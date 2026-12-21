import LeanUI.Scene
/-!
# SceneDamageSpec — U7 stable-node invalidation
-/
namespace LeanUI.Spec

open LeanUI

private def oldBox : Rect := { x := 10, y := 20, w := 40, h := 30 }
private def newBox : Rect := { x := 50, y := 20, w := 40, h := 30 }
private def rec (r : Rect) (fp : UInt64) : SceneNodeRecord :=
  { id := 7, effectBoundsDev := r, fingerprint := fp }

/-- Identical records are quiescent. -/
theorem identical_records_quiescent : diffSceneNodes #[rec oldBox 1] #[rec oldBox 1] = {} := by
  decide

/-- Moving a node damages both its old and new paint bounds. -/
theorem moved_node_damages_old_and_new :
    let d := (diffSceneNodes #[rec oldBox 1] #[rec newBox 2]).damage
    d.covers 10 20 = true ∧ d.covers 50 20 = true := by
  decide

/-- Removal and insertion remain visible changes. -/
theorem removal_and_insertion_change :
    (diffSceneNodes #[rec oldBox 1] #[]).changed = [7] ∧
    (diffSceneNodes #[] #[rec newBox 2]).changed = [7] := by
  decide

end LeanUI.Spec

namespace LeanUI.Spec.SceneDamage

/-- A local draw can transform the accumulated color at the sample. The environment
    (including resolved clips, texture contents and blending) is fixed across frames. -/
abbrev Shade := Prim → Int → Int → Color → Color

def hits (x y : Int) (p : Prim) : Bool :=
  p.bounds.any fun r => r.contains x y

def pixel (shade : Shade) (x y : Int) (clear : Color) (draws : List Prim) : Color :=
  draws.foldl (fun c p => if hits x y p then shade p x y c else c) clear

/-- Replay starts from clear, with disjoint draws culled. Outside the damage,
    read the previous device target. -/
def replay (shade : Shade) (clear : Color) (prior : Int → Int → Color)
    (next : List Prim) (dirty : Rect) (x y : Int) : Color :=
  if dirty.contains x y then
    pixel shade x y clear (next.filter fun p => p.intersects dirty) else prior x y

def Covered (dirty : Rect) (edits : List Prim) : Prop :=
  ∀ p ∈ edits, ∀ x y, hits x y p = true → dirty.contains x y = true

private theorem localOnly (shade : Shade) (x y : Int) (draws : List Prim)
    (keep : Prim → Bool) (h : ∀ p ∈ draws, hits x y p = true → keep p = true)
    (clear : Color) :
    pixel shade x y clear (draws.filter keep) = pixel shade x y clear draws := by
  induction draws generalizing clear with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun q hq => h q (by simp [hq]))
    cases hk : keep p with
    | true => simp [pixel, hk] at tail ⊢; apply tail
    | false =>
      have miss : hits x y p = false := by
        cases e : hits x y p with
        | false => rfl
        | true => exact absurd (h p (by simp) e) (by simp [hk])
      simpa [pixel, hk, miss, List.filter_cons] using tail clear

/-- The order on either side of the edit is significant, even with identical bounds. -/
theorem replay_eq_full (shade : Shade) (clear : Color) (before removed added after : List Prim)
    (dirty : Rect) (oldCover : Covered dirty removed) (newCover : Covered dirty added)
    (x y : Int) :
    replay shade clear (fun i j => pixel shade i j clear (before ++ removed ++ after))
      (before ++ added ++ after) dirty x y =
      pixel shade x y clear (before ++ added ++ after) := by
  unfold replay
  split
  next inside =>
    apply localOnly
    intro p _ hp
    unfold hits at hp
    unfold Prim.intersects
    cases e : p.bounds with
    | none => rfl
    | some r =>
      simp [e, Rect.contains] at hp inside ⊢
      omega
  next outside =>
    have erase (edits : List Prim) (cov : Covered dirty edits) :
        pixel shade x y clear (before ++ edits ++ after) =
        pixel shade x y clear (before ++ after) := by
      have empty := localOnly shade x y edits (fun _ => false)
        (fun p h hp => False.elim (outside (cov p h x y hp))) (pixel shade x y clear before)
      have nil : edits.filter (fun _ => false) = [] := by simp [List.filter_eq_nil_iff]
      simp [pixel, nil] at empty
      simp only [pixel, List.foldl_append]
      rw [← empty]
    exact (erase removed oldCover).trans (erase added newCover).symm

private def ink : Shade
  | .quad _ c _ _ _, _, _, _ => c
  | _, _, _, c => c

private def dot (c : Color) : Prim := .quad ⟨1, 0, 1, 1⟩ c 0 0 0
private def priorInk (x y : Int) := pixel ink x y 0 [dot 1, dot 2]

theorem reorder_repaint :
    replay ink 0 priorInk [dot 2, dot 1] ⟨1, 0, 1, 1⟩ 1 0 = 1 ∧
    replay ink 0 priorInk [] ⟨1, 0, 1, 1⟩ 1 0 = 0 := by decide

/-- A bounds-only or unordered diff misses this change. -/
theorem missed_reorder_mutant :
    replay ink 0 priorInk [dot 2, dot 1] ⟨0, 0, 1, 1⟩ 1 0 ≠
    pixel ink 1 0 0 [dot 2, dot 1] := by decide

theorem stale_target_mutant :
    replay ink 0 (fun _ _ => 1) [dot 1, dot 2] ⟨0, 0, 1, 1⟩ 1 0 ≠ priorInk 1 0 := by decide

/-! ## Scoped backdrop blur

A layer-scoped blur reads pixels inside `haloRect blurClip sigma` (the three-pass box support
`σ + 2(σ − 1) ≤ 3σ`) and writes inside `blurClip`. When `blurDisjoint blurClip dirty sigma = true`,
skipping the blur during partial replay over `dirty` produces the exact same pixel at every
`(x, y)` as a full evaluation `evalWithScopedBlur`. When `dirty` touches the halo boundary
outside `blurClip` but inside `haloRect`, skipping the blur corrupts a pixel inside `blurClip`.
-/

/-- Three-pass box halo: `sigma + 2 * (sigma - 1) = 3 * sigma - 2`, covered by `3 * sigma`. -/
def blurHalo (sigma : Nat) : Int :=
  if sigma = 0 then 0 else (3 * sigma : Nat)

def haloRect (clip : Rect) (sigma : Nat) : Rect :=
  let halo := blurHalo sigma
  ⟨clip.x - halo, clip.y - halo, clip.w + 2 * halo, clip.h + 2 * halo⟩

/-- The blur reads `haloRect` and writes `clip`. Both are disjoint from `dirty`. -/
def blurDisjoint (clip dirty : Rect) (sigma : Nat) : Bool :=
  let h := haloRect clip sigma
  (h.right ≤ dirty.x || dirty.right ≤ h.x || h.bottom ≤ dirty.y || dirty.bottom ≤ h.y) &&
    (clip.right ≤ dirty.x || dirty.right ≤ clip.x || clip.bottom ≤ dirty.y || dirty.bottom ≤ clip.y)

/-- A non-local blur operator transforming an input framebuffer into a blurred pixel value. -/
abbrev BlurKernel := (Int → Int → Color) → Int → Int → Color

/-- A blur kernel with support `haloRect clip sigma` reads only input pixels inside that halo
when evaluating any output pixel inside `clip`. -/
def ReadsOnlyHalo (clip : Rect) (sigma : Nat) (k : BlurKernel) : Prop :=
  ∀ (fb1 fb2 : Int → Int → Color),
    (∀ sx sy, (haloRect clip sigma).contains sx sy = true → fb1 sx sy = fb2 sx sy) →
    ∀ x y, clip.contains x y = true → k fb1 x y = k fb2 x y

/-- Full evaluation of a scene with a layer-scoped non-local blur: draw `before`, apply `kernel`
inside `blurClip` (sampling `before`'s framebuffer), then draw `after`. -/
def evalWithScopedBlur (shade : Shade) (kernel : BlurKernel) (clear : Color)
    (before : List Prim) (blurClip : Rect) (after : List Prim) (x y : Int) : Color :=
  let pre (i j : Int) := pixel shade i j clear before
  let mid := if blurClip.contains x y then kernel pre x y else pre x y
  pixel shade x y mid after

/-- Partial replay that skips the layer-scoped blur inside `dirty` and retains `prior` outside. -/
def replaySkipScopedBlur (shade : Shade) (clear : Color) (prior : Int → Int → Color)
    (before after : List Prim) (dirty : Rect) (x y : Int) : Color :=
  if dirty.contains x y then
    let mid := pixel shade x y clear (before.filter fun p => p.intersects dirty)
    pixel shade x y mid (after.filter fun p => p.intersects dirty)
  else
    prior x y

private theorem erase_covered (shade : Shade) (x y : Int) (clear : Color)
    (pre edits post : List Prim) (dirty : Rect)
    (hcov : Covered dirty edits) (hout : dirty.contains x y = false) :
    pixel shade x y clear (pre ++ edits ++ post) = pixel shade x y clear (pre ++ post) := by
  have empty := localOnly shade x y edits (fun _ => false)
    (fun p h hp => by have hc := hcov p h x y hp; rw [hc] at hout; cases hout)
    (pixel shade x y clear pre)
  have nil : edits.filter (fun _ => false) = [] := by simp [List.filter_eq_nil_iff]
  simp [pixel, nil] at empty
  simp only [pixel, List.foldl_append]
  rw [← empty]

private theorem contains_iff (r : Rect) (px py : Int) :
    r.contains px py = true ↔ r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h := by
  unfold Rect.contains Rect.right Rect.bottom
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩, decide_eq_true h4⟩

private theorem disjoint_clip_of_blurDisjoint (clip dirty : Rect) (sigma : Nat)
    (hdisj : blurDisjoint clip dirty sigma = true) (x y : Int)
    (hd : dirty.contains x y = true) : clip.contains x y = false := by
  simp only [blurDisjoint, Rect.right, Rect.bottom, Bool.and_eq_true, Bool.or_eq_true] at hdisj
  cases hc : clip.contains x y with
  | false => rfl
  | true =>
    rw [contains_iff] at hd hc
    rcases hdisj.2 with ((h | h) | h) | h <;> (have := of_decide_eq_true h; omega)

private theorem disjoint_halo_of_blurDisjoint (clip dirty : Rect) (sigma : Nat)
    (hdisj : blurDisjoint clip dirty sigma = true) (sx sy : Int)
    (hh : (haloRect clip sigma).contains sx sy = true) : dirty.contains sx sy = false := by
  simp only [blurDisjoint, Rect.right, Rect.bottom, Bool.and_eq_true, Bool.or_eq_true] at hdisj
  cases hd : dirty.contains sx sy with
  | false => rfl
  | true =>
    rw [contains_iff] at hd hh
    rcases hdisj.1 with ((h | h) | h) | h <;> (have := of_decide_eq_true h; omega)

/-- Main theorem: when a layer-scoped blur's `haloRect` and `blurClip` are disjoint from `dirty`,
and all edits in `before` and `after` are covered by `dirty`, skipping the blur during partial
replay matches full `evalWithScopedBlur` at every pixel `(x, y)`. -/
theorem replay_scoped_blur_disjoint_eq_full (shade : Shade) (kernel : BlurKernel) (clear : Color)
    (b1 removedB addedB b2 a1 removedA addedA a2 : List Prim)
    (blurClip dirty : Rect) (sigma : Nat)
    (hhalo : ReadsOnlyHalo blurClip sigma kernel)
    (hdisj : blurDisjoint blurClip dirty sigma = true)
    (hremB : Covered dirty removedB) (haddB : Covered dirty addedB)
    (hremA : Covered dirty removedA) (haddA : Covered dirty addedA)
    (x y : Int) :
    let beforeOld := b1 ++ removedB ++ b2
    let beforeNew := b1 ++ addedB ++ b2
    let afterOld := a1 ++ removedA ++ a2
    let afterNew := a1 ++ addedA ++ a2
    let prior := evalWithScopedBlur shade kernel clear beforeOld blurClip afterOld
    replaySkipScopedBlur shade clear prior beforeNew afterNew dirty x y =
      evalWithScopedBlur shade kernel clear beforeNew blurClip afterNew x y := by
  intro beforeOld beforeNew afterOld afterNew prior
  unfold replaySkipScopedBlur
  cases hd : dirty.contains x y with
  | true =>
    simp only [↓reduceIte]
    have hbc : blurClip.contains x y = false :=
      disjoint_clip_of_blurDisjoint blurClip dirty sigma hdisj x y hd
    unfold evalWithScopedBlur
    simp only [hbc, Bool.false_eq_true, ↓reduceIte]
    have hkeep (draws : List Prim) (c0 : Color) :
        pixel shade x y c0 (draws.filter fun p => p.intersects dirty) = pixel shade x y c0 draws := by
      apply localOnly
      intro p _ hp
      unfold hits at hp
      unfold Prim.intersects
      cases e : p.bounds with
      | none => rfl
      | some r =>
        simp [e, Rect.contains] at hp hd ⊢
        omega
    rw [hkeep beforeNew clear, hkeep afterNew (pixel shade x y clear beforeNew)]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold prior evalWithScopedBlur
    dsimp only
    have hpreEq : ∀ sx sy, dirty.contains sx sy = false →
        pixel shade sx sy clear beforeOld = pixel shade sx sy clear beforeNew := fun sx sy hout =>
      (erase_covered shade sx sy clear b1 removedB b2 dirty hremB hout).trans
        (erase_covered shade sx sy clear b1 addedB b2 dirty haddB hout).symm
    have hmid : (if blurClip.contains x y then kernel (fun i j => pixel shade i j clear beforeOld) x y
          else pixel shade x y clear beforeOld) =
        (if blurClip.contains x y then kernel (fun i j => pixel shade i j clear beforeNew) x y
          else pixel shade x y clear beforeNew) := by
      cases hbc : blurClip.contains x y with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hpreEq x y hd
      | true =>
        simp only [↓reduceIte]
        exact hhalo _ _ (fun sx sy hh =>
          hpreEq sx sy (disjoint_halo_of_blurDisjoint blurClip dirty sigma hdisj sx sy hh)) x y hbc
    rw [hmid]
    exact (erase_covered shade x y _ a1 removedA a2 dirty hremA hd).trans
      (erase_covered shade x y _ a1 addedA a2 dirty haddA hd).symm

/-- Concrete non-local blur kernel reading 2 px to the right (inside `haloRect clip 3`). -/
def haloSampleKernel : BlurKernel :=
  fun fb x y => fb (x + 2) y

theorem haloSampleKernel_readsOnlyHalo :
    ReadsOnlyHalo ⟨0, 0, 4, 4⟩ 3 haloSampleKernel := by
  intro fb1 fb2 heq x y hxy
  apply heq
  rw [contains_iff] at hxy ⊢
  simp [haloRect, blurHalo] at hxy ⊢
  omega

/-- Mutant refutation: `haloDirty = ⟨5, 0, 1, 1⟩` lies strictly outside `blurClip = ⟨0, 0, 4, 4⟩`
(so a clip-only disjointness check skips the blur), yet inside `haloRect blurClip 3`.
Skipping the blur corrupts pixel `(3, 0)` inside `blurClip` (`0 ≠ 9`). -/
theorem overlapping_blur_skip_mutant_refuted :
    let blurClip : Rect := ⟨0, 0, 4, 4⟩
    let haloDirty : Rect := ⟨5, 0, 1, 1⟩
    let beforeNew : List Prim := [.quad haloDirty 9 0 0 0]
    let prior := evalWithScopedBlur ink haloSampleKernel 0 [] blurClip []
    blurClip.contains 5 0 = false ∧
    (haloRect blurClip 3).contains 5 0 = true ∧
    blurDisjoint blurClip haloDirty 3 = false ∧
    replaySkipScopedBlur ink 0 prior beforeNew [] haloDirty 3 0 ≠
      evalWithScopedBlur ink haloSampleKernel 0 beforeNew blurClip [] 3 0 := by
  decide

end LeanUI.Spec.SceneDamage
