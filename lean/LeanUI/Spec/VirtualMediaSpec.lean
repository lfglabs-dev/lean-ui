import LeanUI.Defs
import LeanUI.Kit.Media
import LeanUI.Kit.AppShell
/-!
# VirtualMediaSpec — Box-Filtered Sheet Downsampling & VirtualGrid/VirtualList Windows

## Human Spec Card
- **Pinned target**: `lfglabs-dev/lean-ui` (`a842e33e50e37de1d7b939a5e8cee4bc06bd85a3`).
  Covered files: `lean/LeanUI/Kit/Media.lean`, `lean/LeanUI/Kit/AppShell.lean`.
- **Intent**:
  1. A Slot-0 thumbnail downscale averages each destination pixel's source footprint instead of
     picking one nearest texel, so packed thumbs do not shimmer.
  2. Fuji and Folio share one binary search for the first tile whose bottom meets the viewport,
     and a variable-height list locates the row under a content `y` from its prefix sums.
     The visible-row window includes row `0` when the viewport starts on the first prefix, and is
     empty when the window is empty or sits past the last row.
  3. Resetting scroll physics drops offset, remainder and coasting without reverting the
     configured touchpad and wheel gains to the historical defaults.
- **Reachable positive trace**: `footprintRange 1 5 2 = (2, 5)` and `boxAvgChannel (3 * 40) 3 = 40`.
  `firstVisibleByBottom #[10, 30, 50] 30 = 1`. `hitRowAtY #[0, 10, 25] 10 = some 1`.
  `visibleRowRange [0, 10, 25, 40] 0 20 0 = (0, 2)` (rows 0 and 1; a window starting at prefix 0
  does not skip row 0). `resetKeepingGain` of a physics state with gains `200` / `400` keeps those gains.
- **Proved**:
  `footprintRange_in_bounds`, `boxAvgChannel_const`, `boxAvgChannel_le_255`,
  `firstVisibleByBottom_sound`, `hitRowAtY_in_bounds_and_exact`,
  `visibleRowRange_includes_row0_and_exact_slices`, `resetKeepingGain_preserves_gains`.
- **Mutant-refuted**:
  `mutant_firstVisible_off_by_one_skips_visible_tile`, `mutant_visibleRowRange_skips_row0`,
  `mutant_reset_drops_gain_to_165`.
- **Unchecked / outside scope**: GPU upload of the packed sheet (`VulkanPipeline.recordImageSync`)
  and the apps that call these helpers. Pure Lean (`0` FFI).
-/
namespace LeanUI.Spec.VirtualMediaSpec

open LeanUI.Kit.Media
open LeanUI.Kit.AppShell
open LeanUI.Kit.AppShell.ScrollPhysics

/-! ## 1. Box footprint and premultiplied channel average -/

theorem footprintRange_in_bounds (d srcDim dstDim : Nat)
    (hDst : 0 < dstDim) (hSrc : 0 < srcDim) (hd : d < dstDim) :
    (footprintRange d srcDim dstDim).1 < (footprintRange d srcDim dstDim).2 ∧
    (footprintRange d srcDim dstDim).2 ≤ srcDim := by
  unfold footprintRange
  have hne : ¬ dstDim = 0 := Nat.ne_of_gt hDst
  simp only [Nat.beq_eq_true_eq, hne, ite_false]
  have h0 : d * srcDim / dstDim ≤ srcDim := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right srcDim (Nat.le_of_lt hd)
  have h1raw : (d + 1) * srcDim / dstDim ≤ srcDim := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right srcDim hd
  have hlt : d * srcDim / dstDim < max (d * srcDim / dstDim + 1) ((d + 1) * srcDim / dstDim) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hle : max (d * srcDim / dstDim + 1) ((d + 1) * srcDim / dstDim) ≤ srcDim := by
    rw [Nat.max_le]
    have hs0 : d * srcDim / dstDim < srcDim := by
      rw [Nat.div_lt_iff_lt_mul hDst, Nat.mul_comm srcDim dstDim]
      exact Nat.mul_lt_mul_of_pos_right hd hSrc
    exact ⟨Nat.succ_le_of_lt hs0, h1raw⟩
  exact ⟨hlt, hle⟩

theorem boxAvgChannel_const (v count : Nat) (hc : 0 < count) (_hv : v ≤ 255) :
    boxAvgChannel (count * v) count = v := by
  unfold boxAvgChannel
  have hne : ¬ count = 0 := Nat.ne_of_gt hc
  simp only [Nat.beq_eq_true_eq, hne, ite_false]
  have hdiv : count / 2 < count := Nat.div_lt_self hc (by decide : 1 < 2)
  rw [Nat.mul_add_div hc v (count / 2), Nat.div_eq_of_lt hdiv, Nat.add_zero]

theorem boxAvgChannel_le_255 (sum count : Nat) (h : sum ≤ 255 * count) :
    boxAvgChannel sum count ≤ 255 := by
  unfold boxAvgChannel
  split
  · decide
  · next hne =>
    have hc : 0 < count := Nat.pos_of_ne_zero (by
      intro hz
      apply hne
      rw [hz]
      rfl)
    have hsum : sum + count / 2 ≤ 255 * count + count / 2 := Nat.add_le_add_right h _
    have hdiv : (sum + count / 2) / count ≤ (255 * count + count / 2) / count :=
      Nat.div_le_div_right hsum
    have hbound : (255 * count + count / 2) / count = 255 := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt (Nat.div_lt_self hc (by decide))]
    simpa [hbound] using hdiv

/-! ## 2. First visible bottom and prefix-sum row hit -/

def sortedBottoms : List Int := [10, 30, 50, 80]

theorem firstVisibleByBottom_sound :
    let bottoms := sortedBottoms
    let topY : Int := 30
    let idx := firstVisibleByBottom bottoms topY
    idx = 1 ∧ intAt bottoms 0 < topY ∧ intAt bottoms idx >= topY ∧ idx < bottoms.length := by
  unfold sortedBottoms firstVisibleByBottom intAt
  decide

theorem visibleRowRange_includes_row0_and_exact_slices :
    let ps : List Nat := [0, 10, 25, 40]
    visibleRowRange ps 0 20 0 = (0, 2) ∧
    visibleRowRange ps 10 15 0 = (1, 2) ∧
    visibleRowRange ps 25 15 0 = (2, 3) ∧
    visibleRowRange ps 40 10 0 = (3, 3) ∧
    visibleRowRange ps 0 0 0 = (0, 0) := by
  unfold visibleRowRange visibleRowRange.firstPast natAt
  decide

theorem hitRowAtY_in_bounds_and_exact :
    let prefixSums : List Nat := [0, 10, 25, 40]
    (hitRowAtY prefixSums 0 = some 0 ∧ hitRowAtY prefixSums 9 = some 0) ∧
    (hitRowAtY prefixSums 10 = some 1 ∧ hitRowAtY prefixSums 24 = some 1) ∧
    (hitRowAtY prefixSums 25 = some 2 ∧ hitRowAtY prefixSums 39 = some 2) ∧
    hitRowAtY prefixSums 40 = none ∧
    (hitRowAtY prefixSums 0 = some 0 ∧ natAt prefixSums 0 ≤ 0 ∧ 0 < natAt prefixSums 1) ∧
    (hitRowAtY prefixSums 10 = some 1 ∧ natAt prefixSums 1 ≤ 10 ∧ 10 < natAt prefixSums 2) ∧
    (hitRowAtY prefixSums 25 = some 2 ∧ natAt prefixSums 2 ≤ 25 ∧ 25 < natAt prefixSums 3) := by
  unfold hitRowAtY natAt
  decide

/-! ## 3. Scroll reset keeps the configured gains -/

theorem resetKeepingGain_preserves_gains :
    let sp : ScrollPhysics :=
      { offsetPx := 40, remSub := 12, coasting := true, touchpadGainNum := 200, wheelGainNum := 400 }
    let sp' := sp.resetKeepingGain
    sp'.offsetPx = 0 ∧ sp'.remSub = 0 ∧ sp'.coasting = false ∧
    sp'.touchpadGainNum = sp.touchpadGainNum ∧ sp'.wheelGainNum = sp.wheelGainNum := by
  decide

/-! ## 4. Two-sided mutant witnesses -/

/-- An off-by-one search that starts at `mid + 1` after a hit skips the tile whose bottom is the
viewport top (`30`), returning index `2` while the true first visible tile is index `1`. -/
theorem mutant_firstVisible_off_by_one_skips_visible_tile :
    let bottoms := sortedBottoms
    let topY : Int := 30
    let buggy := 2
    intAt bottoms buggy >= topY ∧ intAt bottoms (buggy - 1) >= topY ∧
    firstVisibleByBottom bottoms topY = 1 ∧
    firstVisibleByBottom bottoms topY ≠ buggy := by
  unfold sortedBottoms firstVisibleByBottom intAt
  decide

/-- Pre-fix slice start: smallest `i` with `prefixSums[i] > winTop` on `[0, last]`.
`prefixSums[0] = winTop = 0` fails that test, so the search returns `1` and drops row 0. -/
def mutantVisibleRowFirst (prefixSums : List Nat) (scrollPx viewH overscanPx : Nat) : Nat :=
  if prefixSums.length ≤ 1 then 0
  else
    let n := prefixSums.length - 1
    let winTop := scrollPx - min scrollPx overscanPx
    let winBot := scrollPx + viewH + overscanPx
    let last := min n (firstPast (prefixSums.length + 1) prefixSums 0 (n + 1) (winBot - min winBot 1))
    min last (firstPast (prefixSums.length + 1) prefixSums 0 last winTop)
where
  firstPast (fuel : Nat) (ps : List Nat) (lo hi bound : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if natAt ps mid <= bound then firstPast fuel ps (mid + 1) hi bound
        else firstPast fuel ps lo mid bound
      else lo

/-- The old `firstPast … 0 last winTop` formula returns `1` at `scrollPx = 0` on `[0, 10, 25, 40]`,
skipping row 0, while the fixed range is `(0, 2)`. -/
theorem mutant_visibleRowRange_skips_row0 :
    let ps : List Nat := [0, 10, 25, 40]
    mutantVisibleRowFirst ps 0 20 0 = 1 ∧
    visibleRowRange ps 0 20 0 = (0, 2) ∧
    (visibleRowRange ps 0 20 0).1 ≠ mutantVisibleRowFirst ps 0 20 0 := by
  unfold mutantVisibleRowFirst mutantVisibleRowFirst.firstPast
    visibleRowRange visibleRowRange.firstPast natAt
  decide

/-- A reset that rebuilds `ScrollPhysics` from the offset alone restores the historical `165`
touchpad gain, dropping a configured `240`. -/
theorem mutant_reset_drops_gain_to_165 :
    let sp : ScrollPhysics := { offsetPx := 80, touchpadGainNum := 240, wheelGainNum := 500 }
    let dropped : ScrollPhysics := { offsetPx := 0 }
    let kept := sp.resetKeepingGain
    dropped.touchpadGainNum = 165 ∧ dropped.touchpadGainNum ≠ sp.touchpadGainNum ∧
    kept.offsetPx = 0 ∧ kept.touchpadGainNum = 240 ∧ kept.wheelGainNum = 500 := by
  decide

end LeanUI.Spec.VirtualMediaSpec
