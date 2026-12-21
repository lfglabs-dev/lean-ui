import LeanUI.Swapchain
/-!
# SwapchainSpec — Formal Invariants for LeanUI Vulkan 1.3 Swapchain & Synchronization

Proves the five invariants specified in `docs/specs/leanui-vulkan-swapchain.md` §4.3:
1. `ConservedResource`: WSI acquired count `≤ 1`, bounded 2 frame slots, cross-slot `MAILBOX`
   `imageFence` guard, and no-deadlock fence rule on acquire failure.
2. `ScopedAuthority`: per-image `renderFinished` semaphore indexing is injective across swapchain
   images (disjoint even when `imageCount ≥ 3`).
3. Resize-in-flight & zero-extent recovery: `ready w h n` implies `w > 0 ∧ h > 0 ∧ n ≥ 2`;
   zero extent transitions to `suspendedZeroExtent`; size mismatch forbids submission/present.
4. `StickyFence`: `destroyed` is absorbing across all transitions and `destroy` always sets
   `waitIdleDone = true`.
5. Quiescence preservation: `needsRedraw damage = false` leaves `SwapchainState` untouched.
-/
namespace LeanUI.Spec

open LeanUI.Swapchain

private theorem foldl_acquired_replicate (n : Nat) (acc : Nat) :
    (List.replicate n WsiImageState.withPresentEngine).foldl SwapchainState.acquiredInc acc = acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => exact ih acc

private theorem foldl_acquired_set_withPresentEngine (l : List WsiImageState) (idx : Nat) (acc : Nat) :
    (l.set idx .withPresentEngine).foldl SwapchainState.acquiredInc acc ≤
    l.foldl SwapchainState.acquiredInc acc := by
  induction l generalizing idx acc with
  | nil => simp
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.set, List.foldl]
      cases hd with
      | withPresentEngine => exact Nat.le_refl _
      | acquired _ =>
        have mono : ∀ (xs : List WsiImageState) (a b : Nat), a ≤ b →
            xs.foldl SwapchainState.acquiredInc a ≤
            xs.foldl SwapchainState.acquiredInc b := by
          intro xs
          induction xs with
          | nil => intro a b h; exact h
          | cons x xs ihx =>
            intro a b h
            cases x with
            | withPresentEngine => exact ihx a b h
            | acquired _ => exact ihx (a + 1) (b + 1) (Nat.succ_le_succ h)
        exact mono tl acc (acc + 1) (Nat.le_succ acc)
    | succ i =>
      simp only [List.set, List.foldl]
      exact ih i _

private theorem foldl_acquired_set_acquired_from_zero (l : List WsiImageState) (idx : Nat) (slot : Fin 2)
    (acc : Nat) :
    (l.set idx (.acquired slot)).foldl SwapchainState.acquiredInc acc ≤
    l.foldl SwapchainState.acquiredInc acc + 1 := by
  induction l generalizing idx acc with
  | nil => simp
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.set, List.foldl]
      have shift : ∀ (xs : List WsiImageState) (a : Nat),
          xs.foldl SwapchainState.acquiredInc (a + 1) =
          xs.foldl SwapchainState.acquiredInc a + 1 := by
        intro xs
        induction xs with
        | nil => intro a; rfl
        | cons x xs ihx =>
          intro a
          cases x with
          | withPresentEngine => exact ihx a
          | acquired _ => exact ihx (a + 1)
      cases hd with
      | withPresentEngine =>
        dsimp only [SwapchainState.acquiredInc]
        rw [shift]
        exact Nat.le_refl _
      | acquired _ =>
        dsimp only [SwapchainState.acquiredInc]
        exact Nat.le_succ _
    | succ i =>
      simp only [List.set, List.foldl]
      exact ih i _

/-- Well-formedness predicate for `SwapchainState`. -/
def SwapchainWF (s : SwapchainState) : Prop :=
  (∀ w h n, s.phase = .ready w h n → w > 0 ∧ h > 0 ∧ n ≥ 2 ∧ s.images.length = n ∧ s.imageFence.length = n) ∧
  s.acquiredCount ≤ 1

/-- Invariant 1a: `initOrRecreate` preserves `SwapchainWF` and yields `acquiredCount = 0`. -/
theorem initOrRecreate_wf (s : SwapchainState) (w h n : Nat) (hwf : SwapchainWF s) :
    SwapchainWF (s.initOrRecreate w h n) := by
  unfold SwapchainState.initOrRecreate
  cases hph : s.phase with
  | destroyed => exact hwf
  | deviceLostFallbackShm => exact hwf
  | uninitialized | ready _ _ _ | suspendedZeroExtent | needsRecreate _ _ =>
    by_cases h0 : (w == 0 || h == 0) = true
    · simp only [h0, ↓reduceIte]
      refine ⟨fun _ _ _ h => (by cases h), ?_⟩
      simp [SwapchainState.acquiredCount]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hn : n < 2
      · simp only [hn, ↓reduceIte]
        refine ⟨fun _ _ _ h => (by cases h), ?_⟩
        simp [SwapchainState.acquiredCount]
      · simp only [hn, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro w' h' n' hEq
          injection hEq with hw hh hn'
          subst hw hh hn'
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
          refine ⟨Nat.pos_of_ne_zero h0.1, Nat.pos_of_ne_zero h0.2, Nat.le_of_not_lt hn, ?_, ?_⟩
          · exact List.length_replicate
          · exact List.length_replicate
        · unfold SwapchainState.acquiredCount
          dsimp only
          rw [foldl_acquired_replicate]
          exact Nat.zero_le 1

/-- Invariant 1b (ConservedResource): `onAcquire` never allows more than 1 acquired WSI image. -/
theorem onAcquire_acquiredCount_le_one (s : SwapchainState) (res : WsiResult) (imgIdx : Nat)
    (hwf : SwapchainWF s) :
    (s.onAcquire res imgIdx).acquiredCount ≤ 1 := by
  unfold SwapchainState.onAcquire
  cases hph : s.phase with
  | ready w h n =>
    by_cases ha : s.acquiredCount != 0
    · simp only [ha, ↓reduceIte]; exact hwf.2
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      have hz : s.acquiredCount = 0 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ha
        exact ha
      cases res with
      | success | suboptimal =>
        dsimp only
        by_cases hlt : imgIdx < n
        · simp only [hlt, ↓reduceIte]
          have hguard : ∀ (st : SwapchainState), (st.guardImageFence imgIdx).images = st.images := by
            intro st
            unfold SwapchainState.guardImageFence SwapchainState.waitSlotFence
            cases st.imageFence[imgIdx]? with
            | none => rfl
            | some o =>
              cases o with
              | none => rfl
              | some prev =>
                dsimp only
                by_cases hne : (prev != st.curSlot) = true
                · simp only [hne, ↓reduceIte]
                  cases st.phase <;> rfl
                · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          unfold SwapchainState.acquiredCount
          rw [hguard]
          dsimp only
          have hle := foldl_acquired_set_acquired_from_zero s.images imgIdx s.curSlot 0
          unfold SwapchainState.acquiredCount at hz
          omega
        · simp only [hlt, ↓reduceIte]; exact hwf.2
      | outOfDate | surfaceLost => exact hwf.2
      | deviceLost => simp [SwapchainState.acquiredCount]
  | uninitialized | suspendedZeroExtent | needsRecreate _ _ | deviceLostFallbackShm | destroyed =>
    exact hwf.2

/-- Invariant 1c (No-deadlock fence rule): `OUT_OF_DATE` or `SURFACE_LOST` during `onAcquire`
never unsignals `fences[curSlot]`, preventing `vkWaitForFences` deadlock on the next frame. -/
theorem onAcquire_failure_preserves_fence (s : SwapchainState) (res : WsiResult) (imgIdx : Nat)
    (hfail : res = WsiResult.outOfDate ∨ res = WsiResult.surfaceLost) :
    (s.onAcquire res imgIdx).fences s.curSlot = s.fences s.curSlot := by
  unfold SwapchainState.onAcquire
  cases s.phase with
  | ready w h n =>
    by_cases ha : s.acquiredCount != 0
    · simp [ha]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      rcases hfail with rfl | rfl <;> rfl
  | uninitialized | suspendedZeroExtent | needsRecreate _ _ | deviceLostFallbackShm | destroyed => rfl

/-- Invariant 1d (MAILBOX cross-slot fence guard): after `waitSlotFence prevSlot`, no `imageFence`
entry still references `prevSlot` and `frameSlots prevSlot = .idle`. -/
theorem waitSlotFence_clears_owner (s : SwapchainState) (slot : Fin 2)
    (hactive : s.phase ≠ .destroyed ∧ s.phase ≠ .deviceLostFallbackShm) :
    (s.waitSlotFence slot).frameSlots slot = .idle ∧
    ∀ (i : Nat), (s.waitSlotFence slot).imageFence[i]? ≠ some (some slot) := by
  unfold SwapchainState.waitSlotFence
  cases hph : s.phase with
  | destroyed => exact absurd hph hactive.1
  | deviceLostFallbackShm => exact absurd hph hactive.2
  | uninitialized | ready _ _ _ | suspendedZeroExtent | needsRecreate _ _ =>
    refine ⟨by simp, ?_⟩
    intro i
    simp only [List.getElem?_map]
    cases s.imageFence[i]? with
    | none => simp
    | some opt =>
      simp only [Option.map_some]
      by_cases heq : opt == some slot
      · simp [heq]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, ne_eq, Option.some.injEq]
        intro h
        exact heq (by simp [h])

/-- Invariant 1e: `onSubmitAndPresent` returns the image to `.withPresentEngine` so `acquiredCount`
never grows. -/
theorem onSubmitAndPresent_acquiredCount_le (s : SwapchainState) (bw bh imgIdx : Nat)
    (res : WsiResult) (hwf : SwapchainWF s) :
    (s.onSubmitAndPresent bw bh imgIdx res).acquiredCount ≤ 1 := by
  unfold SwapchainState.onSubmitAndPresent
  by_cases hcan : s.canSubmit bw bh imgIdx = true
  · simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hstep : (s.images.set imgIdx .withPresentEngine).foldl SwapchainState.acquiredInc 0 ≤ 1 :=
      Nat.le_trans (foldl_acquired_set_withPresentEngine s.images imgIdx 0) hwf.2
    cases s.phase <;> cases res
    all_goals simp [SwapchainState.acquiredCount]
    all_goals exact hstep
  · simp [hcan, hwf.2]

/-- Invariant 2a (ScopedAuthority): `renderFinishedSemIndex` is strictly injective across swapchain
images, so distinct swapchain images never alias a `renderFinished` semaphore even when
`imageCount ≥ 3`. -/
theorem renderFinishedSemIndex_injective (i j : Nat) (h : i ≠ j) :
    SwapchainState.renderFinishedSemIndex i ≠ SwapchainState.renderFinishedSemIndex j :=
  h

/-- Invariant 2b: `imageAvailableSemIndex` is injective across frame slots `Fin 2`. -/
theorem imageAvailableSemIndex_injective (a b : Fin 2) (h : a ≠ b) :
    SwapchainState.imageAvailableSemIndex a ≠ SwapchainState.imageAvailableSemIndex b := by
  intro heq
  exact h (Fin.ext heq)

/-- Inductive `SwapchainWF` preservation for `waitSlotFence`. -/
theorem waitSlotFence_wf (s : SwapchainState) (slot : Fin 2) (hwf : SwapchainWF s) :
    SwapchainWF (s.waitSlotFence slot) := by
  unfold SwapchainState.waitSlotFence
  cases hph : s.phase with
  | destroyed | deviceLostFallbackShm => exact hwf
  | uninitialized | ready _ _ _ | suspendedZeroExtent | needsRecreate _ _ =>
    refine ⟨?_, hwf.2⟩
    intro w h n hEq
    have hprev := hwf.1 w h n (hph.trans hEq)
    exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1, by simp [hprev.2.2.2.2]⟩

/-- Inductive `SwapchainWF` preservation for `onExtentChanged`. -/
theorem onExtentChanged_wf (s : SwapchainState) (bw bh : Nat) (hwf : SwapchainWF s) :
    SwapchainWF (s.onExtentChanged bw bh) := by
  unfold SwapchainState.onExtentChanged
  cases hph : s.phase with
  | destroyed | deviceLostFallbackShm => exact hwf
  | ready w h n =>
    by_cases h0 : (bw == 0 || bh == 0) = true
    · simp only [h0, ↓reduceIte]
      exact ⟨fun _ _ _ hEq => (by cases hEq), by simp [SwapchainState.acquiredCount]⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hne : (w != bw || h != bh) = true
      · simp only [hne, ↓reduceIte]
        exact ⟨fun _ _ _ hEq => (by cases hEq), hwf.2⟩
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hwf
  | suspendedZeroExtent =>
    by_cases hp : (bw > 0 && bh > 0) = true
    · simp only [hp, ↓reduceIte]
      exact ⟨fun _ _ _ hEq => (by cases hEq), hwf.2⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact hwf
  | needsRecreate _ _ =>
    by_cases h0 : (bw == 0 || bh == 0) = true
    · simp only [h0, ↓reduceIte]
      exact ⟨fun _ _ _ hEq => (by cases hEq), hwf.2⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ _ _ hEq => (by cases hEq), hwf.2⟩
  | uninitialized =>
    by_cases h0 : (bw == 0 || bh == 0) = true
    · simp only [h0, ↓reduceIte]
      exact ⟨fun _ _ _ hEq => (by cases hEq), hwf.2⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hwf

/-- Inductive `SwapchainWF` preservation for `onAcquire`. -/
theorem onAcquire_wf (s : SwapchainState) (res : WsiResult) (imgIdx : Nat) (hwf : SwapchainWF s) :
    SwapchainWF (s.onAcquire res imgIdx) := by
  refine ⟨?_, onAcquire_acquiredCount_le_one s res imgIdx hwf⟩
  unfold SwapchainState.onAcquire
  cases hph : s.phase with
  | ready w h n =>
    by_cases ha : s.acquiredCount != 0
    · simp only [ha, ↓reduceIte]; exact hwf.1
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      cases res with
      | success | suboptimal =>
        dsimp only
        by_cases hlt : imgIdx < n
        · simp only [hlt, ↓reduceIte]
          intro w' h' n' hEq
          have hprev := hwf.1 w h n hph
          unfold SwapchainState.guardImageFence at hEq ⊢
          dsimp only at hEq ⊢
          cases hget : s.imageFence[imgIdx]? with
          | none =>
            simp only [hget] at hEq ⊢
            injection hEq with hw hh hn
            subst hw hh hn
            exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, by simp [hprev.2.2.2.1], hprev.2.2.2.2⟩
          | some o =>
            cases o with
            | none =>
              simp only [hget] at hEq ⊢
              injection hEq with hw hh hn
              subst hw hh hn
              exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, by simp [hprev.2.2.2.1], hprev.2.2.2.2⟩
            | some prev =>
              simp only [hget] at hEq ⊢
              by_cases hne : (prev != s.curSlot) = true
              · simp only [hne, ↓reduceIte, SwapchainState.waitSlotFence] at hEq ⊢
                injection hEq with hw hh hn
                subst hw hh hn
                exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, by simp [hprev.2.2.2.1], by simp [hprev.2.2.2.2]⟩
              · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
                injection hEq with hw hh hn
                subst hw hh hn
                exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, by simp [hprev.2.2.2.1], hprev.2.2.2.2⟩
        · simp only [hlt, ↓reduceIte]; exact hwf.1
      | outOfDate | surfaceLost => intro _ _ _ hEq; cases hEq
      | deviceLost => intro _ _ _ hEq; cases hEq
  | uninitialized | suspendedZeroExtent | needsRecreate _ _ | deviceLostFallbackShm | destroyed =>
    exact hwf.1

/-- Inductive `SwapchainWF` preservation for `onSubmitAndPresent`. -/
theorem onSubmitAndPresent_wf (s : SwapchainState) (bw bh imgIdx : Nat) (res : WsiResult)
    (hwf : SwapchainWF s) : SwapchainWF (s.onSubmitAndPresent bw bh imgIdx res) := by
  refine ⟨?_, onSubmitAndPresent_acquiredCount_le s bw bh imgIdx res hwf⟩
  unfold SwapchainState.onSubmitAndPresent
  by_cases hcan : s.canSubmit bw bh imgIdx = true
  · simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hph : s.phase with
    | ready w h n =>
      have hprev := hwf.1 w h n hph
      cases res with
      | outOfDate | suboptimal | surfaceLost => intro _ _ _ hEq; cases hEq
      | deviceLost => intro _ _ _ hEq; cases hEq
      | success =>
        intro w' h' n' hEq
        dsimp only at hEq ⊢
        injection hEq with hw hh hn
        subst hw hh hn
        exact ⟨hprev.1, hprev.2.1, hprev.2.2.1,
          by simpa using hprev.2.2.2.1,
          by simpa using hprev.2.2.2.2⟩
    | uninitialized | suspendedZeroExtent | needsRecreate _ _ | deviceLostFallbackShm | destroyed =>
      simp [SwapchainState.canSubmit, SwapchainState.isReadyForExtent, hph] at hcan
  · simp only [hcan, Bool.not_false, ↓reduceIte]; exact hwf.1

/-- Inductive `SwapchainWF` preservation for `onDeviceLost` and `destroy`. -/
theorem onDeviceLost_wf (s : SwapchainState) (hwf : SwapchainWF s) :
    SwapchainWF s.onDeviceLost := by
  unfold SwapchainState.onDeviceLost
  cases s.phase with
  | destroyed => exact hwf
  | _ => exact ⟨fun _ _ _ hEq => (by cases hEq), by simp [SwapchainState.acquiredCount]⟩

theorem destroy_wf (s : SwapchainState) : SwapchainWF s.destroy :=
  ⟨fun _ _ _ hEq => (by cases hEq), by simp [SwapchainState.destroy, SwapchainState.acquiredCount]⟩

/-- Universal `MAILBOX` cross-slot re-acquire readiness: after `onAcquire .success imgIdx` on an
idle slot in a well-formed ready swapchain, `canSubmit w h imgIdx = true` regardless of whether
another slot previously owned `imageFence[imgIdx]`. -/
theorem onAcquire_success_enables_canSubmit (s : SwapchainState) (w h n imgIdx : Nat)
    (hwf : SwapchainWF s) (hph : s.phase = .ready w h n)
    (hacq : s.acquiredCount = 0) (hidle : s.frameSlots s.curSlot = .idle) (hlt : imgIdx < n) :
    (s.onAcquire .success imgIdx).canSubmit w h imgIdx = true := by
  have hprev := hwf.1 w h n hph
  have himLen : imgIdx < s.images.length := by rw [hprev.2.2.2.1]; exact hlt
  have hifLen : imgIdx < s.imageFence.length := by rw [hprev.2.2.2.2]; exact hlt
  unfold SwapchainState.onAcquire
  rw [hph]
  simp only [hacq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlt]
  unfold SwapchainState.guardImageFence
  dsimp only
  cases hget : s.imageFence[imgIdx]? with
  | none =>
    simp [List.getElem?_eq_getElem hifLen] at hget
  | some o =>
    cases o with
    | none =>
      unfold SwapchainState.canSubmit SwapchainState.isReadyForExtent
      simp [hprev.1, hprev.2.1, hprev.2.2.1, List.getElem?_set_self himLen, hidle, hget]
    | some prev =>
      dsimp only
      by_cases hne : (prev != s.curSlot) = true
      · simp only [hne, ↓reduceIte, SwapchainState.waitSlotFence]
        unfold SwapchainState.canSubmit SwapchainState.isReadyForExtent
        simp [hprev.1, hprev.2.1, hprev.2.2.1, List.getElem?_set_self himLen, hidle, List.getElem?_map, hget]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have heq : prev = s.curSlot := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
          exact hne
        subst heq
        unfold SwapchainState.canSubmit SwapchainState.isReadyForExtent
        simp [hprev.1, hprev.2.1, hprev.2.2.1, List.getElem?_set_self himLen, hidle, hget]

/-- Failed `vkQueuePresentKHR` (`outOfDate` / `surfaceLost` / `deviceLost`) never increments
`presentCount` in `SwapchainState`. -/
theorem onSubmitAndPresent_failed_presentCount_unchanged (s : SwapchainState)
    (bw bh imgIdx : Nat) (res : WsiResult)
    (hfail : res = .outOfDate ∨ res = .surfaceLost ∨ res = .deviceLost) :
    (s.onSubmitAndPresent bw bh imgIdx res).presentCount = s.presentCount := by
  unfold SwapchainState.onSubmitAndPresent
  by_cases hcan : s.canSubmit bw bh imgIdx = true
  · simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hfail with rfl | rfl | rfl <;> cases s.phase <;> rfl
  · simp [hcan]

/-- Invariant 3a (Zero-extent guard): `initOrRecreate` with `w = 0 ∨ h = 0` transitions any live
swapchain to `suspendedZeroExtent` rather than creating a zero-extent swapchain. -/
theorem initOrRecreate_zero_extent_suspends (s : SwapchainState) (w h n : Nat)
    (hlive : s.phase ≠ .destroyed ∧ s.phase ≠ .deviceLostFallbackShm)
    (hzero : w = 0 ∨ h = 0) :
    (s.initOrRecreate w h n).phase = .suspendedZeroExtent := by
  unfold SwapchainState.initOrRecreate
  have hcond : (w == 0 || h == 0) = true := by
    rcases hzero with rfl | rfl <;> simp
  cases hph : s.phase with
  | destroyed => exact absurd hph hlive.1
  | deviceLostFallbackShm => exact absurd hph hlive.2
  | uninitialized | ready _ _ _ | suspendedZeroExtent | needsRecreate _ _ =>
    simp [hcond]

/-- Invariant 3b (Resize-in-flight guard): submitting with a mismatched extent `(bw, bh) ≠ (w, h)`
is rejected (`canSubmit = false`) and leaves `presentCount` unchanged. -/
theorem submit_mismatched_extent_forbidden (s : SwapchainState) (w h n bw bh imgIdx : Nat)
    (res : WsiResult) (hph : s.phase = .ready w h n) (hne : w ≠ bw ∨ h ≠ bh) :
    s.canSubmit bw bh imgIdx = false ∧
    (s.onSubmitAndPresent bw bh imgIdx res).presentCount = s.presentCount := by
  have hready : s.isReadyForExtent bw bh = false := by
    unfold SwapchainState.isReadyForExtent
    rw [hph]
    rcases hne with hw | hh
    · have : (w == bw) = false := beq_false_of_ne hw
      simp [this]
    · have : (h == bh) = false := beq_false_of_ne hh
      simp [this]
  have hcan : s.canSubmit bw bh imgIdx = false := by
    simp [SwapchainState.canSubmit, hready]
  refine ⟨hcan, ?_⟩
  simp [SwapchainState.onSubmitAndPresent, hcan]

/-- Invariant 4 (StickyFence): `destroy` always runs `waitIdleDone = true` and enters `.destroyed`,
and `.destroyed` is permanently absorbing across `initOrRecreate`, `onExtentChanged`, `onAcquire`,
`onSubmitAndPresent`, and `onDeviceLost`. -/
theorem destroy_waitIdle_and_absorbing (s : SwapchainState) (w h n bw bh imgIdx : Nat)
    (res : WsiResult) :
    let d := s.destroy
    d.phase = .destroyed ∧
    d.waitIdleDone = true ∧
    (d.initOrRecreate w h n).phase = .destroyed ∧
    (d.onExtentChanged bw bh).phase = .destroyed ∧
    (d.onAcquire res imgIdx).phase = .destroyed ∧
    (d.onSubmitAndPresent bw bh imgIdx res).phase = .destroyed ∧
    d.onDeviceLost.phase = .destroyed := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp [SwapchainState.destroy, SwapchainState.onSubmitAndPresent,
    SwapchainState.canSubmit, SwapchainState.isReadyForExtent]

/-- Invariant 5 (Quiescence preservation): when `needsRedraw damage = false`, `stepDamageGate`
leaves the entire `SwapchainState` (including `acquireCount`, `submitCount`, `presentCount`)
untouched for any `onDirty` callback. -/
theorem stepDamageGate_quiescent_unchanged (s : SwapchainState) (damage : Damage)
    (onDirty : SwapchainState → SwapchainState) (hq : needsRedraw damage = false) :
    s.stepDamageGate damage onDirty = s := by
  simp [SwapchainState.stepDamageGate, hq]

/-! ## Per-image damage ledger & pixel-exact partial swapchain resolve

Models the backing framebuffer `backing : Int → Int → Color` and each swapchain image
`swapImgs : List (Int → Int → Color)` directly. Proves by induction over arbitrary
`(imgIdx, area, newBacking, committed)` step sequences that whenever each backing update
is confined to `area`, a committed present of `imgIdx` via `resolveCopyRect` +
`recordBackingDamage` + `commitImagePresent` leaves `swapImgs'[imgIdx]` pixel-identical
to `newBacking` across the entire viewport `vp`.
-/

/-- Pixel framebuffer mapping device coordinates `(x, y)` to a `Color`. -/
abbrev Framebuffer := Int → Int → Color

/-- Copy pixels inside `copyRect` from `backing` onto `dst`, preserving pixels outside `copyRect`. -/
def blitRect (dst backing : Framebuffer) (copyRect : Rect) : Framebuffer :=
  fun x y => if copyRect.contains x y then backing x y else dst x y

/-- Pixel-level swapchain resolve state: backing image, swapchain images, init flags, damage ledger. -/
structure ResolveModel where
  backing : Framebuffer
  swapImgs : List Framebuffer
  initialized : List Bool
  dirty : List (Option Rect)

/-- One frame step `(imgIdx, area, newBacking, committed)`. -/
structure ResolveStep where
  imgIdx : Nat
  area : Rect
  newBacking : Framebuffer
  committed : Bool

/-- Execute one step of partial swapchain resolve. On a committed present, `imgIdx` receives
`blitRect` over `resolveCopyRect` and its ledger slot is marked initialized and cleared.
On an aborted present (`committed = false`), neither `swapImgs` nor the init/dirty flags clear. -/
def resolveStep (vp : Rect) (st : ResolveModel) (s : ResolveStep) : ResolveModel :=
  let dirty' := recordBackingDamage st.dirty s.area
  let copy := resolveCopyRect vp st.initialized dirty' s.imgIdx
  let swapImgs' :=
    if s.committed then
      match st.swapImgs[s.imgIdx]? with
      | some img => st.swapImgs.set s.imgIdx (blitRect img s.newBacking copy)
      | none => st.swapImgs
    else
      st.swapImgs
  let (init', dirty'') := commitImagePresent st.initialized dirty' s.imgIdx s.committed
  { backing := s.newBacking, swapImgs := swapImgs', initialized := init', dirty := dirty'' }

/-- Initial swapchain state with `n` uninitialized images and empty damage ledger. -/
def resolveInit (n : Nat) (initBacking : Framebuffer) (initImgs : List Framebuffer) : ResolveModel :=
  { backing := initBacking
    swapImgs := initImgs
    initialized := List.replicate n false
    dirty := List.replicate n (none : Option Rect) }

/-- Fold an arbitrary sequence of resolve steps. -/
def resolveRun (vp : Rect) (st : ResolveModel) (steps : List ResolveStep) : ResolveModel :=
  steps.foldl (resolveStep vp) st

/-- Every step's backing update is confined to its reported damage `area`. -/
def StepsConfined : Framebuffer → List ResolveStep → Prop
  | _, [] => True
  | oldBacking, s :: rest =>
    (∀ x y, s.area.contains x y = false → s.newBacking x y = oldBacking x y) ∧
    StepsConfined s.newBacking rest

/-- Inductive pixel invariant: every initialized swapchain image matches `st.backing` at every
viewport pixel outside its pending `dirty[j]` rectangle. -/
def ResolveInv (vp : Rect) (n : Nat) (st : ResolveModel) : Prop :=
  st.swapImgs.length = n ∧
  st.initialized.length = n ∧
  st.dirty.length = n ∧
  ∀ (j : Nat) (img : Framebuffer),
    st.swapImgs[j]? = some img →
    st.initialized[j]? = some true →
    ∀ (x y : Int), vp.contains x y = true →
      (match st.dirty[j]? with
       | some (some d) => d.contains x y = false
       | _ => True) →
      img x y = st.backing x y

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

private theorem union_contains_of_left (a b : Rect) (x y : Int) (h : a.contains x y = true) :
    (a.union b).contains x y = true := by
  rw [contains_iff] at h ⊢
  simp only [Rect.union, Rect.right, Rect.bottom]
  omega

private theorem union_contains_of_right (a b : Rect) (x y : Int) (h : b.contains x y = true) :
    (a.union b).contains x y = true := by
  rw [contains_iff] at h ⊢
  simp only [Rect.union, Rect.right, Rect.bottom]
  omega

private theorem intersect_contains_of_both (a b : Rect) (x y : Int)
    (ha : a.contains x y = true) (hb : b.contains x y = true) :
    (intersectRectLocal a b).contains x y = true := by
  rw [contains_iff] at ha hb ⊢
  simp only [intersectRectLocal, Rect.right, Rect.bottom]
  omega

private theorem recordBackingDamage_getElem? (dirty : List (Option Rect)) (area : Rect) (j : Nat) :
    (recordBackingDamage dirty area)[j]? =
      (dirty[j]?).map fun slot => match slot with | none => some area | some d => some (d.union area) := by
  simp [recordBackingDamage, List.getElem?_map]
  rfl

private theorem other_slot_preserved (vp : Rect) (n : Nat) (st : ResolveModel) (s : ResolveStep)
    (hinv : ResolveInv vp n st)
    (hconf : ∀ x y, s.area.contains x y = false → s.newBacking x y = st.backing x y)
    (j : Nat) (img : Framebuffer)
    (himg : st.swapImgs[j]? = some img) (hinit : st.initialized[j]? = some true)
    (x y : Int) (hvp : vp.contains x y = true)
    (hclean : match (recordBackingDamage st.dirty s.area)[j]? with
      | some (some d) => d.contains x y = false
      | _ => True) :
    img x y = s.newBacking x y := by
  have hj_lt : j < st.dirty.length := by
    have hlt : j < st.initialized.length :=
      match Nat.lt_or_ge j st.initialized.length with
      | .inl h => h
      | .inr hge => by
        have hnone : st.initialized[j]? = none := List.getElem?_eq_none hge
        rw [hnone] at hinit
        cases hinit
    have := hinv.2.1
    have := hinv.2.2.1
    omega
  rw [recordBackingDamage_getElem?] at hclean
  cases hd : st.dirty[j]? with
  | none =>
    simp [List.getElem?_eq_getElem hj_lt] at hd
  | some opt =>
    rw [hd] at hclean
    cases opt with
    | none =>
      simp only [Option.map_some] at hclean
      have hback : s.newBacking x y = st.backing x y := hconf x y hclean
      have hold : img x y = st.backing x y := by
        have h := hinv.2.2.2 j img himg hinit x y hvp
        rw [hd] at h
        exact h trivial
      exact hold.trans hback.symm
    | some d =>
      simp only [Option.map_some] at hclean
      have ha : s.area.contains x y = false := by
        cases hca : s.area.contains x y with
        | false => rfl
        | true => exact absurd (union_contains_of_right d s.area x y hca) (by simp [hclean])
      have hda : d.contains x y = false := by
        cases hcd : d.contains x y with
        | false => rfl
        | true => exact absurd (union_contains_of_left d s.area x y hcd) (by simp [hclean])
      have hback : s.newBacking x y = st.backing x y := hconf x y ha
      have hold : img x y = st.backing x y := by
        have h := hinv.2.2.2 j img himg hinit x y hvp
        rw [hd] at h
        exact h hda
      exact hold.trans hback.symm

/-- One confined step preserves `ResolveInv`. -/
theorem resolveStep_preserves_inv (vp : Rect) (n : Nat) (st : ResolveModel) (s : ResolveStep)
    (hinv : ResolveInv vp n st)
    (hconf : ∀ x y, s.area.contains x y = false → s.newBacking x y = st.backing x y) :
    ResolveInv vp n (resolveStep vp st s) := by
  rcases hinv with ⟨hswLen, hinitLen, hdirtyLen, hpix⟩
  have hinvFull : ResolveInv vp n st := ⟨hswLen, hinitLen, hdirtyLen, hpix⟩
  unfold resolveStep
  cases hcom : s.committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, commitImagePresent]
    refine ⟨hswLen, hinitLen, by simpa [recordBackingDamage] using hdirtyLen, ?_⟩
    intro j img himg hinit x y hvp hclean
    exact other_slot_preserved vp n st s hinvFull hconf j img himg hinit x y hvp hclean
  | true =>
    simp only [commitImagePresent, ↓reduceIte]
    let copy := resolveCopyRect vp st.initialized (recordBackingDamage st.dirty s.area) s.imgIdx
    have hswLen' : (match st.swapImgs[s.imgIdx]? with
        | some img => st.swapImgs.set s.imgIdx (blitRect img s.newBacking copy)
        | none => st.swapImgs).length = n := by
      cases st.swapImgs[s.imgIdx]? <;> simp [hswLen]
    refine ⟨hswLen', by simp [hinitLen], by simp [recordBackingDamage, hdirtyLen], ?_⟩
    intro j img' himg' hinit' x y hvp hclean
    dsimp only at himg' hinit' hclean ⊢
    by_cases hjeq : j = s.imgIdx
    · subst hjeq
      cases hget : st.swapImgs[s.imgIdx]? with
      | none =>
        simp only [hget] at himg'
        cases himg'
      | some oldImg =>
        simp only [hget] at himg'
        have hj_sw : s.imgIdx < st.swapImgs.length :=
          match Nat.lt_or_ge s.imgIdx st.swapImgs.length with
          | .inl h => h
          | .inr hge => by
            have hnone : st.swapImgs[s.imgIdx]? = none := List.getElem?_eq_none hge
            rw [hnone] at hget; cases hget
        rw [List.getElem?_set_self hj_sw] at himg'
        injection himg' with himgEq
        subst himgEq
        unfold blitRect
        unfold resolveCopyRect
        cases hinit0 : st.initialized[s.imgIdx]? with
        | none =>
          simp [hvp]
        | some b =>
          cases b with
          | false =>
            simp [hvp]
          | true =>
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hj_d : s.imgIdx < st.dirty.length := by omega
            rw [recordBackingDamage_getElem?]
            cases hd : st.dirty[s.imgIdx]? with
            | none =>
              simp [List.getElem?_eq_getElem hj_d] at hd
            | some opt =>
              cases opt with
              | none =>
                simp only [Option.map_some, Option.join_some, Option.getD_some]
                cases hca : s.area.contains x y with
                | true =>
                  have hci := intersect_contains_of_both vp s.area x y hvp hca
                  simp [hci]
                | false =>
                  by_cases hci : (intersectRectLocal vp s.area).contains x y = true
                  · simp [hci]
                  · simp only [hci]
                    have hold := hpix s.imgIdx oldImg hget hinit0 x y hvp
                    rw [hd] at hold
                    exact (hold trivial).trans (hconf x y hca).symm
              | some d =>
                simp only [Option.map_some, Option.join_some, Option.getD_some]
                cases hcu : (d.union s.area).contains x y with
                | true =>
                  have hci := intersect_contains_of_both vp (d.union s.area) x y hvp hcu
                  simp [hci]
                | false =>
                  by_cases hci : (intersectRectLocal vp (d.union s.area)).contains x y = true
                  · simp [hci]
                  · simp only [hci]
                    have ha : s.area.contains x y = false := by
                      cases hca : s.area.contains x y with
                      | false => rfl
                      | true => exact absurd (union_contains_of_right d s.area x y hca) (by simp [hcu])
                    have hda : d.contains x y = false := by
                      cases hcd : d.contains x y with
                      | false => rfl
                      | true => exact absurd (union_contains_of_left d s.area x y hcd) (by simp [hcu])
                    have hold := hpix s.imgIdx oldImg hget hinit0 x y hvp
                    rw [hd] at hold
                    exact (hold hda).trans (hconf x y ha).symm
    · have hne : s.imgIdx ≠ j := Ne.symm hjeq
      have himg0 : st.swapImgs[j]? = some img' := by
        cases hget : st.swapImgs[s.imgIdx]? with
        | none => simp only [hget] at himg'; exact himg'
        | some oldImg =>
          simp only [hget] at himg'
          rw [List.getElem?_set_ne hne] at himg'
          exact himg'
      rw [List.getElem?_set_ne hne] at hinit'
      rw [List.getElem?_set_ne hne] at hclean
      exact other_slot_preserved vp n st s hinvFull hconf j img' himg0 hinit' x y hvp hclean

/-- Inductive preservation over arbitrary sequences of `(imgIdx, area, newBacking, committed)` steps. -/
theorem resolveRun_preserves_inv (vp : Rect) (n : Nat) (st : ResolveModel)
    (steps : List ResolveStep) (hinv : ResolveInv vp n st)
    (hconf : StepsConfined st.backing steps) :
    ResolveInv vp n (resolveRun vp st steps) := by
  induction steps generalizing st with
  | nil => exact hinv
  | cons s rest ih =>
    simp only [resolveRun, List.foldl_cons]
    have hstep := resolveStep_preserves_inv vp n st s hinv hconf.1
    exact ih (resolveStep vp st s) hstep hconf.2

/-- Initial uninitialized swapchain satisfies `ResolveInv`. -/
theorem resolveInit_inv (vp : Rect) (n : Nat) (initBacking : Framebuffer)
    (initImgs : List Framebuffer) (hlen : initImgs.length = n) :
    ResolveInv vp n (resolveInit n initBacking initImgs) := by
  refine ⟨hlen, by simp [resolveInit], by simp [resolveInit], ?_⟩
  intro j img _ hinit
  simp only [resolveInit] at hinit
  by_cases hj : j < n
  · rw [List.getElem?_replicate] at hinit
    simp [hj] at hinit
  · rw [List.getElem?_replicate] at hinit
    simp [hj] at hinit

/-- Main theorem: after any confined sequence of `(imgIdx, area, newBacking, committed)` steps
starting from `resolveInit`, a committed present of `imgIdx < n` via `resolveCopyRect` +
`recordBackingDamage` + `commitImagePresent` makes `swapImgs'[imgIdx]` pixel-exact against
`newBacking` across every pixel `(x, y)` in `vp`. -/
theorem perImageResolve_pixel_exact (vp : Rect) (n : Nat) (initBacking : Framebuffer)
    (initImgs : List Framebuffer) (hlen : initImgs.length = n)
    (steps : List ResolveStep) (hsteps : StepsConfined initBacking steps)
    (imgIdx : Nat) (hi : imgIdx < n) (area : Rect) (newBacking : Framebuffer)
    (hfinal : ∀ x y, area.contains x y = false →
      newBacking x y = (resolveRun vp (resolveInit n initBacking initImgs) steps).backing x y) :
    let st0 := resolveRun vp (resolveInit n initBacking initImgs) steps
    let st1 := resolveStep vp st0 { imgIdx, area, newBacking, committed := true }
    ∀ (x y : Int), vp.contains x y = true →
      ∀ img, st1.swapImgs[imgIdx]? = some img → img x y = newBacking x y := by
  intro st0 st1 x y hvp img himg
  have hinv0 : ResolveInv vp n st0 :=
    resolveRun_preserves_inv vp n (resolveInit n initBacking initImgs) steps
      (resolveInit_inv vp n initBacking initImgs hlen) hsteps
  have hinv1 : ResolveInv vp n st1 :=
    resolveStep_preserves_inv vp n st0 { imgIdx, area, newBacking, committed := true } hinv0 hfinal
  have hinit1 : st1.initialized[imgIdx]? = some true := by
    have hlt : imgIdx < st0.initialized.length := by rw [hinv0.2.1]; exact hi
    dsimp only [st1, resolveStep, commitImagePresent]
    simp only [↓reduceIte]
    exact List.getElem?_set_self hlt
  have hdirty1 : st1.dirty[imgIdx]? = some none := by
    have hlt : imgIdx < (recordBackingDamage st0.dirty area).length := by
      simpa [recordBackingDamage, hinv0.2.2.1] using hi
    dsimp only [st1, resolveStep, commitImagePresent]
    simp only [↓reduceIte]
    exact List.getElem?_set_self hlt
  have hp := hinv1.2.2.2 imgIdx img himg hinit1 x y hvp
  rw [hdirty1] at hp
  exact hp trivial

/-- Mutant 1: forgets to union damage into other swapchain image slots. -/
def forgot_other_slot_union_step (vp : Rect) (st : ResolveModel) (s : ResolveStep) : ResolveModel :=
  let dirty' := st.dirty.set s.imgIdx (some s.area)
  let copy := resolveCopyRect vp st.initialized dirty' s.imgIdx
  let swapImgs' :=
    if s.committed then
      match st.swapImgs[s.imgIdx]? with
      | some img => st.swapImgs.set s.imgIdx (blitRect img s.newBacking copy)
      | none => st.swapImgs
    else
      st.swapImgs
  let (init', dirty'') := commitImagePresent st.initialized dirty' s.imgIdx s.committed
  { backing := s.newBacking, swapImgs := swapImgs', initialized := init', dirty := dirty'' }

/-- Concrete pixel corruption refuting `forgot_other_slot_union_mutant`: after slot 0 paints
`⟨0,0,2,2⟩` to color `1` and slot 1 later paints `⟨2,0,2,2⟩` to color `2`, slot 1's pixel `(0,0)`
stays stale (`0 ≠ 1 = backing 0 0`). -/
theorem forgot_other_slot_union_mutant_refuted :
    let vp : Rect := ⟨0, 0, 4, 4⟩
    let fb0 : Framebuffer := fun _ _ => 0
    let fb1 : Framebuffer := fun x y => if (⟨0, 0, 2, 2⟩ : Rect).contains x y then 1 else 0
    let fb2 : Framebuffer := fun x y => if (⟨2, 0, 2, 2⟩ : Rect).contains x y then 2 else fb1 x y
    let st0 : ResolveModel := { backing := fb0, swapImgs := [fb0, fb0], initialized := [true, true], dirty := [none, none] }
    let st1 := forgot_other_slot_union_step vp st0 { imgIdx := 0, area := ⟨0, 0, 2, 2⟩, newBacking := fb1, committed := true }
    let st2 := forgot_other_slot_union_step vp st1 { imgIdx := 1, area := ⟨2, 0, 2, 2⟩, newBacking := fb2, committed := true }
    vp.contains 0 0 = true ∧
    ((st2.swapImgs[1]?).map (fun img => img 0 0) ≠ some (st2.backing 0 0)) := by
  decide

/-- Mutant 2: clears the slot's damage and marks it initialized even when `committed = false`. -/
def cleared_on_aborted_present_step (vp : Rect) (st : ResolveModel) (s : ResolveStep) : ResolveModel :=
  let dirty' := recordBackingDamage st.dirty s.area
  let copy := resolveCopyRect vp st.initialized dirty' s.imgIdx
  let swapImgs' :=
    if s.committed then
      match st.swapImgs[s.imgIdx]? with
      | some img => st.swapImgs.set s.imgIdx (blitRect img s.newBacking copy)
      | none => st.swapImgs
    else
      st.swapImgs
  let (init', dirty'') := commitImagePresent st.initialized dirty' s.imgIdx true
  { backing := s.newBacking, swapImgs := swapImgs', initialized := init', dirty := dirty'' }

/-- Concrete pixel corruption refuting `cleared_on_aborted_present_mutant`: an aborted present
for `⟨0,0,2,2⟩` drops its damage, so the next committed present for `⟨2,0,2,2⟩` leaves pixel
`(0,0)` stale (`0 ≠ 1 = backing 0 0`). -/
theorem cleared_on_aborted_present_mutant_refuted :
    let vp : Rect := ⟨0, 0, 4, 4⟩
    let fb0 : Framebuffer := fun _ _ => 0
    let fb1 : Framebuffer := fun x y => if (⟨0, 0, 2, 2⟩ : Rect).contains x y then 1 else 0
    let fb2 : Framebuffer := fun x y => if (⟨2, 0, 2, 2⟩ : Rect).contains x y then 2 else fb1 x y
    let st0 : ResolveModel := { backing := fb0, swapImgs := [fb0], initialized := [true], dirty := [none] }
    let st1 := cleared_on_aborted_present_step vp st0 { imgIdx := 0, area := ⟨0, 0, 2, 2⟩, newBacking := fb1, committed := false }
    let st2 := cleared_on_aborted_present_step vp st1 { imgIdx := 0, area := ⟨2, 0, 2, 2⟩, newBacking := fb2, committed := true }
    vp.contains 0 0 = true ∧
    ((st2.swapImgs[0]?).map (fun img => img 0 0) ≠ some (st2.backing 0 0)) := by
  decide

end LeanUI.Spec
