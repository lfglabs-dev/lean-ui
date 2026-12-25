import LeanUI.Defs
import LeanUI.Kit.Media
import LeanUI.Kit.AppShell
/-!
# VirtualMediaSpec — Box-Filtered Sheet Downsampling & VirtualGrid/VirtualList Windows

## Human Spec Card
- **Pinned target**: `lfglabs-dev/lean-ui` branch `feat/wave-r1-virtual-media`
  (extends `c61b841f8d57f5b0657db531a70b0cca15259a5e`).
  Covered files: `lean/LeanUI/Kit/Media.lean`, `lean/LeanUI/Kit/AppShell.lean`,
  `lean/LeanUI/SelfTest.lean` (executable sheet downscale only).
- **Intent**:
  1. A Slot-0 thumbnail downscale averages each destination pixel's source footprint instead of
     picking one nearest texel. Adjacent footprints tile `[0, srcDim)` with no gap and no overlap
     whenever `dstDim ≤ srcDim`, and the rounded channel average is half-up, not truncating.
     Box averaging removes aliasing at downscale ratios ≥ 2×.
  2. Fuji and Folio share one O(log N) `Array` search for the first tile whose bottom meets the
     viewport (`bottoms` nondecreasing). A variable-height list locates the row under a content `y`
     from nondecreasing prefix sums, including when the first prefix is not zero. The visible-row
     window includes row `0` when the viewport starts on the first prefix, is empty when the window
     is empty (including a zero-height view parked mid-row) or the prefix array has no rows, and
     does not skip a row the overscan actually covers.
  3. Directional prefetch spends `leadPx` on the side being scrolled toward and `trailPx` on the
     other side.
  4. Resetting scroll physics drops offset, remainder, velocity and coast without reverting
     `limitPx`, the device kind, or the configured touchpad and wheel gains, and without rebuilding
     the structure (later fields stay).
- **Reachable positive trace**: `footprintRange 1 5 2 = (2, 5)` and `boxAvgChannel (3 * 40) 3 = 40`.
  `boxAvgChannel 1 2 = 1`. `firstVisibleByBottom #[10, 30, 50, 80] 30 = 1` and the same bottoms at
  `100` return `4 = size`. `hitRowAtY #[0, 10, 25, 40, 60, 85] 60 = some 4`.
  `visibleRowRange #[0, 10, 25, 40] 0 20 0 = (0, 2)` and `visibleRowRange … 5 0 0 = (0, 0)`.
  `directionalPrefetchWindow 1000 200 true 520 140 = (480, 1340)`.
  `resetKeepingGain` of any `ScrollPhysics` keeps `limitPx` and both gains.
- **Proved**:
  `footprintRange_in_bounds`, `footprintRange_tiles_adjacent`, `boxAvgChannel_const`,
  `boxAvgChannel_le_255`, `boxAvgChannel_round_half_up`, `firstVisibleByBottom_sound`,
  `firstVisibleByBottom_le_size`, `firstVisibleByBottom_boundaries`,
  `hitRowAtY_in_bounds_and_exact`, `visibleRowRange_includes_row0_and_exact_slices`,
  `directionalPrefetchWindow_asymmetric`, `resetKeepingGain_preserves_gains`,
  `resetKeepingGain_fields`.
- **Mutant-refuted** (the twelve review mutants):
  1. footprint gaps or overlaps — `footprintRange_tiles_adjacent` tiles `[0, srcDim)`.
  2. truncating division in `boxAvgChannel` — `boxAvgChannel_round_half_up` (`1/2 → 1`, `3/2 → 2`).
  3. strict `>` first-visible — `mutantFirstVisibleStrictGt` returns `2 ≠ 1` on an exact bottom.
  4. first-visible that never returns `size` — all-above witness `topY = 100` returns `bottoms.size`.
  5. visible-row start that skips row 0 — `mutantVisibleRowFirst` returns `1` while the fix returns `0`.
  6. empty window mid-row reported as a hit — `mutantVisibleRowRangeNoEmpty` returns `(0, 1)` at
     `scrollPx = 5`, `viewH = 0`; the fix returns `(0, 0)`.
  7. hit-test that ignores `y < prefixSums[0]` — `#[5, 15, 30]` at `y = 3` is `none`.
  8. hit-test only exercised for ≤ 3 rows — the 5-row prefix `#[0, 10, 25, 40, 60, 85]`.
  9. reset that restores the historical touchpad gain `165` — `mutant_reset_drops_gain_to_165`.
  10. reset that drops `limitPx`, device kind, either gain, or a velocity/coast field —
      `resetKeepingGain_fields` for every `ScrollPhysics`.
  11. prefetch that swaps `leadPx` and `trailPx` — `mutant_directionalPrefetchWindow_swapped`.
  12. nearest-texel sheet blit instead of the box filter — not a kernel theorem. `lean-ui-selftest`
      inserts a 504×504 checkerboard via `ImageTierBank.put` into a 256px cell (252×252 inner,
      exact 2×) and requires the sampled cell pixel to be `128` (±1) with alpha `255`.
- **Unchecked / outside scope**: GPU upload of the packed sheet (`VulkanPipeline.recordImageSync`),
  aliasing at downscale ratios strictly between 1× and 2×, and the apps that call these helpers.
  Pure Lean (`0` FFI) except the executable self-test above.
-/
namespace LeanUI.Spec.VirtualMediaSpec

open LeanUI.Kit.Media
open LeanUI.Kit.AppShell
open LeanUI.Kit.AppShell.ScrollPhysics

/-! ## 1. Box footprint and premultiplied channel average -/

/-- One destination step advances at least one source pixel and stays inside `srcDim`
when `dstDim ≤ srcDim` and the next destination index is still in range. -/
private theorem footprint_advances (k srcDim dstDim : Nat) (hDst : 0 < dstDim) (hFit : dstDim ≤ srcDim)
    (hk : k + 1 ≤ dstDim) :
    k * srcDim / dstDim + 1 ≤ (k + 1) * srcDim / dstDim ∧
      (k + 1) * srcDim / dstDim ≤ srcDim := by
  have hmul : k * srcDim + dstDim ≤ (k + 1) * srcDim := by
    rw [Nat.succ_mul]; omega
  have hdiv : (k * srcDim + dstDim) / dstDim = k * srcDim / dstDim + 1 :=
    Nat.add_div_right (k * srcDim) hDst
  have hAdv : k * srcDim / dstDim + 1 ≤ (k + 1) * srcDim / dstDim :=
    Nat.le_trans (Nat.le_of_eq hdiv.symm) (Nat.div_le_div_right hmul)
  have hInside : (k + 1) * srcDim / dstDim ≤ srcDim := by
    have hmulSrc : (k + 1) * srcDim ≤ dstDim * srcDim := Nat.mul_le_mul_right srcDim hk
    have hdivSrc : (k + 1) * srcDim / dstDim ≤ dstDim * srcDim / dstDim :=
      Nat.div_le_div_right hmulSrc
    exact Nat.le_trans hdivSrc (Nat.le_of_eq (Nat.mul_div_cancel_left srcDim hDst))
  exact ⟨hAdv, hInside⟩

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

/-- Adjacent destination pixels at a downscale (`dstDim ≤ srcDim`) tile `[0, srcDim)`:
no gap, no overlap. `footprintRange 0` starts at `0` and the last pixel ends at `srcDim`. -/
theorem footprintRange_tiles_adjacent (d srcDim dstDim : Nat)
    (hDst : 0 < dstDim) (hFit : dstDim ≤ srcDim) (hd : d + 1 < dstDim) :
    (footprintRange d srcDim dstDim).2 = (footprintRange (d + 1) srcDim dstDim).1 ∧
    (footprintRange 0 srcDim dstDim).1 = 0 ∧
    (footprintRange (dstDim - 1) srcDim dstDim).2 = srcDim := by
  have hne : ¬ dstDim = 0 := Nat.ne_of_gt hDst
  have hAdj : (footprintRange d srcDim dstDim).2 = (d + 1) * srcDim / dstDim := by
    unfold footprintRange
    simp only [Nat.beq_eq_true_eq, hne, ite_false]
    have hle := (footprint_advances d srcDim dstDim hDst hFit (Nat.le_of_lt hd)).1
    simp [Nat.max_eq_right hle]
  have hNext : (footprintRange (d + 1) srcDim dstDim).1 = (d + 1) * srcDim / dstDim := by
    unfold footprintRange
    simp only [Nat.beq_eq_true_eq, hne, ite_false]
  have hStart : (footprintRange 0 srcDim dstDim).1 = 0 := by
    unfold footprintRange
    simp only [Nat.beq_eq_true_eq, hne, ite_false, Nat.zero_mul, Nat.zero_div]
  have hEnd : (footprintRange (dstDim - 1) srcDim dstDim).2 = srcDim := by
    unfold footprintRange
    simp only [Nat.beq_eq_true_eq, hne, ite_false]
    have hle : (dstDim - 1) * srcDim / dstDim + 1 ≤ dstDim * srcDim / dstDim := by
      have h := (footprint_advances (dstDim - 1) srcDim dstDim hDst hFit (by omega)).1
      simpa [Nat.sub_add_cancel (Nat.one_le_of_lt hDst)] using h
    have hmul : dstDim * srcDim / dstDim = srcDim := Nat.mul_div_cancel_left srcDim hDst
    have hsucc : (dstDim - 1 + 1) * srcDim = dstDim * srcDim := by
      rw [Nat.sub_add_cancel (Nat.one_le_of_lt hDst)]
    simp [Nat.max_eq_right (by simpa [hsucc, hmul] using hle), hsucc, hmul]
  exact ⟨hAdj.trans hNext.symm, hStart, hEnd⟩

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

/-- Half-up rounding: a remainder of exactly `count / 2` rounds away from zero.
Truncating `(sum / count)` yields `0` and `1` here. -/
theorem boxAvgChannel_round_half_up :
    boxAvgChannel 1 2 = 1 ∧ boxAvgChannel 3 2 = 2 := by
  unfold boxAvgChannel
  decide

/-! ## 2. First visible bottom and prefix-sum row hit -/

def sortedBottoms : Array Int := #[10, 30, 50, 80]

theorem firstVisibleByBottom_sound :
    let bottoms := sortedBottoms
    let topY : Int := 30
    let idx := firstVisibleByBottom bottoms topY
    idx = 1 ∧ bottoms.getD 0 0 < topY ∧ bottoms.getD idx 0 >= topY ∧ idx < bottoms.size := by
  unfold sortedBottoms firstVisibleByBottom firstVisibleByBottom.go
  decide

theorem firstVisibleByBottom_le_size (bottoms : Array Int) (topY : Int) :
    firstVisibleByBottom bottoms topY ≤ bottoms.size := by
  have go_le (fuel lo hi : Nat) (hlo : lo ≤ hi) :
      firstVisibleByBottom.go bottoms topY fuel lo hi ≤ hi := by
    induction fuel generalizing lo hi with
    | zero =>
      unfold firstVisibleByBottom.go
      simpa using hlo
    | succ fuel ih =>
      unfold firstVisibleByBottom.go
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceIte]
        by_cases hge : bottoms.getD ((lo + hi) / 2) 0 ≥ topY
        · simp only [hge, ↓reduceIte]
          exact Nat.le_trans (ih lo ((lo + hi) / 2) (by omega)) (by omega)
        · simp only [hge, ↓reduceIte]
          exact ih ((lo + hi) / 2 + 1) hi (by omega)
      · simp only [hlt, ↓reduceIte]
        exact hlo
  unfold firstVisibleByBottom
  exact go_le (bottoms.size + 1) 0 bottoms.size (Nat.zero_le _)

/-- Exact hit, every bottom above the viewport (the result is `size`), the empty array, and a
negative coordinate. The all-above case kills a search that never returns `bottoms.size`. -/
theorem firstVisibleByBottom_boundaries :
    firstVisibleByBottom #[10, 30, 50, 80] 30 = 1 ∧
    firstVisibleByBottom #[10, 30, 50, 80] 100 = 4 ∧
    firstVisibleByBottom #[10, 30, 50, 80] 100 = (#[10, 30, 50, 80] : Array Int).size ∧
    firstVisibleByBottom (#[] : Array Int) 0 = 0 ∧
    firstVisibleByBottom #[-20, -5, 10] (-10) = 1 := by
  unfold firstVisibleByBottom firstVisibleByBottom.go
  decide

theorem visibleRowRange_includes_row0_and_exact_slices :
    let ps : Array Nat := #[0, 10, 25, 40]
    visibleRowRange ps 0 20 0 = (0, 2) ∧
    visibleRowRange ps 10 15 0 = (1, 2) ∧
    visibleRowRange ps 25 15 0 = (2, 3) ∧
    visibleRowRange ps 40 10 0 = (3, 3) ∧
    visibleRowRange ps 0 0 0 = (0, 0) ∧
    visibleRowRange ps 5 10 0 = (0, 2) ∧
    visibleRowRange ps 15 5 10 = (0, 3) ∧
    visibleRowRange ps 5 0 0 = (0, 0) := by
  unfold visibleRowRange visibleRowRange.firstPast
  decide

theorem hitRowAtY_in_bounds_and_exact :
    let three : Array Nat := #[0, 10, 25, 40]
    let five : Array Nat := #[0, 10, 25, 40, 60, 85]
    (hitRowAtY three 0 = some 0 ∧ hitRowAtY three 9 = some 0) ∧
    (hitRowAtY three 10 = some 1 ∧ hitRowAtY three 24 = some 1) ∧
    (hitRowAtY three 25 = some 2 ∧ hitRowAtY three 39 = some 2) ∧
    hitRowAtY three 40 = none ∧
    (hitRowAtY three 0 = some 0 ∧ three.getD 0 0 ≤ 0 ∧ 0 < three.getD 1 0) ∧
    (hitRowAtY three 10 = some 1 ∧ three.getD 1 0 ≤ 10 ∧ 10 < three.getD 2 0) ∧
    (hitRowAtY three 25 = some 2 ∧ three.getD 2 0 ≤ 25 ∧ 25 < three.getD 3 0) ∧
    (hitRowAtY five 0 = some 0 ∧ hitRowAtY five 59 = some 3) ∧
    (hitRowAtY five 60 = some 4 ∧ hitRowAtY five 84 = some 4) ∧
    hitRowAtY five 85 = none ∧
    hitRowAtY #[5, 15, 30] 3 = none := by
  unfold hitRowAtY hitRowAtY.go
  decide

theorem directionalPrefetchWindow_asymmetric :
    directionalPrefetchWindow 1000 200 true 520 140 = (1000 - 520, 1000 + 200 + 140) ∧
    directionalPrefetchWindow 1000 200 false 520 140 = (1000 - 140, 1000 + 200 + 520) ∧
    directionalPrefetchWindow 1000 200 true 520 140 = (480, 1340) ∧
    directionalPrefetchWindow 1000 200 false 520 140 = (860, 1720) := by
  unfold directionalPrefetchWindow
  decide

/-! ## 3. Scroll reset keeps every field it does not zero -/

theorem resetKeepingGain_preserves_gains :
    let sp : ScrollPhysics :=
      { offsetPx := 40, remSub := 12, coasting := true, touchpadGainNum := 200, wheelGainNum := 400 }
    let sp' := sp.resetKeepingGain
    sp'.offsetPx = 0 ∧ sp'.remSub = 0 ∧ sp'.coasting = false ∧
    sp'.touchpadGainNum = sp.touchpadGainNum ∧ sp'.wheelGainNum = sp.wheelGainNum := by
  decide

theorem resetKeepingGain_fields (sp : ScrollPhysics) :
    let sp' := sp.resetKeepingGain
    sp'.offsetPx = 0 ∧ sp'.remSub = 0 ∧ sp'.velPxPerMs = 0.0 ∧
    sp'.prevVelPxPerMs = 0.0 ∧ sp'.prevFlickMs = 0 ∧ sp'.lastEventMs = 0 ∧
    sp'.coasting = false ∧ sp'.brakeCaptured = false ∧
    sp'.limitPx = sp.limitPx ∧ sp'.isTouchpad = sp.isTouchpad ∧
    sp'.touchpadGainNum = sp.touchpadGainNum ∧ sp'.wheelGainNum = sp.wheelGainNum := by
  unfold ScrollPhysics.resetKeepingGain
  simp

/-! ## 4. Two-sided mutant witnesses -/

/-- Strict `>` instead of `≥`: the tile whose bottom equals `topY` is skipped. -/
def mutantFirstVisibleStrictGt (bottoms : Array Int) (topY : Int) : Nat :=
  let rec go (fuel lo hi : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if bottoms.getD mid 0 > topY then go fuel lo mid
        else go fuel (mid + 1) hi
      else lo
  go (bottoms.size + 1) 0 bottoms.size

theorem mutant_firstVisible_off_by_one_skips_visible_tile :
    let bottoms := sortedBottoms
    let topY : Int := 30
    mutantFirstVisibleStrictGt bottoms topY = 2 ∧
    firstVisibleByBottom bottoms topY = 1 ∧
    mutantFirstVisibleStrictGt bottoms topY ≠ firstVisibleByBottom bottoms topY := by
  unfold sortedBottoms mutantFirstVisibleStrictGt mutantFirstVisibleStrictGt.go
    firstVisibleByBottom firstVisibleByBottom.go
  decide

/-- Pre-fix slice start: smallest `i` with `prefixSums[i] > winTop` on `[0, last]`.
`prefixSums[0] = winTop = 0` fails that test, so the search returns `1` and drops row 0. -/
def mutantVisibleRowFirst (prefixSums : Array Nat) (scrollPx viewH overscanPx : Nat) : Nat :=
  if prefixSums.size ≤ 1 then 0
  else
    let n := prefixSums.size - 1
    let winTop := scrollPx - min scrollPx overscanPx
    let winBot := scrollPx + viewH + overscanPx
    let last := min n (firstPast (prefixSums.size + 1) prefixSums 0 (n + 1) (winBot - min winBot 1))
    min last (firstPast (prefixSums.size + 1) prefixSums 0 last winTop)
where
  firstPast (fuel : Nat) (ps : Array Nat) (lo hi bound : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if ps.getD mid 0 <= bound then firstPast fuel ps (mid + 1) hi bound
        else firstPast fuel ps lo mid bound
      else lo

/-- The old `firstPast … 0 last winTop` formula returns `1` at `scrollPx = 0` on `#[0, 10, 25, 40]`,
skipping row 0, while the fixed range is `(0, 2)`. -/
theorem mutant_visibleRowRange_skips_row0 :
    let ps : Array Nat := #[0, 10, 25, 40]
    mutantVisibleRowFirst ps 0 20 0 = 1 ∧
    visibleRowRange ps 0 20 0 = (0, 2) ∧
    (visibleRowRange ps 0 20 0).1 ≠ mutantVisibleRowFirst ps 0 20 0 := by
  unfold mutantVisibleRowFirst mutantVisibleRowFirst.firstPast
    visibleRowRange visibleRowRange.firstPast
  decide

/-- Pre-fix window: only `winBot = 0` is empty, so a zero-height view parked at `y = 5`
(inside row 0 of `#[0, 10, 25, 40]`) still reports `(0, 1)`. -/
def mutantVisibleRowRangeNoEmpty (prefixSums : Array Nat) (scrollPx viewH overscanPx : Nat) : Nat × Nat :=
  if prefixSums.size ≤ 1 then (0, 0)
  else
    let n := prefixSums.size - 1
    let winTop := scrollPx - min scrollPx overscanPx
    let winBot := scrollPx + viewH + overscanPx
    if winBot == 0 then (0, 0)
    else
      let last := firstPast (prefixSums.size + 1) prefixSums 0 n (winBot - 1)
      let k := firstPast (prefixSums.size + 1) prefixSums 1 (n + 1) winTop
      (min last (k - 1), last)
where
  firstPast (fuel : Nat) (ps : Array Nat) (lo hi bound : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if ps.getD mid 0 <= bound then firstPast fuel ps (mid + 1) hi bound
        else firstPast fuel ps lo mid bound
      else lo

theorem mutant_visibleRowRange_empty_window_mid_row :
    let ps : Array Nat := #[0, 10, 25, 40]
    mutantVisibleRowRangeNoEmpty ps 5 0 0 = (0, 1) ∧
    visibleRowRange ps 5 0 0 = (0, 0) ∧
    visibleRowRange ps 5 0 0 ≠ mutantVisibleRowRangeNoEmpty ps 5 0 0 := by
  unfold mutantVisibleRowRangeNoEmpty mutantVisibleRowRangeNoEmpty.firstPast
    visibleRowRange visibleRowRange.firstPast
  decide

/-- Lead and trail swapped: scrolling up would spend `trailPx` above and `leadPx` below. -/
def mutantPrefetchSwapped (scrollPx viewH : Int) (scrollingUp : Bool)
    (leadPx trailPx : Int) : Int × Int :=
  if scrollingUp then (scrollPx - trailPx, scrollPx + viewH + leadPx)
  else (scrollPx - leadPx, scrollPx + viewH + trailPx)

theorem mutant_directionalPrefetchWindow_swapped :
    let up := directionalPrefetchWindow 1000 200 true 520 140
    let down := directionalPrefetchWindow 1000 200 false 520 140
    let swappedUp := mutantPrefetchSwapped 1000 200 true 520 140
    up = (480, 1340) ∧ down = (860, 1720) ∧ swappedUp = (860, 1720) ∧
    up ≠ swappedUp ∧ down = swappedUp ∧ up ≠ down := by
  unfold directionalPrefetchWindow mutantPrefetchSwapped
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
