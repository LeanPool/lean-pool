/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StefanFrontInterface.Basic

/-! # Stefan front: interval readouts

Interval heat readouts are intersected with the
feasible heat range before any width bound is
stated: delivered heat is nonnegative and
melt-through heat is the specimen cut. Sharp
attainable bounds, every width between attained,
and endpoint attainment are proved, never a raw
inverse outside the feasible range. Candidate
only, declared inputs only, no added numbers.
-/

namespace LeanPool.StefanFrontInterface

public section

/-- Width forced by delivered heat t. -/
@[expose] def widthOfHeat (L s0 t : Rat) : Rat :=
  s0 + t / L

theorem widthOfHeat_mono {L s0 t1 t2 : Rat} (hL : 0 < L)
    (h : t1 ≤ t2) :
    widthOfHeat L s0 t1 ≤ widthOfHeat L s0 t2 := by
  exact add_le_add_right (div_le_div_of_nonneg_right h hL.le) s0

theorem widthOfHeat_strictMono {L s0 t1 t2 : Rat}
    (hL : 0 < L) (h : t1 < t2) :
    widthOfHeat L s0 t1 < widthOfHeat L s0 t2 := by
  exact add_lt_add_right (div_lt_div_of_pos_right h hL) s0

theorem widthOfHeat_zero {L s0 : Rat} :
    widthOfHeat L s0 0 = s0 := by
  unfold widthOfHeat; grind

theorem widthOfHeat_crit {L H s0 : Rat} (hL : L ≠ 0) :
    widthOfHeat L s0 (critHeat L H s0) = H := by
  unfold widthOfHeat critHeat; grind

theorem recoveredHeat_widthOfHeat {L s0 t : Rat}
    (hL : L ≠ 0) :
    recoveredHeat L s0 (widthOfHeat L s0 t) = t := by
  unfold widthOfHeat
  exact width_from_heat hL

theorem widthOfHeat_recoveredHeat {L s0 s : Rat}
    (hL : L ≠ 0) :
    widthOfHeat L s0 (recoveredHeat L s0 s) = s := by
  unfold widthOfHeat
  exact heat_from_width hL

theorem heat_interval_width_bounds {L s0 lo hi t : Rat}
    (hL : 0 < L) (hlo : lo ≤ t) (hhi : t ≤ hi) :
    widthOfHeat L s0 lo ≤ widthOfHeat L s0 t
      ∧ widthOfHeat L s0 t ≤ widthOfHeat L s0 hi :=
  ⟨widthOfHeat_mono hL hlo, widthOfHeat_mono hL hhi⟩

theorem feasible_heat_width_mem {L H s0 t : Rat}
    (hL : 0 < L) (h0 : 0 ≤ t)
    (hc : t ≤ critHeat L H s0) :
    s0 ≤ widthOfHeat L s0 t
      ∧ widthOfHeat L s0 t ≤ H := by
  constructor
  · have := widthOfHeat_mono (s0 := s0) hL h0
    rwa [widthOfHeat_zero] at this
  · have := widthOfHeat_mono (s0 := s0) hL hc
    rwa [widthOfHeat_crit (ne_zero_of_pos hL)] at this

theorem width_interval_remaining {H a b s : Rat}
    (ha : a ≤ s) (hb : s ≤ b) :
    remaining H b ≤ remaining H s
      ∧ remaining H s ≤ remaining H a := by
  unfold remaining; constructor <;> grind

theorem width_interval_frac {H a b s : Rat} (hH : 0 < H)
    (ha : a ≤ s) (hb : s ≤ b) :
    meltFrac H a ≤ meltFrac H s
      ∧ meltFrac H s ≤ meltFrac H b := by
  unfold meltFrac
  constructor
  · rw [div_le_iff_of_pos hH]
    have h3 : s / H * H = s := by grind
    grind
  · rw [div_le_iff_of_pos hH]
    have h3 : b / H * H = b := by grind
    grind

theorem width_interval_heat {L s0 a b s : Rat}
    (hL : 0 < L) (ha : a ≤ s) (hb : s ≤ b) :
    recoveredHeat L s0 a ≤ recoveredHeat L s0 s
      ∧ recoveredHeat L s0 s ≤ recoveredHeat L s0 b := by
  unfold recoveredHeat
  constructor
  · have := Rat.mul_le_mul_of_nonneg_left
      (show a - s0 ≤ s - s0 by grind)
      (show (0 : Rat) ≤ L by grind)
    exact this
  · have := Rat.mul_le_mul_of_nonneg_left
      (show s - s0 ≤ b - s0 by grind)
      (show (0 : Rat) ≤ L by grind)
    exact this

-- @main
theorem interval_readout_bounds {L H s0 lo hi : Rat}
    (hL : 0 < L) (_hH : 0 < H) (hs0 : s0 ≤ H)
    (hlohi : lo ≤ hi) (hhi0 : 0 ≤ hi)
    (hloc : lo ≤ critHeat L H s0) :
    (∀ t : Rat, lo ≤ t → t ≤ hi → 0 ≤ t
      → t ≤ critHeat L H s0
      → max s0 (widthOfHeat L s0 lo)
          ≤ widthOfHeat L s0 t
        ∧ widthOfHeat L s0 t
          ≤ min H (widthOfHeat L s0 hi))
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ t
        ∧ t ≤ critHeat L H s0
        ∧ widthOfHeat L s0 t
          = max s0 (widthOfHeat L s0 lo))
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ t
        ∧ t ≤ critHeat L H s0
        ∧ widthOfHeat L s0 t
          = min H (widthOfHeat L s0 hi))
      ∧ (∀ w : Rat,
        max s0 (widthOfHeat L s0 lo) ≤ w
        → w ≤ min H (widthOfHeat L s0 hi)
        → ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ t
          ∧ t ≤ critHeat L H s0
          ∧ widthOfHeat L s0 t = w) := by
  have hcrit : 0 ≤ critHeat L H s0 := by
    unfold critHeat
    exact Rat.mul_nonneg (by grind) (by grind)
  refine ⟨fun t htlo hthi ht0 htc => ⟨?_, ?_⟩,
    ⟨max lo 0, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨min hi (critHeat L H s0), ?_, ?_, ?_, ?_, ?_⟩,
    fun w hwlo hwhi => ?_⟩
  · have h1 := widthOfHeat_mono (s0 := s0) hL htlo
    have h2 := feasible_heat_width_mem hL ht0 htc
    grind
  · have h1 := widthOfHeat_mono (s0 := s0) hL hthi
    have h2 := feasible_heat_width_mem hL ht0 htc
    grind
  · grind
  · grind
  · grind
  · grind
  · by_cases h : lo ≤ 0
    · have e : max lo 0 = 0 := by grind
      have e2 : max s0 (widthOfHeat L s0 lo) = s0 := by
        have hm := widthOfHeat_mono (s0 := s0) hL h
        rw [widthOfHeat_zero] at hm
        grind
      rw [e, e2, widthOfHeat_zero]
    · have e : max lo 0 = lo := by grind
      have e2 : max s0 (widthOfHeat L s0 lo)
          = widthOfHeat L s0 lo := by
        have hm := widthOfHeat_mono (s0 := s0) hL
          (show (0 : Rat) ≤ lo by grind)
        rw [widthOfHeat_zero] at hm
        grind
      rw [e, e2]
  · grind
  · grind
  · grind
  · grind
  · by_cases h : critHeat L H s0 ≤ hi
    · have e : min hi (critHeat L H s0)
          = critHeat L H s0 := by
        grind
      have e2 : min H (widthOfHeat L s0 hi) = H := by
        have hm := widthOfHeat_mono (s0 := s0) hL h
        rw [widthOfHeat_crit (ne_zero_of_pos hL)] at hm
        grind
      rw [e, e2, widthOfHeat_crit (ne_zero_of_pos hL)]
    · have e : min hi (critHeat L H s0) = hi := by
        grind
      have e2 : min H (widthOfHeat L s0 hi)
          = widthOfHeat L s0 hi := by
        have hm := widthOfHeat_mono (s0 := s0) hL
          (show hi ≤ critHeat L H s0 by grind)
        rw [widthOfHeat_crit (ne_zero_of_pos hL)] at hm
        grind
      rw [e, e2]
  · refine ⟨recoveredHeat L s0 w, ?_, ?_, ?_, ?_,
      widthOfHeat_recoveredHeat (ne_zero_of_pos hL)⟩
    · have hw1 : widthOfHeat L s0 lo ≤ w := by grind
      have hmono : recoveredHeat L s0 (widthOfHeat L s0 lo)
          ≤ recoveredHeat L s0 w :=
        (width_interval_heat (s0 := s0) hL hw1
        (show w ≤ w by grind)).1
      rwa [recoveredHeat_widthOfHeat (ne_zero_of_pos hL)]
        at hmono
    · have hw2 : w ≤ widthOfHeat L s0 hi := by grind
      have hmono : recoveredHeat L s0 w
          ≤ recoveredHeat L s0 (widthOfHeat L s0 hi) :=
        (width_interval_heat (s0 := s0) hL (show w ≤ w by grind)
        hw2).2
      rwa [recoveredHeat_widthOfHeat (ne_zero_of_pos hL)]
        at hmono
    · have hw1 : s0 ≤ w := by grind
      unfold recoveredHeat
      exact Rat.mul_nonneg (by grind) (by grind)
    · have hw2 : w ≤ H := by grind
      unfold recoveredHeat critHeat
      have := Rat.mul_le_mul_of_nonneg_left
        (show w - s0 ≤ H - s0 by grind)
        (show (0 : Rat) ≤ L by grind)
      exact this

-- @main
theorem interval_width_bounds {L H s0 a b s : Rat}
    (hL : 0 < L) (hH : 0 < H) (ha : a ≤ s)
    (hb : s ≤ b) :
    remaining H b ≤ remaining H s
      ∧ remaining H s ≤ remaining H a
      ∧ meltFrac H a ≤ meltFrac H s
      ∧ meltFrac H s ≤ meltFrac H b
      ∧ recoveredHeat L s0 a ≤ recoveredHeat L s0 s
      ∧ recoveredHeat L s0 s ≤ recoveredHeat L s0 b
      ∧ (b < H → 0 < remaining H s)
      ∧ (H < a → remaining H s < 0) := by
  obtain ⟨r1, r2⟩ := width_interval_remaining ha hb
  obtain ⟨f1, f2⟩ := width_interval_frac hH ha hb
  obtain ⟨e1, e2⟩ := width_interval_heat hL ha hb
  exact ⟨r1, r2, f1, f2, e1, e2,
    fun h => remaining_pos.mpr (by grind),
    fun h => remaining_neg.mpr (by grind)⟩

-- @main
theorem interval_common_width {L1 L2 s0 w lo1 hi1
    lo2 hi2 : Rat} (h1 : 0 < L1) (h2 : 0 < L2)
    (hw1 : widthOfHeat L1 s0 lo1 ≤ w)
    (hw2 : w ≤ widthOfHeat L1 s0 hi1)
    (hw3 : widthOfHeat L2 s0 lo2 ≤ w)
    (hw4 : w ≤ widthOfHeat L2 s0 hi2) :
    max (widthOfHeat L1 s0 lo1) (widthOfHeat L2 s0 lo2)
      ≤ min (widthOfHeat L1 s0 hi1)
        (widthOfHeat L2 s0 hi2)
      ∧ ¬ (widthOfHeat L1 s0 hi1
        < widthOfHeat L2 s0 lo2)
      ∧ ¬ (widthOfHeat L2 s0 hi2
        < widthOfHeat L1 s0 lo1)
      ∧ recoveredHeat L1 s0 w / L1
        = recoveredHeat L2 s0 w / L2 := by
  refine ⟨?_, by grind, by grind, ?_⟩
  · grind
  · unfold recoveredHeat; grind

/-- Two width bands share a feasible first pulse and a feasible intervening heat input
exactly when the first-pulse heat interval is nonempty. -/
theorem joint_width_observations {L s0 lowerFirst upperFirst lowerSecond upperSecond
    lowerPulse upperPulse : Rat} (hL : 0 < L) (observeOrder : lowerSecond ≤ upperSecond)
    (pulseRange : 0 ≤ lowerPulse ∧ lowerPulse ≤ upperPulse) :
    (∃ first pulse : Rat, 0 ≤ first ∧ lowerPulse ≤ pulse ∧ pulse ≤ upperPulse ∧
      lowerFirst ≤ widthOfHeat L s0 first ∧ widthOfHeat L s0 first ≤ upperFirst ∧
      lowerSecond ≤ widthOfHeat L s0 (first + pulse) ∧
      widthOfHeat L s0 (first + pulse) ≤ upperSecond) ↔
    max 0 (max (recoveredHeat L s0 lowerFirst) (recoveredHeat L s0 lowerSecond - upperPulse)) ≤
      min (recoveredHeat L s0 upperFirst) (recoveredHeat L s0 upperSecond - lowerPulse) := by
  have lower_iff (width heat : Rat) :
      width ≤ widthOfHeat L s0 heat ↔ recoveredHeat L s0 width ≤ heat := by
    constructor
    · intro bound
      have converted := (width_interval_heat (s0 := s0) hL bound le_rfl).1
      rwa [recoveredHeat_widthOfHeat hL.ne'] at converted
    · intro bound
      have converted := widthOfHeat_mono (s0 := s0) hL bound
      rwa [widthOfHeat_recoveredHeat hL.ne'] at converted
  have upper_iff (width heat : Rat) :
      widthOfHeat L s0 heat ≤ width ↔ heat ≤ recoveredHeat L s0 width := by
    constructor
    · intro bound
      have converted := (width_interval_heat (s0 := s0) hL le_rfl bound).2
      rwa [recoveredHeat_widthOfHeat hL.ne'] at converted
    · intro bound
      have converted := widthOfHeat_mono (s0 := s0) hL bound
      rwa [widthOfHeat_recoveredHeat hL.ne'] at converted
  have secondOrder : recoveredHeat L s0 lowerSecond ≤ recoveredHeat L s0 upperSecond :=
    (width_interval_heat (s0 := s0) hL (le_rfl : lowerSecond ≤ lowerSecond) observeOrder).2
  simp only [lower_iff, upper_iff]
  constructor
  · intro ⟨first, pulse, firstNonnegative, pulseLower, pulseUpper,
      firstLower, firstUpper, secondLower, secondUpper⟩
    apply le_trans _ (le_min firstUpper _)
    · exact max_le firstNonnegative (max_le firstLower (by grind))
    · grind
  · intro intersection
    let first := max 0 (max (recoveredHeat L s0 lowerFirst)
      (recoveredHeat L s0 lowerSecond - upperPulse))
    let pulse := max lowerPulse (recoveredHeat L s0 lowerSecond - first)
    have firstUpper : first ≤ recoveredHeat L s0 upperFirst :=
      le_trans intersection (min_le_left ..)
    have secondUpper : first ≤ recoveredHeat L s0 upperSecond - lowerPulse :=
      le_trans intersection (min_le_right ..)
    have firstNonnegative : 0 ≤ first := le_max_left ..
    have firstLower : recoveredHeat L s0 lowerFirst ≤ first :=
      le_trans (le_max_left ..) (le_max_right ..)
    have pulseLower : lowerPulse ≤ pulse := le_max_left ..
    have secondLower : recoveredHeat L s0 lowerSecond - first ≤ pulse := le_max_right ..
    have pulseBound : recoveredHeat L s0 lowerSecond - upperPulse ≤ first :=
      le_trans (le_max_right ..) (le_max_right ..)
    have pulseUpper : pulse ≤ upperPulse := max_le pulseRange.2 (by grind)
    have pulseSecond : pulse ≤ recoveredHeat L s0 upperSecond - first :=
      max_le (by grind) (by grind)
    exact ⟨first, pulse, firstNonnegative, pulseLower, pulseUpper, firstLower, firstUpper,
      by grind, by grind⟩

/-- The first width band must meet the nonnegative-heat range. The largest possible width
increase must fit the least pulse, and the smallest possible increase must fit the largest
pulse. These three conditions characterize each feasible positive latent-heat coefficient. -/
theorem latentHeat_feasible_iff {L s0 lowerFirst upperFirst lowerSecond upperSecond
    lowerPulse upperPulse : Rat} (hL : 0 < L) (observeOrder : lowerSecond ≤ upperSecond)
    (pulseRange : 0 ≤ lowerPulse ∧ lowerPulse ≤ upperPulse) :
    (∃ first pulse : Rat, 0 ≤ first ∧ lowerPulse ≤ pulse ∧ pulse ≤ upperPulse ∧
      lowerFirst ≤ widthOfHeat L s0 first ∧ widthOfHeat L s0 first ≤ upperFirst ∧
      lowerSecond ≤ widthOfHeat L s0 (first + pulse) ∧
      widthOfHeat L s0 (first + pulse) ≤ upperSecond) ↔
    max s0 lowerFirst ≤ upperFirst ∧
      lowerPulse ≤ L * (upperSecond - max s0 lowerFirst) ∧
      L * (lowerSecond - upperFirst) ≤ upperPulse := by
  have heatOrder {a b : Rat} : recoveredHeat L s0 a ≤ recoveredHeat L s0 b ↔ a ≤ b := by
    constructor
    · intro bound
      simpa only [widthOfHeat_recoveredHeat hL.ne'] using widthOfHeat_mono (s0 := s0) hL bound
    · intro bound
      exact (width_interval_heat (s0 := s0) hL bound le_rfl).1
  have initialHeat : recoveredHeat L s0 s0 = 0 := by simp [recoveredHeat]
  have heatMax : recoveredHeat L s0 (max s0 lowerFirst) =
      max 0 (recoveredHeat L s0 lowerFirst) := by
    obtain bound | bound := le_total s0 lowerFirst
    · have nonnegative : 0 ≤ recoveredHeat L s0 lowerFirst := by
        simpa only [initialHeat] using heatOrder.mpr bound
      rw [max_eq_right bound, max_eq_right nonnegative]
    · have nonpositive : recoveredHeat L s0 lowerFirst ≤ 0 := by
        simpa only [initialHeat] using heatOrder.mpr bound
      rw [max_eq_left bound, max_eq_left nonpositive, initialHeat]
  have heatGap (upper lower : Rat) :
      recoveredHeat L s0 upper - recoveredHeat L s0 lower = L * (upper - lower) := by
    simp only [recoveredHeat, ← mul_sub]
    congr 1
    grind
  have heatSecond : recoveredHeat L s0 lowerSecond ≤ recoveredHeat L s0 upperSecond :=
    heatOrder.mpr observeOrder
  rw [joint_width_observations hL observeOrder pulseRange, ← max_assoc, ← heatMax, max_le_iff]
  simp only [le_min_iff, heatOrder]
  constructor
  · rintro ⟨⟨firstBound, pulseLower⟩, pulseUpper, _⟩
    refine ⟨firstBound, ?_, ?_⟩
    · rw [← heatGap]
      grind
    · rw [← heatGap]
      grind
  · rintro ⟨firstBound, pulseLower, pulseUpper⟩
    rw [← heatGap] at pulseLower pulseUpper
    exact ⟨⟨firstBound, by grind⟩, by grind, by grind⟩

/-- Separated width bands give sharp bounds on the unknown latent-heat coefficient. Every
positive rational coefficient in the interval realizes both bands with an allowed pulse. -/
theorem latentHeat_separated_observations {L s0 lowerFirst upperFirst lowerSecond upperSecond
    lowerPulse upperPulse : Rat} (hL : 0 < L) (firstOrder : max s0 lowerFirst ≤ upperFirst)
    (separated : upperFirst < lowerSecond) (observeOrder : lowerSecond ≤ upperSecond)
    (pulseRange : 0 ≤ lowerPulse ∧ lowerPulse ≤ upperPulse) :
    (∃ first pulse : Rat, 0 ≤ first ∧ lowerPulse ≤ pulse ∧ pulse ≤ upperPulse ∧
      lowerFirst ≤ widthOfHeat L s0 first ∧ widthOfHeat L s0 first ≤ upperFirst ∧
      lowerSecond ≤ widthOfHeat L s0 (first + pulse) ∧
      widthOfHeat L s0 (first + pulse) ≤ upperSecond) ↔
    lowerPulse / (upperSecond - max s0 lowerFirst) ≤ L ∧
      L ≤ upperPulse / (lowerSecond - upperFirst) := by
  have widest : 0 < upperSecond - max s0 lowerFirst :=
    sub_pos.mpr ((firstOrder.trans_lt separated).trans_le observeOrder)
  have narrowest : 0 < lowerSecond - upperFirst := sub_pos.mpr separated
  rw [latentHeat_feasible_iff hL observeOrder pulseRange, div_le_iff_of_pos widest,
    le_div_iff_of_pos narrowest]
  exact ⟨fun bound => bound.2, fun bound => ⟨firstOrder, bound⟩⟩

end

end LeanPool.StefanFrontInterface
