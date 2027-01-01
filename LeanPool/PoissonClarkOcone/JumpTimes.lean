/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/PointProcess/CountingIntensity/Survival.lean
-/

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.OccurrenceTime.Gap
public import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping
public import TauCeti.Probability.PointProcess.Poisson.Basic


/-!
# Jump times of a counting measure on the half-line

## Main declarations

- `ProbabilityTheory.countingJumpTime`: the `k`-th jump time of a measure on `ℝ`, after time `0`.
- `ProbabilityTheory.countingJumpTime_le_ofReal_iff`,
  `ProbabilityTheory.countingJumpTime_strictMono_of_lt_top`: comparison with the mass of
  `Ioc 0 t`, and strict monotonicity.
- `ProbabilityTheory.restrict_Ioi_eq_sum_dirac_countingJumpTime`: the measure restricted to `Ioi 0`
  is the sum of the Dirac masses at its jump times.
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Orderly Counting Measures and Jump Times -/

section OrderlyCountingMeasure
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `k`-th positive jump time of a measure `μ` on `ℝ`, extracted via `Measure.occurrenceTime`
of `((μ.restrict (Ioi 0)).map Real.toNNReal)`. -/
def countingJumpTime (μ : Measure ℝ) (k : ℕ) : ℝ≥0∞ :=
  ((μ.restrict (Ioi 0)).map Real.toNNReal).occurrenceTime k

/-- Defining equation for `countingJumpTime`. -/
theorem countingJumpTime_def (μ : Measure ℝ) (k : ℕ) :
    countingJumpTime μ k = ((μ.restrict (Ioi 0)).map Real.toNNReal).occurrenceTime k := rfl

/-- Monotonicity of `countingJumpTime μ` in the jump index `k`. -/
theorem monotone_countingJumpTime (μ : Measure ℝ) : Monotone (countingJumpTime μ) :=
  ((μ.restrict (Ioi 0)).map Real.toNNReal).monotone_occurrenceTime

/-- Mass of `(0, t]` equals the `Iic t` mass of `(μ.restrict (Ioi 0)).map Real.toNNReal`. -/
theorem map_toNNReal_restrict_Ioi_Iic (μ : Measure ℝ) (t : ℝ≥0) :
    ((μ.restrict (Ioi 0)).map Real.toNNReal) (Iic t) = μ (Ioc 0 (t : ℝ)) := by
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  congr 1; ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
  exact ⟨fun ⟨hx, h0⟩ ↦ ⟨h0, (Real.toNNReal_le_iff_le_coe).mp hx⟩,
    fun ⟨h0, hx⟩ ↦ ⟨(Real.toNNReal_le_iff_le_coe).mpr hx, h0⟩⟩

private lemma isLocallyFinite_map_toNNReal_restrict_Ioi {μ : Measure ℝ}
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) :
    IsLocallyFiniteMeasure ((μ.restrict (Ioi 0)).map Real.toNNReal) := by
  refine ⟨fun t ↦ ⟨Iio (t + 1), Iio_mem_nhds (lt_add_one t), ?_⟩⟩
  refine (measure_mono Iio_subset_Iic_self).trans_lt ?_
  rw [map_toNNReal_restrict_Ioi_Iic]; exact hfin (t + 1 : ℝ≥0) (by positivity)

/-- Threshold equivalence for locally finite `μ` on `(0, ∞)`:
`countingJumpTime μ n ≤ ENNReal.ofReal t ↔ (n + 1 : ℝ≥0∞) ≤ μ (Ioc 0 t)` for `0 ≤ t`. -/
theorem countingJumpTime_le_ofReal_iff {μ : Measure ℝ} (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    countingJumpTime μ n ≤ ENNReal.ofReal t ↔ (n + 1 : ℝ≥0∞) ≤ μ (Ioc 0 t) := by
  have := isLocallyFinite_map_toNNReal_restrict_Ioi hfin
  rw [countingJumpTime_def, ENNReal.ofReal_eq_coe_nnreal ht, Measure.occurrenceTime_le_iff,
    map_toNNReal_restrict_Ioi_Iic]
  rfl

/-- Positivity of every jump time when `μ (Ioc 0 T) < ∞` for all `T ≥ 0`. -/
theorem countingJumpTime_pos {μ : Measure ℝ} (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) (k : ℕ) :
    0 < countingJumpTime μ k := by
  by_contra hle; push Not at hle
  have h0 : countingJumpTime μ k ≤ ENNReal.ofReal 0 := by simpa using hle
  rw [countingJumpTime_le_ofReal_iff hfin k le_rfl] at h0
  simp at h0

/-- Strict monotonicity of finite jump times for an orderly measure `μ`. -/
theorem countingJumpTime_strictMono_of_lt_top {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, μ {x} ≤ 1)
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) {j k : ℕ} (hjk : j < k)
    (hfin_j : countingJumpTime μ j ≠ ∞) :
    countingJumpTime μ j < countingJumpTime μ k := by
  have hle : countingJumpTime μ j ≤ countingJumpTime μ k := monotone_countingJumpTime μ hjk.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set t : ℝ := (countingJumpTime μ j).toReal
  have ht_pos : 0 < t := ENNReal.toReal_pos (countingJumpTime_pos hfin j).ne' hfin_j
  have ht_eq : ENNReal.ofReal t = countingJumpTime μ j := ENNReal.ofReal_toReal hfin_j
  have hk_le : (k + 1 : ℝ≥0∞) ≤ μ (Ioc 0 t) :=
    (countingJumpTime_le_ofReal_iff hfin k ht_pos.le).mp (ht_eq ▸ heq.ge)
  have hlt_s (s : ℝ) (hs0 : 0 ≤ s) (hst : s < t) : μ (Ioc 0 s) ≤ j := by
    have hnot : ¬ (countingJumpTime μ j ≤ ENNReal.ofReal s) := by
      rw [← ht_eq, ENNReal.ofReal_le_ofReal_iff hs0]; exact hst.not_ge
    rw [countingJumpTime_le_ofReal_iff hfin j hs0] at hnot
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc (by
      rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self]; exact hfin s hs0)
    rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self] at hm
    rw [hm] at hnot ⊢; norm_cast at hnot ⊢; omega
  have hIoo_le : μ (Ioo 0 t) ≤ j := by
    have hseq : Ioo 0 t = ⋃ m : ℕ, Ioc 0 (t - t / ((m : ℝ) + 2)) := by
      ext x; simp only [mem_Ioo, mem_iUnion, mem_Ioc]; constructor
      · rintro ⟨hx0, hxt⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (t / (t - x))
        refine ⟨m, hx0, ?_⟩
        have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have h1 : t / ((m : ℝ) + 2) < t - x := by
          rw [div_lt_iff₀ hpos]
          have h2 : t < (m : ℝ) * (t - x) := (div_lt_iff₀ (sub_pos.mpr hxt)).mp hm
          nlinarith
        linarith
      · rintro ⟨m, hx0, hxm⟩
        exact ⟨hx0, hxm.trans_lt (sub_lt_self t (by positivity))⟩
    have hmono_seq : Monotone (fun m : ℕ ↦ Ioc 0 (t - t / ((m : ℝ) + 2))) := by
      intro a b hab; refine Ioc_subset_Ioc_right ?_
      have : t / ((b : ℝ) + 2) ≤ t / ((a : ℝ) + 2) := by gcongr
      linarith
    rw [hseq, hmono_seq.measure_iUnion]
    refine iSup_le fun m ↦ hlt_s _ ?_ (sub_lt_self t (by positivity))
    have : t / ((m : ℝ) + 2) ≤ t := div_le_self ht_pos.le (by linarith)
    linarith
  have hsplit : Ioc 0 t = Ioo 0 t ∪ {t} := (Ioo_union_right ht_pos).symm
  have hdisj : Disjoint (Ioo 0 t) {t} := disjoint_singleton_right.mpr fun h ↦ h.2.ne rfl
  have hle_j1 : μ (Ioc 0 t) ≤ (j : ℝ≥0∞) + 1 := by
    rw [hsplit, measure_union hdisj (measurableSet_singleton t)]
    exact add_le_add hIoo_le (hsimp t ht_pos)
  have hkj : (k + 1 : ℝ≥0∞) ≤ (j : ℝ≥0∞) + 1 := hk_le.trans hle_j1
  have hkj' : k + 1 ≤ j + 1 := by exact_mod_cast hkj
  omega

/-- Pathwise count reconstruction for an orderly measure `μ`: on `(0, ∞)`, `μ` equals the sum of
Dirac masses at its finite jump times `countingJumpTime μ k`. -/
theorem restrict_Ioi_eq_sum_dirac_countingJumpTime {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) :
    μ.restrict (Ioi 0) = Measure.sum (fun k : ℕ ↦
      if countingJumpTime μ k ≠ ∞ then Measure.dirac (countingJumpTime μ k).toReal else 0) := by
  let ν : Measure ℝ := Measure.sum (fun k : ℕ ↦
    if countingJumpTime μ k ≠ ∞ then Measure.dirac (countingJumpTime μ k).toReal else 0)
  have hν_nonpos (t : ℝ) (ht : t ≤ 0) : ν (Iic t) = 0 := by
    rw [Measure.sum_apply _ measurableSet_Iic, tsum_eq_zero_iff]
    intro k; split_ifs with hk
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem]
      simp only [mem_Iic, not_le]
      exact ht.trans_lt (ENNReal.toReal_pos (countingJumpTime_pos hfin k).ne' hk)
    · simp
  have hν_Ioc (t : ℝ) (ht : 0 ≤ t) : ν (Ioc 0 t) = μ (Ioc 0 t) := by
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc (by
      rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self]; exact hfin t ht)
    rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self] at hm
    rw [Measure.sum_apply _ measurableSet_Ioc, hm]
    have hiff (k : ℕ) : (countingJumpTime μ k ≠ ∞ ∧
        (countingJumpTime μ k).toReal ∈ Ioc 0 t) ↔ k < m := by
      constructor
      · rintro ⟨hk, _, hkt⟩
        have hle : countingJumpTime μ k ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal hk]
          exact ENNReal.ofReal_le_ofReal hkt
        rw [countingJumpTime_le_ofReal_iff hfin k ht, hm] at hle
        exact_mod_cast hle
      · intro hkm
        have hle : countingJumpTime μ k ≤ ENNReal.ofReal t := by
          rw [countingJumpTime_le_ofReal_iff hfin k ht, hm]; exact_mod_cast hkm
        have hk : countingJumpTime μ k ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        refine ⟨hk, ENNReal.toReal_pos (countingJumpTime_pos hfin k).ne' hk, ?_⟩
        exact (ENNReal.toReal_le_toReal hk ENNReal.ofReal_ne_top).mpr hle |>.trans_eq
          (ENNReal.toReal_ofReal ht)
    rw [tsum_eq_sum (s := Finset.range m)]
    · rw [Finset.sum_congr rfl fun k hk ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      obtain ⟨hfin_k, hmem⟩ := (hiff k).mpr (Finset.mem_range.mp hk)
      simp [hfin_k, hmem]
    · intro k hk
      have hnot : ¬ (countingJumpTime μ k ≠ ∞ ∧ (countingJumpTime μ k).toReal ∈ Ioc 0 t) :=
        fun h ↦ hk (Finset.mem_range.mpr ((hiff k).mp h))
      split_ifs with hfin_k
      · rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem]
        exact fun hm' ↦ hnot ⟨hfin_k, hm'⟩
      · simp
  have hIic_empty (t : ℝ) (ht : t ≤ 0) : Iic t ∩ Ioi 0 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and,
      not_lt]; intro hx; linarith
  have hμ_Iic (t : ℝ) : (μ.restrict (Ioi 0)) (Iic t) = ν (Iic t) := by
    rcases le_or_gt t 0 with ht | ht
    · rw [Measure.restrict_apply measurableSet_Iic, hIic_empty t ht, measure_empty, hν_nonpos t ht]
    · have hsplit : Iic t = Iic 0 ∪ Ioc 0 t := by
        ext x; simp only [mem_Iic, mem_union, mem_Ioc]; constructor
        · intro hx; rcases le_or_gt x 0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, hx⟩
        · rintro (h0 | ⟨_, hx⟩); · exact h0.trans ht.le
          · exact hx
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 t) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ h2.1.not_ge h1
      rw [hsplit, measure_union hdisj measurableSet_Ioc, measure_union hdisj measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Iic, hIic_empty 0 le_rfl,
        measure_empty, hν_nonpos 0 le_rfl, zero_add, zero_add,
        Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self, hν_Ioc t ht.le]
  refine Measure.ext_of_Iic' (μ.restrict (Ioi 0)) ν (fun t ↦ ?_) hμ_Iic
  rcases le_or_gt t 0 with ht | ht
  · rw [Measure.restrict_apply measurableSet_Iic, hIic_empty t ht, measure_empty]
    exact ENNReal.zero_ne_top
  · rw [Measure.restrict_apply measurableSet_Iic,
      show Iic t ∩ Ioi 0 = Ioc 0 t by ext x; simp [and_comm]]
    exact (hfin t ht.le).ne

end OrderlyCountingMeasure

end ProbabilityTheory
