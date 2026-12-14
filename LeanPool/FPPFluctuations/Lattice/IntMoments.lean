/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moment bounds from tails and negative deviations

The variance conversions used in the proof of the intrinsic-scale theorem
(`intrinsic.tex:608–616,620–624`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FPPLattice

universe u

/-- Above one, the normalized square is bounded by the contribution indexed by the
last square threshold strictly below the absolute value. -/
private theorem int_sq_le_one_add_tail_series {Ω : Type*} (X : Ω → ℝ) (ω : Ω) :
    ENNReal.ofReal (X ω ^ 2) ≤ 1 + ∑' n : ℕ,
      {z | ((n : ℝ) + 1) ^ 2 < |X z|}.indicator
        (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 2) ^ 4)) ω := by
  classical
  by_cases h : |X ω| ≤ 1
  · have hs : X ω ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith only [abs_nonneg (X ω), h]
    calc
      ENNReal.ofReal (X ω ^ 2) ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs
      _ ≤ _ := le_self_add
  · have hex : ∃ n : ℕ, |X ω| ≤ ((n : ℝ) + 2) ^ 2 := by
      obtain ⟨n, hn⟩ := exists_nat_gt |X ω|
      exact ⟨n, by nlinarith only [hn, Nat.cast_nonneg (α := ℝ) n]⟩
    let n := Nat.find hex
    have hu : |X ω| ≤ ((n : ℝ) + 2) ^ 2 := Nat.find_spec hex
    have hl : ((n : ℝ) + 1) ^ 2 < |X ω| := by
      cases hn : n with
      | zero => simpa [hn] using lt_of_not_ge h
      | succ k =>
        have hk : k < Nat.find hex := by change k < n; rw [hn]; exact Nat.lt_succ_self k
        simpa only [hn, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
          lt_of_not_ge (Nat.find_min hex hk)
    have hs : X ω ^ 2 ≤ ((n : ℝ) + 2) ^ 4 := by
      rw [← sq_abs, show ((n : ℝ) + 2) ^ 4 = (((n : ℝ) + 2) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    calc
      ENNReal.ofReal (X ω ^ 2) ≤ ENNReal.ofReal (((n : ℝ) + 2) ^ 4) :=
        ENNReal.ofReal_le_ofReal hs
      _ = {z | ((n : ℝ) + 1) ^ 2 < |X z|}.indicator
          (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 2) ^ 4)) ω :=
        (indicator_of_mem (s := {z | ((n : ℝ) + 1) ^ 2 < |X z|}) hl
          (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 2) ^ 4))).symm
      _ ≤ ∑' j : ℕ, {z | ((j : ℝ) + 1) ^ 2 < |X z|}.indicator
          (fun _ ↦ ENNReal.ofReal (((j : ℝ) + 2) ^ 4)) ω := le_tsum (f := fun j : ℕ ↦
            {z | ((j : ℝ) + 1) ^ 2 < |X z|}.indicator
              (fun _ ↦ ENNReal.ofReal (((j : ℝ) + 2) ^ 4)) ω) n
      _ ≤ _ := le_add_self

/-- An exponential bound at the square thresholds gives a uniform second moment. -/
private theorem int_normalized_second_moment_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}, Measurable X →
      (∀ j : ℕ, P {ω | ((j : ℝ) + 1) ^ 2 < |X ω|} ≤
        ENNReal.ofReal (Real.exp (-((j : ℝ) + 1)))) →
      (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) ≤ ENNReal.ofReal K := by
  let b (j : ℕ) := ((j : ℝ) + 2) ^ 4 * Real.exp (-((j : ℝ) + 1))
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hs : Summable b := by
    have hshift := (summable_nat_add_iff 2).2
      (Real.summable_pow_mul_exp_neg_nat_mul 4 (show (0 : ℝ) < 1 by norm_num))
    convert hshift.mul_right (Real.exp 1) using 1
    ext j
    simp only [b, Nat.cast_add, Nat.cast_ofNat, neg_mul, one_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ⟨1 + ∑' j, b j, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hb), ?_⟩
  intro Ω _ P _ X hX htail
  let s (j : ℕ) : Set Ω := {ω | ((j : ℝ) + 1) ^ 2 < |X ω|}
  let f (j : ℕ) : Ω → ℝ≥0∞ :=
    (s j).indicator (fun _ ↦ ENNReal.ofReal (((j : ℝ) + 2) ^ 4))
  have hms (j : ℕ) : MeasurableSet (s j) := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hX)
  have hmf (j : ℕ) : Measurable (f j) := measurable_const.indicator (hms j)
  calc
    (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) ≤ ∫⁻ ω, 1 + ∑' j, f j ω ∂P :=
      lintegral_mono (int_sq_le_one_add_tail_series X)
    _ = 1 + ∑' j, ∫⁻ ω, f j ω ∂P := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun j ↦ (hmf j).aemeasurable)]
      simp only [lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ∑' j, ENNReal.ofReal (b j) := by
      refine add_le_add_right (tsum_le_tsum fun j ↦ ?_) 1
      rw [show (∫⁻ ω, f j ω ∂P) =
        ENNReal.ofReal (((j : ℝ) + 2) ^ 4) * P (s j) from lintegral_indicator_const (hms j) _,
        show b j = ((j : ℝ) + 2) ^ 4 * Real.exp (-((j : ℝ) + 1)) from rfl,
        ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact htail j
    _ = ENNReal.ofReal (1 + ∑' j, b j) := by
      rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg hb), ENNReal.ofReal_tsum_of_nonneg hb hs,
        ENNReal.ofReal_one]

/-- A stretched exponential tail about a deterministic center gives a variance bound
on the square of the tail scale. -/
theorem int_memLp_evariance_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a q : ℝ, 0 < q →
      (∀ v : ℝ, 1 ≤ v →
        P {ω | v ^ 2 * q < |T ω - a|} ≤ ENNReal.ofReal (Real.exp (-v))) →
      MemLp T 2 P ∧ evariance T P ≤ ENNReal.ofReal ((C * q) ^ 2) := by
  obtain ⟨K, hK, hmoment⟩ := int_normalized_second_moment_bound
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro a q hq htail
  let X (ω : Ω) := (T ω - a) / q
  have hX : Measurable X := (hT.sub_const a).div_const q
  have hbound := hmoment P hX (by
    intro j
    simpa only [X, abs_div, abs_of_pos hq, lt_div_iff₀ hq] using
      htail ((j : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  have hsq_meas : AEStronglyMeasurable (fun ω ↦ X ω ^ 2) P :=
    (hX.pow_const 2).aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ X ω ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable hsq_meas
      (ae_of_all _ fun ω ↦ sq_nonneg (X ω))).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hXp : MemLp X 2 P := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 hsq
  have hcenter : (fun ω ↦ T ω - a) = fun ω ↦ q * X ω := by
    ext ω
    change T ω - a = q * ((T ω - a) / q)
    rw [mul_comm q, div_mul_cancel₀ _ hq.ne']
  have hrestore : T = (fun ω ↦ q * X ω) + (fun _ ↦ a) := by
    ext ω
    rw [Pi.add_apply, ← congrFun hcenter]
    exact (sub_add_cancel _ _).symm
  have hTp : MemLp T 2 P := hrestore ▸ (hXp.const_mul q).add (memLp_const a)
  have hXmoment : (∫ ω, X ω ^ 2 ∂P) ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hsq_meas]
    simpa only [ENNReal.toReal_ofReal hK.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  refine ⟨hTp, ?_⟩
  rw [← ofReal_variance hTp, ← variance_sub_const hT.aestronglyMeasurable a, hcenter,
    variance_const_mul, mul_pow, Real.sq_sqrt hK.le, mul_comm K]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ((variance_le_expectation_sq hX.aestronglyMeasurable).trans
      hXmoment) (sq_nonneg q))

/-- A deviation below a lower bound for the mean forces a variance contribution
proportional to its probability times the square of its size. -/
theorem int_evariance_ge_of_lower_deviation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {T : Ω → ℝ} (hT : MemLp T 2 P)
    {a q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hE : a ≤ ∫ ω, T ω ∂P)
    (h : ENNReal.ofReal p ≤ P {ω | T ω < a - q}) :
    ENNReal.ofReal (p * q ^ 2) ≤ evariance T P := by
  let s : Set Ω := {ω | T ω < a - q}
  have hs : NullMeasurableSet s P := nullMeasurableSet_lt hT.aemeasurable aemeasurable_const
  rw [evariance_eq_lintegral_ofReal, ENNReal.ofReal_mul hp.le, mul_comm]
  calc
    ENNReal.ofReal (q ^ 2) * ENNReal.ofReal p ≤ ENNReal.ofReal (q ^ 2) * P s :=
      by gcongr
    _ = ∫⁻ ω, s.indicator (fun _ ↦ ENNReal.ofReal (q ^ 2)) ω ∂P :=
      (lintegral_indicator_const₀ hs _).symm
    _ ≤ _ := by
      refine lintegral_mono fun ω ↦ ?_
      by_cases hw : ω ∈ s
      · rw [indicator_of_mem hw]
        have hdist : q ≤ (∫ x, T x ∂P) - T ω := by
          change T ω < a - q at hw
          linarith only [hw, hE]
        apply ENNReal.ofReal_le_ofReal
        rw [← neg_sub, neg_sq]
        exact pow_le_pow_left₀ hq.le hdist 2
      · rw [indicator_of_notMem hw]
        exact zero_le

/-- The stretched exponential tail bound gives a variance constant uniform over
the probability space and random variable. -/
theorem int_memLp_evariance_of_tail_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {T : Ω → ℝ}, Measurable T → ∀ a q : ℝ, 0 < q →
      (∀ v : ℝ, 1 ≤ v →
        P {ω | v ^ 2 * q < |T ω - a|} ≤ ENNReal.ofReal (Real.exp (-v))) →
      MemLp T 2 P ∧ evariance T P ≤ ENNReal.ofReal ((C * q) ^ 2) := by
  obtain ⟨K, hK, hmoment⟩ := int_normalized_second_moment_bound
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro Ω _ P _ T hT a q hq htail
  let X (ω : Ω) := (T ω - a) / q
  have hX : Measurable X := (hT.sub_const a).div_const q
  have hbound := hmoment P hX (by
    intro j
    simpa only [X, abs_div, abs_of_pos hq, lt_div_iff₀ hq] using
      htail ((j : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  have hsq_meas : AEStronglyMeasurable (fun ω ↦ X ω ^ 2) P :=
    (hX.pow_const 2).aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ X ω ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable hsq_meas
      (ae_of_all _ fun ω ↦ sq_nonneg (X ω))).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hXp : MemLp X 2 P := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 hsq
  have hcenter : (fun ω ↦ T ω - a) = fun ω ↦ q * X ω := by
    ext ω
    change T ω - a = q * ((T ω - a) / q)
    rw [mul_comm q, div_mul_cancel₀ _ hq.ne']
  have hrestore : T = (fun ω ↦ q * X ω) + (fun _ ↦ a) := by
    ext ω
    rw [Pi.add_apply, ← congrFun hcenter]
    exact (sub_add_cancel _ _).symm
  have hTp : MemLp T 2 P := hrestore ▸ (hXp.const_mul q).add (memLp_const a)
  have hXmoment : (∫ ω, X ω ^ 2 ∂P) ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hsq_meas]
    simpa only [ENNReal.toReal_ofReal hK.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  refine ⟨hTp, ?_⟩
  rw [← ofReal_variance hTp, ← variance_sub_const hT.aestronglyMeasurable a, hcenter,
    variance_const_mul, mul_pow, Real.sq_sqrt hK.le, mul_comm K]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ((variance_le_expectation_sq hX.aestronglyMeasurable).trans
      hXmoment) (sq_nonneg q))

end FPPLattice
