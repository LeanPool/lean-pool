/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Minkowski
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# KC-01c: moment bounds in the form `ofReal (b ^ max ν 1)`

Interface of helper item KC-01c. All moment bookkeeping of the chaining is done in `ℝ` and
converted once.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

private theorem root_ofReal {ν b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (b ^ max ν 1) ^ (1 / max ν 1) = ENNReal.ofReal b := by
  have hp : 0 < max ν 1 := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb _) (one_div_pos.mpr hp).le,
    ← Real.rpow_mul hb, mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem raise_root {ν : ℝ} {x y : ℝ≥0∞}
    (h : x ^ (1 / max ν 1) ≤ y) : x ≤ y ^ max ν 1 := by
  have hp : 0 < max ν 1 := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
  have hr := ENNReal.rpow_le_rpow h hp.le
  simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] using hr

/-- Summable real moment bounds control a countable sum
(Krätschmer–Urusov, Theorem 1.1, moment estimate). -/

theorem lintegral_rpow_tsum_le_ofReal {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Countable ι] {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) {ν : ℝ} (hν : 0 < ν)
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hbs : Summable b)
    (hfb : ∀ i, ∫⁻ ω, f i ω ^ ν ∂μ ≤ ENNReal.ofReal (b i ^ max ν 1)) :
    ∫⁻ ω, (∑' i, f i ω) ^ ν ∂μ ≤ ENNReal.ofReal ((∑' i, b i) ^ max ν 1) := by
  apply (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr
    (lt_of_lt_of_le zero_lt_one (le_max_right ν 1)))).mp
  calc
    _ ≤ ∑' i, (∫⁻ ω, f i ω ^ ν ∂μ) ^ (1 / max ν 1) := lintegral_rpow_tsum_le hf hν
    _ ≤ ∑' i, ENNReal.ofReal (b i) := ENNReal.tsum_le_tsum fun i => by
      rw [← root_ofReal (ν := ν) (hb i)]
      exact ENNReal.rpow_le_rpow (hfb i) (by positivity)
    _ = ENNReal.ofReal (∑' i, b i) := (ENNReal.ofReal_tsum_of_nonneg hb hbs).symm
    _ = ENNReal.ofReal ((∑' i, b i) ^ max ν 1) ^ (1 / max ν 1) :=
      (root_ofReal (ν := ν) (tsum_nonneg hb)).symm

/-- Real moment bounds control a finite sum
(Krätschmer–Urusov, Theorem 1.1, moment estimate). -/
theorem lintegral_rpow_finsetSum_le_ofReal {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {ν : ℝ}
    (hν : 0 < ν) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hfb : ∀ i ∈ s, ∫⁻ ω, f i ω ^ ν ∂μ ≤ ENNReal.ofReal (b i ^ max ν 1)) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ^ ν ∂μ ≤ ENNReal.ofReal ((∑ i ∈ s, b i) ^ max ν 1) := by
  apply (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr
    (lt_of_lt_of_le zero_lt_one (le_max_right ν 1)))).mp
  calc
    _ ≤ ∑ i ∈ s, (∫⁻ ω, f i ω ^ ν ∂μ) ^ (1 / max ν 1) :=
      lintegral_rpow_finsetSum_le s hf hν
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (b i) := Finset.sum_le_sum fun i hi => by
      rw [← root_ofReal (ν := ν) (hb i hi)]
      exact ENNReal.rpow_le_rpow (hfb i hi) (by positivity)
    _ = ENNReal.ofReal (∑ i ∈ s, b i) := (ENNReal.ofReal_sum_of_nonneg hb).symm
    _ = ENNReal.ofReal ((∑ i ∈ s, b i) ^ max ν 1) ^ (1 / max ν 1) :=
      (root_ofReal (ν := ν) (Finset.sum_nonneg hb)).symm

/-- A common moment bound controls a finite sum through its cardinality
(Krätschmer–Urusov, Theorem 1.1, moment estimate). -/
theorem lintegral_rpow_finsetSum_le_card {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {ν : ℝ}
    (hν : 0 < ν) {M : ℝ≥0∞} (hM : ∀ i ∈ s, ∫⁻ ω, f i ω ^ ν ∂μ ≤ M) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ^ ν ∂μ ≤ (s.card : ℝ≥0∞) ^ max ν 1 * M := by
  have hp : 0 < max ν 1 := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
  have hroot : (∫⁻ ω, (∑ i ∈ s, f i ω) ^ ν ∂μ) ^ (1 / max ν 1) ≤
      (s.card : ℝ≥0∞) * M ^ (1 / max ν 1) := by
    calc
      _ ≤ ∑ i ∈ s, (∫⁻ ω, f i ω ^ ν ∂μ) ^ (1 / max ν 1) :=
        lintegral_rpow_finsetSum_le s hf hν
      _ ≤ ∑ _i ∈ s, M ^ (1 / max ν 1) :=
        Finset.sum_le_sum fun i hi => ENNReal.rpow_le_rpow (hM i hi) (one_div_pos.mpr hp).le
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hr := raise_root hroot
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one] using hr

/-- Two real moment bounds control the moment of a sum
(Krätschmer–Urusov, Theorem 1.1, moment estimate). -/
theorem lintegral_rpow_add_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {ν : ℝ} (hν : 0 < ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : ∫⁻ ω, f ω ^ ν ∂μ ≤ ENNReal.ofReal (a ^ max ν 1))
    (hgb : ∫⁻ ω, g ω ^ ν ∂μ ≤ ENNReal.ofReal (b ^ max ν 1)) :
    ∫⁻ ω, (f ω + g ω) ^ ν ∂μ ≤ ENNReal.ofReal ((a + b) ^ max ν 1) := by
  have hm := lintegral_rpow_finsetSum_le_ofReal (μ := μ) (ν := ν)
    (Finset.univ : Finset Bool) (f := fun i => if i then f else g)
    (b := fun i => if i then a else b)
    (by intro i _; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> assumption)
    hν (by intro i _; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> assumption)
    (by intro i _; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> assumption)
  simpa [Fintype.sum_bool, add_comm] using hm

/-- Doubling a function doubles its real moment-root bound
(Krätschmer–Urusov, Theorem 1.1, moment estimate; NB-3). -/
theorem lintegral_rpow_two_mul_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} {ν : ℝ} (hν : 0 < ν) {a : ℝ} (ha : 0 ≤ a)
    (hfa : ∫⁻ ω, f ω ^ ν ∂μ ≤ ENNReal.ofReal (a ^ max ν 1)) :
    ∫⁻ ω, (2 * f ω) ^ ν ∂μ ≤ ENNReal.ofReal ((2 * a) ^ max ν 1) := by
  have hp : 0 ≤ max ν 1 := le_trans hν.le (le_max_left ν 1)
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hν.le]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  calc
    _ ≤ (2 : ℝ≥0∞) ^ max ν 1 * ENNReal.ofReal (a ^ max ν 1) :=
      mul_le_mul (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (le_max_left ν
        1)) hfa (by positivity) (by positivity)
    _ = ENNReal.ofReal ((2 * a) ^ max ν 1) := by
      rw [Real.mul_rpow (by norm_num) ha, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp]
      norm_num

/-- A finite sum plus twice a countable tail has the combined real moment bound
(Krätschmer–Urusov, Theorem 1.1, chaining estimate C4). -/
theorem lintegral_rpow_sum_add_two_tsum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {E : ι → Ω → ℝ≥0∞} {W : ℕ → Ω → ℝ≥0∞} (hE : ∀ i, AEMeasurable (E i) μ)
    (hW : ∀ k, AEMeasurable (W k) μ) {ν : ℝ} (hν : 0 < ν) {e : ℝ} (he : 0 ≤ e) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hws : Summable w)
    (hEe : ∀ i, ∫⁻ ω, E i ω ^ ν ∂μ ≤ ENNReal.ofReal (e ^ max ν 1))
    (hWw : ∀ k, ∫⁻ ω, W k ω ^ ν ∂μ ≤ ENNReal.ofReal (w k ^ max ν 1)) :
    ∫⁻ ω, (∑ i, E i ω + 2 * ∑' k, W k ω) ^ ν ∂μ ≤
      ENNReal.ofReal (((Fintype.card ι : ℝ) * e + 2 * ∑' k, w k) ^ max ν 1) := by
  have hsum := lintegral_rpow_finsetSum_le_ofReal (μ := μ) Finset.univ
    (fun i _ => hE i) hν (b := fun _ => e) (fun _ _ => he) (fun i _ => hEe i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have htsum := lintegral_rpow_tsum_le_ofReal hW hν hw hws hWw
  exact lintegral_rpow_add_le_ofReal (Finset.aemeasurable_fun_sum _ (fun i _ => hE i))
    (aemeasurable_const.mul (AEMeasurable.tsum hW)) hν
    (mul_nonneg (Nat.cast_nonneg _) he) (mul_nonneg (by norm_num) (tsum_nonneg hw))
    hsum (lintegral_rpow_two_mul_le_ofReal hν (tsum_nonneg hw) htsum)

end PathLaws

end
