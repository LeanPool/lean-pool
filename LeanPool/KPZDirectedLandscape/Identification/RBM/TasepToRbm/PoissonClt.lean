/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Basic

/-!
# Central limit theorem for Poisson walks (packet PK4d, step T3)

The sum of `κ` independent Poisson(`h`) variables is Poisson(`κ h`); centred and divided by `√κ`
it converges in law to a Gaussian of variance `h`, by Lévy's theorem and the explicit
characteristic function.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators

namespace KPZIdentification.RBM.TasepToRbm

/-- The centred and rescaled Poisson(`κ h`) law. -/
@[expose] noncomputable def scaledPoissonLaw (h : ℝ≥0) (κ : ℕ) : Measure ℝ :=
  (poissonMeasure (κ * h)).map fun n : ℕ => ((n : ℝ) - h * κ) / Real.sqrt κ

instance isProbabilityMeasure_scaledPoissonLaw (h : ℝ≥0) (κ : ℕ) :
    IsProbabilityMeasure (scaledPoissonLaw h κ) := by
  unfold scaledPoissonLaw
  infer_instance

/-- Sums of independent Poisson variables are Poisson. -/
theorem hasLaw_sum_poisson {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ} {h : ℝ≥0} (hm : ∀ i, Measurable (X i))
    (hX : ∀ i, HasLaw (X i) (poissonMeasure h) P) (hind : iIndepFun X P) (κ : ℕ) :
    HasLaw (fun ω => ∑ i ∈ Finset.range κ, X i ω) (poissonMeasure (κ * h)) P := by
  induction κ with
  | zero =>
    have h0 : poissonMeasure 0 = Measure.dirac 0 := by
      refine Measure.ext_of_singleton fun n => ?_
      rw [poissonMeasure_singleton]
      cases n <;> simp
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, h0]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  | succ κ ih =>
    have h1 : IndepFun (fun ω => ∑ i ∈ Finset.range κ, X i ω) (X κ) P := by
      convert! hind.indepFun_finsetSum_of_notMem hm (s := Finset.range κ) (i := κ)
        (by simp) using 1
      funext ω
      simp
    have h2 := h1.hasLaw_add_poissonMeasure ih (hX κ)
    rw [Nat.cast_succ, add_mul, one_mul]
    convert! h2 using 1
    funext ω
    simp [Finset.sum_range_succ]

private theorem charFun_scaledPoissonLaw (h : ℝ≥0) (κ : ℕ) (x : ℝ) :
    charFun (scaledPoissonLaw h κ) x =
      Complex.exp (h * (κ * (Complex.exp ((x / Real.sqrt κ : ℝ) * Complex.I) - 1 -
        (x / Real.sqrt κ : ℝ) * Complex.I))) := by
  have h1 : scaledPoissonLaw h κ = (((poissonMeasure (κ * h)).map (Nat.cast : ℕ → ℝ)).map
      ((Real.sqrt κ)⁻¹ * ·)).map (· + (-(h * κ / Real.sqrt κ))) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) Measurable.of_discrete, scaledPoissonLaw]
    congr 1
    funext n
    simp only [Function.comp_apply]
    ring
  rw [h1, charFun_map_add_const, charFun_map_mul, charFun_map_cast_poissonMeasure,
    ← Complex.exp_add]
  congr 1
  rw [Real.inner_apply]
  push_cast
  rw [show (Real.sqrt κ : ℂ)⁻¹ * (x : ℂ) = x / Real.sqrt κ by ring]
  ring

/-- **Central limit theorem** for the centred Poisson walk. -/
theorem tendsto_scaledPoissonLaw (h : ℝ≥0) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun κ : ℕ => ⟨scaledPoissonLaw h κ, inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 h, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun x => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_scaledPoissonLaw, charFun_gaussianReal]
  have hlim : Tendsto (fun κ : ℕ => (κ : ℂ) * (Complex.exp ((x / Real.sqrt κ : ℝ) * Complex.I) -
      1 - (x / Real.sqrt κ : ℝ) * Complex.I)) atTop (𝓝 (-(x ^ 2 / 2 : ℝ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hq : Tendsto (fun κ : ℕ => |x| ^ 3 / Real.sqrt κ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hs : ∀ᶠ κ : ℕ in atTop, |x| + 1 ≤ Real.sqrt κ :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hq
    filter_upwards [hs] with κ hκ
    have hpos : 0 < Real.sqrt κ := by have := abs_nonneg x; linarith
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt κ.cast_nonneg
    set q := Real.sqrt κ with hqdef
    set z : ℂ := (x / q : ℝ) * Complex.I with hz
    have hznorm : ‖z‖ = |x| / q := by
      rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hpos]
    have hz1 : ‖z‖ ≤ 1 := by
      rw [hznorm, div_le_one hpos]
      linarith
    have hb := Complex.exp_bound hz1 (n := 3) (by norm_num)
    have hb' : ‖Complex.exp z - 1 - z - z ^ 2 / 2‖ ≤ ‖z‖ ^ 3 := by
      have e1 : Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) =
          Complex.exp z - 1 - z - z ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        ring
      rw [e1] at hb
      refine hb.trans (mul_le_of_le_one_right (by positivity) ?_)
      norm_num [Nat.factorial]
    have hκz : (κ : ℂ) * (z ^ 2 / 2) = -(x ^ 2 / 2 : ℝ) := by
      have hκ' : (κ : ℂ) = (q : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, hsq]; simp
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hκ', hz, mul_pow, Complex.I_sq]
      push_cast
      field_simp
    rw [← hκz, ← mul_sub, norm_mul, Complex.norm_natCast]
    calc (κ : ℝ) * ‖Complex.exp z - 1 - z - z ^ 2 / 2‖ ≤ κ * ‖z‖ ^ 3 := by gcongr
      _ = |x| ^ 3 / q := by rw [hznorm, ← hsq]; field_simp
  have h2 := (Complex.continuous_exp.tendsto _).comp (hlim.const_mul (h : ℂ))
  convert! h2 using 2
  push_cast
  ring_nf

end KPZIdentification.RBM.TasepToRbm

end
