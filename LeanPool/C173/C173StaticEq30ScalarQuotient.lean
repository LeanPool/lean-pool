/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30ScalarTaylorDonor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fifth-order approximation of the true normalized static scalar
likelihood by the quotient of its exact integrated fourth-order donors. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright initialDark initialMerge harmonicGraphMatrix)

/-- Spatially averaged native quartic action. -/
def initialActionMean (G : PairGraph) (α κ T : ℝ) : ℝ :=
  ∫ x, Call36.staticQuartic T x ∂initialReference G α κ T

/-- Physical denominator's finite Call 36 donor (not a probability mass). -/
def fourthSpatialDonor (G : PairGraph) (α κ T u : ℝ) : ℝ :=
  ∫ x, Call36.staticDonorJet T u x ∂initialReference G α κ T

private theorem quotient_posDef (G : PairGraph) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) : (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

private theorem static_action_nonneg {T : ℝ} (hT : 0 < T) (x : Site → ℝ) :
    0 ≤ Call36.staticQuartic T x := by
  unfold Call36.staticQuartic
  positivity

private theorem static_weight_le_one {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (x : Site → ℝ) :
    Real.exp (-u * Call36.staticQuartic T x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hu)
    (static_action_nonneg hT x))

private theorem static_weight_measurable (T u : ℝ) :
    Measurable (fun x : Site → ℝ ↦ Real.exp (-u * Call36.staticQuartic T x)) := by
  unfold Call36.staticQuartic
  fun_prop

private theorem static_weight_integrable {ν : Measure (Site → ℝ)} [IsFiniteMeasure ν]
    {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) :
    Integrable (fun x ↦ Real.exp (-u * Call36.staticQuartic T x)) ν := by
  refine (integrable_const (1 : ℝ)).mono' (static_weight_measurable T u).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact static_weight_le_one hT hu x

private theorem shifted_scalar_probability (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (y : ℝ) :
    IsProbabilityMeasure (scalarKernel G α κ T y) := by
  let Q := initialReference G α κ T
  let _ : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  have hB : Measurable (initialBright : (Site → ℝ) → ℝ) := by
    unfold initialBright
    fun_prop
  have hDark : Measurable (initialDark : (Site → ℝ) → (Site → ℝ)) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i).sub (measurable_const.mul hB)
  have hM : Measurable (initialMerge (ι := Site) y) := by
    unfold initialMerge
    fun_prop
  let _ : IsProbabilityMeasure (Q.map initialDark) :=
    (Measure.isProbabilityMeasure_map_iff hDark.aemeasurable).2 inferInstance
  change IsProbabilityMeasure (initialShiftedKernel (Q.map initialDark) y)
  rw [initialShiftedKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance

/-- Elementary tangent bounds for the genuine Gibbs denominator. -/
theorem actual_gibbs_denominator_bounds (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    1-u * initialActionMean G α κ T ≤ gibbsDenominator G α κ T u ∧
      gibbsDenominator G α κ T u ≤ 1 := by
  let Q := initialReference G α κ T
  let _ : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  let F (x : Site → ℝ) := Real.exp (-u * Call36.staticQuartic T x)
  have hFi : Integrable F Q := static_weight_integrable hT hu
  have hβ := Call36.staticQuartic_memLp (pairStiffness G α κ) (quotient_posDef G hα hκ) hT 1
    (by decide)
  rw [Nat.cast_one] at hβ
  have hβi : Integrable (Call36.staticQuartic (ι := Site) T) Q := memLp_one_iff_integrable.mp hβ
  have hL : Integrable (fun x ↦ 1-u * Call36.staticQuartic T x) Q :=
    (integrable_const (1 : ℝ)).sub (hβi.const_mul u)
  have hleft := integral_mono hL hFi (fun x ↦ by
    have hh := Real.add_one_le_exp (-u * Call36.staticQuartic T x)
    change 1-u * Call36.staticQuartic T x ≤ Real.exp (-u * Call36.staticQuartic T x)
    linarith only [hh])
  have hone : (∫ x, (1 : ℝ) ∂Q) = 1 := by simp
  rw [integral_sub (integrable_const _) (hβi.const_mul u), integral_const_mul, hone] at hleft
  have hright := integral_mono hFi (integrable_const (1 : ℝ)) (static_weight_le_one hT hu)
  rw [hone] at hright
  exact ⟨hleft, hright⟩

/-- On an actual positive-size right chart both denominators in the
normalized donor comparison are at least one half. -/
theorem static_gibbs_donor_chart (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ δ →
      1/2 ≤ gibbsDenominator G α κ T u ∧ 1/2 ≤ fourthSpatialDonor G α κ T u := by
  obtain ⟨E, _, herr⟩ := gibbsDenominator_taylor_error G hα hκ hT
  let B := 1 + max 0 (initialActionMean G α κ T)
  let C := 1 + E.toReal
  have hB : 0 < B := by
    dsimp [B]
    have := le_max_left (0 : ℝ) (initialActionMean G α κ T)
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min (1/(4 * B)) (min 1 (1/(4 * C)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro u hu hsmall
  have huB : u ≤ 1/(4 * B) := hsmall.trans (min_le_left _ _)
  have huMid : u ≤ min 1 (1/(4 * C)) := hsmall.trans (min_le_right _ _)
  have hu1 : u ≤ 1 := huMid.trans (min_le_left _ _)
  have huC : u ≤ 1/(4 * C) := huMid.trans (min_le_right _ _)
  have hbmul := (le_div_iff₀ (by positivity : 0 < 4 * B)).1 huB
  have hcmul := (le_div_iff₀ (by positivity : 0 < 4 * C)).1 huC
  have hmB : initialActionMean G α κ T ≤ B := by
    dsimp [B]
    have := le_max_right (0 : ℝ) (initialActionMean G α κ T)
    linarith
  have hm : u * initialActionMean G α κ T ≤ 1/4 := by
    have := mul_le_mul_of_nonneg_left hmB hu
    nlinarith only [this, hbmul]
  have hu5 : u ^ 5 ≤ u := by
    rw [show u ^ 5 = u * u ^ 4 by ring]
    exact mul_le_of_le_one_right hu (pow_le_one₀ hu hu1)
  have heC : E.toReal ≤ C := by dsimp [C]; linarith
  have hesmall : u ^ 5 * E.toReal ≤ 1/4 := by
    have he₁ := mul_le_mul_of_nonneg_right hu5 (ENNReal.toReal_nonneg : 0 ≤ E.toReal)
    have he₂ := mul_le_mul_of_nonneg_left heC hu
    nlinarith only [he₁, he₂, hcmul]
  have hD := (actual_gibbs_denominator_bounds G hα hκ hT hu).1
  have hdif : gibbsDenominator G α κ T u - fourthSpatialDonor G α κ T u ≤ 1/4 := by
    have h := (herr u hu).trans hesmall
    change ‖gibbsDenominator G α κ T u-fourthSpatialDonor G α κ T u‖ ≤ _ at h
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  constructor <;> linarith

/-- Fifth-order L² approximation for the true normalized static likelihood.
The denominator of the donor is its true harmonic average; it is not
assumed to agree with the exact partition-function ratio. The numerator is
the canonical physical scalar Gibbs tilt via the verified shifted kernel. -/
theorem normalized_static_quotient_taylor_error (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ δ →
        let err := fun y ↦
          (∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂scalarKernel G α κ T y) /
                gibbsDenominator G α κ T u -
          (∫ x, Call36.staticDonorJet T u x ∂scalarKernel G α κ T y) /
                fourthSpatialDonor G α κ T u
        MemLp err 2 (observedReference G α κ T) ∧
          eLpNorm err 2 (observedReference G α κ T) ≤ ENNReal.ofReal (u ^ 5) * C := by
  obtain ⟨δ, hδ, hchart⟩ := static_gibbs_donor_chart G hα hκ hT
  obtain ⟨E, hE, hEbound⟩ := scalarKernel_taylor_error G hα hκ hT 2 (by decide)
  obtain ⟨M, hM, hMbound⟩ := gibbsDenominator_taylor_error G hα hκ hT
  let C := ENNReal.ofReal 2 * E + ENNReal.ofReal (4 * M.toReal)
  have hC : C < ∞ := by
    unfold C
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE,
      ENNReal.ofReal_lt_top⟩
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro u hu huδ
  let Q := observedReference G α κ T
  let D := gibbsDenominator G α κ T u
  let d := fourthSpatialDonor G α κ T u
  let U (y : ℝ) := ∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂scalarKernel G α κ T y
  let J (y : ℝ) := ∫ x, Call36.staticDonorJet T u x ∂scalarKernel G α κ T y
  let v : ℝ → ℝ := fun y ↦ U y-J y
  let a := d⁻¹
  let b := (d-D)/(D * d)
  have hs : 1/2 ≤ D ∧ 1/2 ≤ d := hchart u hu huδ
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) hs.1
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hs.2
  have hev : eLpNorm v 2 Q ≤ ENNReal.ofReal (u ^ 5) * E := by
    simpa only [Nat.cast_ofNat] using (hEbound u hu).2
  have hde : ‖D-d‖ ≤ u ^ 5 * M.toReal := hMbound u hu
  let _ : IsProbabilityMeasure (initialReference G α κ T) :=
    initial_reference_isProbability G hα hκ hT
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (f := initialBright) (by
      unfold initialBright
      fun_prop)).2 inferInstance
  have hUM : StronglyMeasurable U :=
    (static_weight_measurable T u).stronglyMeasurable.integral_kernel
  have hU : eLpNorm U 2 Q ≤ ENNReal.ofReal 1 := by
    have hab : ∀ᵐ y ∂Q, ‖U y‖ ≤ 1 := Eventually.of_forall fun y ↦ by
      let μ := scalarKernel G α κ T y
      let _ : IsProbabilityMeasure μ := shifted_scalar_probability G hα hκ hT y
      let F (x : Site → ℝ) := Real.exp (-u * Call36.staticQuartic T x)
      have hFi : Integrable F μ := static_weight_integrable hT hu
      have hpos : 0 ≤ U y := integral_nonneg (fun x ↦ (Real.exp_pos _).le)
      have hle := integral_mono hFi (integrable_const (1 : ℝ)) (static_weight_le_one hT hu)
      change ‖U y‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      simpa only [integral_const, probReal_univ, one_smul] using hle
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hUM.aestronglyMeasurable hab)
  have ha : ‖a‖ₑ ≤ ENNReal.ofReal 2 := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le)]
    apply ENNReal.ofReal_mono
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hd).2 (by linarith only [hs.2])
  have hb : ‖b‖ₑ ≤ ENNReal.ofReal (4 * (u ^ 5 * M.toReal)) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    change ENNReal.ofReal |(d-D)/(D * d)| ≤ _
    apply ENNReal.ofReal_mono
    rw [abs_div, abs_of_pos (mul_pos hD hd)]
    apply (div_le_iff₀ (mul_pos hD hd)).2
    have hdd : (1/4 : ℝ) ≤ D * d := by
      have hh := mul_le_mul hs.1 hs.2 (by norm_num : (0 : ℝ) ≤ 1/2) hD.le
      nlinarith only [hh]
    calc
      |d-D| = ‖D-d‖ := by rw [Real.norm_eq_abs, abs_sub_comm]
      _ ≤ u ^ 5 * M.toReal := hde
      _ = 4 * (u ^ 5 * M.toReal) * (1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdd (by positivity)
  have hEq : (fun y ↦ U y / D - J y / d) = a • v + b • U := by
    funext y
    change U y/D-J y/d = a * (U y-J y) + b * U y
    dsimp only [a, b]
    field_simp [hD.ne', hd.ne']
    ring
  have hnorm : eLpNorm (fun y ↦ U y / D - J y / d) 2 Q ≤ ENNReal.ofReal (u ^ 5) * C := by
    rw [hEq]
    calc
      _ ≤ eLpNorm (a • v) 2 Q + eLpNorm (b • U) 2 Q :=
        eLpNorm_add_le (by norm_num)
      _ = ‖a‖ₑ * eLpNorm v 2 Q + ‖b‖ₑ * eLpNorm U 2 Q := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul]
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (u ^ 5) * E) +
          ENNReal.ofReal (4 * (u ^ 5 * M.toReal)) * ENNReal.ofReal 1 :=
        add_le_add (mul_le_mul' ha hev) (mul_le_mul' hb hU)
      _ = _ := by
        change _ = ENNReal.ofReal (u ^ 5) * (ENNReal.ofReal 2 * E + ENNReal.ofReal (4 * M.toReal))
        have hprod : 4 * (u ^ 5 * M.toReal) = u ^ 5 * (4 * M.toReal) := by ring
        rw [hprod, ENNReal.ofReal_mul (pow_nonneg hu 5), ENNReal.ofReal_one, mul_one, mul_add,
          ← mul_assoc, mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (u ^ 5)), mul_assoc]
  exact ⟨memLp_iff.2 (hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC)), hnorm⟩

end C173.StaticEq30
