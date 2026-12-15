/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173StaticEq30Final
public import LeanPool.C173.C173RookBoundedHellingerProbe
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import LeanPool.C173.C173Call30InitialGibbsCandidate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # A bounded, signed probe of the exact Eq. (30) stationary coefficient -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C173.RookPath
open StaticEq30 SpringProfile
open Call38 (PairGraph Site pairStiffness)

private theorem bounded_test_error {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    [IsProbabilityMeasure Q] {e b : Y → ℝ} (he : MemLp e 2 Q) (hb : Measurable b)
    (hB : ∀ y, |b y| ≤ 1) :
    Integrable (fun y ↦ e y * b y) Q ∧ |∫ y, e y * b y ∂Q| ≤ lpNorm e 2 Q := by
  have hle (y : Y) : ‖e y * b y‖ ≤ ‖e y‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB y)
  refine ⟨(he.integrable (by norm_num)).norm.mono'
    (he.aestronglyMeasurable.mul hb.aestronglyMeasurable) (Eventually.of_forall hle), ?_⟩
  calc
    _ ≤ ∫ y, ‖e y * b y‖ ∂Q := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := Q) (fun y ↦ e
        y * b y)
    _ ≤ ∫ y, ‖e y‖ ∂Q := integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (he.integrable (by norm_num)).norm
      (Eventually.of_forall hle)
    _ = lpNorm e 1 Q := (lpNorm_one_eq_integral_norm he.aestronglyMeasurable).symm
    _ ≤ _ := ENNReal.toReal_mono he.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem static_ac (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    actualStaticObservedLaw G α κ T u ≪ staticReference α T := by
  have h := scalarDensity_exact G hα hκ hT hu
  rw [observedReference_eq_gaussian G hα hκ hT] at h
  change actualStaticObservedLaw G α κ T u = (staticReference α T).withDensity _ at h
  rw [h]
  exact withDensity_absolutelyContinuous _ _

private theorem actual_static_probability (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u) :
    IsProbabilityMeasure (actualStaticObservedLaw G α κ T u) := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  have h₀ : ∀ x, (α/2) * radiusSq x ≤ quarticPotential 0 0 K x := by
    intro x
    simpa only [K, pairStiffness_eq_harmonicGraphMatrix] using
      RootDensity.harmonicGraphMatrix_coercive (pairSimpleGraph G) α hκ x
  have hShift (x : Site → ℝ) :
      -(0 * radiusSq x) ≤ quarticPotential (fun _ ↦ u) 0 K x - quarticPotential 0 0 K x := by
    have hn : 0 ≤ ∑ i : Site, u * (x i) ^ 4 :=
      Finset.sum_nonneg (fun i _ ↦ mul_nonneg hu (by positivity))
    simp only [quarticPotential, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_div, neg_zero]
    linarith only [hn]
  have h := Call30.initial_moving_gibbs K K hT
    (m := α/2) (η := 0) (by positivity) le_rfl (by linarith) h₀ hShift
  let : IsProbabilityMeasure (gibbsMeasure (fun _ ↦ u) 0 K T) := ⟨h.2.1⟩
  have hm : Measurable (RootDensity.initialBright (ι := Site)) := by
    unfold RootDensity.initialBright
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- A fixed unit-bounded scalar probe sees the actual order-four contrast
with strictly positive expectation gap for all sufficiently small quartic
strength. It is the sign of the exact centered physical Hermite profile. -/
theorem actual_static_fourth_probe {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ (b : ℝ → ℝ) (δ c : ℝ), Measurable b ∧ (∀ y, |b y| ≤ 1) ∧ 0 < δ ∧ 0 < c ∧
      ∀ u : ℝ, 0 < u → u ≤ δ →
        c * u ^ 4 ≤ (∫ y, b y ∂actualStaticObservedLaw .rook α κ T u) -
                ∫ y, b y ∂actualStaticObservedLaw .shrikhande α κ T u := by
  let Q := staticReference α T
  let : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (gaussianReal 0 (Real.toNNReal (16 * T/α)))
    infer_instance
  let q := nativeCenteredFourth α κ T
  have hq : MemLp q 2 Q := nativeCenteredFourth_memLp α κ T
  have hqm : Measurable q := by
    rw [show q = nativeCenteredFourth α κ T from rfl, native_centered_fourth_eq_profile hα hκ.le hT]
    unfold standardObservation staticHermiteContrast
    fun_prop
  let b (y : ℝ) : ℝ := if 0 ≤ q y then 1 else -1
  have hm : Measurable b := measurable_const.ite (measurableSet_le measurable_const hqm)
    measurable_const
  have hb (y : ℝ) : |b y| ≤ 1 := by unfold b; split <;> norm_num
  have hf (y : ℝ) : q y * b y = |q y| := by
    unfold b
    split
    · rw [mul_one, abs_of_nonneg (by assumption)]
    · rw [mul_neg, mul_one, abs_of_nonpos (le_of_not_ge (by assumption))]
  let a := ∫ y, |q y| ∂Q
  have ha : 0 < a := by
    apply lt_of_le_of_ne (integral_nonneg fun y ↦ abs_nonneg _)
    intro haz
    have hqa := (integral_eq_zero_iff_of_nonneg (fun y ↦ abs_nonneg (q y))
      (hq.integrable (by norm_num)).abs).1 haz.symm
    have hqs : (∫ y, (q y) ^ 2 ∂Q) = 0 := by
      calc
        _ = ∫ _ : ℝ, (0 : ℝ) ∂Q := by
          apply integral_congr_ae
          filter_upwards [hqa] with y hy
          change |q y| = 0 at hy
          simp only [abs_eq_zero.mp hy, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        _ = 0 := integral_zero _ _
    have hp := physical_static_contrast_sq (standardObservation_hasLaw hα hT) hα hκ hT
    exact (not_lt_of_ge (le_of_eq hqs)) (by
      change 0 < ∫ y, (q y) ^ 2 ∂Q
      rw [show q = nativeCenteredFourth α κ T from rfl, native_centered_fourth_eq_profile hα
        hκ.le hT]
      exact hp.1.symm ▸ hp.2)
  obtain ⟨δ₀, C, hδ₀, hC, hErr⟩ := actual_static_density_eq30 hα hκ.le hT R S hiR hiS hH
  let θ := T/α ^ 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let K := C * θ ^ 5
  have hK : 0 ≤ K := mul_nonneg hC (pow_nonneg hθ.le _)
  let δ := min δ₀ (a/(2 * (K + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos ha (by positivity))
  refine ⟨b, δ, a/2, hm, hb, hδ, by positivity, ?_⟩
  intro u hu huU
  have hu₀ : u ≤ δ₀ := huU.trans (min_le_left _ _)
  have hU := huU.trans (min_le_right δ₀ (a/(2 * (K + 1))))
  have hsmall : K * u ≤ a/2 := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * (K + 1))] at hU
    nlinarith only [hU, hu.le]
  let A := actualStaticObservedLaw .rook α κ T u
  let B := actualStaticObservedLaw .shrikhande α κ T u
  have hA := static_ac .rook hα hκ.le hT hu.le
  have hB := static_ac .shrikhande hα hκ.le hT hu.le
  let f (y : ℝ) := (A.rnDeriv Q y).toReal
  let g (y : ℝ) := (B.rnDeriv Q y).toReal
  let e (y : ℝ) := f y-g y-u ^ 4 * q y
  have heArg (y : ℝ) : u ^ 4 * q y = (u * T/α ^ 2) ^ 4 *
      staticHermiteContrast (κ/α) (standardObservation α T y) := by
    rw [show q y = nativeCenteredFourth α κ T y from rfl, native_centered_fourth_eq_profile
      hα hκ.le hT]
    rw [mul_div_assoc, mul_pow]
    ring
  have he : MemLp e 2 Q ∧ eLpNorm e 2 Q ≤ ENNReal.ofReal (K * u ^ 5) := by
    have heq : C * (u * T/α ^ 2) ^ 5 = K * u ^ 5 := by
      rw [mul_div_assoc, mul_pow]
      dsimp [K, θ]
      ring
    have hh := hErr u hu hu₀
    dsimp only at hh
    simpa only [← heArg, heq, e, f, g, A, B, Q] using hh
  have heN : lpNorm e 2 Q ≤ K * u ^ 5 := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he.2).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨heI, heB⟩ := bounded_test_error he.1 hm hb
  have hqaI : Integrable (fun y ↦ q y * b y) Q := (bounded_test_error hq hm hb).1
  let : IsProbabilityMeasure A := actual_static_probability .rook hα hκ.le hT hu.le
  let : IsProbabilityMeasure B := actual_static_probability .shrikhande hα hκ.le hT hu.le
  have hi₁ : Integrable (fun y ↦ f y * b y) Q := probed_rnDeriv_integrable hm hb
  have hi₂ : Integrable (fun y ↦ g y * b y) Q := probed_rnDeriv_integrable hm hb
  have hΔ : (∫ y, b y ∂A)-(∫ y, b y ∂B) = (∫ y, e y * b y ∂Q) + u ^ 4 * a := by
    rw [← probe_integral_rnDeriv hA b, ← probe_integral_rnDeriv hB b]
    change (∫ y, f y * b y ∂Q)-(∫ y, g y * b y ∂Q) = _
    rw [← integral_sub hi₁ hi₂]
    have hAeq : a = ∫ y, q y * b y ∂Q := integral_congr_ae (Eventually.of_forall fun y ↦ (hf
      y).symm)
    rw [hAeq, ← integral_const_mul, ← integral_add heI (hqaI.const_mul _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y ↦ by dsimp [e]; ring
  change a/2 * u ^ 4 ≤ (∫ y, b y ∂A)-(∫ y, b y ∂B)
  rw [hΔ]
  have hBnd := (abs_le.mp (heB.trans heN)).1
  have hPow := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hu.le 4)
  nlinarith only [hBnd, hPow]

end C173.RookPath
