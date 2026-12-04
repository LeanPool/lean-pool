/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.DirichletGraphFourierPosition
public import LeanPool.HalflineCapacityBounds.PhysicalMomentTrace
public import LeanPool.HalflineCapacityBounds.WeakDerivativeMollification
public import LeanPool.HalflineCapacityBounds.StrongL2Mollification
public import LeanPool.HalflineCapacityBounds.PositiveInteriorBumps
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Function.Holder

/-! Physical Finite Weak Derivative for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter FourierTransform LineDeriv ContinuousLinearMap
open scoped Topology ComplexConjugate SchwartzMap Real Convolution ContDiff
namespace CXS6105f.DirichletCore

/-- Reverse exact rescaling: finite literal physical position moment forces the
actual reflected-forward frequency moment to be integrable. -/
theorem physicalPosition_frequency_moment_integrable
    (U : Lp ℂ 2 (volume : Measure ℝ))
    (hQ : Integrable (fun q : ℝ => q ^ 2 * ‖physicalPosition U q‖ ^ 2) volume) :
    Integrable (fun ξ : ℝ => physicalFrequency ξ ^ 2 * ‖U ξ‖ ^ 2) volume := by
  simp_rw [physicalPosition_moment_integrand] at hQ
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hcomp : Integrable (fun q : ℝ =>
      physicalFrequency (q / (-(2 * Real.pi))) ^ 2 *
        ‖U (q / (-(2 * Real.pi)))‖ ^ 2) volume := by
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hQ
  exact (integrable_comp_div_iff _
    (show -(2 * Real.pi) ≠ 0 from neg_ne_zero.mpr (by positivity))).mp hcomp

/-- No domain or derivative premise: actual finite physical Q alone yields
L2 membership of the genuine Fourier derivative multiplier. -/
theorem physicalWavefunction_multiplier_memLp (F : HL2)
    (hQ : Integrable (fun q : ℝ => q ^ 2 * ‖physicalWavefunction F q‖ ^ 2) volume) :
    MemLp (fun ξ : ℝ => ((physicalFrequency ξ : ℂ) * Complex.I) *
      (𝓕 (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume := by
  have he := physicalPosition_fourier_eq_inverse (zeroExtendLp F)
  have heQ : (fun q : ℝ => q ^ 2 * ‖physicalPosition (𝓕 (zeroExtendLp F)) q‖ ^ 2) =ᵐ[volume]
      (fun q : ℝ => q ^ 2 * ‖physicalWavefunction F q‖ ^ 2) :=
    he.mono (fun q hq => congrArg (fun z : ℂ => q ^ 2 * ‖z‖ ^ 2) hq)
  have hi := physicalPosition_frequency_moment_integrable (𝓕 (zeroExtendLp F))
    (hQ.congr heQ.symm)
  have hm : AEStronglyMeasurable (fun ξ : ℝ =>
      ((physicalFrequency ξ : ℂ) * Complex.I) *
        (𝓕 (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
    physical_multiplier_temperate.1.continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [physical_multiplier_squared_norm] using hi

/-- A literal MemLp multiplier represents the distributional multiplier. -/
lemma L2_multiplier_toTemperedDistribution
    (U : Lp ℂ 2 (volume : Measure ℝ)) (m : ℝ → ℂ)
    (hm : m.HasTemperateGrowth)
    (hL2 : MemLp (fun x => m x * U x) 2 volume) :
    TemperedDistribution.smulLeftCLM ℂ m (U : 𝓢'(ℝ, ℂ)) =
      (hL2.toLp (fun x => m x * U x) : 𝓢'(ℝ, ℂ)) := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hL2.coeFn_toLp] with x hx
  rw [SchwartzMap.smulLeftCLM_apply hm, hx]
  simp only [smul_eq_mul]
  ring

/-- Reversing the genuine Fourier derivative identity constructs an actual
full-line L2 distributional derivative from finite physical position Q. -/
theorem physicalWavefunction_has_L2_tempered_derivative (F : HL2)
    (hQ : Integrable (fun q : ℝ => q ^ 2 * ‖physicalWavefunction F q‖ ^ 2) volume) :
    ∃ V : Lp ℂ 2 (volume : Measure ℝ),
      ∂_{(1 : ℝ)} (zeroExtendLp F : 𝓢'(ℝ, ℂ)) = (V : 𝓢'(ℝ, ℂ)) := by
  let U : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (zeroExtendLp F)
  let m : ℝ → ℂ := fun ξ => (physicalFrequency ξ : ℂ) * Complex.I
  have hm : m.HasTemperateGrowth := physical_multiplier_temperate
  have hL2 : MemLp (fun ξ => m ξ * U ξ) 2 volume :=
    physicalWavefunction_multiplier_memLp F hQ
  let W : Lp ℂ 2 (volume : Measure ℝ) := hL2.toLp (fun ξ => m ξ * U ξ)
  refine ⟨𝓕⁻ W, ?_⟩
  have hmul : TemperedDistribution.smulLeftCLM ℂ m
      (U : 𝓢'(ℝ, ℂ)) = (W : 𝓢'(ℝ, ℂ)) :=
    L2_multiplier_toTemperedDistribution U m hm hL2
  have hfor : 𝓕 (∂_{(1 : ℝ)} (zeroExtendLp F : 𝓢'(ℝ, ℂ))) =
      (W : 𝓢'(ℝ, ℂ)) := by
    rw [TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    rw [← smul_apply, ← TemperedDistribution.smulLeftCLM_smul (by fun_prop)]
    convert hmul using 1
    congr 2
    ext ξ
    simp [m,physicalFrequency,mul_comm,mul_left_comm]
  have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => 𝓕⁻ T) hfor
  rw [fourierInv_fourier_eq, Lp.fourierInv_toTemperedDistribution_eq] at h
  exact h

/-- Test pairing is a continuous bilinear functional on actual complex L2. -/
def fullL2Pairing : FullL2 →L[ℂ] FullL2 →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2

lemma fullL2Pairing_integral (A B : FullL2) :
    fullL2Pairing A B = ∫ x, A x * B x := by
  exact (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral A B

lemma fullL2Pairing_toLp {H : ℝ → ℂ} (hH : MemLp H 2 volume) (V : FullL2) :
    fullL2Pairing (hH.toLp H) V = ∫ x, H x * V x := by
  rw [fullL2Pairing_integral]
  apply integral_congr_ae
  filter_upwards [hH.coeFn_toLp] with x hx
  rw [hx]

lemma fullL2Pairing_ae (A B : FullL2) {H : ℝ → ℂ}
    (hA : (fun x => A x) =ᵐ[volume] H) :
    fullL2Pairing A B = ∫ x, H x * B x := by
  rw [fullL2Pairing_integral]
  exact integral_congr_ae (hA.mono (fun x hx => congrArg (fun z => z * B x) hx))

/-- Literal compact smooth test identity recovered from an actual L2 tempered
line-derivative equality; no graph membership appears. -/
theorem L2_tempered_derivative_compact_smooth
    (U V : FullL2)
    (hderiv : ∂_{(1 : ℝ)} (U : 𝓢'(ℝ, ℂ)) = (V : 𝓢'(ℝ, ℂ)))
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, ψ x * V x) = -(∫ x, deriv ψ x * U x) := by
  let t : 𝓢(ℝ, ℂ) := hcψ.toSchwartzMap hψ
  have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => T t) hderiv
  rw [TemperedDistribution.lineDerivOp_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at h
  have ht : ∀ x : ℝ, (∂_{(1 : ℝ)} t) x = deriv ψ x := by
    intro x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    rfl
  have hl : (∫ x, (- ∂_{(1 : ℝ)} t) x • U x) =
      -(∫ x, deriv ψ x * U x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [neg_apply, ht, smul_eq_mul, neg_mul]
  have hr : (∫ x, t x • V x) = ∫ x, ψ x * V x := by
    rfl
  rw [hl,hr] at h
  exact h.symm

/-- Genuine compact-C1 tests follow by normalized-bump strong L2 approximation
of BOTH the test and its actual derivative. Compact complex smooth tests are
Schwartz tests; their derivative is computed by differentiation of convolution. -/
theorem L2_tempered_derivative_fullLineWeakDerivative
    (U V : FullL2)
    (hderiv : ∂_{(1 : ℝ)} (U : 𝓢'(ℝ, ℂ)) = (V : 𝓢'(ℝ, ℂ))) :
    FullLineWeakDerivative (fun x => U x) (fun x => V x) := by
  intro φ hφ hdφ hcφ
  let Ψ : ℝ → ℂ := fun x => (φ x : ℂ)
  have hΨ₁ : ContDiff ℝ 1 Ψ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_one_iff_deriv.mpr ⟨hφ, hdφ⟩)
  have hdΨ : deriv Ψ = fun x => Complex.ofReal (deriv φ x) := by
    funext x
    exact ((hφ x).hasDerivAt.ofReal_comp).deriv
  have hcΨ : HasCompactSupport Ψ :=
    hcφ.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)
  have hΨ : MemLp Ψ 2 volume := hΨ₁.continuous.memLp_of_hasCompactSupport hcΨ
  have hdΨL2 : MemLp (deriv Ψ) 2 volume :=
    (hΨ₁.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcΨ.deriv
  have hi : Integrable (fun x => φ x • V x) volume := by
    have h := hΨ.integrable_mul (Lp.memLp V)
    change Integrable (fun x => Ψ x * V x) volume at h
    simpa only [Ψ, Complex.real_smul] using h
  have hdi : Integrable (fun x => deriv φ x • U x) volume := by
    have h := hdΨL2.integrable_mul (Lp.memLp U)
    change Integrable (fun x => deriv Ψ x * U x) volume at h
    simpa only [hdΨ, Complex.real_smul] using h
  refine ⟨hi,hdi,?_⟩
  let b : ℕ → ContDiffBump (0 : ℝ) := smallBump 1 (by norm_num)
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    smallBump_rOut_tendsto 1 (by norm_num)
  let A : ℕ → FullL2 := fun n => bumpMollifiedL2Fun (b n) hΨ
  let D : ℕ → FullL2 := fun n => bumpMollifiedL2Fun (b n) hdΨL2
  have hA : Tendsto A atTop (𝓝 (hΨ.toLp Ψ)) :=
    bumpMollifiedL2Fun_tendsto b hb hΨ
  have hD : Tendsto D atTop (𝓝 (hdΨL2.toLp (deriv Ψ))) :=
    bumpMollifiedL2Fun_tendsto b hb hdΨL2
  have hpair (n : ℕ) : fullL2Pairing (A n) V = -fullL2Pairing (D n) U := by
    let ψ : ℝ → ℂ := (b n).normed volume ⋆[lsmul ℝ ℝ, volume] Ψ
    have hcψ : HasCompactSupport ψ := (b n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hcΨ
    have hψ : ContDiff ℝ ∞ ψ := (b n).hasCompactSupport_normed.contDiff_convolution_left
      (lsmul ℝ ℝ) (b n).contDiff_normed
      ((hΨ.locallyIntegrable (by norm_num)))
    have hdψ : deriv ψ = (b n).normed volume ⋆[lsmul ℝ ℝ, volume] deriv Ψ := by
      funext x
      exact (hcΨ.hasDerivAt_convolution_right (lsmul ℝ ℝ)
        (b n).integrable_normed.locallyIntegrable hΨ₁ x).deriv
    rw [fullL2Pairing_ae (A n) V (bumpMollifiedL2Fun_ae (b n) hΨ),
      fullL2Pairing_ae (D n) U (bumpMollifiedL2Fun_ae (b n) hdΨL2)]
    have h := L2_tempered_derivative_compact_smooth U V hderiv ψ hψ hcψ
    rw [hdψ] at h
    exact h
  have hpA : Tendsto (fun n => fullL2Pairing (A n) V) atTop
      (𝓝 (fullL2Pairing (hΨ.toLp Ψ) V)) :=
    ((fullL2Pairing.flip V).continuous.tendsto _).comp hA
  have hpD : Tendsto (fun n => -fullL2Pairing (D n) U) atTop
      (𝓝 (-fullL2Pairing (hdΨL2.toLp (deriv Ψ)) U)) :=
    (((fullL2Pairing.flip U).continuous.tendsto _).comp hD).neg
  have heq : fullL2Pairing (hΨ.toLp Ψ) V =
      -fullL2Pairing (hdΨL2.toLp (deriv Ψ)) U :=
    tendsto_nhds_unique hpA (hpD.congr' (Eventually.of_forall (fun n => (hpair n).symm)))
  rw [fullL2Pairing_toLp hΨ V, fullL2Pairing_toLp hdΨL2 U] at heq
  simpa only [Ψ,hdΨ,Complex.real_smul] using heq

/-- Actual finite inverse-Fourier physical position moment implies an actual
full-line L2 weak derivative of the literal zero extension. Compact C1 tests
across zero are retained; neither a derivative nor domain is a premise. -/
theorem physicalWavefunction_has_fullLineWeakDerivative (F : HL2)
    (hQ : Integrable (fun q : ℝ => q ^ 2 * ‖physicalWavefunction F q‖ ^ 2) volume) :
    ∃ V : Lp ℂ 2 (volume : Measure ℝ),
      FullLineWeakDerivative (zeroExtend F) (fun x => V x) := by
  obtain ⟨V,hV⟩ := physicalWavefunction_has_L2_tempered_derivative F hQ
  refine ⟨V,?_⟩
  have hw := L2_tempered_derivative_fullLineWeakDerivative (zeroExtendLp F) V hV
  intro φ hφ hdφ hcφ
  obtain ⟨hi,hdi,he⟩ := hw φ hφ hdφ hcφ
  have hdEq : (fun x => deriv φ x • zeroExtendLp F x) =ᵐ[volume]
      (fun x => deriv φ x • zeroExtend F x) :=
    (zeroExtendLp_coeFn F).mono (fun x hx => congrArg (fun z => deriv φ x • z) hx)
  refine ⟨hi,hdi.congr hdEq,?_⟩
  rw [← integral_congr_ae hdEq]
  exact he

/-- Extended moments retain divergence; finite means actual integrability of the
nonnegative literal coordinate moment, with measurability explicit. -/
lemma extendedMoment_lt_top_iff_integrable {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    extendedMoment μ f < ⊤ ↔ Integrable (fun x => x ^ 2 * ‖f x‖ ^ 2) μ := by
  unfold extendedMoment
  rw [lt_top_iff_ne_top]
  apply lintegral_ofReal_ne_top_iff_integrable
  · exact (continuous_id.pow 2).aestronglyMeasurable.mul (hf.norm.pow 2)
  · filter_upwards [] with x
    positivity

/-- The source-facing extended finite-Q version of the same actual derivative
construction; infinity is excluded rather than converted to a real zero. -/
theorem physicalWavefunction_finite_extendedMoment_has_fullLineWeakDerivative (F : HL2)
    (hQ : extendedMoment volume (physicalWavefunction F) < ⊤) :
    ∃ V : Lp ℂ 2 (volume : Measure ℝ),
      FullLineWeakDerivative (zeroExtend F) (fun x => V x) :=
  physicalWavefunction_has_fullLineWeakDerivative F
    ((extendedMoment_lt_top_iff_integrable
      (physicalWavefunction_memLp F).aestronglyMeasurable).mp hQ)

end CXS6105f.DirichletCore
