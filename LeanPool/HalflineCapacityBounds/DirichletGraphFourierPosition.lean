/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.DirichletGraphZeroExtension
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-! Actual Fourier position form of the literal zero extension of the unchanged
Dirichlet graph closure. The derivation starts with actual compact-state IBP,
passes through L2 graph closure for Schwartz tests and identifies the genuine
Fourier multiplier as an L2 representative using distribution uniqueness.
Mathlib's forward transform uses exp(-2π i u ξ). The source inverse-transform
coordinate is q = -2π ξ in the reflected-forward representation, and q = +2π ξ
with inverse Fourier. The squared multiplier weight is (2π ξ)^2 in either sign. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter FourierTransform LineDeriv
open scoped Topology ComplexConjugate SchwartzMap Real
namespace CXS6105f.DirichletCore

/-- Closed graph pairing extends compact-state IBP to every C1 test whose
function and derivative genuinely belong to half-line L2. -/
theorem graph_weak_derivative_L2_test {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (φ : ℝ → ℂ) (hφ : Differentiable ℝ φ) (hdφ : Continuous (deriv φ))
    (ht : MemLp φ 2 HalflineGround.halfline)
    (hdt : MemLp (deriv φ) 2 HalflineGround.halfline) :
    (∫ x, g.2.2 x * φ x ∂HalflineGround.halfline) =
      -(∫ x, g.1 x * deriv φ x ∂HalflineGround.halfline) := by
  let t : HL2 := (memLp_conjugate ht).toLp (fun x => conj (φ x))
  let dt : HL2 := (memLp_conjugate hdt).toLp (fun x => conj (deriv φ x))
  have hclosed : IsClosed {p : GraphPoint |
      inner ℂ t p.2.2 = -(inner ℂ dt p.1)} :=
    isClosed_eq (continuous_const.inner (continuous_snd.snd))
      ((continuous_const.inner continuous_fst).neg)
  have hcore : smoothCoreGraph ⊆ {p : GraphPoint |
      inner ℂ t p.2.2 = -(inner ℂ dt p.1)} := by
    intro p hp
    change inner ℂ t p.2.2 = -(inner ℂ dt p.1)
    rw [l2_inner_conjugate_test p.2.2 φ ht,
      l2_inner_conjugate_test p.1 (deriv φ) hdt]
    exact core_weak_derivative_arbitrary_test hp φ hφ hdφ
  have h := closure_minimal hcore hclosed hg
  change inner ℂ t g.2.2 = -(inner ℂ dt g.1) at h
  rw [l2_inner_conjugate_test g.2.2 φ ht,
    l2_inner_conjugate_test g.1 (deriv φ) hdt] at h
  exact h

lemma schwartz_halfline_L2 (φ : 𝓢(ℝ, ℂ)) :
    MemLp φ 2 HalflineGround.halfline ∧
    MemLp (deriv φ) 2 HalflineGround.halfline := by
  refine ⟨(φ.memLp 2 two_ne_zero volume).restrict _, ?_⟩
  have h := ((SchwartzMap.derivCLM ℂ ℂ) φ).memLp 2 two_ne_zero volume
  change MemLp (deriv φ) 2 (volume.restrict (Ioi (0 : ℝ)))
  convert h.restrict (Ioi (0 : ℝ)) using 1
  ext x
  rfl

/-- The actual zero-extended derivative is the full-line tempered derivative
in direction 1. Schwartz tests may be nonzero at the boundary. -/
theorem graph_zeroExtend_lineDeriv {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    ∂_{(1 : ℝ)} (zeroExtendLp g.1 : 𝓢'(ℝ, ℂ)) =
      (zeroExtendLp g.2.2 : 𝓢'(ℝ, ℂ)) := by
  ext φ
  obtain ⟨ht,hdt⟩ := schwartz_halfline_L2 φ
  have h := graph_weak_derivative_L2_test hg φ φ.differentiable
    ((SchwartzMap.derivCLM ℂ ℂ φ).continuous) ht hdt
  rw [TemperedDistribution.lineDerivOp_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  have hderiv : ∀ x : ℝ, (∂_{(1 : ℝ)} φ) x = deriv φ x := by
    intro x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hleft : (∫ x, (- ∂_{(1 : ℝ)} φ) x • zeroExtendLp g.1 x) =
      -(∫ x, zeroExtend g.1 x * deriv φ x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [zeroExtendLp_coeFn g.1] with x hx
    simp only [neg_apply, hderiv, hx, smul_eq_mul, mul_neg, mul_comm]
  have hright : (∫ x, φ x • zeroExtendLp g.2.2 x) =
      ∫ x, zeroExtend g.2.2 x * φ x := by
    apply integral_congr_ae
    filter_upwards [zeroExtendLp_coeFn g.2.2] with x hx
    simp only [hx, smul_eq_mul, mul_comm]
  rw [hleft, hright, zeroExtend_integral_mul_test, zeroExtend_integral_mul_test]
  exact h.symm

/-- Generic recovery of the literal product from a polynomial-growth multiplier
identity of genuine L2 distributions. L2 membership of the product is a conclusion. -/
theorem L2_mul_ae_of_tempered_eq (U V : Lp ℂ 2 (volume : Measure ℝ))
    (m : ℝ → ℂ) (hm : m.HasTemperateGrowth)
    (he : TemperedDistribution.smulLeftCLM ℂ m (U : 𝓢'(ℝ, ℂ)) =
      (V : 𝓢'(ℝ, ℂ))) :
    (fun x => m x * U x) =ᵐ[volume] (fun x => V x) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp U).locallyIntegrable (by norm_num) |>.continuous_mul hm.1.continuous)
    ((Lp.memLp V).locallyIntegrable (by norm_num))
  intro φ hφ hcφ
  let ψ : 𝓢(ℝ, ℂ) :=
    (hcφ.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ)
  have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => T ψ) he
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply hm, smul_eq_mul] at h
  change (∫ x, (m x * (φ x : ℂ)) * U x) = ∫ x, (φ x : ℂ) * V x at h
  simpa only [Complex.real_smul, mul_assoc, mul_comm, mul_left_comm] using h

/-- Signed derivative-multiplier frequency 2π ξ. For source inverse-transform
position, q = -2π ξ with forward Fourier and q = +2π ξ with inverse Fourier.
The forward-frequency moment uses the square of this signed frequency. -/
def physicalFrequency (ξ : ℝ) : ℝ := 2 * Real.pi * ξ

lemma physical_multiplier_temperate :
    (fun ξ : ℝ => (physicalFrequency ξ : ℂ) * Complex.I).HasTemperateGrowth := by
  unfold physicalFrequency
  fun_prop

/-- Fourier transforming the derived actual weak derivative gives the precise
2π i ξ multiplier; this identity is derived on distributions, not assumed. -/
theorem graph_fourier_derivative_distribution {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : ℝ => (physicalFrequency ξ : ℂ) * Complex.I)
      ((𝓕 (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
      ((𝓕 (zeroExtendLp g.2.2) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => 𝓕 T) (graph_zeroExtend_lineDeriv hg)
  rw [TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq] at h
  rw [← smul_apply,
    ← TemperedDistribution.smulLeftCLM_smul (by fun_prop)] at h
  convert h using 1
  congr 2
  ext ξ
  simp [physicalFrequency, mul_comm, mul_left_comm]

/-- The precise derivative multiplier times the actual Fourier representative
coincides almost everywhere with the Fourier transform of the actual derivative. -/
theorem graph_fourier_derivative_ae {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    (fun ξ : ℝ => ((physicalFrequency ξ : ℂ) * Complex.I) *
      (𝓕 (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) ξ) =ᵐ[volume]
      (fun ξ => (𝓕 (zeroExtendLp g.2.2) : Lp ℂ 2 (volume : Measure ℝ)) ξ) :=
  L2_mul_ae_of_tempered_eq _ _ _ physical_multiplier_temperate
    (graph_fourier_derivative_distribution hg)

/-- Frequency-weighted membership is derived, not a premise of the physical form. -/
theorem graph_fourier_weight_memLp {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    MemLp (fun ξ : ℝ => (physicalFrequency ξ : ℂ) *
      (𝓕 (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume := by
  have hL2 := (memLp_congr_ae (graph_fourier_derivative_ae hg)).mpr
    (Lp.memLp (𝓕 (zeroExtendLp g.2.2) : Lp ℂ 2 (volume : Measure ℝ)))
  convert hL2.mul_const (-Complex.I) using 1
  ext ξ
  ring_nf
  simp [Complex.I_sq]

lemma L2_integral_squared_norm {μ : Measure ℝ} (F : Lp ℂ 2 μ) :
    (∫ x, ‖F x‖ ^ 2 ∂μ) = ‖F‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) F F)]
  apply integral_congr_ae
  filter_upwards with x
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (F x)

lemma physical_multiplier_squared_norm (ξ : ℝ) (z : ℂ) :
    ‖((physicalFrequency ξ : ℂ) * Complex.I) * z‖ ^ 2 =
      physicalFrequency ξ ^ 2 * ‖z‖ ^ 2 := by
  simp [mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The actual physical frequency second moment is finite on the unchanged
Dirichlet graph; no separate weighted-Fourier membership is assumed. -/
theorem graph_fourier_position_integrable {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    Integrable (fun ξ : ℝ => physicalFrequency ξ ^ 2 *
      ‖(𝓕 (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) volume := by
  have hL2 := (memLp_congr_ae (graph_fourier_derivative_ae hg)).mpr
    (Lp.memLp (𝓕 (zeroExtendLp g.2.2) : Lp ℂ 2 (volume : Measure ℝ)))
  have hi := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  simpa only [physical_multiplier_squared_norm] using hi

/-- Actual forward-frequency Plancherel identity of the literal zero extension.
Its squared weight is (2π ξ)^2. Source physical inverse-transform position is
q = -2π ξ for this forward representation; the reflected normalization below
identifies it with the genuine inverse Fourier transform at q/(2π).
Every term uses actual L2 representatives and the literal graph derivative. -/
theorem graph_fourier_position_identity {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    (∫ ξ : ℝ, physicalFrequency ξ ^ 2 *
      ‖(𝓕 (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) =
      ∫ u, ‖g.2.2 u‖ ^ 2 ∂HalflineGround.halfline := by
  calc
    _ = ∫ ξ : ℝ, ‖(𝓕 (zeroExtendLp g.2.2) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [graph_fourier_derivative_ae hg] with ξ hξ
      rw [← hξ, physical_multiplier_squared_norm]
    _ = ‖(𝓕 (zeroExtendLp g.2.2) : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 :=
      L2_integral_squared_norm _
    _ = ‖g.2.2‖ ^ 2 := by rw [Lp.norm_fourier_eq, zeroExtendLp_norm]
    _ = _ := (L2_integral_squared_norm g.2.2).symm

/-- On actual L2, inverse Fourier is reflected forward Fourier. This is proved
from the genuine L2 extension and density of Schwartz functions. -/
lemma L2_fourierInv_reflection (U : Lp ℂ 2 (volume : Measure ℝ)) :
    (fun ξ : ℝ => (𝓕⁻ U : Lp ℂ 2 (volume : Measure ℝ)) ξ) =ᵐ[volume]
      (fun ξ => (𝓕 U : Lp ℂ 2 (volume : Measure ℝ)) (-ξ)) := by
  let R : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : ℝ => -ξ)
    (Measure.measurePreserving_neg volume)
  have hEq : (𝓕⁻ U : Lp ℂ 2 (volume : Measure ℝ)) = R (𝓕 U) := by
    apply DenseRange.induction_on (p := fun V : Lp ℂ 2 (volume : Measure ℝ) =>
      (𝓕⁻ V : Lp ℂ 2 (volume : Measure ℝ)) = R (𝓕 V))
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
        ENNReal.ofNat_ne_top) U
    · exact isClosed_eq continuous_fourierInv (R.continuous.comp continuous_fourier)
    intro φ
    change (𝓕⁻ (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) = R (𝓕 (φ.toLp 2))
    rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕⁻ φ).coeFn_toLp (p := 2) two_ne_zero volume,
      Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2)
        (Measure.measurePreserving_neg volume),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume)] with ξ hinv href hfor
    change (𝓕⁻ φ).toLp 2 volume ξ =
      Lp.compMeasurePreserving (fun ξ : ℝ => -ξ)
        (Measure.measurePreserving_neg volume) ((𝓕 φ).toLp 2) ξ
    rw [hinv, href]
    change (𝓕⁻ φ) ξ = (𝓕 φ).toLp 2 volume (-ξ)
    rw [hfor]
    simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] using
      Real.fourierInv_eq_fourier_neg (φ : ℝ → ℂ) ξ
  rw [hEq]
  exact Lp.coeFn_compMeasurePreserving (𝓕 U) (Measure.measurePreserving_neg volume)

/-- Normalized physical-position representative of a Mathlib-frequency L2
representative. Reflection gives the inverse-transform sign exp(+i u q).
Thus Ψ(q)=(2π)^(-1/2) Fhat(-q/(2π)), with q the source physical coordinate. -/
def physicalPosition (U : Lp ℂ 2 (volume : Measure ℝ)) (q : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * U (q / (-(2 * Real.pi)))

/-- The chosen normalized reflected-forward representative agrees almost
everywhere with the normalized genuine L2 inverse Fourier transform. -/
lemma physicalPosition_fourier_eq_inverse (U : Lp ℂ 2 (volume : Measure ℝ)) :
    physicalPosition (𝓕 U) =ᵐ[volume] (fun q : ℝ =>
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (𝓕⁻ U : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))) := by
  have hscale : 2 * Real.pi ≠ 0 := by positivity
  have h := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hscale)).ae
    (L2_fourierInv_reflection U)
  filter_upwards [h] with q hq
  simpa only [physicalPosition, smul_eq_mul, div_eq_mul_inv, inv_neg, mul_neg,
    neg_mul, mul_comm] using
    congrArg (fun z : ℂ => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * z) hq.symm

lemma physicalPosition_squared_norm (U : Lp ℂ 2 (volume : Measure ℝ)) (q : ℝ) :
    ‖physicalPosition U q‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ‖U (q / (-(2 * Real.pi)))‖ ^ 2 := by
  simp only [physicalPosition, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow]
  rw [Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)]

/-- The normalized physical-coordinate representative is genuinely L2. -/
lemma physicalPosition_memLp (U : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (physicalPosition U) 2 volume := by
  have hscale : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ => U (q / (-(2 * Real.pi)))) volume := by
    convert (Lp.aestronglyMeasurable U).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hscale)) using 1
    ext q
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hphysmeas : AEStronglyMeasurable (physicalPosition U) volume :=
    aestronglyMeasurable_const.mul hmeas
  apply (memLp_two_iff_integrable_sq_norm hphysmeas).mpr
  simp_rw [physicalPosition_squared_norm]
  exact (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp
    (Lp.memLp U)).comp_div hscale).const_mul _

/-- The physical-coordinate normalization preserves the actual L2 norm. -/
lemma physicalPosition_integral_squared_norm (U : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ q : ℝ, ‖physicalPosition U q‖ ^ 2) = ‖U‖ ^ 2 := by
  simp_rw [physicalPosition_squared_norm]
  rw [integral_const_mul, Measure.integral_comp_div
    (fun ξ : ℝ => ‖U ξ‖ ^ 2) (-(2 * Real.pi))]
  simp only [abs_neg, abs_of_pos (show 0 < 2 * Real.pi by positivity), smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (show 2 * Real.pi ≠ 0 by positivity), one_mul]
  exact L2_integral_squared_norm U

lemma physicalPosition_moment_integrand (U : Lp ℂ 2 (volume : Measure ℝ)) (q : ℝ) :
    q ^ 2 * ‖physicalPosition U q‖ ^ 2 =
      (2 * Real.pi)⁻¹ * (physicalFrequency (q / (-(2 * Real.pi))) ^ 2 *
        ‖U (q / (-(2 * Real.pi)))‖ ^ 2) := by
  rw [physicalPosition_squared_norm]
  unfold physicalFrequency
  field_simp

/-- Change of variables includes the Jacobian and normalization factor exactly.
The reflected-forward transform has the physical inverse-transform convention. -/
theorem physicalPosition_moment_rescaling (U : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ q : ℝ, q ^ 2 * ‖physicalPosition U q‖ ^ 2) =
      ∫ ξ : ℝ, physicalFrequency ξ ^ 2 * ‖U ξ‖ ^ 2 := by
  simp_rw [physicalPosition_moment_integrand]
  rw [integral_const_mul, Measure.integral_comp_div
    (fun ξ : ℝ => physicalFrequency ξ ^ 2 * ‖U ξ‖ ^ 2) (-(2 * Real.pi))]
  simp only [abs_neg, abs_of_pos (show 0 < 2 * Real.pi by positivity), smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (show 2 * Real.pi ≠ 0 by positivity), one_mul]

/-- Physical-coordinate moment integrability is obtained from the derived
frequency moment and the actual change of variables. -/
theorem graph_physicalPosition_integrable {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    Integrable (fun q : ℝ => q ^ 2 *
      ‖physicalPosition (𝓕 (zeroExtendLp g.1)) q‖ ^ 2) volume := by
  simp_rw [physicalPosition_moment_integrand]
  exact ((graph_fourier_position_integrable hg).comp_div
    (show -(2 * Real.pi) ≠ 0 from neg_ne_zero.mpr (by positivity))).const_mul _

/-- Source physical Q for the actual zero extension, with inverse-transform sign,
normalized amplitude and full-line physical q measure explicit. -/
theorem graph_physicalPosition_identity {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    (∫ q : ℝ, q ^ 2 * ‖physicalPosition (𝓕 (zeroExtendLp g.1)) q‖ ^ 2) =
      ∫ u, ‖g.2.2 u‖ ^ 2 ∂HalflineGround.halfline := by
  rw [physicalPosition_moment_rescaling]
  exact graph_fourier_position_identity hg

/-- The source physical Q in the genuine inverse-L2 Fourier representation:
Psi(q)=(2π)^(-1/2) (F^- zeroExtendLp f)(q/(2π)). Its actual q^2 moment is
integrable and equals the actual half-line derivative energy. -/
theorem graph_inverseFourier_position {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    Integrable (fun q : ℝ => q ^ 2 *
      ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (𝓕⁻ (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))‖ ^ 2)
      volume ∧
    (∫ q : ℝ, q ^ 2 * ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      (𝓕⁻ (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))‖ ^ 2) =
      ∫ u, ‖g.2.2 u‖ ^ 2 ∂HalflineGround.halfline := by
  have he := physicalPosition_fourier_eq_inverse (zeroExtendLp g.1)
  have hew : (fun q : ℝ => q ^ 2 * ‖physicalPosition (𝓕 (zeroExtendLp g.1)) q‖ ^ 2) =ᵐ[volume]
      (fun q : ℝ => q ^ 2 * ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (𝓕⁻ (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))‖ ^ 2) :=
    he.mono (fun q hq => congrArg (fun z : ℂ => q ^ 2 * ‖z‖ ^ 2) hq)
  refine ⟨(graph_physicalPosition_integrable hg).congr hew, ?_⟩
  rw [← integral_congr_ae hew]
  exact graph_physicalPosition_identity hg

/-- The source physical wavefunction: genuine inverse L2 Fourier transform
of the literal zero extension, with argument q/(2π) and amplitude (2π)^(-1/2). -/
def physicalWavefunction (F : HL2) (q : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    (𝓕⁻ (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))

lemma physicalWavefunction_memLp (F : HL2) : MemLp (physicalWavefunction F) 2 volume := by
  exact (memLp_congr_ae (physicalPosition_fourier_eq_inverse (zeroExtendLp F))).mp
    (physicalPosition_memLp (𝓕 (zeroExtendLp F)))

lemma physicalWavefunction_integral_squared_norm (F : HL2) :
    (∫ q : ℝ, ‖physicalWavefunction F q‖ ^ 2) =
      ∫ u, ‖F u‖ ^ 2 ∂HalflineGround.halfline := by
  have he := physicalPosition_fourier_eq_inverse (zeroExtendLp F)
  calc
    _ = ∫ q : ℝ, ‖physicalPosition (𝓕 (zeroExtendLp F)) q‖ ^ 2 := by
      apply integral_congr_ae
      exact he.symm.mono (fun q hq => congrArg (fun z : ℂ => ‖z‖ ^ 2) hq)
    _ = ‖(𝓕 (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 :=
      physicalPosition_integral_squared_norm _
    _ = ‖F‖ ^ 2 := by rw [Lp.norm_fourier_eq, zeroExtendLp_norm]
    _ = _ := (L2_integral_squared_norm F).symm

/-- Source-facing physical certificate on the unchanged weighted Dirichlet graph.
A normalized actual half-line state produces a normalized genuine physical L2
inverse-Fourier wavefunction. Both actual momentum E and physical position Q
moments are integrable and E*Q ≥ 9/4. No domain-converse equality is assumed. -/
theorem normalized_graph_physical_certificate {g : GraphPoint}
    (hg : g ∈ dirichletGraph)
    (hn : (∫ u, ‖g.1 u‖ ^ 2 ∂HalflineGround.halfline) = 1) :
    MemLp (physicalWavefunction g.1) 2 volume ∧
    (∫ q : ℝ, ‖physicalWavefunction g.1 q‖ ^ 2) = 1 ∧
    Integrable (fun u => u ^ 2 * ‖g.1 u‖ ^ 2) HalflineGround.halfline ∧
    Integrable (fun q : ℝ => q ^ 2 * ‖physicalWavefunction g.1 q‖ ^ 2) volume ∧
    (9 : ℝ) / 4 ≤
      (∫ u, u ^ 2 * ‖g.1 u‖ ^ 2 ∂HalflineGround.halfline) *
      (∫ q : ℝ, q ^ 2 * ‖physicalWavefunction g.1 q‖ ^ 2) := by
  obtain ⟨-, hE, -, hproduct⟩ := normalized_graph_halfline_certificate hg hn
  obtain ⟨hQ, hQeq⟩ := graph_inverseFourier_position hg
  refine ⟨physicalWavefunction_memLp g.1,
    (physicalWavefunction_integral_squared_norm g.1).trans hn, hE, hQ, ?_⟩
  change (9 : ℝ) / 4 ≤
    (∫ u, u ^ 2 * ‖g.1 u‖ ^ 2 ∂HalflineGround.halfline) *
    (∫ q : ℝ, q ^ 2 * ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      (𝓕⁻ (zeroExtendLp g.1) : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))‖ ^ 2)
  rw [hQeq]
  exact hproduct

end CXS6105f.DirichletCore
