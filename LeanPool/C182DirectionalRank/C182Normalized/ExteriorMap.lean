/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.Actual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # Exterior Map -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace C182TriadOp
open U22V

variable {d : ℕ} (a : TriadExteriorData d)

/-- The Hilbert direct sum of the three tagged L² spaces on the aperture complement. -/
abbrev TriadExteriorData.Exterior := PiLp 2 (fun _ : Fin 3 => H2 (volume.restrict a.Aᶜ))

theorem TriadExteriorData.exteriorRow_memLp (θ : ℝ) (s : Fin 3) (f : a.Mode) :
    MemLp (fullTaggedWave f a.R θ s) 2 (volume.restrict a.Aᶜ) := by
  let K : Kernel (ProbePoint d a.pockets) (ApertureSite d) := taggedKernel a.pockets a.R θ
  let := finite_probeMeasure_of_bounded a.pockets a.Ω a.boundedPockets
  have hc : Continuous (fullTaggedWave f a.R θ s) :=
    (K.form_continuous f).comp (continuous_const.prodMk continuous_id)
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ((fullTaggedWave_row_energy_int a.measurablePockets a.boundedPockets f
      a.radius_pos θ s).mono_measure Measure.restrict_le_self)

theorem TriadExteriorData.exteriorRow_add (θ : ℝ) (s : Fin 3) (f g : a.Mode) (x : Site d) :
    fullTaggedWave (f+g) a.R θ s x =
      fullTaggedWave f a.R θ s x + fullTaggedWave g a.R θ s x := by
  let K : Kernel (ProbePoint d a.pockets) (ApertureSite d) := taggedKernel a.pockets a.R θ
  let := finite_probeMeasure_of_bounded a.pockets a.Ω a.boundedPockets
  change K.form (f+g) (s,x) = K.form f (s,x) + K.form g (s,x)
  unfold Kernel.form
  calc
    _ = ∫ p, K.amp p (s,x) * (f p+g p) ∂probeMeasure a.pockets a.Ω :=
      integral_congr_ae ((Lp.coeFn_add f g).mono fun p h => congrArg (K.amp p (s,x) * ·) h)
    _ = _ := by
      simp_rw [mul_add]; exact integral_add (K.integrable_form f _) (K.integrable_form g _)

theorem TriadExteriorData.exteriorRow_smul (θ : ℝ) (s : Fin 3) (z : ℂ) (f : a.Mode)
    (x : Site d) : fullTaggedWave (z • f) a.R θ s x = z • fullTaggedWave f a.R θ s x := by
  let K : Kernel (ProbePoint d a.pockets) (ApertureSite d) := taggedKernel a.pockets a.R θ
  let := finite_probeMeasure_of_bounded a.pockets a.Ω a.boundedPockets
  change K.form (z • f) (s,x) = z • K.form f (s,x)
  unfold Kernel.form
  calc
    _ = ∫ p, z • (K.amp p (s,x) * f p) ∂probeMeasure a.pockets a.Ω := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul z f] with p h
      rw [h, Pi.smul_apply]
      simp only [smul_eq_mul]
      ring
    _ = _ := integral_smul ..

/-- The contraction sending a mode to its three tagged fields on the aperture complement. -/
def TriadExteriorData.exteriorMap (θ : ℝ) : a.Mode →L[ℂ] a.Exterior := by
  let F (f : a.Mode) (s : Fin 3) :=
    (a.exteriorRow_memLp θ s f).toLp (fullTaggedWave f a.R θ s)
  refine LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp 2 (F f)
      map_add' := ?_
      map_smul' := ?_ } 1 ?_
  · intro f g
    ext s : 1
    change F (f+g) s = F f s + F g s
    apply Lp.ext
    filter_upwards [(a.exteriorRow_memLp θ s (f+g)).coeFn_toLp,
      (a.exteriorRow_memLp θ s f).coeFn_toLp,(a.exteriorRow_memLp θ s g).coeFn_toLp,
      Lp.coeFn_add (F f s) (F g s)] with x hfg hf hg h
    rw [hfg,h,Pi.add_apply,hf,hg]
    exact a.exteriorRow_add θ s f g x
  · intro z f
    ext s : 1
    change F (z • f) s = z • F f s
    apply Lp.ext
    filter_upwards [(a.exteriorRow_memLp θ s (z • f)).coeFn_toLp,
      (a.exteriorRow_memLp θ s f).coeFn_toLp,Lp.coeFn_smul z (F f s)] with x hzf hf h
    rw [hzf,h,Pi.smul_apply,hf]
    exact a.exteriorRow_smul θ s z f x
  · intro f
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (F f)‖^2 ≤ ‖f‖^2
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ s : Fin 3, ‖F f s‖^2) ≤ ‖f‖^2
    have split := actual_exterior_energy_split a.pockets a.Ω a.A a.measurablePockets
      a.boundedPockets a.disjointPockets a.finiteAperture a.measurableAperture a.radius_pos θ f
    have e (s : Fin 3) : ‖F f s‖^2 = ∫ x in a.Aᶜ, ‖fullTaggedWave f a.R θ s x‖^2 :=
      normSq_of_rep _ (a.exteriorRow_memLp θ s f).coeFn_toLp
    simp_rw [e]
    have hp : 0 ≤ ‖taggedFourierX a.pockets a.Ω a.A a.boundedPockets
        a.finiteAperture a.R θ f‖^2 := sq_nonneg _
    linarith only [split,hp]

theorem TriadExteriorData.exteriorMap_rep (θ : ℝ) (s : Fin 3) (f : a.Mode) :
    ⇑(a.exteriorMap θ f s) =ᵐ[volume.restrict a.Aᶜ] fullTaggedWave f a.R θ s :=
  (a.exteriorRow_memLp θ s f).coeFn_toLp

theorem TriadExteriorData.exteriorMap_energy (θ : ℝ) (f : a.Mode) :
    ‖a.exteriorMap θ f‖^2 = ∑ s : Fin 3, ∫ x in a.Aᶜ, ‖fullTaggedWave f a.R θ s x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => normSq_of_rep _ (a.exteriorMap_rep θ s f)

/-- Form the exterior fields of a mode after applying the actual block whitening. -/
def TriadExteriorData.whitenedExteriorMap (θ : ℝ) : a.Mode →L[ℂ] a.Exterior :=
  (a.exteriorMap θ).comp (a.actualWhitening θ)

theorem TriadExteriorData.whitenedExteriorMap_isometry_on_mark (θ : ℝ) (i : a.pockets)
    (f : a.Mode) (hf : a.marks.P i f = f) : ‖a.whitenedExteriorMap θ f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖a.exteriorMap θ (a.actualWhitening θ f)‖^2 = _
  rw [a.exteriorMap_energy, a.actualSingleExterior_energy θ f i hf]

/-- Literal bounded-operator Gram identity for the exterior synthesized field. -/
theorem TriadExteriorData.actualNormalized_eq_whitenedExteriorGram (θ : ℝ) :
    a.actualNormalized θ = (a.whitenedExteriorMap θ).adjoint.comp (a.whitenedExteriorMap θ) := by
  let V := a.whitenedExteriorMap θ
  let G := V.adjoint.comp V
  let B := a.actualNormalized θ
  have bs : B.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp (a.actualNormalized_strict
      θ).isSelfAdjoint
  have gs : G.IsSymmetric := (isPositive_adjoint_comp_self V).isSymmetric
  change B = G
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  rw [bs f f,gs f f,← bs.coe_re_inner_self_apply f,← gs.coe_re_inner_self_apply f]
  congr 1
  change (⟪f,a.actualNormalized θ f⟫_ℂ).re = _
  simp only [a.actualNormalized_exterior_energy]
  change _ = (⟪f,V.adjoint (V f)⟫_ℂ).re
  rw [adjoint_inner_right]
  change _ = RCLike.re (⟪V f,V f⟫_ℂ)
  rw [← @norm_sq_eq_re_inner ℂ]
  exact (a.exteriorMap_energy θ (a.actualWhitening θ f)).symm


/-- Before whitening, the actual exterior operator has the joint
deficiency as its Gram. Hence the exact i-th exterior block is the
compression of this continuum Gram by the i-th count projection. -/
theorem TriadExteriorData.exteriorMap_gram_eq_jointDeficiency (θ : ℝ) :
    (a.exteriorMap θ).adjoint.comp (a.exteriorMap θ) = 1 - a.covariance θ := by
  let V := a.exteriorMap θ
  let G := V.adjoint.comp V
  let Q := 1 - a.covariance θ
  have qs : Q.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp
    (jointDeficiency_strict (a.covariance θ) (a.covariance_nonneg θ)
      (a.covariance_norm_lt_one θ)).isSelfAdjoint
  have gs : G.IsSymmetric := (isPositive_adjoint_comp_self V).isSymmetric
  change G = Q
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  rw [gs f f,qs f f,← gs.coe_re_inner_self_apply f,← qs.coe_re_inner_self_apply f]
  congr 1
  change (⟪f,V.adjoint (V f)⟫_ℂ).re = (⟪f,Q f⟫_ℂ).re
  have q := actual_deficiency_form_eq_exterior a.pockets a.Ω a.A a.measurablePockets
    a.boundedPockets a.disjointPockets a.finiteAperture a.measurableAperture a.radius_pos θ f
  change (⟪f,Q f⟫_ℂ).re = _ at q
  rw [q,adjoint_inner_right]
  change RCLike.re (⟪V f,V f⟫_ℂ) = _
  rw [← @norm_sq_eq_re_inner ℂ]
  exact a.exteriorMap_energy θ f

end C182TriadOp
