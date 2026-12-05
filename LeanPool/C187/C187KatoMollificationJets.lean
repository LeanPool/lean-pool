/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import all LeanPool.C187.C187WeakAdditive
public import LeanPool.C187.C187KatoSmoothApproximation
public import LeanPool.C187.C187PassBMehlerSmoothResponse
public import LeanPool.C187.C187KatoAdditive

/-! Every endpoint jet of a normalized mollified potential is the
convolution of the original input with a compactly supported smooth jet. -/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution Topology ContDiff Distributions

namespace C187.PassB

open Mehler

private noncomputable def directional (e : KatoPlane) (f : KatoPlane → ℝ)
    (x : KatoPlane) := fderiv ℝ f x e

private theorem smooth_directional (e : KatoPlane) {f : KatoPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (directional e f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem directional_convolution (e : KatoPlane) {f w : KatoPlane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (hw : LocallyIntegrable w volume) :
    directional e (f ⋆[lsmul ℝ ℝ, volume] w) =
      directional e f ⋆[lsmul ℝ ℝ, volume] w := by
  ext x
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  let E := (ContinuousLinearMap.apply ℝ ℝ e)
  have hDer := hc.hasFDerivAt_convolution_left L (hf.of_le (by simp)) hw x
  unfold directional
  rw [hDer.fderiv]
  have hI := ((hc.fderiv ℝ).convolutionExists_left (L.precompL KatoPlane)
    (hf.continuous_fderiv (by simp)) hw x).integrable
  change E (∫ y, L.precompL KatoPlane (fderiv ℝ f y) (w (x-y))) = _
  rw [← E.integral_comp_comm hI]
  rfl

private theorem hasCompactSupport_of_unit {f : KatoPlane → ℝ}
    (h : tsupport f ⊆ closedBall (0 : KatoPlane) 1) : HasCompactSupport f :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h

private theorem iterated_directional_convolution (e : KatoPlane) (n : ℕ) {f w : KatoPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall (0 : KatoPlane) 1)
    (hw : LocallyIntegrable w volume) :
    ∃ g : KatoPlane → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ closedBall (0 : KatoPlane) 1 ∧
      ((directional e)^[n]) (f ⋆[lsmul ℝ ℝ, volume] w) = g ⋆[lsmul ℝ ℝ, volume] w := by
  induction n with
  | zero => exact ⟨f, hf, hs, rfl⟩
  | succ n ih =>
    obtain ⟨g, hg, hgS, h⟩ := ih
    refine ⟨directional e g, smooth_directional e hg,
      (tsupport_fderiv_apply_subset ℝ e).trans hgS, ?_⟩
    rw [Function.iterate_succ_apply', h]
    exact directional_convolution e (hasCompactSupport_of_unit hgS) hg hw

private theorem bounded_convolution_unit {f w : KatoPlane → ℝ}
    (hf : Continuous f) (hs : tsupport f ⊆ closedBall (0 : KatoPlane) 1)
    (hLocal : LocallyIntegrable w volume)
    (B : ℝ) (hwB : ∀ a : KatoPlane, (∫ p in closedBall a 1, |w p|) ≤ B) :
    ∃ M : ℝ, ∀ x, ‖(f ⋆[lsmul ℝ ℝ, volume] w) x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (hasCompactSupport_of_unit hs)
  have hC₀ : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  refine ⟨C*B, fun x => ?_⟩
  let K := closedBall x 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hDom : IntegrableOn (fun p => C * |w p|) K :=
    (hLocal.integrableOn_isCompact hK).abs.const_mul C
  have hS : ∀ p ∉ K, f (x-p) * w p = 0 := by
    intro p hp
    have hz : f (x-p) = 0 := by
      by_contra h
      have hx := hs (subset_tsupport _ (show x-p ∈ Function.support f from h))
      apply hp
      simpa only [K, mem_closedBall, dist_zero_right, ← dist_eq_norm_sub', dist_comm] using hx
    rw [hz, zero_mul]
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hS]
  have hReal : ∀ᵐ p ∂volume.restrict K, ‖f (x-p) * w p‖ ≤ C * |w p| :=
    ae_of_all _ fun p => by
      simpa only [norm_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right (hC (x-p)) (norm_nonneg (w p))
  exact (norm_integral_le_of_norm_le hDom hReal).trans (by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hwB x) hC₀)

private theorem endpointDx_directional {f : KatoPlane → ℝ} (hf : Differentiable ℝ f) :
    endpointDx f = directional ((1,0) : KatoPlane) f := by
  ext p
  have hLine : HasDerivAt (fun x : ℝ => (x,p.2)) ((1,0) : KatoPlane) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hLine).deriv

private theorem endpointDy_directional {f : KatoPlane → ℝ} (hf : Differentiable ℝ f) :
    endpointDy f = directional ((0,1) : KatoPlane) f := by
  ext p
  have hLine : HasDerivAt (fun y : ℝ => (p.1,y)) ((0,1) : KatoPlane) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hLine).deriv

private theorem iterate_endpoint_directional
    {D : (KatoPlane → ℝ) → KatoPlane → ℝ} (e : KatoPlane)
    (hD : ∀ {f : KatoPlane → ℝ}, Differentiable ℝ f → D f = directional e f)
    (n : ℕ) {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    (D^[n]) f = ((directional e)^[n]) f ∧ ContDiff ℝ ∞ ((D^[n]) f) := by
  induction n with
  | zero => exact ⟨rfl, hf⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hD (ih.2.differentiable (by simp))]
    exact ⟨congrArg (directional e) ih.1, smooth_directional e ih.2⟩

theorem bounded_endpointJet_katoMollification {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (n j k : ℕ) :
    ∃ M : ℝ, ∀ p, ‖endpointJet j k (katoMollification w n) p‖ ≤ M := by
  obtain ⟨hLocal, B, hB⟩ := locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato
  have hm := smooth_katoMollification hLocal n
  let f := (katoBump n).normed (volume : Measure KatoPlane)
  have hf : ContDiff ℝ ∞ f := (katoBump n).contDiff_normed
  have hs : tsupport f ⊆ closedBall (0 : KatoPlane) 1 := by
    rw [(katoBump n).tsupport_normed_eq (μ := volume)]
    apply closedBall_subset_closedBall
    change ((n : ℝ)+1)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨hy, hyC⟩ := iterate_endpoint_directional (D := endpointDy) (0,1)
    endpointDy_directional k hm
  obtain ⟨hx, _⟩ := iterate_endpoint_directional (D := endpointDx) (1,0)
    endpointDx_directional j hyC
  obtain ⟨g, hg, hgS, hgy⟩ := iterated_directional_convolution (0,1) k hf hs hLocal
  obtain ⟨r, hr, hrS, hrx⟩ := iterated_directional_convolution (1,0) j hg hgS hLocal
  have h : endpointJet j k (katoMollification w n) = r ⋆[lsmul ℝ ℝ, volume] w := by
    unfold endpointJet
    rw [hx, hy, katoMollification_eq_convolution, hgy, hrx]
  rw [h]
  exact bounded_convolution_unit hr.continuous hrS hLocal B hB

private abbrev PlaneTest := 𝓓((⊤ : TopologicalSpace.Opens KatoPlane), ℝ)
private abbrev PlaneDistribution := 𝓓'((⊤ : TopologicalSpace.Opens KatoPlane), ℝ)

private noncomputable def distDirectional (e : KatoPlane) (T : PlaneDistribution) :
    PlaneDistribution := Distribution.lineDerivCLM e T

private theorem distDirectional_ofFun (e : KatoPlane) {f : KatoPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    distDirectional e (Distribution.ofFun ⊤ f volume ⊤) =
      Distribution.ofFun ⊤ (directional e f) volume ⊤ := by
  ext φ
  have h₀ : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have h₁ : LocallyIntegrable (directional e f) volume := (smooth_directional
      e hf).continuous.locallyIntegrable
  let T : PlaneTest := TestFunction.lineDerivCLM ℝ e φ
  have hT : (T : KatoPlane → ℝ) = directional e φ := by
    funext x
    unfold T directional
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv
  change Distribution.lineDerivCLM e (Distribution.ofFun ⊤ f volume ⊤) φ = _
  rw [Distribution.lineDerivCLM_apply]
  change -Distribution.ofFun ⊤ f volume ⊤ T = _
  rw [Distribution.ofFun_apply (h₀.locallyIntegrableOn _),
    Distribution.ofFun_apply (h₁.locallyIntegrableOn _)]
  have hx (x : KatoPlane) : HasLineDerivAt ℝ f (directional e f x) x e :=
    ((hf.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt e
  have ht (x : KatoPlane) : HasLineDerivAt ℝ φ (directional e φ x) x e :=
    ((φ.contDiff.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt e
  have hF : Integrable (fun x => directional e f x * φ x) :=
    h₁.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hD : Integrable (fun x => f x * directional e φ x) :=
    h₀.integrable_smul_right_of_hasCompactSupport (smooth_directional e φ.contDiff).continuous
      (by change HasCompactSupport (directional e φ); rw [← hT]; exact T.hasCompactSupport)
  have hMain : Integrable (fun x => f x * φ x) :=
    h₀.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hParts := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure KatoPlane)) (B := lsmul ℝ ℝ)
    hF hD hMain (fun x _ => hx x) (fun x _ => ht x)
  change (∫ x, f x * directional e φ x) = -(∫ x, directional e f x * φ x) at hParts
  simp only [hT, smul_eq_mul, mul_comm (directional e φ _), mul_comm (φ _)]
  simpa only [neg_neg] using congrArg Neg.neg hParts

private theorem iterate_distDirectional_ofFun (e : KatoPlane) (n : ℕ)
    {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ((distDirectional e)^[n]) (Distribution.ofFun ⊤ f volume ⊤) =
      Distribution.ofFun ⊤ (((directional e)^[n]) f) volume ⊤ ∧
      ContDiff ℝ ∞ (((directional e)^[n]) f) := by
  induction n with
  | zero => exact ⟨rfl, hf⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨distDirectional_ofFun e ih.2, smooth_directional e ih.2⟩

theorem passBDistributionDerivative_ofFun_smooth (k : ℕ) {f : KatoPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    passBDistributionDerivative k (Distribution.ofFun ⊤ f volume ⊤) =
      Distribution.ofFun ⊤ (endpointJet k 2 f) volume ⊤ := by
  change ((distDirectional (1,0))^[k])
    (((distDirectional (0,1))^[2]) (Distribution.ofFun ⊤ f volume ⊤)) = _
  obtain ⟨hy, hyC⟩ := iterate_distDirectional_ofFun (0,1) 2 hf
  obtain ⟨hx, _⟩ := iterate_distDirectional_ofFun (1,0) k hyC
  rw [hy, hx]
  obtain ⟨hEy, hEyC⟩ := iterate_endpoint_directional (D := endpointDy) (0,1)
    endpointDy_directional 2 hf
  obtain ⟨hEx, _⟩ := iterate_endpoint_directional (D := endpointDx) (1,0)
    endpointDx_directional k hEyC
  unfold endpointJet
  rw [hEx, hEy]

end C187.PassB
