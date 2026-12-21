/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasNativeSobolevEquivalence
public import LeanPool.AtiyahSinger.Analysis.ResidualAdjointApproximation

/-!
# Residual adjoint estimates on the atlas domain

Public module ID: M0265.

Transport a negative-order error through the supplied smooth bundle maps.
Its paired reverse error uses the given bounded residual's literal adjoint,
with the specified metric completions and order-one domain. The resulting
operator-norm bound has a constant fixed before the maps and error size.
This is the common estimate used for horizontal and vertical corners.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff

private theorem norm_le_of_continuousLinearEquiv_transport
    {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C]
    [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (e : A ≃L[ℂ] B) (f : C ≃L[ℂ] D) (x : A) (y : C) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ‖y‖ ≤ δ * ‖x‖) :
    ‖f y‖ ≤ (‖f.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ * δ) * ‖e x‖ := by
  have hx : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ :=
    (congrArg norm (e.symm_apply_apply x)).symm.le.trans (e.symm.toContinuousLinearMap.le_opNorm _)
  calc
    ‖f y‖ ≤ ‖f.toContinuousLinearMap‖ * ‖y‖ := f.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖f.toContinuousLinearMap‖ * (δ * ‖x‖) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ ‖f.toContinuousLinearMap‖ * (δ * (‖e.symm.toContinuousLinearMap‖ * ‖e x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hδ) (norm_nonneg _)
    _ = _ := by ring


private theorem transported_smooth_residual_bound
    {S S' V V' X X' Y Y' : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup S'] [Module ℂ S']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
    (input : S ≃ₗ[ℂ] S') (output : V ≃ₗ[ℂ] V')
    (e : X ≃L[ℂ] X') (f : Y ≃L[ℂ] Y')
    (i : S →ₗ[ℂ] X) (i' : S' →ₗ[ℂ] X')
    (j : V →ₗ[ℂ] Y) (j' : V' →ₗ[ℂ] Y')
    (hi : ∀ u, e (i u) = i' (input u)) (hj : ∀ v, f (j v) = j' (output v))
    (P : S' →ₗ[ℂ] V') (Pa T W : S →ₗ[ℂ] V)
    (hP : ∀ u, P (input u) = output (Pa u))
    {δ : ℝ} (hδ : 0 ≤ δ) (hneg : ∀ u, ‖j (Pa u - T u + W u)‖ ≤ δ * ‖i u‖)
    (u : S') :
    ‖j' (P u - output (T (input.symm u)) + output (W (input.symm u)))‖ ≤
      (‖f.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ * δ) * ‖i' u‖ := by
  let w := input.symm u
  let err := Pa w - T w + W w
  have hu : input w = u := input.apply_symm_apply u
  have hp : P u = output (Pa w) := (congrArg P hu).symm.trans (hP w)
  have hinput := (hi w).trans (congrArg i' hu)
  have hvalue : P u - output (T w) + output (W w) = output err := by
    rw [hp, show err = Pa w - T w + W w from rfl, map_add, map_sub]
  have hnorm := norm_le_of_continuousLinearEquiv_transport e f (i w) (j err) hδ (hneg w)
  have hleft := congrArg (fun v ↦ ‖j' v‖) hvalue
  have hright := congrArg (fun v ↦
    (‖f.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ * δ) * ‖v‖) hinput
  exact (hleft.trans (congrArg norm (hj err)).symm).trans_le (hnorm.trans_eq hright)

private theorem adjoint_residual_comp_equiv {X X' Y Y' Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : X ≃L[ℂ] X') (f : Y ≃L[ℂ] Y') (A : X' →L[ℂ] Y) (B : X →L[ℂ] Y')
    (R : Z →L[ℂ] Y') (J : X' →L[ℂ] Z) (J₀ : X →L[ℂ] Z)
    (hJ : J.comp e.toContinuousLinearMap = J₀) (C factor δ : ℝ)
    (hbound : ‖f.toContinuousLinearMap.comp (A -
      f.symm.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)) +
        R.comp J‖ ≤ C * (factor * δ)) :
    ‖(f.toContinuousLinearMap.comp A).comp e.toContinuousLinearMap - B + R.comp J₀‖ ≤
      (C * factor * ‖e.toContinuousLinearMap‖) * δ := by
  let R' := f.toContinuousLinearMap.comp (A -
    f.symm.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)) + R.comp J
  have heq : (f.toContinuousLinearMap.comp A).comp e.toContinuousLinearMap - B + R.comp J₀ =
      R'.comp e.toContinuousLinearMap := by
    rw [← hJ]
    apply ContinuousLinearMap.ext
    intro x
    simp only [R', add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, map_sub, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  calc
    _ ≤ ‖R'‖ * ‖e.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * (factor * δ) * ‖e.toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ = _ := by ring

private theorem transported_realization_apply {V V' X X' Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : V ≃ V') (input : X ≃L[ℂ] X') (output : Y ≃L[ℂ] Z)
    (f : V → X) (f' : V' → X') (g : V → Z) (g' : V' → Y)
    (A : X →L[ℂ] Z) (hf : ∀ v, input (f v) = f' (e v))
    (hg : ∀ v, A (f v) = g v) (hout : ∀ v, output (g' (e v)) = g v) (v : V') :
    output.symm (A (input.symm (f' v))) = g' v := by
  obtain ⟨u, rfl⟩ := e.surjective v
  rw [← hf u, input.symm_apply_apply, hg u, ← hout u, output.symm_apply_apply]

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {E F : M → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)]
  (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]

private theorem native_output_inclusion
    (B : SmoothComplexBundleAtlas (n := n) F) (Lo : AtlasBundlePresentation B)
    (N : SmoothFiniteComplexBundle (n := n) M)
    (k : SmoothHermitianMetric (n := n) (r := N.rank) N.Fiber)
    (Do : SmoothBundlePresentation (n := n) (r := N.rank) N.Fiber)
    (S : B.smoothSections ≃ₗ[ℂ] smoothSections N.Fiber)
    (Ξ : Lo.SobolevSpace 1 ≃L[ℂ] Do.SobolevSpace 1)
    (Θ : Lo.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace μ)
    (hΞ : ∀ v, Ξ (Lo.smoothToSobolev 1 v) = Do.smoothToSobolev 1 (S v))
    (hΘ : ∀ v, Θ (Lo.smoothToSobolev 0 v) = k.smoothToL2 μ (S v)) :
    ((k.sobolevZeroEquivL2 (μ := μ) Do).toContinuousLinearMap.comp
      (Do.sobolevInclusion 1 0 (by norm_num))).comp Ξ.toContinuousLinearMap =
      Θ.toContinuousLinearMap.comp (Lo.sobolevInclusion 1 0 (by norm_num)) := by
  let Ψ := k.sobolevZeroEquivL2 (μ := μ) Do
  let I := Do.sobolevInclusion 1 0 (by norm_num)
  let J := Lo.sobolevInclusion 1 0 (by norm_num)
  let left := (Ψ.toContinuousLinearMap.comp I).comp Ξ.toContinuousLinearMap
  let right := Θ.toContinuousLinearMap.comp J
  change left = right
  apply ContinuousLinearMap.ext
  intro x
  refine (Lo.denseRange_smoothToSobolev 1).induction_on x
    (isClosed_eq left.continuous right.continuous) ?_
  intro v
  change Ψ (I (Ξ (Lo.smoothToSobolev 1 v))) = Θ (J (Lo.smoothToSobolev 1 v))
  exact (congrArg (Ψ ∘ I) (hΞ v)).trans
    ((congrArg Ψ (Do.sobolevInclusion_smoothToSobolev 1 0 (by norm_num) (S v))).trans
      ((k.sobolevZeroEquivL2_smooth (μ := μ) Do (S v)).trans
        ((congrArg Θ (Lo.sobolevInclusion_smoothToSobolev 1 0 (by norm_num) v)).trans
          (hΘ v)).symm))

private abbrev NativeResidualBound
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (h : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (Di : SmoothBundlePresentation (n := n) (r := N₀.rank) N₀.Fiber)
    (Do : SmoothBundlePresentation (n := n) (r := N₁.rank) N₁.Fiber)
    (S₀ : A.smoothSections ≃ₗ[ℂ] smoothSections (n := n) (r := N₀.rank) N₀.Fiber)
    (S₁ : B.smoothSections ≃ₗ[ℂ] smoothSections (n := n) (r := N₁.rank) N₁.Fiber)
    (Ξo : Lo.SobolevSpace 1 ≃L[ℂ] Do.SobolevSpace 1)
    (Θi : Li.SobolevSpace 0 ≃L[ℂ] h.L2SectionSpace μ)
    (Θo : Lo.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace μ) : Prop :=
  let Φ := h.sobolevZeroEquivL2 (μ := μ) Di
  let Jo := Θo.toContinuousLinearMap.comp (Lo.sobolevInclusion 1 0 (by norm_num))
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
    ∀ (T W : A.smoothSections →ₗ[ℂ] B.smoothSections)
      (S : B.smoothSections →ₗ[ℂ] A.smoothSections)
      (Sb : Lo.SobolevSpace 1 →L[ℂ] Li.SobolevSpace 0)
      (R : h.L2SectionSpace μ →L[ℂ] k.L2SectionSpace μ)
      (P : PseudodifferentialOperator N₀.Fiber N₁.Fiber μ 1)
      (Pa : A.smoothSections →ₗ[ℂ] B.smoothSections),
      (∀ u v, k.sectionPairing μ (S₁ (T u)) (S₁ v) =
        h.sectionPairing μ (S₀ u) (S₀ (S v))) →
      (∀ u, R (h.smoothToL2 μ (S₀ u)) = k.smoothToL2 μ (S₁ (W u))) →
      (∀ v, Sb (Lo.smoothToSobolev 1 v) = Li.smoothToSobolev 0 (S v)) →
      (∀ u, P.toLinearMap (S₀ u) = S₁ (Pa u)) →
      (∀ u, ‖Lo.smoothToSobolev (-1) (Pa u - T u + W u)‖ ≤
        δ * ‖Li.smoothToSobolev 0 u‖) →
      ‖(Φ.toContinuousLinearMap.comp
          ((P.metricFormalAdjoint h k).sobolevRealization Do Di 1 0 (by norm_num))).comp
            Ξo.toContinuousLinearMap - Θi.toContinuousLinearMap.comp Sb +
              R.adjoint.comp Jo‖ ≤ C * δ

private theorem exists_native_residual_bound_of_equivalences
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (h : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (Di : SmoothBundlePresentation (n := n) (r := N₀.rank) N₀.Fiber)
    (Do : SmoothBundlePresentation (n := n) (r := N₁.rank) N₁.Fiber)
    (S₀ : A.smoothSections ≃ₗ[ℂ] smoothSections N₀.Fiber)
    (S₁ : B.smoothSections ≃ₗ[ℂ] smoothSections N₁.Fiber)
    (Ξi₀ : Li.SobolevSpace 0 ≃L[ℂ] Di.SobolevSpace 0)
    (ΞoNeg : Lo.SobolevSpace (-1) ≃L[ℂ] Do.SobolevSpace (-1))
    (hΞi₀ : ∀ u, Ξi₀ (Li.smoothToSobolev 0 u) = Di.smoothToSobolev 0 (S₀ u))
    (hΞoNeg : ∀ v, ΞoNeg (Lo.smoothToSobolev (-1) v) = Do.smoothToSobolev (-1) (S₁ v)) :
    ∀ (Ξo : Lo.SobolevSpace 1 ≃L[ℂ] Do.SobolevSpace 1)
      (Θi : Li.SobolevSpace 0 ≃L[ℂ] h.L2SectionSpace μ)
      (Θo : Lo.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace μ),
      (∀ v, Ξo (Lo.smoothToSobolev 1 v) = Do.smoothToSobolev 1 (S₁ v)) →
      (∀ u, Θi (Li.smoothToSobolev 0 u) = h.smoothToL2 μ (S₀ u)) →
      (∀ v, Θo (Lo.smoothToSobolev 0 v) = k.smoothToL2 μ (S₁ v)) →
      NativeResidualBound μ A B Li Lo N₀ N₁ h k Di Do S₀ S₁ Ξo Θi Θo := by
  classical
  let estimate := exists_residual_metricFormalAdjoint_sub_bound
    (n := n) (r := N₀.rank) (q := N₁.rank) μ h k Di Do
  let Cd := estimate.choose
  have hCd := estimate.choose_spec.1
  have hdual := estimate.choose_spec.2
  intro Ξo Θi Θo hΞo hΘi hΘo
  unfold NativeResidualBound
  intro Φ Jo
  refine ⟨Cd * (‖ΞoNeg.toContinuousLinearMap‖ * ‖Ξi₀.symm.toContinuousLinearMap‖) *
    ‖Ξo.toContinuousLinearMap‖, by positivity, ?_⟩
  intro δ hδ T W S Sb R P Pa hpair hR hSb hP hneg
  let Tn := S₁.toLinearMap.comp (T.comp S₀.symm.toLinearMap)
  let Wn := S₁.toLinearMap.comp (W.comp S₀.symm.toLinearMap)
  let Sn := S₀.toLinearMap.comp (S.comp S₁.symm.toLinearMap)
  let SbL2 := Θi.toContinuousLinearMap.comp Sb
  let Sbn := Φ.symm.toContinuousLinearMap.comp (SbL2.comp Ξo.symm.toContinuousLinearMap)
  let adjoint := (P.metricFormalAdjoint h k).sobolevRealization Do Di 1 0 (by norm_num)
  let Rstar := R.adjoint
  have hSbn (v : smoothSections N₁.Fiber) :
      Sbn (Do.smoothToSobolev 1 v) = Di.smoothToSobolev 0 (Sn v) := by
    let g (w : B.smoothSections) := h.smoothToL2 μ (S₀ (S w))
    let g' (w : smoothSections N₁.Fiber) := Di.smoothToSobolev 0 (Sn w)
    have hg (w : B.smoothSections) : SbL2 (Lo.smoothToSobolev 1 w) = g w :=
      (congrArg Θi (hSb w)).trans (hΘi (S w))
    have hout (w : B.smoothSections) : Φ (g' (S₁ w)) = g w := by
      have hw := congrArg (fun w ↦ h.smoothToL2 μ (S₀ (S w))) (S₁.symm_apply_apply w)
      exact (h.sobolevZeroEquivL2_smooth Di (Sn (S₁ w))).trans hw
    exact transported_realization_apply S₁.toEquiv Ξo Φ (Lo.smoothToSobolev 1)
      (Do.smoothToSobolev 1) g g' SbL2 hΞo hg hout v
  have hpairN : IsMetricFormalAdjoint h k μ Tn Sn := by
    intro u v
    have hp := hpair (S₀.symm u) (S₁.symm v)
    rw [S₀.apply_symm_apply, S₁.apply_symm_apply] at hp
    exact hp
  have hRN (u : smoothSections N₀.Fiber) :
      R (h.smoothToL2 μ u) = k.smoothToL2 μ (Wn u) := by
    simpa only [Wn, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      S₀.apply_symm_apply] using hR (S₀.symm u)
  have hnegN (u : smoothSections N₀.Fiber) :
      ‖Do.smoothToSobolev (-1) (P.toLinearMap u - Tn u + Wn u)‖ ≤
        (‖ΞoNeg.toContinuousLinearMap‖ * ‖Ξi₀.symm.toContinuousLinearMap‖ * δ) *
          ‖Di.smoothToSobolev 0 u‖ :=
    transported_smooth_residual_bound S₀ S₁ Ξi₀ ΞoNeg
      (Li.smoothToSobolev 0) (Di.smoothToSobolev 0)
      (Lo.smoothToSobolev (-1)) (Do.smoothToSobolev (-1)) hΞi₀ hΞoNeg
      P.toLinearMap Pa T W hP hδ hneg u
  -- Apply dense-core duality, then transport its norm to the original order-one domain.
  let Ψ := k.sobolevZeroEquivL2 (μ := μ) Do
  let Jn := Ψ.toContinuousLinearMap.comp (Do.sobolevInclusion 1 0 (by norm_num))
  let ErrN := Φ.toContinuousLinearMap.comp (adjoint - Sbn) + Rstar.comp Jn
  have hb : ‖ErrN‖ ≤ Cd *
      (‖ΞoNeg.toContinuousLinearMap‖ * ‖Ξi₀.symm.toContinuousLinearMap‖ * δ) :=
    hdual _ (by positivity) Tn Wn Sn Sbn R P hpairN hRN hSbn hnegN
  have hcoords : Jn.comp Ξo.toContinuousLinearMap = Jo :=
    native_output_inclusion μ B Lo N₁ k Do S₁ Ξo Θo hΞo hΘo
  exact adjoint_residual_comp_equiv (X := Lo.SobolevSpace 1) (X' := Do.SobolevSpace 1)
    (Y := Di.SobolevSpace 0) (Y' := h.L2SectionSpace μ) (Z := k.L2SectionSpace μ)
    Ξo Φ adjoint SbL2 Rstar Jn Jo hcoords Cd
    (‖ΞoNeg.toContinuousLinearMap‖ * ‖Ξi₀.symm.toContinuousLinearMap‖) δ hb

/-- The corrected literal adjoint has a uniform bound on the specified atlas domain. -/
theorem exists_atlas_native_residual_adjoint_bound
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (h : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (Di : SmoothBundlePresentation (n := n) (r := N₀.rank) N₀.Fiber)
    (Do : SmoothBundlePresentation (n := n) (r := N₁.rank) N₁.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
    ∀ (e : Iso E N₀.Fiber) (f : Iso F N₁.Fiber)
      (he : IsSmoothAtlasBundleMap A (nativeSmoothComplexBundleAtlas N₀.Fiber)
        e.toHom.linearMap)
      (hei : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₀.Fiber) A
        e.symm.toHom.linearMap)
      (hf : IsSmoothAtlasBundleMap B (nativeSmoothComplexBundleAtlas N₁.Fiber)
        f.toHom.linearMap)
      (hfi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₁.Fiber) B
        f.symm.toHom.linearMap),
      let S₀ := (atlasSmoothSectionEquiv A (nativeSmoothComplexBundleAtlas N₀.Fiber)
        e he hei).trans (nativeSmoothSectionLinearEquiv N₀.Fiber)
      let S₁ := (atlasSmoothSectionEquiv B (nativeSmoothComplexBundleAtlas N₁.Fiber)
        f hf hfi).trans (nativeSmoothSectionLinearEquiv N₁.Fiber)
      ∀ (Ξo : Lo.SobolevSpace 1 ≃L[ℂ] Do.SobolevSpace 1)
        (Θi : Li.SobolevSpace 0 ≃L[ℂ] h.L2SectionSpace μ)
        (Θo : Lo.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace μ),
        (∀ v, Ξo (Lo.smoothToSobolev 1 v) = Do.smoothToSobolev 1 (S₁ v)) →
        (∀ u, Θi (Li.smoothToSobolev 0 u) = h.smoothToL2 μ (S₀ u)) →
        (∀ v, Θo (Lo.smoothToSobolev 0 v) = k.smoothToL2 μ (S₁ v)) →
        let Φ := h.sobolevZeroEquivL2 (μ := μ) Di
        let Jo := Θo.toContinuousLinearMap.comp (Lo.sobolevInclusion 1 0 (by norm_num))
        ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
          ∀ (T W : A.smoothSections →ₗ[ℂ] B.smoothSections)
            (S : B.smoothSections →ₗ[ℂ] A.smoothSections)
            (Sb : Lo.SobolevSpace 1 →L[ℂ] Li.SobolevSpace 0)
            (R : h.L2SectionSpace μ →L[ℂ] k.L2SectionSpace μ)
            (P : PseudodifferentialOperator N₀.Fiber N₁.Fiber μ 1)
            (Pa : A.smoothSections →ₗ[ℂ] B.smoothSections),
            (∀ u v, k.sectionPairing μ (S₁ (T u)) (S₁ v) =
              h.sectionPairing μ (S₀ u) (S₀ (S v))) →
            (∀ u, R (h.smoothToL2 μ (S₀ u)) = k.smoothToL2 μ (S₁ (W u))) →
            (∀ v, Sb (Lo.smoothToSobolev 1 v) = Li.smoothToSobolev 0 (S v)) →
            (∀ u, P.toLinearMap (S₀ u) = S₁ (Pa u)) →
            (∀ u, ‖Lo.smoothToSobolev (-1) (Pa u - T u + W u)‖ ≤
              δ * ‖Li.smoothToSobolev 0 u‖) →
            ‖(Φ.toContinuousLinearMap.comp
                ((P.metricFormalAdjoint h k).sobolevRealization Do Di 1 0 (by norm_num))).comp
                  Ξo.toContinuousLinearMap - Θi.toContinuousLinearMap.comp Sb +
                    R.adjoint.comp Jo‖ ≤ C * δ := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  intro e f he hei hf hfi S₀ S₁
  let input := A.exists_sobolev_equiv_native Li N₀ Di 0 e he hei
  let output := B.exists_sobolev_equiv_native Lo N₁ Do (-1) f hf hfi
  let Ξi₀ := input.choose
  let ΞoNeg := output.choose
  have hΞi₀ := input.choose_spec
  have hΞoNeg := output.choose_spec
  exact exists_native_residual_bound_of_equivalences μ A B Li Lo N₀ N₁ h k Di Do
    S₀ S₁ Ξi₀ ΞoNeg hΞi₀ hΞoNeg

end AtiyahSinger
