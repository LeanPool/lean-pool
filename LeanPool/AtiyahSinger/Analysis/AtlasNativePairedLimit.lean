/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasNativeResidualApproximation

/-!
# Paired norm limits for the specified native operators

Public module ID: M0263.

The original forward and reverse extensions, metric completions and one bounded
residual determine norm limits for a native PDO family and its literal adjoint.
Every smooth value remains that of the supplied family. This common interface
is used for the four corners of the associated product without changing domains.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe sequenceLevel

open Bundle ComplexBundle MeasureTheory Filter
open scoped Manifold ContDiff Topology

private theorem opNorm_le_of_dense_factor {S X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : S → X) (he : DenseRange e) (T : X →L[ℂ] Y) (Q : Z →L[ℂ] Y)
    (f : S → Z) (c : ℝ) (hc : 0 ≤ c) (hT : ∀ s, T (e s) = Q (f s))
    (hf : ∀ s, ‖f s‖ ≤ c * ‖e s‖) : ‖T‖ ≤ ‖Q‖ * c := by
  apply T.opNorm_le_bound (mul_nonneg (norm_nonneg Q) hc)
  intro x
  refine he.induction_on x (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro y
  rw [hT]
  exact (Q.le_opNorm (f y)).trans
    ((mul_le_mul_of_nonneg_left (hf y) (norm_nonneg Q)).trans_eq (mul_assoc _ _ _).symm)

private theorem norm_add_sub_le_of_dense_core {S W X Y Z : Type*}
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (e : S → X) (he : DenseRange e) (B R T : X →L[ℂ] Y)
    (j : W →ₗ[ℂ] Z) (Q : Z →L[ℂ] Y) (b r t : S → W)
    (hb : ∀ s, B (e s) = Q (j (b s))) (hr : ∀ s, R (e s) = Q (j (r s)))
    (ht : ∀ s, T (e s) = Q (j (t s))) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ s, ‖j (b s - t s + r s)‖ ≤ C * ‖e s‖) :
    ‖B + R - T‖ ≤ ‖Q‖ * C := by
  refine opNorm_le_of_dense_factor e he (B + R - T) Q
    (fun s ↦ j (b s - t s + r s)) C hC ?_ h
  intro s
  change B (e s) + R (e s) - T (e s) = _
  rw [hb, hr, ht, map_add, map_sub, map_add, map_sub]
  abel

private theorem tendsto_add_of_norm_sub_bound
    {ι X : Type*} [NormedAddCommGroup X] {l : Filter ι} {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (f : ι → X) (R T : X) (C : ℝ)
    (h : ∀ i, ‖f i + R - T‖ ≤ C * ε i) : Tendsto (fun i ↦ f i + R) l (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) h (by simpa only [mul_zero] using hε.const_mul C)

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

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem atlas_residual_forward_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : SmoothComplexBundleAtlas (n := n) E} {B : SmoothComplexBundleAtlas (n := n) F}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (Θi : Li.SobolevSpace 0 ≃L[ℂ] X) (Θo : Lo.SobolevSpace 0 ≃L[ℂ] Y)
    (R : X →L[ℂ] Y) (Tb : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (S : Li.SobolevSpace 1 →L[ℂ] Y) (Pa T W : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (hS : ∀ u, S (Li.smoothToSobolev 1 u) = Θo (Lo.smoothToSobolev 0 (Pa u)))
    (hR : ∀ u, R (Θi (Li.smoothToSobolev 0 u)) = Θo (Lo.smoothToSobolev 0 (W u)))
    (hTb : ∀ u, Tb (Li.smoothToSobolev 1 u) = Lo.smoothToSobolev 0 (T u))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hpos : ∀ u, ‖Lo.smoothToSobolev 0 (Pa u - T u + W u)‖ ≤ δ * ‖Li.smoothToSobolev 1 u‖) :
    let Ji := Θi.toContinuousLinearMap.comp (Li.sobolevInclusion 1 0 (by norm_num))
    ‖S + R.comp Ji - Θo.toContinuousLinearMap.comp Tb‖ ≤ ‖Θo.toContinuousLinearMap‖ * δ := by
  intro Ji
  have hRegularizer (u : A.smoothSections) :
      (R.comp Ji) (Li.smoothToSobolev 1 u) = Θo (Lo.smoothToSobolev 0 (W u)) :=
    (congrArg (fun x ↦ R (Θi x))
      (Li.sobolevInclusion_smoothToSobolev 1 0 (by norm_num) u)).trans (hR u)
  exact norm_add_sub_le_of_dense_core (Li.smoothToSobolev 1)
    (Li.denseRange_smoothToSobolev 1) S (R.comp Ji) (Θo.toContinuousLinearMap.comp Tb)
    (Lo.smoothToSobolev 0) Θo.toContinuousLinearMap Pa W T hS hRegularizer
    (fun u ↦ congrArg Θo (hTb u)) δ hδ hpos

private theorem nativeMetricRealization_atlasCore
    (A : SmoothComplexBundleAtlas (n := n) E) (L : AtlasBundlePresentation A)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (Di : SmoothBundlePresentation (n := n) (r := N₀.rank) N₀.Fiber)
    (Do : SmoothBundlePresentation (n := n) (r := N₁.rank) N₁.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (S : A.smoothSections ≃ₗ[ℂ] smoothSections N₀.Fiber)
    (Ξ : L.SobolevSpace 1 ≃L[ℂ] Di.SobolevSpace 1)
    (hΞ : ∀ u, Ξ (L.smoothToSobolev 1 u) = Di.smoothToSobolev 1 (S u))
    (P : PseudodifferentialOperator N₀.Fiber N₁.Fiber μ 1)
    (u : A.smoothSections) :
    let Φ := k.sobolevZeroEquivL2 (μ := μ) Do
    let T := P.sobolevRealization Di Do 1 0 (by norm_num)
    ((Φ.toContinuousLinearMap.comp T).comp Ξ.toContinuousLinearMap) (L.smoothToSobolev 1 u) =
      k.smoothToL2 μ (P.toLinearMap (S u)) := by
  intro Φ T
  change Φ (T (Ξ (L.smoothToSobolev 1 u))) = _
  have hrealization := P.sobolevRealization_smoothToSobolev Di Do 1 0 (by norm_num) (S u)
  have hmetric := k.sobolevZeroEquivL2_smooth (μ := μ) Do (P.toLinearMap (S u))
  exact (congrArg (fun y ↦ Φ (T y)) (hΞ u)).trans ((congrArg Φ hrealization).trans hmetric)

private theorem tendsto_nativeMetricFormalAdjoint_of_residual_bound
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (h : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (Di : SmoothBundlePresentation (n := n) (r := N₀.rank) N₀.Fiber)
    (Do : SmoothBundlePresentation (n := n) (r := N₁.rank) N₁.Fiber) :
    let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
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
        ∀ (T W : A.smoothSections →ₗ[ℂ] B.smoothSections)
          (S : B.smoothSections →ₗ[ℂ] A.smoothSections)
          (Sb : Lo.SobolevSpace 1 →L[ℂ] Li.SobolevSpace 0)
          (R : h.L2SectionSpace μ →L[ℂ] k.L2SectionSpace μ),
          (∀ u v, k.sectionPairing μ (S₁ (T u)) (S₁ v) =
            h.sectionPairing μ (S₀ u) (S₀ (S v))) →
          (∀ u, R (h.smoothToL2 μ (S₀ u)) = k.smoothToL2 μ (S₁ (W u))) →
          (∀ v, Sb (Lo.smoothToSobolev 1 v) = Li.smoothToSobolev 0 (S v)) →
          ∀ (Cn : ℝ), 0 ≤ Cn →
          ∀ {ι : Type sequenceLevel} (l : Filter ι) (ε : ι → ℝ),
          (∀ t, 0 ≤ ε t) → Tendsto ε l (𝓝 0) →
          ∀ (P : ι → PseudodifferentialOperator N₀.Fiber N₁.Fiber μ 1)
            (Pa : ι → A.smoothSections →ₗ[ℂ] B.smoothSections),
            (∀ t u, (P t).toLinearMap (S₀ u) = S₁ (Pa t u)) →
            (∀ t u, ‖Lo.smoothToSobolev (-1) (Pa t u - T u + W u)‖ ≤
              Cn * ε t * ‖Li.smoothToSobolev 0 u‖) →
            let Φ := h.sobolevZeroEquivL2 (μ := μ) Di
            let Jo := Θo.toContinuousLinearMap.comp (Lo.sobolevInclusion 1 0 (by norm_num))
            let Ss (t : ι) := (Φ.toContinuousLinearMap.comp
              (((P t).metricFormalAdjoint h k).sobolevRealization Do Di 1 0 (by norm_num))).comp
                Ξo.toContinuousLinearMap
            Tendsto (fun t ↦ Ss t + R.adjoint.comp Jo) l
              (𝓝 (Θi.toContinuousLinearMap.comp Sb)) := by
  intro _ _ e f he hei hf hfi S₀ S₁ Ξo Θi Θo hΞo hΘi hΘo T W S Sb R hpair hR hSb
    Cn hCn ι l ε hε hεlim P Pa hP hneg Φ Jo Ss
  let adjointBound := exists_atlas_native_residual_adjoint_bound μ A B Li Lo
    N₀ N₁ h k Di Do e f he hei hf hfi Ξo Θi Θo hΞo hΘi hΘo
  let C := adjointBound.choose
  have hbound := adjointBound.choose_spec.2
  apply tendsto_add_of_norm_sub_bound hεlim Ss (R.adjoint.comp Jo)
    (Θi.toContinuousLinearMap.comp Sb) (C * Cn)
  intro t
  have hb := hbound (Cn * ε t) (mul_nonneg hCn (hε t))
    T W S Sb R (P t) (Pa t) hpair hR hSb (hP t) (hneg t)
  have heq := add_sub_right_comm (Ss t) (R.adjoint.comp Jo) (Θi.toContinuousLinearMap.comp Sb)
  exact (congrArg norm heq).trans_le (hb.trans_eq (mul_assoc _ _ _).symm)

/-- The paired forward and adjoint approximations on two fixed smooth cores. -/
def HasNativePairedLimits {ι : Type sequenceLevel} (l : Filter ι)
    {SourceDomain : Type*} {TargetDomain : Type*} {SourceZero : Type*} {TargetZero : Type*}
    {Source : Type*} {Target : Type*}
    [NormedAddCommGroup SourceDomain] [NormedSpace ℂ SourceDomain]
    [NormedAddCommGroup TargetDomain] [NormedSpace ℂ TargetDomain]
    [NormedAddCommGroup SourceZero] [NormedSpace ℂ SourceZero]
    [NormedAddCommGroup TargetZero] [NormedSpace ℂ TargetZero]
    [NormedAddCommGroup Source] [InnerProductSpace ℂ Source] [CompleteSpace Source]
    [NormedAddCommGroup Target] [InnerProductSpace ℂ Target] [CompleteSpace Target]
    {SourceSmooth : Type*} {TargetSmooth : Type*}
    (sourceCore : SourceSmooth → SourceDomain) (targetCore : TargetSmooth → TargetDomain)
    (sourceValue : ι → SourceSmooth → Target) (targetValue : ι → TargetSmooth → Source)
    (sourceZero : SourceZero ≃L[ℂ] Source) (targetZero : TargetZero ≃L[ℂ] Target)
    (sourceInclusion : SourceDomain →L[ℂ] SourceZero)
    (targetInclusion : TargetDomain →L[ℂ] TargetZero)
    (forwardRealization : SourceDomain →L[ℂ] TargetZero)
    (reverseRealization : TargetDomain →L[ℂ] SourceZero)
    (residual : Source →L[ℂ] Target) : Prop :=
  let forwardCorrection := residual.comp (sourceZero.toContinuousLinearMap.comp sourceInclusion)
  let reverseCorrection :=
    residual.adjoint.comp (targetZero.toContinuousLinearMap.comp targetInclusion)
  let forwardLimit := targetZero.toContinuousLinearMap.comp forwardRealization
  let reverseLimit := sourceZero.toContinuousLinearMap.comp reverseRealization
  ∃ (R : ι → SourceDomain →L[ℂ] Target) (Ra : ι → TargetDomain →L[ℂ] Source),
    (∀ m a, R m (sourceCore a) = sourceValue m a) ∧
    (∀ m a, Ra m (targetCore a) = targetValue m a) ∧
    Tendsto (fun m ↦ R m + forwardCorrection) l (𝓝 forwardLimit) ∧
    Tendsto (fun m ↦ Ra m + reverseCorrection) l (𝓝 reverseLimit)

-- The extended limit accommodates both residual bounds and the paired operator-adjoint limits.
/-- The paired limit conclusion for fixed atlas-to-native coordinates, completions and full maps. -/
def HasAtlasNativeResidualPairedLimit
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (h : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (S₀ : A.smoothSections ≃ₗ[ℂ] smoothSections (n := n) (r := N₀.rank) N₀.Fiber)
    (S₁ : B.smoothSections ≃ₗ[ℂ] smoothSections (n := n) (r := N₁.rank) N₁.Fiber)
    (Θi : Li.SobolevSpace 0 ≃L[ℂ] h.L2SectionSpace μ)
    (Θo : Lo.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace μ)
    (T W : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (S : B.smoothSections →ₗ[ℂ] A.smoothSections)
    (Tb : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
    (Sb : Lo.SobolevSpace 1 →L[ℂ] Li.SobolevSpace 0)
    (R : h.L2SectionSpace μ →L[ℂ] k.L2SectionSpace μ) : Prop :=
  (∀ u v, k.sectionPairing μ (S₁ (T u)) (S₁ v) =
    h.sectionPairing μ (S₀ u) (S₀ (S v))) →
  (∀ u, R (h.smoothToL2 μ (S₀ u)) = k.smoothToL2 μ (S₁ (W u))) →
  (∀ u, Tb (Li.smoothToSobolev 1 u) = Lo.smoothToSobolev 0 (T u)) →
  (∀ v, Sb (Lo.smoothToSobolev 1 v) = Li.smoothToSobolev 0 (S v)) →
  ∀ (Cp Cn : ℝ), 0 ≤ Cp → 0 ≤ Cn →
  ∀ {ι : Type sequenceLevel} (l : Filter ι) (ε : ι → ℝ),
  (∀ t, 0 ≤ ε t) → Tendsto ε l (𝓝 0) →
  ∀ (P : ι → PseudodifferentialOperator N₀.Fiber N₁.Fiber μ 1)
    (Pa : ι → A.smoothSections →ₗ[ℂ] B.smoothSections),
    (∀ t u, (P t).toLinearMap (S₀ u) = S₁ (Pa t u)) →
    (∀ t u, ‖Lo.smoothToSobolev 0 (Pa t u - T u + W u)‖ ≤
      Cp * ε t * ‖Li.smoothToSobolev 1 u‖) →
    (∀ t u, ‖Lo.smoothToSobolev (-1) (Pa t u - T u + W u)‖ ≤
      Cn * ε t * ‖Li.smoothToSobolev 0 u‖) →
    HasNativePairedLimits l (Li.smoothToSobolev 1) (Lo.smoothToSobolev 1)
      (fun t u ↦ k.smoothToL2 μ ((P t).toLinearMap (S₀ u)))
      (fun t v ↦ h.smoothToL2 μ (((P t).metricFormalAdjoint h k).toLinearMap (S₁ v)))
      Θi Θo (Li.sobolevInclusion 1 0 (by norm_num))
      (Lo.sobolevInclusion 1 0 (by norm_num)) Tb Sb R

/-- The paired-limit theorem after fixing the two smooth atlas-to-native comparisons. -/
def HasAtlasNativeResidualPairedLimitComparison
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (h : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (S₀ : A.smoothSections ≃ₗ[ℂ] smoothSections (n := n) (r := N₀.rank) N₀.Fiber)
    (S₁ : B.smoothSections ≃ₗ[ℂ] smoothSections (n := n) (r := N₁.rank) N₁.Fiber) : Prop :=
  ∀ (Θi : Li.SobolevSpace 0 ≃L[ℂ] h.L2SectionSpace μ)
    (Θo : Lo.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace μ),
    (∀ u, Θi (Li.smoothToSobolev 0 u) = h.smoothToL2 μ (S₀ u)) →
    (∀ v, Θo (Lo.smoothToSobolev 0 v) = k.smoothToL2 μ (S₁ v)) →
    ∀ (T W : A.smoothSections →ₗ[ℂ] B.smoothSections)
      (S : B.smoothSections →ₗ[ℂ] A.smoothSections)
      (Tb : Li.SobolevSpace 1 →L[ℂ] Lo.SobolevSpace 0)
      (Sb : Lo.SobolevSpace 1 →L[ℂ] Li.SobolevSpace 0)
      (R : h.L2SectionSpace μ →L[ℂ] k.L2SectionSpace μ),
      HasAtlasNativeResidualPairedLimit.{sequenceLevel, _, _, _, _, _}
        μ A B Li Lo N₀ N₁ h k S₀ S₁ Θi Θo T W S Tb Sb R

/-- Positive and negative error bounds give paired limits with R and its adjoint. -/
theorem exists_atlas_native_residual_paired_limit
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (N₀ N₁ : SmoothFiniteComplexBundle (n := n) M)
    (h : SmoothHermitianMetric (n := n) (r := N₀.rank) N₀.Fiber)
    (k : SmoothHermitianMetric (n := n) (r := N₁.rank) N₁.Fiber)
    (Di : SmoothBundlePresentation (n := n) (r := N₀.rank) N₀.Fiber)
    (Do : SmoothBundlePresentation (n := n) (r := N₁.rank) N₁.Fiber) :
    let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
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
      HasAtlasNativeResidualPairedLimitComparison.{sequenceLevel, _, _, _, _, _}
        μ A B Li Lo N₀ N₁ h k S₀ S₁ := by
  classical
  intro _ _ e f he hei hf hfi S₀ S₁
  delta HasAtlasNativeResidualPairedLimitComparison
  intro Θi Θo hΘi hΘo T W S Tb Sb R
  delta HasAtlasNativeResidualPairedLimit
  intro hpair hR hTb hSb Cp Cn hCp hCn ι l ε hε hεlim P Pa hP hpos hneg
  let Ji := Θi.toContinuousLinearMap.comp (Li.sobolevInclusion 1 0 (by norm_num))
  let Jo := Θo.toContinuousLinearMap.comp (Lo.sobolevInclusion 1 0 (by norm_num))
  -- The domain equivalences use the same smooth maps as the metric completions.
  let source := A.exists_sobolev_equiv_native Li N₀ Di 1 e he hei
  let target := B.exists_sobolev_equiv_native Lo N₁ Do 1 f hf hfi
  let Ξi := source.choose
  let Ξo := target.choose
  have hΞi := source.choose_spec
  have hΞo := target.choose_spec
  let Φ := h.sobolevZeroEquivL2 (μ := μ) Di
  let Ψ := k.sobolevZeroEquivL2 (μ := μ) Do
  let Ts (t : ι) := (Ψ.toContinuousLinearMap.comp
    ((P t).sobolevRealization Di Do 1 0 (by norm_num))).comp Ξi.toContinuousLinearMap
  let Ss (t : ι) := (Φ.toContinuousLinearMap.comp
    (((P t).metricFormalAdjoint h k).sobolevRealization Do Di 1 0 (by norm_num))).comp
      Ξo.toContinuousLinearMap
  have hTs (t : ι) (u : A.smoothSections) :
      Ts t (Li.smoothToSobolev 1 u) = k.smoothToL2 μ ((P t).toLinearMap (S₀ u)) :=
    nativeMetricRealization_atlasCore μ A Li N₀ N₁ Di Do k S₀ Ξi hΞi (P t) u
  have hSs (t : ι) (v : B.smoothSections) :
      Ss t (Lo.smoothToSobolev 1 v) =
        h.smoothToL2 μ (((P t).metricFormalAdjoint h k).toLinearMap (S₁ v)) :=
    nativeMetricRealization_atlasCore μ B Lo N₁ N₀ Do Di h S₁ Ξo hΞo
      ((P t).metricFormalAdjoint h k) v
  have hforward (t : ι) : ‖Ts t + R.comp Ji - Θo.toContinuousLinearMap.comp Tb‖ ≤
      (‖Θo.toContinuousLinearMap‖ * Cp) * ε t := by
    have hoperator (u : A.smoothSections) :
        Ts t (Li.smoothToSobolev 1 u) = Θo (Lo.smoothToSobolev 0 (Pa t u)) :=
      (hTs t u).trans ((congrArg (k.smoothToL2 μ) (hP t u)).trans (hΘo (Pa t u)).symm)
    have hregularizer (u : A.smoothSections) :
        R (Θi (Li.smoothToSobolev 0 u)) = Θo (Lo.smoothToSobolev 0 (W u)) :=
      (congrArg R (hΘi u)).trans ((hR u).trans (hΘo (W u)).symm)
    have bound := atlas_residual_forward_bound Li Lo Θi Θo R Tb (Ts t) (Pa t) T W
      hoperator hregularizer hTb (Cp * ε t) (mul_nonneg hCp (hε t)) (hpos t)
    exact bound.trans_eq (mul_assoc _ _ _).symm
  have hreverse : Tendsto (fun t ↦ Ss t + R.adjoint.comp Jo) l
      (𝓝 (Θi.toContinuousLinearMap.comp Sb)) :=
    tendsto_nativeMetricFormalAdjoint_of_residual_bound μ A B Li Lo N₀ N₁ h k Di Do
      e f he hei hf hfi Ξo Θi Θo hΞo hΘi hΘo T W S Sb R hpair hR hSb Cn hCn
      l ε hε hεlim P Pa hP hneg
  exact ⟨Ts, Ss, hTs, hSs,
    tendsto_add_of_norm_sub_bound hεlim Ts (R.comp Ji) (Θo.toContinuousLinearMap.comp Tb)
      (‖Θo.toContinuousLinearMap‖ * Cp) hforward, hreverse⟩

end AtiyahSinger
