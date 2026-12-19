/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedCutoffTensorFiniteInverse
public import LeanPool.AtiyahSinger.Analysis.AssociatedForwardJointReverseBound
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCommonBasePartition
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereVerticalAtlasApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalFamilyRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalNativeRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffFactor
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalSymbolFactor
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalSymbolFactor
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePrincipalConjugate
public import LeanPool.AtiyahSinger.Analysis.AtlasQuantization
public import LeanPool.AtiyahSinger.Analysis.NativeEllipticGradedTensorFamily

/-!
# The original joint horizontal and vertical graph controls H1

Public module ID: M0097.

For arbitrary original elliptic C and the specified invariant elliptic full symbol
of the original equivariant Q, the joint graph bound uses the supplied native corner models,
metrics and source domain.
The auxiliary cutoff matrix is constructed internally on those same models.
Its quantitative full-symbol ellipticity follows from the original finite
cutoff factors. All localizations and cutoffs used in the graph estimate are
the ones used by this actual auxiliary matrix; no target graph estimate or
ellipticity of a supplied auxiliary operator is assumed.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- One chart partition with the native frames of two bundles. -/
private def HasChartCutoffOperators {m : ℕ} {M Outer Inner : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j)) : Prop :=
  ∃ (I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))))
    (O : ∀ (_k : Outer) j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ]
      B.smoothSections),
    (∀ k j w z, I k j w z = localize k j w z) ∧
    (∀ k j v z, (O k j v).val z = extend k j v z) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (Q : Outer → Inner → AtlasPseudodifferentialOperator A B 1)
        (U : ∀ (_k : Outer) j,
          𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
            𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))),
        (∀ k j, (Q k j).toLinearMap = (O k j).comp ((U k j).toLinearMap.comp (I k j))) ∧
        (∀ k j v z, U k j v z = quantize (symbol k j ε) v z)

private theorem horizontalCutoffOperators {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (limit : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (data : PrincipalPseudodifferentialLocalization.HasHorizontalLiftCutoffRealization
      Li Lo rankIn rankOut localize extend limit symbol) :
    HasChartCutoffOperators (A := A) (B := B) rankIn rankOut localize extend symbol := by
  obtain ⟨I, O, hI, hO, _, _, _, _, hpos⟩ := data
  refine ⟨I, O, hI, hO, ?_⟩
  intro ε hε hεone
  obtain ⟨Q, U, _, hQ, hU, _, _⟩ := hpos ε hε hεone
  exact ⟨Q, U, hQ, hU⟩

private theorem verticalCutoffOperators {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (Li : AtlasBundlePresentation A) (Lo : AtlasBundlePresentation B)
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (original : ∀ (_k : Outer) j, SymbolFunction m (rankIn j) (rankOut j))
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (support : Outer → Inner → Set (EuclideanSpace ℝ (Fin m)))
    (value : Outer → Inner → A.smoothSections → B.smoothSections → Prop)
    (V : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (residualSupport residualValue : Outer → A.smoothSections → B.smoothSections → Prop)
    (data : HasVerticalGlobalFamilyRealization Li Lo rankIn rankOut localize extend original symbol
      support value V residualSupport residualValue) :
    HasChartCutoffOperators (A := A) (B := B) rankIn rankOut localize extend symbol := by
  obtain ⟨I, O, hI, hO, _, _, _, _, _, _, _, _, hbound⟩ := data
  obtain ⟨_, _, hpos⟩ := hbound
  refine ⟨I, O, hI, hO, ?_⟩
  intro ε hε hεone
  obtain ⟨Q, U, _, hQ, hU, _, _⟩ := hpos ε hε hεone
  exact ⟨Q, U, hQ, hU⟩

private structure PairedNativePresentation {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (E F : SmoothFiniteComplexBundle (n := d) M) where
  first : SmoothBundlePresentation (n := d) (r := E.rank) E.Fiber
  otherFrame : Fin first.size → Trivialization (EuclideanSpace ℂ (Fin F.rank))
    (π (EuclideanSpace ℂ (Fin F.rank)) F.Fiber)
  otherFrame_mem_atlas : ∀ j, MemTrivializationAtlas (otherFrame j)
  otherSupport : ∀ j, tsupport (first.cutoff j) ⊆ (otherFrame j).baseSet

private def PairedNativePresentation.second {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {E F : SmoothFiniteComplexBundle (n := d) M} (data : PairedNativePresentation E F) :
    SmoothBundlePresentation (n := d) (r := F.rank) F.Fiber where
  size := data.first.size
  chart := data.first.chart
  chart_mem_atlas := data.first.chart_mem_atlas
  frame := data.otherFrame
  frame_mem_atlas := data.otherFrame_mem_atlas
  cutoff := data.first.cutoff
  smooth_cutoff := data.first.smooth_cutoff
  cutoff_nonneg := data.first.cutoff_nonneg
  compact_support := data.first.compact_support
  support_subset := fun j _ hx ↦ ⟨(data.first.support_subset j hx).1, data.otherSupport j hx⟩
  sum_cutoff := data.first.sum_cutoff

private theorem pairedNativePresentation_nonempty {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [CompactSpace M] (E F : SmoothFiniteComplexBundle (n := d) M) :
    Nonempty (PairedNativePresentation E F) := by
  obtain ⟨L₀, L₁, e, _, _, hcutoff, _⟩ := exists_common_smoothBundlePresentation_subordinate
    (n := d) (r := E.rank) (q := F.rank) E.Fiber F.Fiber
    (fun _ : Unit ↦ (Set.univ : Set M)) (fun _ ↦ isOpen_univ)
    (fun _ ↦ ⟨(), Set.mem_univ _⟩)
  refine ⟨⟨L₀, fun j ↦ L₁.frame (e j), fun j ↦ L₁.frame_mem_atlas (e j), ?_⟩⟩
  intro j y hy
  exact (L₁.support_subset (e j) (by rwa [hcutoff])).2

private theorem native_conjugate_sum_apply {Source Target Space NativeTarget Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [AddCommGroup Source] [Module ℂ Source]
    [AddCommGroup Target] [Module ℂ Target] [AddCommGroup Space] [Module ℂ Space]
    [AddCommGroup NativeTarget] [Module ℂ NativeTarget]
    (S₀ : Source ≃ₗ[ℂ] Space) (S₁ : Target ≃ₗ[ℂ] NativeTarget)
    (P : Space →ₗ[ℂ] NativeTarget) (Q : Source →ₗ[ℂ] Target)
    (pieces : Outer → Inner → Source →ₗ[ℂ] Target)
    (value : Outer → Inner → Source → Target)
    (hconjugate : P = S₁.toLinearMap.comp (Q.comp S₀.symm.toLinearMap))
    (hsum : Q = ∑ k, ∑ j, pieces k j)
    (hpiece : ∀ k j w, pieces k j w = value k j w) (w : Source) :
    P (S₀ w) = S₁ (∑ k, ∑ j, value k j w) := by
  rw [hconjugate]
  change S₁ (Q (S₀.symm (S₀ w))) = _
  rw [S₀.symm_apply_apply, hsum]
  apply congrArg S₁
  simp only [LinearMap.sum_apply, hpiece]

private structure NativeFactoredChartCutoff {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M)
    (ei : ∀ z, Source z ≃ₗ[ℂ] Nin.Fiber z) (eo : ∀ z, Target z ≃ₗ[ℂ] Nout.Fiber z)
    (Si : A.smoothSections ≃ₗ[ℂ] smoothSections (n := m) (r := Nin.rank) Nin.Fiber)
    (So : B.smoothSections ≃ₗ[ℂ] smoothSections (n := m) (r := Nout.rank) Nout.Fiber) where
  I : ∀ (_k : Outer) j, A.smoothSections →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j)))
  O : ∀ (_k : Outer) j, 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) →ₗ[ℂ]
    B.smoothSections
  input_eq : ∀ k j w z, I k j w z = localize k j w z
  output_eq : ∀ k j v z, (O k j v).val z = extend k j v z
  U : ∀ (_ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankIn j))) →L[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j)))
  P : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
    PseudodifferentialOperator (n := m) (r := Nin.rank) (q := Nout.rank) Nin.Fiber Nout.Fiber η 1
  s : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → globalSymbolSpace (n := m) (r := Nin.rank) (q := Nout.rank)
    Nin.Fiber Nout.Fiber 1
  quantize_eq : ∀ ε k j v z, U ε k j v z = quantize (symbol k j ε.val) v z
  principal : ∀ ε, (P ε).principalSymbol = globalPrincipalSymbolClass Nin.Fiber Nout.Fiber 1 (s ε)
  value : ∀ ε z ξ w, (s ε).val z ξ (ei z w) = eo z (formula ε.val z ξ w)
  native_eq : ∀ ε w, (P ε).toLinearMap (Si w) = So (∑ k, ∑ j, O k j (U ε k j (I k j w)))

private def HasNativeFactoredChartCutoff {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
  let Ai := nativeSmoothComplexBundleAtlas (n := m) (r := Nin.rank) Nin.Fiber
  let Ao := nativeSmoothComplexBundleAtlas (n := m) (r := Nout.rank) Nout.Fiber
  ∀ (ei : Iso Source Nin.Fiber) (eo : Iso Target Nout.Fiber)
    (hei : IsSmoothAtlasBundleMap A Ai ei.toHom.linearMap)
    (hii : IsSmoothAtlasBundleMap Ai A ei.symm.toHom.linearMap)
    (heo : IsSmoothAtlasBundleMap B Ao eo.toHom.linearMap)
    (hio : IsSmoothAtlasBundleMap Ao B eo.symm.toHom.linearMap),
    let Si := (atlasSmoothSectionEquiv A Ai ei hei hii).trans
      (nativeSmoothSectionLinearEquiv (n := m) (r := Nin.rank) Nin.Fiber)
    let So := (atlasSmoothSectionEquiv B Ao eo heo hio).trans
      (nativeSmoothSectionLinearEquiv (n := m) (r := Nout.rank) Nout.Fiber)
    Nonempty (NativeFactoredChartCutoff (A := A) (B := B)
      rankIn rankOut localize extend symbol formula η Nin Nout
      ei.linearEquiv eo.linearEquiv Si So)

private theorem HasNativeFactoredChartCutoff.of_atlas {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M)
    (data : HasChartCutoffOperators (A := A) (B := B) rankIn rankOut localize extend symbol)
    (principal : HasChartPrincipalFactor (A := A) (B := B) rankIn rankOut localize extend
      symbol formula) :
    HasNativeFactoredChartCutoff (A := A) (B := B) rankIn rankOut localize extend
      symbol formula η Nin Nout := by
  classical
  delta HasNativeFactoredChartCutoff
  let := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
  intro Ai Ao ei eo hei hii heo hio Si So
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  obtain ⟨I, O, hI, hO, hpos⟩ := data
  have hex (ε : Eps) := hpos ε.val ε.property.1 ε.property.2
  choose Q U hQ hU using hex
  have hsum (ε : Eps) := principal I O hI hO ε.val ε.property.1 (Q ε) (U ε) (hQ ε) (hU ε)
  choose Pat pAt hPat hpAt hfactor using hsum
  have hnative (ε : Eps) := (Pat ε).exists_native_conjugate_principalSymbol (μ := η)
    (pAt ε) (hpAt ε) Nin Nout ei eo hei hii heo hio
  choose s P hsymbol hP hprincipal hindex using hnative
  refine ⟨⟨I, O, hI, hO, U, P, s, hU, hprincipal, ?_, ?_⟩⟩
  · intro ε z ξ w
    have h := LinearMap.congr_fun (hsymbol ε z ξ) (ei.linearEquiv z w)
    change (s ε).val z ξ (ei.linearEquiv z w) =
      eo.linearEquiv z ((pAt ε).val z ξ ((ei.linearEquiv z).symm (ei.linearEquiv z w))) at h
    rw [LinearEquiv.symm_apply_apply, hfactor ε z ξ] at h
    exact h
  · intro ε w
    exact native_conjugate_sum_apply Si So (P ε).toLinearMap (Pat ε).toLinearMap
      (fun k j ↦ (Q ε k j).toLinearMap) (fun k j v ↦ O k j (U ε k j (I k j v)))
      (hP ε) (hPat ε) (fun k j v ↦ LinearMap.congr_fun (hQ ε k j) v) w

private theorem HasNativeFactoredChartCutoff.in_models {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (data : HasChartCutoffOperators (A := A) (B := B) rankIn rankOut localize extend symbol)
    (principal : HasChartPrincipalFactor (A := A) (B := B) rankIn rankOut localize extend
      symbol formula) :
    ∀ (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
      (Nin Nout : SmoothFiniteComplexBundle (n := m) M),
      HasNativeFactoredChartCutoff (A := A) (B := B) rankIn rankOut localize extend
        symbol formula η Nin Nout := by
  intro η hη Nin Nout
  exact HasNativeFactoredChartCutoff.of_atlas rankIn rankOut localize extend symbol formula
    η Nin Nout data principal

private structure NativeFactoredChartCutoffFamily {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z) where
  rankIn : Inner → ℕ
  rankOut : Inner → ℕ
  localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℂ (Fin (rankIn j))
  extend : ∀ (_k : Outer) j,
    𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z
  symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j)
  native : ∀ (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Nin Nout : SmoothFiniteComplexBundle (n := m) M),
    HasNativeFactoredChartCutoff (A := A) (B := B) rankIn rankOut localize extend
      symbol formula η Nin Nout

private abbrev NativeFactoredChartCutoffFamily.formula
    {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    {formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z}
    (_family : NativeFactoredChartCutoffFamily (A := A) (B := B)
      (Outer := Outer) (Inner := Inner) formula) := formula

private def NativeFactoredChartCutoffFamily.of_models {m : ℕ} {M Outer Inner : Type*}
    [Fintype Outer] [Fintype Inner] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    (rankIn rankOut : Inner → ℕ)
    (localize : ∀ (_k : Outer) j, A.smoothSections → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin (rankIn j)))
    (extend : ∀ (_k : Outer) j,
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin (rankOut j))) → ∀ z, Target z)
    (symbol : ∀ (_k : Outer) j, ℝ → SymbolFunction m (rankIn j) (rankOut j))
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (data : HasChartCutoffOperators (A := A) (B := B) rankIn rankOut localize extend symbol)
    (principal : HasChartPrincipalFactor (A := A) (B := B) rankIn rankOut localize extend
      symbol formula) :
    NativeFactoredChartCutoffFamily (A := A) (B := B) (Outer := Outer) (Inner := Inner) formula :=
  ⟨rankIn, rankOut, localize, extend, symbol,
    HasNativeFactoredChartCutoff.in_models rankIn rankOut localize extend symbol formula
      data principal⟩

private theorem HasAtlasVerticalApproximation.nativeSymbols
    {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    {Li : AtlasBundlePresentation A} {Lo : AtlasBundlePresentation B}
    {V : A.smoothSections →ₗ[ℂ] B.smoothSections}
    {formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z}
    {residualSupport residualValue : Index → A.smoothSections → B.smoothSections → Prop}
    {GeneratorLeft GeneratorRight : M → Type*}
    (sourceVector : ∀ z, GeneratorLeft z → GeneratorRight z → Source z)
    (data : HasAtlasVerticalApproximation Li Lo V formula residualSupport residualValue) :
    PrincipalPseudodifferentialLocalization.HasNativeLiftSymbolFamily A B sourceVector
      (fun ε z ξ u v ↦ formula ε z ξ (sourceVector z u v)) := by
  classical
  obtain ⟨_, _, Pat, pAt, _, _, _, _, _, hprincipal, hformula, _⟩ := data
  intro η hη Nin Nout Ai Ao ei eo hei hii heo hio
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  let := modelTopology (EuclideanSpace ℂ (Fin Nin.rank)) Nin.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nout.rank)) Nout.Fiber
  have native (ε : Eps) := (Pat ε).exists_native_conjugate_principalSymbol (μ := η)
    (pAt ε) (hprincipal ε) Nin Nout ei eo hei hii heo hio
  choose p P hsymbol hP hprincipalNative hindex using native
  refine ⟨⟨P, p, hprincipalNative, ?_⟩⟩
  intro ε z ξ u v
  have h := LinearMap.congr_fun (hsymbol ε z ξ) (ei.linearEquiv z (sourceVector z u v))
  change (p ε).val z ξ (ei.linearEquiv z (sourceVector z u v)) =
    eo.linearEquiv z ((pAt ε).val z ξ ((ei.linearEquiv z).symm
      (ei.linearEquiv z (sourceVector z u v)))) at h
  rw [LinearEquiv.symm_apply_apply, hformula ε z ξ] at h
  exact h

private abbrev NativeLiftSymbolFamily.symbolValue
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*} [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    {A : SmoothComplexBundleAtlas (n := m) Source} {B : SmoothComplexBundleAtlas (n := m) Target}
    {GeneratorLeft GeneratorRight : M → Type*}
    {sourceVector : ∀ z, GeneratorLeft z → GeneratorRight z → Source z}
    {value : ℝ → ∀ z : M, CotangentFiber (n := m) z → GeneratorLeft z → GeneratorRight z → Target z}
    (_data : PrincipalPseudodifferentialLocalization.HasNativeLiftSymbolFamily A B
      sourceVector value) := value

private theorem HasUniformTensorCutoffInverseBounds.of_scalar
    {m : ℕ} {M Index : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E₀ E₁ F₀ F₁ : M → Type*}
    [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [∀ x, AddCommGroup (F₀ x)] [∀ x, Module ℂ (F₀ x)]
    [∀ x, AddCommGroup (F₁ x)] [∀ x, Module ℂ (F₁ x)]
    (c₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (c₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (d₀ : ∀ x, InnerProductSpace.Core ℂ (F₀ x))
    (d₁ : ∀ x, InnerProductSpace.Core ℂ (F₁ x))
    (c : Index → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))) (L : Index → Set M)
    (pf : ℝ → ∀ x, CotangentFiber (n := m) x → E₀ x →ₗ[ℂ] E₁ x)
    (qf : ℝ → ∀ x, CotangentFiber (n := m) x → F₀ x →ₗ[ℂ] F₁ x)
    (bounds : ∀ i, ∃ ε₀ R C : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < R ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ x ∈ L i, ∀ ξ : CotangentFiber (n := m) x,
        R ≤ ‖covectorInChart (c i) x ξ‖ →
        HasReciprocalTensorLowerBound (pf ε x ξ) (qf ε x ξ) (c₀ x) (c₁ x) (d₀ x) (d₁ x)
          (C / (1 + ‖covectorInChart (c i) x ξ‖))) :
    HasUniformTensorCutoffInverseBounds c₀ c₁ d₀ d₁ c L pf qf := by
  intro i
  obtain ⟨ε₀, R, C, hε₀, hε₀One, hR, hC, hbound⟩ := bounds i
  refine ⟨ε₀, R, C, hε₀, hε₀One, hR, hC, ?_⟩
  intro ε hε x hx ξ hξ
  exact hbound ε.val ε.property.1 hε x hx ξ hξ

variable {n r : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
  (E E' : SmoothFiniteComplexBundle (n := n) B)
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Sphere" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Sphere

variable [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

open scoped Classical in
/-- A base chart partition subordinate to the actual principal cover. -/
private structure JointBasePartition where
  chartData : PairedNativePresentation E E'
  center : Fin chartData.first.size → B
  principalSupport : ∀ j,
    tsupport (chartData.first.cutoff j) ⊆ (S.trivialization (center j)).baseSet
  covers : ∀ z : Z, ∑ j : Fin chartData.first.size,
    (if z ∈ (associatedSphereTrivialization S (center j)).source ∧
        (associatedSphereTrivialization S (center j) z).1 ∈ (chartData.first.chart j).source then
      (chartData.first.chartCutoff E.Fiber j).cutoff
        (chartData.first.chart j (associatedSphereTrivialization S (center j) z).1)
    else 0) = 1

omit [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] in
private theorem jointBasePartition_nonempty : Nonempty (JointBasePartition S E E') := by
  obtain ⟨J, frame, hframe, hsupport, b, hb, _, hcover⟩ :=
    exists_associatedSphere_common_base_partition
      (n := n) (r := r) (a := E.rank) (a' := E'.rank) S E.Fiber E'.Fiber
  exact ⟨⟨⟨J, frame, hframe, hsupport⟩, b, hb, hcover⟩⟩

omit [CompactSpace B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] in
private theorem paired_verticalCutoffFactor_eq
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (partition : PairedNativePresentation E E') (b : Fin partition.first.size → B) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (N : ℕ) (Lq : Fin N → AtlasPseudodifferentialPiece A A' 1),
      verticalCutoffFactor (a := E'.rank) S E'.Fiber A σ A' σ' hA hA' partition.second b N Lq =
        verticalCutoffFactor (a := E.rank) S E.Fiber A σ A' σ' hA hA' partition.first b N Lq := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' N Lq
  funext ε z ξ
  simp only [verticalCutoffFactor, SmoothBundlePresentation.chartCutoff,
    AtlasBundlePresentation.chartCutoff, SmoothBundlePresentation.toAtlasBundlePresentation,
    PairedNativePresentation.second]
  rfl

omit [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] in
private theorem paired_horizontalCutoffFactor_eq
    (partition : PairedNativePresentation F F')
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
      (a := E.rank) (a' := E'.rank) S E.Fiber A' E'.Fiber C
      partition.second.toAtlasBundlePresentation =
    PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
      (a := E.rank) (a' := E'.rank) S E.Fiber A E'.Fiber C
      partition.first.toAtlasBundlePresentation := by
  intros
  funext ε z ξ
  simp only [PrincipalPseudodifferentialLocalization.horizontalCutoffFactor,
    PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol,
    SmoothBundlePresentation.toAtlasBundlePresentation, PairedNativePresentation.second]
  rfl

/-- The prescribed four native tensor models and the reverse graph estimate. -/
def HasNativeJointReverseBoundAtPresentation {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (Li : AtlasBundlePresentation A₀₀) : Prop :=
    ∀ (l₀₀ : ContinuousHermitianMetric (fun z ↦ A z ⊗[ℂ] D z))
      (_hl₀₀ : A₀₀.IsSmoothHermitianMetric l₀₀)
      (l₁₀ : ContinuousHermitianMetric (fun z ↦ A' z ⊗[ℂ] D z))
      (_hl₁₀ : A₁₀.IsSmoothHermitianMetric l₁₀)
      (l₀₁ : ContinuousHermitianMetric (fun z ↦ A z ⊗[ℂ] D' z))
      (_hl₀₁ : A₀₁.IsSmoothHermitianMetric l₀₁)
      (N₀₀ N₁₀ N₀₁ N₁₁ : SmoothFiniteComplexBundle (n := dimension) M)
      (k₀₀ : SmoothHermitianMetric (n := dimension) (r := N₀₀.rank) N₀₀.Fiber)
      (k₁₀ : SmoothHermitianMetric (n := dimension) (r := N₁₀.rank) N₁₀.Fiber)
      (k₀₁ : SmoothHermitianMetric (n := dimension) (r := N₀₁.rank) N₀₁.Fiber)
      (k₁₁ : SmoothHermitianMetric (n := dimension) (r := N₁₁.rank) N₁₁.Fiber)
      (η : Measure M) [IsSmoothPositiveMeasure (n := dimension) η],
      letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    ∀ (e₀₀ : Iso (fun z ↦ A z ⊗[ℂ] D z) N₀₀.Fiber)
      (he₀₀ : IsSmoothAtlasBundleMap A₀₀
        (nativeSmoothComplexBundleAtlas N₀₀.Fiber) e₀₀.toHom.linearMap)
      (hi₀₀ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₀₀.Fiber)
        A₀₀ e₀₀.symm.toHom.linearMap)
      (e₁₀ : Iso (fun z ↦ A' z ⊗[ℂ] D z) N₁₀.Fiber)
      (he₁₀ : IsSmoothAtlasBundleMap A₁₀
        (nativeSmoothComplexBundleAtlas N₁₀.Fiber) e₁₀.toHom.linearMap)
      (hi₁₀ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₁₀.Fiber)
        A₁₀ e₁₀.symm.toHom.linearMap)
      (e₀₁ : Iso (fun z ↦ A z ⊗[ℂ] D' z) N₀₁.Fiber)
      (he₀₁ : IsSmoothAtlasBundleMap A₀₁
        (nativeSmoothComplexBundleAtlas N₀₁.Fiber) e₀₁.toHom.linearMap)
      (hi₀₁ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₀₁.Fiber)
        A₀₁ e₀₁.symm.toHom.linearMap)
      (e₁₁ : Iso (fun z ↦ A' z ⊗[ℂ] D' z) N₁₁.Fiber)
      (_he₁₁ : IsSmoothAtlasBundleMap A₁₁
        (nativeSmoothComplexBundleAtlas (n := dimension) (r := N₁₁.rank) N₁₁.Fiber)
        e₁₁.toHom.linearMap)
      (_hi₁₁ : IsSmoothAtlasBundleMap
        (nativeSmoothComplexBundleAtlas (n := dimension) (r := N₁₁.rank) N₁₁.Fiber)
        A₁₁ e₁₁.symm.toHom.linearMap)
      (_hk₀₀ : ∀ z u v, k₀₀.pairing z (e₀₀.linearEquiv z u)
        (e₀₀.linearEquiv z v) = (l₀₀.toCore z).inner u v)
      (_hk₁₀ : ∀ z u v, k₁₀.pairing z (e₁₀.linearEquiv z u)
        (e₁₀.linearEquiv z v) = (l₁₀.toCore z).inner u v)
      (_hk₀₁ : ∀ z u v, k₀₁.pairing z (e₀₁.linearEquiv z u)
        (e₀₁.linearEquiv z v) = (l₀₁.toCore z).inner u v)
      (_hkPure₀₀ : ∀ z u v a b, k₀₀.pairing z (e₀₀.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₀₀.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₀ z).inner u v * (d₀ z).inner a b)
      (_hkPure₁₀ : ∀ z u v a b, k₁₀.pairing z (e₁₀.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₁₀.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₁ z).inner u v * (d₀ z).inner a b)
      (_hkPure₀₁ : ∀ z u v a b, k₀₁.pairing z (e₀₁.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₀₁.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₀ z).inner u v * (d₁ z).inner a b)
      (_hkPure₁₁ : ∀ z u v a b, k₁₁.pairing z (e₁₁.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₁₁.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₁ z).inner u v * (d₁ z).inner a b),
      let S₀₀ := (atlasSmoothSectionEquiv A₀₀
        (nativeSmoothComplexBundleAtlas N₀₀.Fiber) e₀₀ he₀₀ hi₀₀).trans
          (nativeSmoothSectionLinearEquiv N₀₀.Fiber)
      let i₀₀ := (k₀₀.smoothToL2 η).comp S₀₀.toLinearMap
      let S₁₀ := (atlasSmoothSectionEquiv A₁₀
        (nativeSmoothComplexBundleAtlas N₁₀.Fiber) e₁₀ he₁₀ hi₁₀).trans
          (nativeSmoothSectionLinearEquiv N₁₀.Fiber)
      let i₁₀ := (k₁₀.smoothToL2 η).comp S₁₀.toLinearMap
      let S₀₁ := (atlasSmoothSectionEquiv A₀₁
        (nativeSmoothComplexBundleAtlas N₀₁.Fiber) e₀₁ he₀₁ hi₀₁).trans
          (nativeSmoothSectionLinearEquiv N₀₁.Fiber)
      let i₀₁ := (k₀₁.smoothToL2 η).comp S₀₁.toLinearMap
      ∃ B : ℝ, 0 ≤ B ∧ ∀ w : A₀₀.smoothSections,
        ‖Li.smoothToSobolev 1 w‖ ≤ B *
          (‖i₀₀ w‖ + ‖i₁₀ (H w)‖ + ‖i₀₁ (V w)‖)


private def HasNativeJointReverseBoundFromFamilies {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (Li : AtlasBundlePresentation A₀₀)
    {OuterH InnerH OuterV InnerV : Type*}
    [Fintype OuterH] [Fintype InnerH] [Fintype OuterV] [Fintype InnerV]
    (rankInH rankOutH : InnerH → ℕ)
    (localizeH : ∀ (_k : OuterH) j, A₀₀.smoothSections → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℂ (Fin (rankInH j)))
    (extendH : ∀ (_k : OuterH) j,
      𝓢(EuclideanSpace ℝ (Fin dimension), EuclideanSpace ℂ (Fin (rankOutH j))) → ∀ z, A' z ⊗[ℂ] D z)
    (symbolH : ∀ (_k : OuterH) j, ℝ → SymbolFunction dimension (rankInH j) (rankOutH j))
    (rankInV rankOutV : InnerV → ℕ)
    (localizeV : ∀ (_k : OuterV) j, A₀₀.smoothSections → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℂ (Fin (rankInV j)))
    (extendV : ∀ (_k : OuterV) j,
      𝓢(EuclideanSpace ℝ (Fin dimension), EuclideanSpace ℂ (Fin (rankOutV j))) → ∀ z, A z ⊗[ℂ] D' z)
    (symbolV : ∀ (_k : OuterV) j, ℝ → SymbolFunction dimension (rankInV j) (rankOutV j))
    (pf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (qf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z) : Prop :=
    ∀ (l₀₀ : ContinuousHermitianMetric (fun z ↦ A z ⊗[ℂ] D z))
      (_hl₀₀ : A₀₀.IsSmoothHermitianMetric l₀₀)
      (l₁₀ : ContinuousHermitianMetric (fun z ↦ A' z ⊗[ℂ] D z))
      (_hl₁₀ : A₁₀.IsSmoothHermitianMetric l₁₀)
      (l₀₁ : ContinuousHermitianMetric (fun z ↦ A z ⊗[ℂ] D' z))
      (_hl₀₁ : A₀₁.IsSmoothHermitianMetric l₀₁)
      (N₀₀ N₁₀ N₀₁ N₁₁ : SmoothFiniteComplexBundle (n := dimension) M)
      (k₀₀ : SmoothHermitianMetric (n := dimension) (r := N₀₀.rank) N₀₀.Fiber)
      (k₁₀ : SmoothHermitianMetric (n := dimension) (r := N₁₀.rank) N₁₀.Fiber)
      (k₀₁ : SmoothHermitianMetric (n := dimension) (r := N₀₁.rank) N₀₁.Fiber)
      (k₁₁ : SmoothHermitianMetric (n := dimension) (r := N₁₁.rank) N₁₁.Fiber)
      (η : Measure M) [IsSmoothPositiveMeasure (n := dimension) η],
      letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    ∀ (e₀₀ : Iso (fun z ↦ A z ⊗[ℂ] D z) N₀₀.Fiber)
      (he₀₀ : IsSmoothAtlasBundleMap A₀₀
        (nativeSmoothComplexBundleAtlas N₀₀.Fiber) e₀₀.toHom.linearMap)
      (hi₀₀ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₀₀.Fiber)
        A₀₀ e₀₀.symm.toHom.linearMap)
      (e₁₀ : Iso (fun z ↦ A' z ⊗[ℂ] D z) N₁₀.Fiber)
      (he₁₀ : IsSmoothAtlasBundleMap A₁₀
        (nativeSmoothComplexBundleAtlas N₁₀.Fiber) e₁₀.toHom.linearMap)
      (hi₁₀ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₁₀.Fiber)
        A₁₀ e₁₀.symm.toHom.linearMap)
      (e₀₁ : Iso (fun z ↦ A z ⊗[ℂ] D' z) N₀₁.Fiber)
      (he₀₁ : IsSmoothAtlasBundleMap A₀₁
        (nativeSmoothComplexBundleAtlas N₀₁.Fiber) e₀₁.toHom.linearMap)
      (hi₀₁ : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N₀₁.Fiber)
        A₀₁ e₀₁.symm.toHom.linearMap)
      (e₁₁ : Iso (fun z ↦ A' z ⊗[ℂ] D' z) N₁₁.Fiber)
      (_he₁₁ : IsSmoothAtlasBundleMap A₁₁
        (nativeSmoothComplexBundleAtlas (n := dimension) (r := N₁₁.rank) N₁₁.Fiber)
        e₁₁.toHom.linearMap)
      (_hi₁₁ : IsSmoothAtlasBundleMap
        (nativeSmoothComplexBundleAtlas (n := dimension) (r := N₁₁.rank) N₁₁.Fiber)
        A₁₁ e₁₁.symm.toHom.linearMap)
      (_hk₀₀ : ∀ z u v, k₀₀.pairing z (e₀₀.linearEquiv z u)
        (e₀₀.linearEquiv z v) = (l₀₀.toCore z).inner u v)
      (_hk₁₀ : ∀ z u v, k₁₀.pairing z (e₁₀.linearEquiv z u)
        (e₁₀.linearEquiv z v) = (l₁₀.toCore z).inner u v)
      (_hk₀₁ : ∀ z u v, k₀₁.pairing z (e₀₁.linearEquiv z u)
        (e₀₁.linearEquiv z v) = (l₀₁.toCore z).inner u v)
      (_hkPure₀₀ : ∀ z u v a b, k₀₀.pairing z (e₀₀.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₀₀.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₀ z).inner u v * (d₀ z).inner a b)
      (_hkPure₁₀ : ∀ z u v a b, k₁₀.pairing z (e₁₀.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₁₀.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₁ z).inner u v * (d₀ z).inner a b)
      (_hkPure₀₁ : ∀ z u v a b, k₀₁.pairing z (e₀₁.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₀₁.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₀ z).inner u v * (d₁ z).inner a b)
      (_hkPure₁₁ : ∀ z u v a b, k₁₁.pairing z (e₁₁.linearEquiv z (u ⊗ₜ[ℂ] a))
        (e₁₁.linearEquiv z (v ⊗ₜ[ℂ] b)) = (c₁ z).inner u v * (d₁ z).inner a b),
      let S₀₀ := (atlasSmoothSectionEquiv A₀₀
        (nativeSmoothComplexBundleAtlas N₀₀.Fiber) e₀₀ he₀₀ hi₀₀).trans
          (nativeSmoothSectionLinearEquiv N₀₀.Fiber)
      let i₀₀ := (k₀₀.smoothToL2 η).comp S₀₀.toLinearMap
      let S₁₀ := (atlasSmoothSectionEquiv A₁₀
        (nativeSmoothComplexBundleAtlas N₁₀.Fiber) e₁₀ he₁₀ hi₁₀).trans
          (nativeSmoothSectionLinearEquiv N₁₀.Fiber)
      let i₁₀ := (k₁₀.smoothToL2 η).comp S₁₀.toLinearMap
      let S₀₁ := (atlasSmoothSectionEquiv A₀₁
        (nativeSmoothComplexBundleAtlas N₀₁.Fiber) e₀₁ he₀₁ hi₀₁).trans
          (nativeSmoothSectionLinearEquiv N₀₁.Fiber)
      let i₀₁ := (k₀₁.smoothToL2 η).comp S₀₁.toLinearMap
      ∀ (horizontal : NativeFactoredChartCutoff (A := A₀₀) (B := A₁₀)
          rankInH rankOutH localizeH extendH symbolH
          (fun ε z ξ ↦ TensorProduct.map (pf ε z ξ) LinearMap.id) η N₀₀ N₁₀
          e₀₀.linearEquiv e₁₀.linearEquiv S₀₀ S₁₀)
        (vertical : NativeFactoredChartCutoff (A := A₀₀) (B := A₀₁)
          rankInV rankOutV localizeV extendV symbolV
          (fun ε z ξ ↦ TensorProduct.map LinearMap.id (qf ε z ξ)) η N₀₀ N₀₁
          e₀₀.linearEquiv e₀₁.linearEquiv S₀₀ S₀₁)
        (horizontalOther : PrincipalPseudodifferentialLocalization.NativeLiftSymbolFamily
          (fun (z : M) (u : A z) (v : D' z) ↦ u ⊗ₜ[ℂ] v)
          (fun ε z ξ u v ↦ pf ε z ξ u ⊗ₜ[ℂ] v) η N₀₁ N₁₁ e₀₁.linearEquiv e₁₁.linearEquiv)
        (verticalOther : PrincipalPseudodifferentialLocalization.NativeLiftSymbolFamily
          (fun (z : M) (u : A' z) (v : D z) ↦ u ⊗ₜ[ℂ] v)
          (fun ε z ξ u v ↦ (TensorProduct.map LinearMap.id (qf ε z ξ)) (u ⊗ₜ[ℂ] v))
          η N₁₀ N₁₁ e₁₀.linearEquiv e₁₁.linearEquiv),
        HasNativeEllipticGradedFamily (μ := η) N₀₀ N₁₀ N₀₁ N₁₁ k₁₀ k₀₁ k₁₁
          horizontal.P horizontalOther.operators vertical.P verticalOther.operators →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ w : A₀₀.smoothSections,
        ‖Li.smoothToSobolev 1 w‖ ≤ B *
          (‖i₀₀ w‖ + ‖i₁₀ (H w)‖ + ‖i₀₁ (V w)‖)


private theorem HasNativeJointReverseBoundFromFamilies.of_forward {dimension : ℕ} {M : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (Li : AtlasBundlePresentation A₀₀) (Li₁ : AtlasBundlePresentation A₀₁)
    (Lo : AtlasBundlePresentation A₁₀)
    {OuterH InnerH OuterV InnerV : Type*}
    [Fintype OuterH] [Fintype InnerH] [Fintype OuterV] [Fintype InnerV]
    {rankIn rankHorizontal rankVertical : ℕ}
    {localizeH : OuterH → InnerH → A₀₀.smoothSections → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℂ (Fin rankIn)}
    {extendH : OuterH → InnerH →
      𝓢(EuclideanSpace ℝ (Fin dimension), EuclideanSpace ℂ (Fin rankHorizontal)) →
        ∀ z, A' z ⊗[ℂ] D z}
    {symbolH : OuterH → InnerH → ℝ → SymbolFunction dimension rankIn rankHorizontal}
    {localizeV : OuterV → InnerV → A₀₀.smoothSections → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℂ (Fin rankIn)}
    {extendV : OuterV → InnerV →
      𝓢(EuclideanSpace ℝ (Fin dimension), EuclideanSpace ℂ (Fin rankVertical)) → ∀ z, A z ⊗[ℂ] D' z}
    {symbolV : OuterV → InnerV → ℝ → SymbolFunction dimension rankIn rankVertical}
    (pf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (qf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    (forwardRule : HasForwardJointReverseBoundOfCharts A₀₀ A₀₁ A₁₀ H V
      localizeH extendH localizeV extendV symbolH symbolV) :
    HasNativeJointReverseBoundFromFamilies A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ H V Li
      (fun _ ↦ rankIn) (fun _ ↦ rankHorizontal) localizeH extendH symbolH
      (fun _ ↦ rankIn) (fun _ ↦ rankVertical) localizeV extendV symbolV pf qf := by
  classical
  unfold HasForwardJointReverseBoundOfCharts at forwardRule
  delta HasNativeJointReverseBoundFromFamilies
  intro l₀₀ hl₀₀ l₁₀ hl₁₀ l₀₁ hl₀₁ N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁ η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  intro e₀₀ he₀₀ hi₀₀ e₁₀ he₁₀ hi₁₀ e₀₁ he₀₁ hi₀₁ e₁₁ he₁₁ hi₁₁
    hk₀₀ hk₁₀ hk₀₁ hkPure₀₀ hkPure₁₀ hkPure₀₁ hkPure₁₁ S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁
    horizontal vertical horizontalOther verticalOther hNativeFamily
  let IH₀ := horizontal.I
  let OH₀ := horizontal.O
  have hIH₀ := horizontal.input_eq
  have hOH₀ := horizontal.output_eq
  let I0 := vertical.I
  let O0 := vertical.O
  have hI0 := vertical.input_eq
  have hO0 := vertical.output_eq
  let UHloc₀Family (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) := horizontal.U ⟨ε, hε, hε1⟩
  let UVloc₀Family (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) := vertical.U ⟨ε, hε, hε1⟩
  let nativeU₀Family (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) := horizontal.P ⟨ε, hε, hε1⟩
  let nativeV₀Family (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) := vertical.P ⟨ε, hε, hε1⟩
  let nativeU₁Family (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) := horizontalOther.operators ⟨ε, hε, hε1⟩
  let nativeV₁Family (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) := verticalOther.operators ⟨ε, hε, hε1⟩
  have hQuantizeH₀ := horizontal.quantize_eq
  have hQuantizeV₀ := vertical.quantize_eq
  have hNativeH₀ := horizontal.native_eq
  have hNativeV₀ := vertical.native_eq
  unfold HasNativeEllipticGradedFamily at hNativeFamily
  dsimp only at hNativeFamily
  let NE := hNativeFamily.choose
  have remainingOddBundle := hNativeFamily.choose_spec
  let NO := remainingOddBundle.choose
  have remainingEvenIso := remainingOddBundle.choose_spec
  let es := remainingEvenIso.choose
  have remainingOddIso := remainingEvenIso.choose_spec
  let fs := remainingOddIso.choose
  have remainingEvenFirstSmooth := remainingOddIso.choose_spec
  let hes₀ := remainingEvenFirstSmooth.choose
  have remainingEvenSecondSmooth := remainingEvenFirstSmooth.choose_spec
  let hes₁ := remainingEvenSecondSmooth.choose
  have remainingOddFirstSmooth := remainingEvenSecondSmooth.choose_spec
  let hfs₀ := remainingOddFirstSmooth.choose
  have remainingOddSecondSmooth := remainingOddFirstSmooth.choose_spec
  let hfs₁ := remainingOddSecondSmooth.choose
  have remainingEvenPresentations := remainingOddSecondSmooth.choose_spec
  let DD := remainingEvenPresentations.choose
  have remainingOddPresentations := remainingEvenPresentations.choose_spec
  let HH := remainingOddPresentations.choose
  have remainingEvenModelPresentation := remainingOddPresentations.choose_spec
  let Dplus := remainingEvenModelPresentation.choose
  have remainingOddModelPresentation := remainingEvenModelPresentation.choose_spec
  let Dminus := remainingOddModelPresentation.choose
  have remainingParameter := remainingOddModelPresentation.choose_spec
  let ε := remainingParameter.choose
  have remainingOperator := remainingParameter.choose_spec
  let K := remainingOperator.choose
  have ellipticOperatorData := remainingOperator.choose_spec
  have hKmatrix := ellipticOperatorData.1
  have hKell := ellipticOperatorData.2
  let := modelTopology (EuclideanSpace ℂ (Fin NE.rank)) NE.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NO.rank)) NO.Fiber
  let : TopologicalSpace (TotalSpace Unit (fun z : M ↦ N₀₀.Fiber z × N₁₁.Fiber z)) :=
    sumTopology (E := N₀₀.Fiber) (F := N₁₁.Fiber)
  let : TopologicalSpace (TotalSpace Unit (fun z : M ↦ N₁₀.Fiber z × N₀₁.Fiber z)) :=
    sumTopology (E := N₁₀.Fiber) (F := N₀₁.Fiber)
  let AA : Fin 2 → SmoothFiniteComplexBundle (n := dimension) M := ![N₀₀, N₁₁]
  let BB : Fin 2 → SmoothFiniteComplexBundle (n := dimension) M := ![N₁₀, N₀₁]
  -- Recover the actual finite O/U/I formulas through the same native section maps.
  have hUn (w : A₀₀.smoothSections) :
      (nativeU₀Family ε.val ε.property.1 ε.property.2).toLinearMap (S₀₀ w) =
        S₁₀ (∑ i, ∑ j, OH₀ i j
          (UHloc₀Family ε.val ε.property.1 ε.property.2 i j (IH₀ i j w))) :=
    hNativeH₀ ε w
  have hVn (w : A₀₀.smoothSections) :
      (nativeV₀Family ε.val ε.property.1 ε.property.2).toLinearMap (S₀₀ w) =
        S₀₁ (∑ i, ∑ j, O0 i j
          (UVloc₀Family ε.val ε.property.1 ε.property.2 i j (I0 i j w))) :=
    hNativeV₀ ε w
  -- The original forward graph theorem now receives its actual constructed elliptic first column.
  refine forwardRule IH₀ OH₀ hIH₀ hOH₀ I0 O0 hI0 hO0
    Li Li₁ Lo l₀₀ hl₀₀ l₀₁ hl₀₁ l₁₀ hl₁₀ AA BB k₀₀ k₀₁ k₁₀ η
    e₀₀ he₀₀ hi₀₀ e₀₁ he₀₁ hi₀₁ e₁₀ he₁₀ hi₁₀ hk₀₀ hk₀₁ hk₁₀
    ε.val ε.property.1
    (UHloc₀Family ε.val ε.property.1 ε.property.2)
    (UVloc₀Family ε.val ε.property.1 ε.property.2)
    (hQuantizeH₀ ε)
    (hQuantizeV₀ ε)
    NE NO es.linearEquiv fs.linearEquiv hes₀ hes₁ hfs₀ hfs₁
    (nativeU₀Family ε.val ε.property.1 ε.property.2)
    (nativeV₀Family ε.val ε.property.1 ε.property.2)
    ((nativeV₁Family ε.val ε.property.1 ε.property.2).metricFormalAdjoint k₁₀ k₁₁)
    ((nativeU₁Family ε.val ε.property.1 ε.property.2).metricFormalAdjoint k₀₁ k₁₁)
    DD HH Dplus Dminus K hKell hKmatrix hUn hVn

private def HasNativeJointReverseBoundFromChartFactors {dimension : ℕ} {M : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (Li : AtlasBundlePresentation A₀₀)
    {OuterH InnerH OuterV InnerV : Type*}
    [Fintype OuterH] [Fintype InnerH] [Fintype OuterV] [Fintype InnerV]
    {rankInH rankOutH : InnerH → ℕ}
    {localizeH : ∀ (_k : OuterH) j, A₀₀.smoothSections → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℂ (Fin (rankInH j))}
    {extendH : ∀ (_k : OuterH) j,
      𝓢(EuclideanSpace ℝ (Fin dimension), EuclideanSpace ℂ (Fin (rankOutH j))) → ∀ z, A' z ⊗[ℂ] D z}
    {symbolH : ∀ (_k : OuterH) j, ℝ → SymbolFunction dimension (rankInH j) (rankOutH j)}
    {rankInV rankOutV : InnerV → ℕ}
    {localizeV : ∀ (_k : OuterV) j, A₀₀.smoothSections → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℂ (Fin (rankInV j))}
    {extendV : ∀ (_k : OuterV) j,
      𝓢(EuclideanSpace ℝ (Fin dimension), EuclideanSpace ℂ (Fin (rankOutV j))) → ∀ z, A z ⊗[ℂ] D' z}
    {symbolV : ∀ (_k : OuterV) j, ℝ → SymbolFunction dimension (rankInV j) (rankOutV j)}
    (pf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (qf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    {horizontalFormula : ℝ → ∀ z : M, CotangentFiber (n := dimension) z →
      (A z ⊗[ℂ] D z) →ₗ[ℂ] (A' z ⊗[ℂ] D z)}
    {verticalFormula : ℝ → ∀ z : M, CotangentFiber (n := dimension) z →
      (A z ⊗[ℂ] D z) →ₗ[ℂ] (A z ⊗[ℂ] D' z)}
    (_horizontal : HasChartPrincipalFactor (A := A₀₀) (B := A₁₀)
      rankInH rankOutH localizeH extendH symbolH horizontalFormula)
    (_vertical : HasChartPrincipalFactor (A := A₀₀) (B := A₀₁)
      rankInV rankOutV localizeV extendV symbolV verticalFormula) : Prop :=
  HasNativeJointReverseBoundFromFamilies A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ H V Li
    rankInH rankOutH localizeH extendH symbolH rankInV rankOutV localizeV extendV symbolV pf qf

private abbrev equalityLeft {α : Sort*} {left right : α} (_h : left = right) : α := left

private abbrev equalityRight {α : Sort*} {left right : α} (_h : left = right) : α := right

private structure NativeJointReverseBoundFamilies
    {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (Li : AtlasBundlePresentation A₀₀)
    {OuterH InnerH OuterV InnerV : Type*}
    [Fintype OuterH] [Fintype InnerH] [Fintype OuterV] [Fintype InnerV]
    [∀ z, FiniteDimensional ℂ (A z)] [∀ z, FiniteDimensional ℂ (A' z)]
    [∀ z, FiniteDimensional ℂ (D z)] [∀ z, FiniteDimensional ℂ (D' z)]
    {ι : Type*} [Finite ι] where
  pf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z
  pfOther : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z
  hHorizontalFactor : pfOther = pf
  qf : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z
  qfOther : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z
  hFactor : qfOther = qf
  horizontalFormula : ℝ → ∀ z : M, CotangentFiber (n := dimension) z →
    (A z ⊗[ℂ] D z) →ₗ[ℂ] (A' z ⊗[ℂ] D z)
  horizontalFamily : NativeFactoredChartCutoffFamily (A := A₀₀) (B := A₁₀)
    (Outer := OuterH) (Inner := InnerH) horizontalFormula
  hHorizontalFormula : horizontalFormula = fun ε z ξ ↦ TensorProduct.map (pf ε z ξ) LinearMap.id
  verticalFormula : ℝ → ∀ z : M, CotangentFiber (n := dimension) z →
    (A z ⊗[ℂ] D z) →ₗ[ℂ] (A z ⊗[ℂ] D' z)
  verticalFamily : NativeFactoredChartCutoffFamily (A := A₀₀) (B := A₀₁)
    (Outer := OuterV) (Inner := InnerV) verticalFormula
  hVerticalFormula : verticalFormula = fun ε z ξ ↦ TensorProduct.map LinearMap.id (qf ε z ξ)
  symbolsH₁ : PrincipalPseudodifferentialLocalization.HasNativeLiftSymbolFamily A₀₁ A₁₁
    (fun (z : M) (u : A z) (v : D' z) ↦ u ⊗ₜ[ℂ] v)
    (fun ε z ξ u v ↦ pfOther ε z ξ u ⊗ₜ[ℂ] v)
  verticalSymbolValue : ℝ → ∀ z : M, CotangentFiber (n := dimension) z →
    A' z → D z → A' z ⊗[ℂ] D' z
  symbolsV₁ : PrincipalPseudodifferentialLocalization.HasNativeLiftSymbolFamily A₁₀ A₁₁
    (fun (z : M) (u : A' z) (v : D z) ↦ u ⊗ₜ[ℂ] v) verticalSymbolValue
  hVerticalSymbol : verticalSymbolValue =
    fun ε z ξ u v ↦ (TensorProduct.map LinearMap.id (qfOther ε z ξ)) (u ⊗ₜ[ℂ] v)
  gZ : SmoothCotangentMetric (n := dimension) (M := M)
  CC : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin dimension))
  hCC : ∀ i, CC i ∈ IsManifold.maximalAtlas (𝓡 dimension) ∞ M
  KK : ι → Set M
  hKK : ∀ i, IsCompact (KK i)
  hKKsource : ∀ i, KK i ⊆ (CC i).source
  hcover : ∀ z : M, ∃ i, z ∈ KK i
  hUniform : HasUniformTensorCutoffInverseBounds c₀ c₁ d₀ d₁ CC KK pf qf
  finish : HasNativeJointReverseBoundFromFamilies A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ H V Li
    horizontalFamily.rankIn horizontalFamily.rankOut horizontalFamily.localize
    horizontalFamily.extend
    horizontalFamily.symbol verticalFamily.rankIn verticalFamily.rankOut verticalFamily.localize
    verticalFamily.extend verticalFamily.symbol pf qf

private theorem HasNativeJointReverseBoundAtPresentation.of_cutoff_families
    {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (Li : AtlasBundlePresentation A₀₀)
    {OuterH InnerH OuterV InnerV : Type*}
    [Fintype OuterH] [Fintype InnerH] [Fintype OuterV] [Fintype InnerV]
    [∀ z, FiniteDimensional ℂ (A z)] [∀ z, FiniteDimensional ℂ (A' z)]
    [∀ z, FiniteDimensional ℂ (D z)] [∀ z, FiniteDimensional ℂ (D' z)]
    {ι : Type*} [Finite ι]
    (data : NativeJointReverseBoundFamilies
      (OuterH := OuterH) (InnerH := InnerH) (OuterV := OuterV) (InnerV := InnerV) (ι := ι)
      A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ H V Li) :
    HasNativeJointReverseBoundAtPresentation A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ H V Li := by
  obtain ⟨pf, pfOther, hHorizontalFactor, qf, qfOther, hFactor, horizontalFormula,
    horizontalFamily, hHorizontalFormula, verticalFormula, verticalFamily, hVerticalFormula,
    symbolsH₁, verticalSymbolValue, symbolsV₁, hVerticalSymbol, gZ, CC, hCC, KK,
    hKK, hKKsource, hcover, hUniform, finish⟩ := data
  subst horizontalFormula
  subst verticalFormula
  subst verticalSymbolValue
  subst pfOther
  subst qfOther
  delta HasNativeJointReverseBoundAtPresentation
  intro l₀₀ hl₀₀ l₁₀ hl₁₀ l₀₁ hl₀₁ N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁ η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  intro e₀₀ he₀₀ hi₀₀ e₁₀ he₁₀ hi₁₀ e₀₁ he₀₁ hi₀₁ e₁₁ he₁₁ hi₁₁
    hk₀₀ hk₁₀ hk₀₁ hkPure₀₀ hkPure₁₀ hkPure₀₁ hkPure₁₁ S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁
  obtain ⟨horizontal⟩ := @horizontalFamily.native η hη N₀₀ N₁₀ e₀₀ e₁₀ he₀₀ hi₀₀ he₁₀ hi₁₀
  obtain ⟨vertical⟩ := @verticalFamily.native η hη N₀₀ N₀₁ e₀₀ e₀₁ he₀₀ hi₀₀ he₀₁ hi₀₁
  obtain ⟨horizontalOther⟩ := @symbolsH₁ η hη N₀₁ N₁₁ e₀₁ e₁₁ he₀₁ hi₀₁ he₁₁ hi₁₁
  obtain ⟨verticalOther⟩ := @symbolsV₁ η hη N₁₀ N₁₁ e₁₀ e₁₁ he₁₀ hi₁₀ he₁₁ hi₁₁
  have nativeFamily := exists_native_elliptic_graded_family (μ := η) N₀₀ N₁₀ N₀₁ N₁₁ A A' D D'
    e₀₀.linearEquiv e₁₀.linearEquiv e₀₁.linearEquiv e₁₁.linearEquiv
    k₀₀ k₁₀ k₀₁ k₁₁ c₀ c₁ d₀ d₁ hkPure₀₀ hkPure₁₀ hkPure₀₁ hkPure₁₁
    horizontal.P horizontalOther.operators vertical.P verticalOther.operators
    horizontal.s horizontalOther.symbols vertical.s verticalOther.symbols
    horizontal.principal horizontalOther.principal vertical.principal verticalOther.principal pf qf
    (fun ε z ξ u v ↦ by
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using
        horizontal.value ε z ξ (u ⊗ₜ[ℂ] v)) horizontalOther.value
    (fun ε z ξ u v ↦ by
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using
        vertical.value ε z ξ (u ⊗ₜ[ℂ] v))
    (fun ε z ξ u v ↦ by
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using verticalOther.value ε z ξ u v)
    gZ CC hCC KK hKK hKKsource hcover hUniform
  exact finish l₀₀ hl₀₀ l₁₀ hl₁₀ l₀₁ hl₀₁ N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁ η
    e₀₀ he₀₀ hi₀₀ e₁₀ he₁₀ hi₁₀ e₀₁ he₀₁ hi₀₁ e₁₁ he₁₁ hi₁₁ hk₀₀ hk₁₀ hk₀₁
    hkPure₀₀ hkPure₁₀ hkPure₀₁ hkPure₁₁
    horizontal vertical horizontalOther verticalOther nativeFamily



/-- The reverse bound holds for every presentation of the original source atlas. -/
def HasNativeJointReverseBound {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M]
    [IsManifold (𝓡 dimension) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A z ⊗[ℂ] D' z))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ A' z ⊗[ℂ] D' z))]
    (A₀₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D z))
    (A₁₀ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D z))
    (A₀₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A z ⊗[ℂ] D' z))
    (A₁₁ : SmoothComplexBundleAtlas (n := dimension) (fun z ↦ A' z ⊗[ℂ] D' z))
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z))
    (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z))
    (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (H : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (V : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections) : Prop :=
  ∀ Li : AtlasBundlePresentation A₀₀,
    HasNativeJointReverseBoundAtPresentation A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ H V Li

/-- The original invariant symbol and prescribed native tensor models for the reverse bound. -/
def HasAssociatedJointReverseBound
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    have hA := σ.isSmoothAtlas_native IG hσ
    have hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
    let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
    let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
    let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
    let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
    letI : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    letI := linearModelChartedSpace split.symm Z
    letI := isManifold_linearModelChartedSpace split.symm Z
    let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
    let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
    let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
    let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
    let c₀ (z : Z) := h.toCore (πS z)
    let c₁ (z : Z) := h'.toCore (πS z)
    let d₀ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
    let d₁ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
    HasNativeJointReverseBound (dimension := n + r) (M := Z)
      (A := fun z ↦ E.Fiber (πS z)) (A' := fun z ↦ E'.Fiber (πS z))
      (D := D) (D' := D') A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
      (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
      (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA)

private def HasAssociatedHorizontalChartPrincipalFactor
    : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
        (σ : EquivariantStructure G F.Fiber)
    (_hA : σ.IsSmoothAtlas IG A)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (J : AtlasBundlePresentation A)
    (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
    (_hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (C.center k)).baseSet)
    (κ : Fin C.size → Fin J.size → Er → ℝ)
    (_hκ : ∀ k j, ContDiff ℝ ∞ (κ k j))
    (_hκK : ∀ k j, HasCompactSupport (κ k j))
    (_hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet), Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A σ hA C J Co hCo κ hκ hκK hκsupport
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI := associatedSphereChartedSpace S
  letI := linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AT := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let Kout (k : Fin C.size) (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
    ⟨J.frameIndex j, κ k j, hκ k j, hκK k j, hκsupport k j⟩
  let Din (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E.Fiber A σ hA (C.center k) (C.piece k).chart
      (C.piece k).input (fun _ ⟨x, hx, hxy⟩ ↦ C.piece_support k ⟨x, Or.inr hx, hxy⟩)
      (J.chart j) (J.chartCutoff j)
  let Dout (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E'.Fiber A σ hA (C.center k) (C.piece k).chart
      (Co k) (hCo k) (J.chart j) (Kout k j)
  let α (k : Fin C.size) := zeroExtendedSymbol Set.univ (C.piece k).output.cutoff (C.piece k).symbol
  exact HasChartPrincipalFactor (A := AT) (B := AT') (Outer := Fin C.size) (Inner := Fin J.size)
    (fun j ↦ E.rank * A.rank (J.frameIndex j)) (fun j ↦ E'.rank * A.rank (J.frameIndex j))
    (fun k j ↦ (Din k j).localizedFunction) (fun k j ↦ (Dout k j).extendedFunction)
    (fun k j ε x ξ ↦ tensorIdentitySymbolMap E.rank E'.rank (A.rank (J.frameIndex j))
      (productCutoffSymbol (α k) (κ k j) ε x ξ))
    (fun ε z ξ ↦ TensorProduct.map
      (PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
        (a := E.rank) (a' := E'.rank) S E.Fiber A E'.Fiber C J ε z ξ)
      (LinearMap.id : Module.End ℂ (D z)))

private def HasAssociatedHorizontalChartOperators
    : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
        (σ : EquivariantStructure G F.Fiber)
    (_hA : σ.IsSmoothAtlas IG A)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (J : AtlasBundlePresentation A)
    (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
    (_hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (C.center k)).baseSet)
    (κ : Fin C.size → Fin J.size → Er → ℝ)
    (_hκ : ∀ k j, ContDiff ℝ ∞ (κ k j))
    (_hκK : ∀ k j, HasCompactSupport (κ k j))
    (_hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet), Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A σ hA C J Co hCo κ hκ hκK hκsupport
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI := associatedSphereChartedSpace S
  letI := linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AT := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let Kout (k : Fin C.size) (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
    ⟨J.frameIndex j, κ k j, hκ k j, hκK k j, hκsupport k j⟩
  let Din (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E.Fiber A σ hA (C.center k) (C.piece k).chart
      (C.piece k).input (fun _ ⟨x, hx, hxy⟩ ↦ C.piece_support k ⟨x, Or.inr hx, hxy⟩)
      (J.chart j) (J.chartCutoff j)
  let Dout (k : Fin C.size) (j : Fin J.size) :=
    associatedSphereTensorChartCutoff S E'.Fiber A σ hA (C.center k) (C.piece k).chart
      (Co k) (hCo k) (J.chart j) (Kout k j)
  let α (k : Fin C.size) := zeroExtendedSymbol Set.univ (C.piece k).output.cutoff (C.piece k).symbol
  exact HasChartCutoffOperators (A := AT) (B := AT') (Outer := Fin C.size) (Inner := Fin J.size)
    (fun j ↦ E.rank * A.rank (J.frameIndex j)) (fun j ↦ E'.rank * A.rank (J.frameIndex j))
    (fun k j ↦ (Din k j).localizedFunction) (fun k j ↦ (Dout k j).extendedFunction)
    (fun k j ε x ξ ↦ tensorIdentitySymbolMap E.rank E'.rank (A.rank (J.frameIndex j))
      (productCutoffSymbol (α k) (κ k j) ε x ξ))

omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem exists_associatedHorizontalChartPrincipalFactor
    : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
        (σ : EquivariantStructure G F.Fiber)
    (hA : σ.IsSmoothAtlas IG A)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (J : AtlasBundlePresentation A)
    (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
    (hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
      (S.trivialization (C.center k)).baseSet)
    (κ : Fin C.size → Fin J.size → Er → ℝ)
    (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j))
    (hκK : ∀ k j, HasCompactSupport (κ k j))
    (hκsupport : ∀ k j, tsupport (κ k j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (_hCoF : ∀ k, (Co k).frame = (C.piece k).output.frame)
    (_hCoI : ∀ k, tsupport (Co k).cutoff ⊆
      (C.piece k).chart.symm ⁻¹' (C.piece k).input.frame.baseSet)
    (_hCoOne : ∀ k x, x ∈ tsupport (C.piece k).output.cutoff → (Co k).cutoff x = 1)
    (_hκOne : ∀ k j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ k j y = 1),
    HasAssociatedHorizontalChartPrincipalFactor S μ E E' F A σ hA C J
      Co hCo κ hκ hκK hκsupport := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A σ hA C J Co hCo κ hκ hκK hκsupport hCoF hCoI hCoOne hκOne
  delta HasAssociatedHorizontalChartPrincipalFactor
  intro πS D
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) := associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro AT AT' Kout Din Dout α
  have rawPrincipal := C.exists_horizontalCutoff_principalSymbol
    S E.Fiber A σ E'.Fiber hA J Co hCo κ hκ hκK hκsupport hCoF hCoI
  have factor := PrincipalPseudodifferentialLocalization.horizontalCutoff_sum_eq_tensorFactor
    S E.Fiber A σ E'.Fiber C hA J Co hCo hCoF hCoOne κ hκ hκK hκsupport hκOne
  exact HasChartPrincipalFactor.of_sum (A := AT) (B := AT')
    (Outer := Fin C.size) (Inner := Fin J.size)
    (fun j ↦ E.rank * A.rank (J.frameIndex j)) (fun j ↦ E'.rank * A.rank (J.frameIndex j)) _ _ _ _ _
    rawPrincipal factor

private def HasPreparedAssociatedJointReverseBound
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    have hA := σ.isSmoothAtlas_native IG hσ
    have hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
    let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
    let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
    let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
    let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
    letI : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    letI := linearModelChartedSpace split.symm Z
    letI := isManifold_linearModelChartedSpace split.symm Z
    let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
    let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
    let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
    let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
    let c₀ (z : Z) := h.toCore (πS z)
    let c₁ (z : Z) := h'.toCore (πS z)
    let d₀ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
    let d₁ (z : Z) :=
      associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
    let L₀ := sphereData.first
    let L₁ := sphereData.second
    let Bpres := baseData.chartData.first
    let Bpres' := baseData.chartData.second
    let b := baseData.center
    have hb := baseData.principalSupport
    have hb' (j : Fin Bpres'.size) :
        tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
    let JH := L₀.toAtlasBundlePresentation
    let JH' := L₁.toAtlasBundlePresentation
    let JV := Bpres
    let JV' := Bpres'
    have hJV := hb
    have hJV' := hb'
    let qa := nativeAtlasGlobalSymbol 1 qfull
    let Lq := fun j ↦ (Rq.patch j).toPiece qa
    ∀ (Li : AtlasBundlePresentation A₀₀) (_Lo : AtlasBundlePresentation A₁₀)
      (_Li₁ : AtlasBundlePresentation A₀₁) (_Lo₁ : AtlasBundlePresentation A₁₁)
      (_hregH₀ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftRegularization
        S E.Fiber A σ E'.Fiber C hA JH)
      (_hregH₁ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftNativeRegularization
        S E.Fiber A' σ' E'.Fiber C hA' JH')
      (_hreg0 : HasAssociatedSphereTensorVerticalGlobalFamilyRegularization
        (a := E.rank) S E.Fiber A σ A' σ' hA hA' QA hQA Rq.size Lq JV b hJV)
      (_hreg1 : HasAssociatedSphereVerticalAtlasApproximation
        (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq _Lo _Lo₁),
      HasNativeJointReverseBoundAtPresentation (dimension := n + r) (M := Z)
      (A := fun z ↦ E.Fiber (πS z)) (A' := fun z ↦ E'.Fiber (πS z))
      (D := D) (D' := D') A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
      (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
      (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA) Li

private def HasPreparedAssociatedJointReverseBoundAtCutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  have hA := σ.isSmoothAtlas_native IG hσ
  have hA' := σ'.isSmoothAtlas_native IG hσ'
  let QA := Q.toAtlasPseudodifferentialOperator
  have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
  let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
  let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
  let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
  letI : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  letI : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
  let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
  let c₀ (z : Z) := h.toCore (πS z)
  let c₁ (z : Z) := h'.toCore (πS z)
  let d₀ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
  let d₁ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
  let L₀ := sphereData.first
  let L₁ := sphereData.second
  let Bpres := baseData.chartData.first
  let Bpres' := baseData.chartData.second
  let b := baseData.center
  have hb := baseData.principalSupport
  have hb' (j : Fin Bpres'.size) :
      tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
  let JH := L₀.toAtlasBundlePresentation
  let JH' := L₁.toAtlasBundlePresentation
  let JV := Bpres
  let JV' := Bpres'
  have hJV := hb
  have hJV' := hb'
  let qa := nativeAtlasGlobalSymbol 1 qfull
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  exact ∀ (Li : AtlasBundlePresentation A₀₀) (Lo : AtlasBundlePresentation A₁₀)
      (Li₁ : AtlasBundlePresentation A₀₁) (Lo₁ : AtlasBundlePresentation A₁₁)
      (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
      (hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
        (S.trivialization (C.center k)).baseSet)
      (κ : Fin C.size → Fin JH.size → Er → ℝ)
      (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hκK : ∀ k j, HasCompactSupport (κ k j))
      (hκs : ∀ k j, tsupport (κ k j) ⊆ (JH.chart j).target ∩
        (JH.chart j).symm ⁻¹' (A.chart (JH.frameIndex j)).baseSet)
      (_hCoF : ∀ k, (Co k).frame = (C.piece k).output.frame)
      (_hCoI : ∀ k, tsupport (Co k).cutoff ⊆
        (C.piece k).chart.symm ⁻¹' (C.piece k).input.frame.baseSet)
      (_hCoOne : ∀ k x, x ∈ tsupport (C.piece k).output.cutoff → (Co k).cutoff x = 1)
      (_hκOne : ∀ k j y, y ∈ tsupport (JH.chartCutoff j).cutoff → κ k j y = 1),
      ∀ (_horizontalOperators : HasAssociatedHorizontalChartOperators S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (_principalH₀ : HasAssociatedHorizontalChartPrincipalFactor S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (cutoffs0 : AssociatedVerticalGlobalCutoffFamily S E.Fiber A A' Rq.size Lq JV b)
      (_cutoffBounds0 : HasAssociatedVerticalGlobalFamilyCutoffs S E.Fiber A σ A' σ' hA hA'
        QA hQA Rq.size Lq JV b hJV Li Li₁ cutoffs0)
      (_principalV₀ : HasAssociatedVerticalPrincipalFactor S E.Fiber A σ A' σ' hA hA' JV b hJV
        Rq.size Lq cutoffs0.baseCutoff cutoffs0.baseSmooth cutoffs0.baseCompact cutoffs0.baseSupport
        cutoffs0.principalSupport cutoffs0.sphereCutoff cutoffs0.sphereSmooth
        cutoffs0.sphereCompact cutoffs0.sphereSupport)
      (_hregH₁ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftNativeRegularization
        S E.Fiber A' σ' E'.Fiber C hA' JH')
      (_hreg1 : HasAssociatedSphereVerticalAtlasApproximation
        (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq Lo Lo₁),
      letI : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
      letI : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
      letI (z : Z) : FiniteDimensional ℂ (E.Fiber (πS z)) := finite_fiber (E := E.Fiber) (πS z)
      letI (z : Z) : FiniteDimensional ℂ (E'.Fiber (πS z)) := finite_fiber (E := E'.Fiber) (πS z)
      letI (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber (E := D) z
      letI (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber (E := D') z
      ∃ size : ℕ, Nonempty (NativeJointReverseBoundFamilies (dimension := n + r) (M := Z)
        (A := fun z ↦ E.Fiber (πS z)) (A' := fun z ↦ E'.Fiber (πS z))
        (D := D) (D' := D') (OuterH := Fin C.size) (InnerH := Fin JH.size)
        (OuterV := Fin JV.size) (InnerV := Fin Rq.size) (ι := Fin size)
        A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
        (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA) Li)

private def HasPreparedAssociatedJointReverseFinishAtCutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  have hA := σ.isSmoothAtlas_native IG hσ
  have hA' := σ'.isSmoothAtlas_native IG hσ'
  let QA := Q.toAtlasPseudodifferentialOperator
  have hQA := (Q.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQ
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  let T := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z
  let U := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z
  let T' := fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z
  let U' := fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z
  letI : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  letI : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  letI : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  let A₀₀ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A σ hA
  let A₁₀ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A σ hA
  let A₀₁ := associatedSphereTensorBundleAtlas (a := E.rank) S E.Fiber A' σ' hA'
  let A₁₁ := associatedSphereTensorBundleAtlas (a := E'.rank) S E'.Fiber A' σ' hA'
  let c₀ (z : Z) := h.toCore (πS z)
  let c₁ (z : Z) := h'.toCore (πS z)
  let d₀ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
  let d₁ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
  let L₀ := sphereData.first
  let L₁ := sphereData.second
  let Bpres := baseData.chartData.first
  let Bpres' := baseData.chartData.second
  let b := baseData.center
  have hb := baseData.principalSupport
  have hb' (j : Fin Bpres'.size) :
      tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
  let JH := L₀.toAtlasBundlePresentation
  let JH' := L₁.toAtlasBundlePresentation
  let JV := Bpres
  let JV' := Bpres'
  have hJV := hb
  have hJV' := hb'
  let qa := nativeAtlasGlobalSymbol 1 qfull
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  refine ∀ (Li : AtlasBundlePresentation A₀₀) (Lo : AtlasBundlePresentation A₁₀)
      (Li₁ : AtlasBundlePresentation A₀₁) (Lo₁ : AtlasBundlePresentation A₁₁)
      (Co : ∀ k : Fin C.size, BundleChartCutoff (r := E'.rank) E'.Fiber (C.piece k).chart)
      (hCo : ∀ k, (C.piece k).chart.symm '' tsupport (Co k).cutoff ⊆
        (S.trivialization (C.center k)).baseSet)
      (κ : Fin C.size → Fin JH.size → Er → ℝ)
      (hκ : ∀ k j, ContDiff ℝ ∞ (κ k j)) (hκK : ∀ k j, HasCompactSupport (κ k j))
      (hκs : ∀ k j, tsupport (κ k j) ⊆ (JH.chart j).target ∩
        (JH.chart j).symm ⁻¹' (A.chart (JH.frameIndex j)).baseSet)
      (_hCoF : ∀ k, (Co k).frame = (C.piece k).output.frame)
      (_hCoI : ∀ k, tsupport (Co k).cutoff ⊆
        (C.piece k).chart.symm ⁻¹' (C.piece k).input.frame.baseSet)
      (_hCoOne : ∀ k x, x ∈ tsupport (C.piece k).output.cutoff → (Co k).cutoff x = 1)
      (_hκOne : ∀ k j y, y ∈ tsupport (JH.chartCutoff j).cutoff → κ k j y = 1),
      ∀ (_horizontalOperators : HasAssociatedHorizontalChartOperators S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (principalH₀ : HasAssociatedHorizontalChartPrincipalFactor S μ E E' F A σ hA C JH
        Co hCo κ hκ hκK hκs)
      (cutoffs0 : AssociatedVerticalGlobalCutoffFamily S E.Fiber A A' Rq.size Lq JV b)
      (_cutoffBounds0 : HasAssociatedVerticalGlobalFamilyCutoffs S E.Fiber A σ A' σ' hA hA'
        QA hQA Rq.size Lq JV b hJV Li Li₁ cutoffs0)
      (principalV₀ : HasAssociatedVerticalPrincipalFactor S E.Fiber A σ A' σ' hA hA' JV b hJV
        Rq.size Lq cutoffs0.baseCutoff cutoffs0.baseSmooth cutoffs0.baseCompact cutoffs0.baseSupport
        cutoffs0.principalSupport cutoffs0.sphereCutoff cutoffs0.sphereSmooth
        cutoffs0.sphereCompact cutoffs0.sphereSupport)
      (_hregH₁ : PrincipalPseudodifferentialLocalization.HasHorizontalLiftNativeRegularization
        S E.Fiber A' σ' E'.Fiber C hA' JH')
      (_hreg1 : HasAssociatedSphereVerticalAtlasApproximation
        (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq Lo Lo₁), ?_
  delta HasAssociatedHorizontalChartPrincipalFactor at principalH₀
  delta HasAssociatedVerticalPrincipalFactor at principalV₀
  let pf := PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
    (a := E.rank) (a' := E'.rank) S E.Fiber A E'.Fiber C JH
  let qf := verticalCutoffFactor (a := E.rank) S E.Fiber A σ A' σ' hA hA' JV b Rq.size Lq
  exact HasNativeJointReverseBoundFromChartFactors A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
    (C.horizontalLift S E.Fiber A σ E'.Fiber hA)
    (associatedSphereTensorVerticalOperator (a := E.rank) S E.Fiber A σ hA A' σ' hA' QA hQA) Li
    pf qf principalH₀ principalV₀

private def HasAssociatedJointUniformInverseBounds
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) : Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
  have hA := σ.isSmoothAtlas_native IG hσ
  have hA' := σ'.isSmoothAtlas_native IG hσ'
  let πS := associatedBundleProjection (F := Sphere) S.toIsPrincipalBundle
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  letI (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  letI (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  letI (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  letI := linearModelChartedSpace split.symm Z
  letI := isManifold_linearModelChartedSpace split.symm Z
  let c₀ (z : Z) := h.toCore (πS z)
  let c₁ (z : Z) := h'.toCore (πS z)
  let d₀ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
  let d₁ (z : Z) :=
    associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
  let JH := sphereData.first.toAtlasBundlePresentation
  let JV := baseData.chartData.first
  let b := baseData.center
  let qa := nativeAtlasGlobalSymbol 1 qfull
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  let pfFamily := PrincipalPseudodifferentialLocalization.horizontalCutoffFactor
    (a := E.rank) (a' := E'.rank) S E.Fiber A E'.Fiber C JH
  let qfFamily := verticalCutoffFactor (a := E.rank) S E.Fiber A σ A' σ' hA hA'
    JV b Rq.size Lq
  exact ∃ (N : ℕ) (CC : Fin N → OpenPartialHomeomorph Z Enr) (KK : Fin N → Set Z),
    (∀ i, CC i ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z) ∧
    (∀ i, IsCompact (KK i)) ∧ (∀ i, KK i ⊆ (CC i).source) ∧
    (∀ z : Z, ∃ i, z ∈ KK i) ∧
    HasUniformTensorCutoffInverseBounds c₀ c₁ d₀ d₁ CC KK pfFamily qfFamily

omit [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] in
private theorem exists_associatedJointUniformInverseBounds
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasAssociatedJointUniformInverseBounds S μ E E' F F' σ σ' hσ hσ' k k'
      qfull C h h' sphereData baseData Rq := by
  delta HasAssociatedJointUniformInverseBounds
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' πS D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro c₀ c₁ d₀ d₁ JH JV b qa Lq pfFamily qfFamily
  have hJV := baseData.principalSupport
  let gB : SmoothCotangentMetric (n := n) (M := B) :=
    Classical.choice (SmoothCotangentMetric.nonempty (n := n) (M := B))
  let g : SmoothCotangentMetric (n := r) (M := Sphere) :=
    Classical.choice (SmoothCotangentMetric.nonempty (n := r) (M := Sphere))
  -- Quantitative inverse bounds use the same finite C/R(q) factors and all original metrics.
  have hFinite := exists_associatedSphereCutoffTensorSymbol_finite_inverse_bounds
    (n := n) (r := r) (d := F.rank) (e := F'.rank) (ι := Fin JV.size)
    S σ σ' E.Fiber E'.Fiber C hCell gB h h' qfull hqfixed hqfull g k k' hk hk'
    hA hA' JH Rq b JV.chart JV.chart_mem_atlas
    (fun j ↦ (JV.chartCutoff E.Fiber j).cutoff)
    (fun j ↦ (JV.chartCutoff E.Fiber j).compact_support)
    (fun j _ hx ↦ ((JV.chartCutoff E.Fiber j).support_subset hx).1)
    (fun j _ hx ↦ hJV j (JV.chartCutoff_support_subset E.Fiber j hx)) baseData.covers
  let N := hFinite.choose
  let CC := hFinite.choose_spec.choose
  let KK := hFinite.choose_spec.choose_spec.choose
  have hFiniteData := hFinite.choose_spec.choose_spec.choose_spec
  have hCC := hFiniteData.1
  have hKK := hFiniteData.2.1
  have hKKsource := hFiniteData.2.2.1
  have hcover := hFiniteData.2.2.2.1
  have hlocal := hFiniteData.2.2.2.2
  have hUniform := HasUniformTensorCutoffInverseBounds.of_scalar c₀ c₁ d₀ d₁
    CC KK pfFamily qfFamily hlocal
  exact ⟨N, CC, KK, hCC, hKK, hKKsource, hcover, hUniform⟩

private theorem associated_joint_reverse_finish_at_cutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasPreparedAssociatedJointReverseFinishAtCutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ
      qfull C h h' sphereData baseData Rq := by
  delta HasPreparedAssociatedJointReverseFinishAtCutoffs
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ L₀ L₁ Bpres Bpres' b hb hb' JH JH' JV JV' hJV hJV' qa Lq
    Li Lo Li₁ Lo₁
    Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  let Co0 (k : Fin JV.size) (j : Fin Rq.size) : BundleChartCutoff E.Fiber (JV.chart k) := {
    JV.chartCutoff E.Fiber k with
      cutoff := cutoffs0.baseCutoff k j
      smooth_cutoff := cutoffs0.baseSmooth k j
      compact_support := cutoffs0.baseCompact k j
      support_subset := cutoffs0.baseSupport k j }
  let Kov0 (i : Fin JV.size) (j : Fin Rq.size) : AtlasChartCutoff A' (Lq j).chart := {
    (Lq j).output with
      cutoff := cutoffs0.sphereCutoff i j
      smooth_cutoff := cutoffs0.sphereSmooth i j
      compact_support := cutoffs0.sphereCompact i j
      support_subset := cutoffs0.sphereSupport i j }
  have forwardRule := associated_forward_joint_reverse_bound
    S E.Fiber F σ hσ F' σ' hσ' E'.Fiber
    ν k k' Q hQ (by exact ⟨qfull, hQpr, hqfull⟩) L₁ C L₀
    Co hCoF hCo hCoOne κ hκ hκK hκs hκOne
    Rq.size JV b hJV Co0 cutoffs0.principalSupport Lq Kov0
  unfold HasAssociatedForwardJointReverseBound at forwardRule
  delta HasNativeJointReverseBoundFromChartFactors
  intro _ _
  exact HasNativeJointReverseBoundFromFamilies.of_forward A₀₀ A₁₀ A₀₁ A₁₁
    c₀ c₁ d₀ d₁ _ _ Li Li₁ Lo _ _ forwardRule

private theorem associated_joint_reverse_bound_at_cutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasPreparedAssociatedJointReverseBoundAtCutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ
      qfull C h h' sphereData baseData Rq := by
  have finishBuilder := associated_joint_reverse_finish_at_cutoffs S μ E E' F F' σ σ' hσ hσ' ν k k'
    Q hQ qfull hQpr hqfull C h h' sphereData baseData Rq
  have uniformBounds := exists_associatedJointUniformInverseBounds S μ E E' F F' σ σ'
    hσ hσ' k k' hk hk' qfull hqfixed hqfull C hCell h h' sphereData baseData Rq
  unfold HasAssociatedJointUniformInverseBounds at uniformBounds
  let N := uniformBounds.choose
  have coverData := uniformBounds.choose_spec
  let CC := coverData.choose
  have compactSets := coverData.choose_spec
  let KK := compactSets.choose
  have hypotheses := compactSets.choose_spec
  have hCC := hypotheses.1
  have hKK := hypotheses.2.1
  have hKKsource := hypotheses.2.2.1
  have hcover := hypotheses.2.2.2.1
  have hUniform := hypotheses.2.2.2.2
  have factorEquality := paired_verticalCutoffFactor_eq S E E' F F' σ σ'
    baseData.chartData baseData.center
  have horizontalEquality := paired_horizontalCutoffFactor_eq S μ E E' F F' sphereData C
  delta HasPreparedAssociatedJointReverseBoundAtCutoffs
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ L₀ L₁ Bpres Bpres' b hb hb' JH JH' JV JV' hJV hJV' qa Lq
    Li Lo Li₁ Lo₁
    Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  have finish := finishBuilder Li Lo Li₁ Lo₁ Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  have hfactor := factorEquality A A' hA hA' Rq.size Lq
  delta HasAssociatedSphereVerticalAtlasApproximation at hreg1
  have symbolsV₁ := HasAtlasVerticalApproximation.nativeSymbols
    (A := A₁₀) (B := A₁₁) (fun (z : Z) (u : E'.Fiber (πS z)) (v : D z) ↦ u ⊗ₜ[ℂ] v) hreg1
  let actualVerticalValue := NativeLiftSymbolFamily.symbolValue symbolsV₁
  have symbolsH₁ := PrincipalPseudodifferentialLocalization.HasNativeLiftInAtlas.symbols
    A₀₁ A₁₁ Li₁ Lo₁ _ _ _ (hregH₁ Li₁ Lo₁)
  have verticalOperators₀ := verticalCutoffOperators Li Li₁ _ _ _ _ _ _ _ _ _ _ _
    cutoffBounds0.2.2.2
  delta HasAssociatedHorizontalChartOperators at horizontalOperators
  delta HasAssociatedHorizontalChartPrincipalFactor at principalH₀
  let horizontalNative := NativeFactoredChartCutoffFamily.of_models
    (A := A₀₀) (B := A₁₀) _ _ _ _ _ _ horizontalOperators principalH₀
  let actualHorizontalFormula := NativeFactoredChartCutoffFamily.formula horizontalNative
  delta HasAssociatedVerticalPrincipalFactor at principalV₀
  let verticalNative := NativeFactoredChartCutoffFamily.of_models
    (A := A₀₀) (B := A₀₁) _ _ _ _ _ _ verticalOperators₀ principalV₀
  let actualVerticalFormula := NativeFactoredChartCutoffFamily.formula verticalNative
  let gZ : SmoothCotangentMetric (n := n + r) (M := Z) :=
    Classical.choice (SmoothCotangentMetric.nonempty (n := n + r) (M := Z))
  let : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
  let : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
  let (z : Z) : FiniteDimensional ℂ (E.Fiber (πS z)) := finite_fiber (E := E.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (E'.Fiber (πS z)) := finite_fiber (E := E'.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber (E := D) z
  let (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber (E := D') z
  let pf := equalityRight horizontalEquality
  let pfOther := equalityLeft horizontalEquality
  let qf := equalityRight hfactor
  let qfOther := equalityLeft hfactor
  refine ⟨N, ⟨?_⟩⟩
  refine {
    pf := pf,
    pfOther := pfOther,
    hHorizontalFactor := horizontalEquality,
    qf := qf,
    qfOther := qfOther,
    hFactor := hfactor,
    horizontalFormula := actualHorizontalFormula,
    horizontalFamily := horizontalNative,
    hHorizontalFormula := ?_,
    verticalFormula := actualVerticalFormula,
    verticalFamily := verticalNative,
    hVerticalFormula := ?_,
    symbolsH₁ := symbolsH₁,
    verticalSymbolValue := actualVerticalValue,
    symbolsV₁ := symbolsV₁,
    hVerticalSymbol := ?_,
    gZ := gZ,
    CC := CC,
    hCC := hCC,
    KK := KK,
    hKK := hKK,
    hKKsource := hKKsource,
    hcover := hcover,
    hUniform := hUniform,
    finish := ?_
  }
  · funext ε z ξ
    rfl
  · funext ε z ξ
    rfl
  · funext ε z ξ u v
    rfl
  · unfold HasNativeJointReverseBoundFromChartFactors at finish
    exact finish



private theorem associated_joint_reverse_bound_of_cutoffs
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasPreparedAssociatedJointReverseBound S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ
      qfull C h h' sphereData baseData Rq := by
  delta HasPreparedAssociatedJointReverseBound
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁ L₀ L₁ Bpres Bpres' b hb hb' JH JH' JV JV' hJV hJV' qa Lq
    Li Lo Li₁ Lo₁
    hregH₀ hregH₁ hreg0 hreg1
  obtain ⟨Co, hCo, κ, hκ, hκK, hκs, hCoF, hCoI, hCoOne, hκOne, hio⟩ := hregH₀ Li Lo
  have horizontalOperators := horizontalCutoffOperators Li Lo _ _ _ _ _ _ hio
  -- The first-column chart data retain the original cutoffs and raw quantizations.
  have cutoffData0 := hreg0 Li Li₁
  let cutoffs0 := cutoffData0.choose
  have cutoffBounds0 := cutoffData0.choose_spec
  have principalH₀ := exists_associatedHorizontalChartPrincipalFactor S μ E E' F
    A σ hA C JH Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
  have principalV₀ := exists_associatedVerticalPrincipalFactor
    (a := E.rank) S E.Fiber A σ A' σ' hA hA' JV b hJV Rq.size Lq
    cutoffs0.baseCutoff cutoffs0.baseSmooth cutoffs0.baseCompact cutoffs0.baseSupport
    cutoffs0.principalSupport cutoffs0.sphereCutoff cutoffs0.sphereSmooth
    cutoffs0.sphereCompact cutoffs0.sphereSupport cutoffBounds0.2.2.1
    cutoffBounds0.1 cutoffBounds0.2.1
  have prepared := associated_joint_reverse_bound_at_cutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' hk hk'
    Q hQ qfull hQpr hqfixed hqfull C hCell h h' sphereData baseData Rq
    Li Lo Li₁ Lo₁ Co hCo κ hκ hκK hκs hCoF hCoI hCoOne hκOne
    horizontalOperators principalH₀ cutoffs0 cutoffBounds0 principalV₀ hregH₁ hreg1
  let : IsFiniteRank D := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ
  let : IsFiniteRank D' := isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'
  let (z : Z) : FiniteDimensional ℂ (E.Fiber (πS z)) := finite_fiber (E := E.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (E'.Fiber (πS z)) := finite_fiber (E := E'.Fiber) (πS z)
  let (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber (E := D) z
  let (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber (E := D') z
  have data := prepared
  let size := data.choose
  apply HasNativeJointReverseBoundAtPresentation.of_cutoff_families
    (OuterH := Fin C.size) (InnerH := Fin JH.size) (OuterV := Fin JV.size) (InnerV := Fin Rq.size)
    (ι := Fin size)
  exact Classical.choice data.choose_spec


private theorem associated_joint_reverse_bound_of_presentations
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
    (sphereData : PairedNativePresentation F F') (baseData : JointBasePartition S E E')
    (Rq : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      AtlasQuantizationPresentation (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
        (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber)) :
    HasAssociatedJointReverseBound S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ C h h' := by
  delta HasAssociatedJointReverseBound
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA hQA πS D D'
  -- Use the descended fiber algebraic structures when forming the Hom sums.
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro T U T' U'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E.Fiber) (F := D')
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E'.Fiber) (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  intro A₀₀ A₁₀ A₀₁ A₁₁ c₀ c₁ d₀ d₁
  let L₀ := sphereData.first
  let L₁ := sphereData.second
  let Bpres := baseData.chartData.first
  let Bpres' := baseData.chartData.second
  let b := baseData.center
  have hb := baseData.principalSupport
  have hb' (j : Fin Bpres'.size) :
      tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b j)).baseSet := hb j
  -- Select the actual component domains once, then retain every original cutoff-row witness.
  let Lo : AtlasBundlePresentation A₁₀ :=
    Classical.choice (nonempty_atlasBundlePresentation A₁₀)
  let Li₁ : AtlasBundlePresentation A₀₁ :=
    Classical.choice (nonempty_atlasBundlePresentation A₀₁)
  let Lo₁ : AtlasBundlePresentation A₁₁ :=
    Classical.choice (nonempty_atlasBundlePresentation A₁₁)
  let JH := L₀.toAtlasBundlePresentation
  let JH' := L₁.toAtlasBundlePresentation
  let JV := Bpres
  let JV' := Bpres'
  have hJV := hb
  have hJV' := hb'
  let qa := nativeAtlasGlobalSymbol 1 qfull
  delta HasNativeJointReverseBound
  intro Li
  have hregH₀ := C.exists_horizontalLift_regularization S E.Fiber A σ E'.Fiber hA JH
  have hregH₁ := C.exists_horizontalLift_native_regularization
    S E.Fiber A' σ' E'.Fiber hA' JH'
  let Lq := fun j ↦ (Rq.patch j).toPiece qa
  have hreg0 := exists_associatedSphereTensorVerticalGlobalFamily_regularization
    (a := E.rank) S E.Fiber A σ A' σ' hA hA' QA hQA Rq.size Lq JV b hJV
  have hreg1 := exists_associatedSphereTensorVertical_atlas_approximation
    (a := E'.rank) S E'.Fiber F F' σ σ' hσ hσ' JV' b hJV' QA hQA Rq.size Lq Lo Lo₁
  exact associated_joint_reverse_bound_of_cutoffs S μ E E' F F' σ σ' hσ hσ' ν k k' hk hk'
    Q hQ qfull hQpr hqfixed hqfull C hCell h h' sphereData baseData Rq Li Lo Li₁ Lo₁
    hregH₀ hregH₁ hreg0 hreg1


/-- The original operators and specified invariant full symbol control their joint domain. -/
theorem associated_joint_reverse_bound_of_invariant_full_symbol
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (ν : Measure Sphere) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Sphere) (u v : F.Fiber y),
        k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Sphere) (u v : F'.Fiber y),
        k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hQpr : Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull)
    (hqfixed : ∀ g : G, equivariantGlobalSymbolLinearMap
      (n := r) (r := F.rank) (q := F'.rank) IG σ σ' g qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1 qfull.val)
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
    (h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber) :
    HasAssociatedJointReverseBound S μ E E' F F' σ σ' hσ hσ' ν k k' Q hQ C h h' := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let sphereData := Classical.choice (pairedNativePresentation_nonempty F F')
  let baseData := Classical.choice (jointBasePartition_nonempty S E E')
  let Rq := Classical.choice (nonempty_atlasQuantizationPresentation
    (nativeSmoothComplexBundleAtlas (n := r) F.Fiber)
    (nativeSmoothComplexBundleAtlas (n := r) F'.Fiber))
  exact associated_joint_reverse_bound_of_presentations S μ E E' F F' σ σ' hσ hσ' ν
    k k' hk hk' Q hQ qfull hQpr hqfixed hqfull C hCell h h' sphereData baseData Rq

end AtiyahSinger
