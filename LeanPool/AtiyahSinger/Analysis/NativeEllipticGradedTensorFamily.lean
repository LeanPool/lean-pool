/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.NativeGradedTensorFamily
public import LeanPool.AtiyahSinger.Analysis.NativeTensorMetricEllipticity

/-!
# An elliptic member of a native graded tensor family

A common finite-cover inverse estimate for the reciprocal tensor factors
selects an elliptic graded operator with the prescribed four native corners.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff TensorProduct Topology

attribute [local instance] sumTopology

/-- Local inverse estimates uniform over all metric adjoints of the cutoff factors. -/
def HasUniformTensorCutoffInverseBounds {n : ℕ} {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {E₀ E₁ F₀ F₁ : M → Type*}
    [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    [∀ x, AddCommGroup (F₀ x)] [∀ x, Module ℂ (F₀ x)]
    [∀ x, AddCommGroup (F₁ x)] [∀ x, Module ℂ (F₁ x)]
    (c₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (c₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (d₀ : ∀ x, InnerProductSpace.Core ℂ (F₀ x))
    (d₁ : ∀ x, InnerProductSpace.Core ℂ (F₁ x))
    (c : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (L : ι → Set M)
    (pf : ℝ → ∀ x, CotangentFiber (n := n) x → E₀ x →ₗ[ℂ] E₁ x)
    (qf : ℝ → ∀ x, CotangentFiber (n := n) x → F₀ x →ₗ[ℂ] F₁ x) : Prop :=
    ∀ i, ∃ ε₀ R C : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < R ∧ 0 ≤ C ∧
      ∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}, ε.val ≤ ε₀ →
        ∀ x ∈ L i, ∀ ξ : CotangentFiber (n := n) x,
        R ≤ ‖covectorInChart (c i) x ξ‖ →
        ∀ (pi : E₁ x →ₗ[ℂ] E₀ x) (qi : F₁ x →ₗ[ℂ] F₀ x),
        (∀ u v, (c₁ x).inner (pf ε.val x ξ u) v = (c₀ x).inner u (pi v)) →
        (∀ u v, (d₁ x).inner (qf ε.val x ξ u) v = (d₀ x).inner u (qi v)) →
        letI : InnerProductSpace.Core ℂ (E₀ x) := c₀ x
        letI : InnerProductSpace.Core ℂ (E₁ x) := c₁ x
        letI : InnerProductSpace.Core ℂ (F₀ x) := d₀ x
        letI : InnerProductSpace.Core ℂ (F₁ x) := d₁ x
        letI : NormedAddCommGroup (E₀ x) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        letI : NormedAddCommGroup (E₁ x) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        letI : NormedAddCommGroup (F₀ x) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        letI : NormedAddCommGroup (F₁ x) :=
          InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
        letI : InnerProductSpace ℂ (E₀ x) := InnerProductSpace.ofCore
          (inferInstance : PreInnerProductSpace.Core ℂ _)
        letI : InnerProductSpace ℂ (E₁ x) := InnerProductSpace.ofCore
          (inferInstance : PreInnerProductSpace.Core ℂ _)
        letI : InnerProductSpace ℂ (F₀ x) := InnerProductSpace.ofCore
          (inferInstance : PreInnerProductSpace.Core ℂ _)
        letI : InnerProductSpace ℂ (F₁ x) := InnerProductSpace.ofCore
          (inferInstance : PreInnerProductSpace.Core ℂ _)
        let T := reciprocalTensorSymbol (pf ε.val x ξ) pi
          (qf ε.val x ξ) qi
        Function.Bijective T ∧ ∀ u,
          ‖u‖ ≤ (C / (1 + ‖covectorInChart (c i) x ξ‖)) * ‖T u‖

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
  (N₀₀ N₁₀ N₀₁ N₁₁ : SmoothFiniteComplexBundle (n := n) M)
  (E₀ E₁ F₀ F₁ : M → Type*)
  [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, AddCommGroup (F₀ x)] [∀ x, Module ℂ (F₀ x)]
  [∀ x, AddCommGroup (F₁ x)] [∀ x, Module ℂ (F₁ x)]
  [∀ x, FiniteDimensional ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₁ x)]
  [∀ x, FiniteDimensional ℂ (F₀ x)] [∀ x, FiniteDimensional ℂ (F₁ x)]

/-- An elliptic operator assembled from one member of the prescribed four cutoff families. -/
def HasNativeEllipticGradedFamily
    (k₁₀ : SmoothHermitianMetric (n := n) (r := N₁₀.rank) N₁₀.Fiber)
    (k₀₁ : SmoothHermitianMetric (n := n) (r := N₀₁.rank) N₀₁.Fiber)
    (k₁₁ : SmoothHermitianMetric (n := n) (r := N₁₁.rank) N₁₁.Fiber)
    (U₀Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₀₀.rank) (q := N₁₀.rank)
      N₀₀.Fiber N₁₀.Fiber μ 1)
    (U₁Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₀₁.rank) (q := N₁₁.rank)
      N₀₁.Fiber N₁₁.Fiber μ 1)
    (V₀Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₀₀.rank) (q := N₀₁.rank)
      N₀₀.Fiber N₀₁.Fiber μ 1)
    (V₁Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₁₀.rank) (q := N₁₁.rank)
      N₁₀.Fiber N₁₁.Fiber μ 1)
    : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    ∃ (Nplus Nminus : SmoothFiniteComplexBundle (n := n) M),
      letI := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
      ∃ (ePlus : Iso (N₀₀.Fiber ×ᵇ N₁₁.Fiber) Nplus.Fiber)
        (eMinus : Iso (N₁₀.Fiber ×ᵇ N₀₁.Fiber) Nminus.Fiber)
        (hPlus₀ : IsSmoothBundleMap (n := n) (r := N₀₀.rank) (q := Nplus.rank)
          (fun z ↦ (ePlus.linearEquiv z).toLinearMap.comp
            (LinearMap.inl ℂ (N₀₀.Fiber z) (N₁₁.Fiber z))))
        (hPlus₁ : IsSmoothBundleMap (n := n) (r := N₁₁.rank) (q := Nplus.rank)
          (fun z ↦ (ePlus.linearEquiv z).toLinearMap.comp
            (LinearMap.inr ℂ (N₀₀.Fiber z) (N₁₁.Fiber z))))
        (hMinus₀ : IsSmoothBundleMap (n := n) (r := N₁₀.rank) (q := Nminus.rank)
          (fun z ↦ (eMinus.linearEquiv z).toLinearMap.comp
            (LinearMap.inl ℂ (N₁₀.Fiber z) (N₀₁.Fiber z))))
        (hMinus₁ : IsSmoothBundleMap (n := n) (r := N₀₁.rank) (q := Nminus.rank)
          (fun z ↦ (eMinus.linearEquiv z).toLinearMap.comp
            (LinearMap.inr ℂ (N₁₀.Fiber z) (N₀₁.Fiber z)))),
        let AA : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₀₀, N₁₁]
        let BB : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₁₀, N₀₁]
        ∃ (_DD : ∀ i, SmoothBundlePresentation (n := n) (r := (AA i).rank) (AA i).Fiber)
          (_HH : ∀ i, SmoothBundlePresentation (n := n) (r := (BB i).rank) (BB i).Fiber)
          (_Dplus : SmoothBundlePresentation (n := n) (r := Nplus.rank) Nplus.Fiber)
          (_Dminus : SmoothBundlePresentation (n := n) (r := Nminus.rank) Nminus.Fiber)
          (t : {ε : ℝ // 0 < ε ∧ ε ≤ 1}),
        let U₀ := U₀Family t
        let U₁ := U₁Family t
        let V₀ := V₀Family t
        let V₁op := V₁Family t
        let Φ := smoothSectionSumEquiv ePlus.linearEquiv hPlus₀ hPlus₁
        let Ψ := smoothSectionSumEquiv eMinus.linearEquiv hMinus₀ hMinus₁
        ∃ K : PseudodifferentialOperator (n := n)
            (r := Nplus.rank) (q := Nminus.rank) Nplus.Fiber Nminus.Fiber μ 1,
          (∀ u v, K.toLinearMap (Φ (u, v)) =
            Ψ (U₀.toLinearMap u - (V₁op.metricFormalAdjoint k₁₀ k₁₁).toLinearMap v,
              V₀.toLinearMap u + (U₁.metricFormalAdjoint k₀₁ k₁₁).toLinearMap v)) ∧
          K.IsElliptic

/-- The prescribed native symbols determine an elliptic member of their graded cutoff family. -/
theorem exists_native_elliptic_graded_family {ι : Type*} [Finite ι]
    (e₀₀ : ∀ x, (E₀ x ⊗[ℂ] F₀ x) ≃ₗ[ℂ] N₀₀.Fiber x)
    (e₁₀ : ∀ x, (E₁ x ⊗[ℂ] F₀ x) ≃ₗ[ℂ] N₁₀.Fiber x)
    (e₀₁ : ∀ x, (E₀ x ⊗[ℂ] F₁ x) ≃ₗ[ℂ] N₀₁.Fiber x)
    (e₁₁ : ∀ x, (E₁ x ⊗[ℂ] F₁ x) ≃ₗ[ℂ] N₁₁.Fiber x)
    (k₀₀ : SmoothHermitianMetric (n := n) (r := N₀₀.rank) N₀₀.Fiber)
    (k₁₀ : SmoothHermitianMetric (n := n) (r := N₁₀.rank) N₁₀.Fiber)
    (k₀₁ : SmoothHermitianMetric (n := n) (r := N₀₁.rank) N₀₁.Fiber)
    (k₁₁ : SmoothHermitianMetric (n := n) (r := N₁₁.rank) N₁₁.Fiber)
    (c₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
    (c₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
    (d₀ : ∀ x, InnerProductSpace.Core ℂ (F₀ x))
    (d₁ : ∀ x, InnerProductSpace.Core ℂ (F₁ x))
    (hk₀₀ : ∀ x u v a b, k₀₀.pairing x (e₀₀ x (u ⊗ₜ[ℂ] a))
      (e₀₀ x (v ⊗ₜ[ℂ] b)) = (c₀ x).inner u v * (d₀ x).inner a b)
    (hk₁₀ : ∀ x u v a b, k₁₀.pairing x (e₁₀ x (u ⊗ₜ[ℂ] a))
      (e₁₀ x (v ⊗ₜ[ℂ] b)) = (c₁ x).inner u v * (d₀ x).inner a b)
    (hk₀₁ : ∀ x u v a b, k₀₁.pairing x (e₀₁ x (u ⊗ₜ[ℂ] a))
      (e₀₁ x (v ⊗ₜ[ℂ] b)) = (c₀ x).inner u v * (d₁ x).inner a b)
    (hk₁₁ : ∀ x u v a b, k₁₁.pairing x (e₁₁ x (u ⊗ₜ[ℂ] a))
      (e₁₁ x (v ⊗ₜ[ℂ] b)) = (c₁ x).inner u v * (d₁ x).inner a b)
    (U₀Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₀₀.rank) (q := N₁₀.rank)
      N₀₀.Fiber N₁₀.Fiber μ 1)
    (U₁Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₀₁.rank) (q := N₁₁.rank)
      N₀₁.Fiber N₁₁.Fiber μ 1)
    (V₀Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₀₀.rank) (q := N₀₁.rank)
      N₀₀.Fiber N₀₁.Fiber μ 1)
    (V₁Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      PseudodifferentialOperator (n := n) (r := N₁₀.rank) (q := N₁₁.rank)
      N₁₀.Fiber N₁₁.Fiber μ 1)
    (a₀Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      globalSymbolSpace (n := n) (r := N₀₀.rank) (q := N₁₀.rank)
      N₀₀.Fiber N₁₀.Fiber 1)
    (a₁Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      globalSymbolSpace (n := n) (r := N₀₁.rank) (q := N₁₁.rank)
      N₀₁.Fiber N₁₁.Fiber 1)
    (b₀Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      globalSymbolSpace (n := n) (r := N₀₀.rank) (q := N₀₁.rank)
      N₀₀.Fiber N₀₁.Fiber 1)
    (b₁Family : {ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      globalSymbolSpace (n := n) (r := N₁₀.rank) (q := N₁₁.rank)
      N₁₀.Fiber N₁₁.Fiber 1)
    (ha₀ : ∀ t, (U₀Family t).principalSymbol =
      globalPrincipalSymbolClass N₀₀.Fiber N₁₀.Fiber 1 (a₀Family t))
    (ha₁ : ∀ t, (U₁Family t).principalSymbol =
      globalPrincipalSymbolClass N₀₁.Fiber N₁₁.Fiber 1 (a₁Family t))
    (hb₀ : ∀ t, (V₀Family t).principalSymbol =
      globalPrincipalSymbolClass N₀₀.Fiber N₀₁.Fiber 1 (b₀Family t))
    (hb₁ : ∀ t, (V₁Family t).principalSymbol =
      globalPrincipalSymbolClass N₁₀.Fiber N₁₁.Fiber 1 (b₁Family t))
    (pfFamily : ℝ → ∀ x, CotangentFiber (n := n) x → E₀ x →ₗ[ℂ] E₁ x)
    (qfFamily : ℝ → ∀ x, CotangentFiber (n := n) x → F₀ x →ₗ[ℂ] F₁ x)
    (ha₀tensor : ∀ t x ξ u v, (a₀Family t).val x ξ (e₀₀ x (u ⊗ₜ[ℂ] v)) =
      e₁₀ x (pfFamily t.val x ξ u ⊗ₜ[ℂ] v))
    (ha₁tensor : ∀ t x ξ u v, (a₁Family t).val x ξ (e₀₁ x (u ⊗ₜ[ℂ] v)) =
      e₁₁ x (pfFamily t.val x ξ u ⊗ₜ[ℂ] v))
    (hb₀tensor : ∀ t x ξ u v, (b₀Family t).val x ξ (e₀₀ x (u ⊗ₜ[ℂ] v)) =
      e₀₁ x (u ⊗ₜ[ℂ] qfFamily t.val x ξ v))
    (hb₁tensor : ∀ t x ξ u v, (b₁Family t).val x ξ (e₁₀ x (u ⊗ₜ[ℂ] v)) =
      e₁₁ x (u ⊗ₜ[ℂ] qfFamily t.val x ξ v))
    (g : SmoothCotangentMetric (n := n) (M := M))
    (c : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M)
    (L : ι → Set M) (hL : ∀ i, IsCompact (L i))
    (hLc : ∀ i, L i ⊆ (c i).source) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hlocal : HasUniformTensorCutoffInverseBounds c₀ c₁ d₀ d₁ c L pfFamily qfFamily) :
    HasNativeEllipticGradedFamily N₀₀ N₁₀ N₀₁ N₁₁ k₁₀ k₀₁ k₁₁
      U₀Family U₁Family V₀Family V₁Family := by
  delta HasNativeEllipticGradedFamily
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  have families := exists_native_graded_family_of_tensor_symbols (ι := {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    N₀₀ N₁₀ N₀₁ N₁₁ E₀ E₁ F₀ F₁ e₀₀ e₁₀ e₀₁ e₁₁ k₀₀ k₁₀ k₀₁ k₁₁ c₀ c₁ d₀ d₁
    hk₁₀ hk₀₁ hk₁₁ U₀Family U₁Family V₀Family V₁Family a₀Family a₁Family b₀Family b₁Family
    ha₀ ha₁ hb₀ hb₁ (fun ε ↦ pfFamily ε.val) (fun ε ↦ qfFamily ε.val)
    ha₀tensor ha₁tensor hb₀tensor hb₁tensor
  obtain ⟨NE, NO, _, _, sums⟩ := families
  let := modelTopology (EuclideanSpace ℂ (Fin NE.rank)) NE.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NO.rank)) NO.Fiber
  obtain ⟨es, fs, hes₀, hes₁, hfs₀, hfs₁, kPlus, kMinus, hkPlus, hkMinus, family⟩ := sums
  let AA : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₀₀, N₁₁]
  let BB : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₁₀, N₀₁]
  let DD (i : Fin 2) := Classical.choice
    (nonempty_smoothBundlePresentation (n := n) (r := (AA i).rank) (AA i).Fiber)
  let HH (i : Fin 2) := Classical.choice
    (nonempty_smoothBundlePresentation (n := n) (r := (BB i).rank) (BB i).Fiber)
  let Dplus : SmoothBundlePresentation (n := n) (r := NE.rank) NE.Fiber :=
    Classical.choice (nonempty_smoothBundlePresentation NE.Fiber)
  let Dminus : SmoothBundlePresentation (n := n) (r := NO.rank) NO.Fiber :=
    Classical.choice (nonempty_smoothBundlePresentation NO.Fiber)
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  have data (ε : Eps) := family DD HH Dplus Dminus ε
  let K (ε : Eps) := (data ε).choose
  have hmatrix (ε : Eps) := (data ε).choose_spec.1
  have symbols (ε : Eps) := (data ε).choose_spec.2.2.2
  let pi (ε : Eps) := (symbols ε).choose
  let qi (ε : Eps) := (symbols ε).choose_spec.choose
  have hpi (ε : Eps) := (symbols ε).choose_spec.choose_spec.1
  have hqi (ε : Eps) := (symbols ε).choose_spec.choose_spec.2.1
  have symbolData (ε : Eps) := (symbols ε).choose_spec.choose_spec.2.2
  let qK (ε : Eps) := (symbolData ε).choose
  have hclass (ε : Eps) := (symbolData ε).choose_spec.1
  have hformula (ε : Eps) := (symbolData ε).choose_spec.2
  have ellipticity := exists_isEllipticFullGlobalSymbol_of_tensor_inverse_bounds
    N₀₀ N₁₀ N₀₁ N₁₁ NE NO E₀ E₁ F₀ F₁ e₀₀ e₁₀ e₀₁ e₁₁
    k₀₀ k₁₀ k₀₁ k₁₁ c₀ c₁ d₀ d₁ hk₀₀ hk₁₀ hk₀₁ hk₁₁
    es.linearEquiv fs.linearEquiv kPlus kMinus hkPlus hkMinus g c hc L hL hLc hcover
    pfFamily qfFamily pi qi (fun ε ↦ (qK ε).val) hformula
  obtain ⟨ε₀, hε₀, hε₀one, hfull⟩ := ellipticity (by
    intro i
    obtain ⟨δ, R, C, hδ, hδone, hR, hC, hbound⟩ := hlocal i
    exact ⟨δ, R, C, hδ, hδone, hR, hC, fun ε hε x hx ξ hξ ↦
      hbound ε hε x hx ξ hξ (pi ε x ξ) (qi ε x ξ) (hpi ε x ξ) (hqi ε x ξ)⟩)
  let ε : Eps := ⟨ε₀, hε₀, hε₀one⟩
  exact ⟨NE, NO, es, fs, hes₀, hes₁, hfs₀, hfs₁, DD, HH, Dplus, Dminus, ε, K ε, hmatrix ε,
    qK ε, hclass ε, hfull ε le_rfl⟩

end AtiyahSinger
