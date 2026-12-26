/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantHomogeneousAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.EquivariantIndexOperations
import LeanPool.AtiyahSinger.Analysis.EquivariantNativeSumL2
public import LeanPool.AtiyahSinger.Analysis.HomogeneousSymbolOperatorComposition
public import LeanPool.AtiyahSinger.Analysis.SmoothBundleMapPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.SmoothBundleSumDecomposition
public import LeanPool.AtiyahSinger.Analysis.ZeroOrderBundleMap
public import LeanPool.AtiyahSinger.Topology.EquivariantVectorBundle

/-!
# Additivity of the canonical equivariant homogeneous symbol index

Public module ID: M0594.

The direct sum is specified by two original continuous bundle isomorphisms
from the existing product-fiber bundles, with their existing sum topologies.
Smoothness is expressed by the four actual inclusion maps between the six
original modeled bundles. Inverse projections are then smooth by finite local
matrix inversion. No replacement smooth structure or Hilbert product norm is
introduced, and the original actions are compared with their existing sum actions.

Sources: SG III.5 Lemma 5.1, III.9 Definition 9.3 and Proposition 9.4,
pp.212--213, and the direct-sum well-definedness argument of III.13,
pp.246--247. This explicit smooth-equivariant symbol formulation is a project
supplement to the book's index construction, not a separately numbered lemma.

The result concerns actual degree-zero homogeneous symbols and equality of
full virtual representations. Descent through the relations of the original
equivariant compact-support K group is a separate construction. All six ranks
remain independent, allowing the empty base. The proof keeps the specified
section maps and their native metric-completion decompositions throughout.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff


variable {n r₁ q₁ r₂ q₂ r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E₁ : M → Type*}
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₁)) E₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₁)) E₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₁)) E₁]
  {F₁ : M → Type*}
  [∀ x, NormedAddCommGroup (F₁ x)] [∀ x, NormedSpace ℂ (F₁ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q₁)) F₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin q₁)) F₁]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q₁)) F₁]
  {E₂ : M → Type*}
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, NormedSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r₂)) E₂)]
  [FiberBundle (EuclideanSpace ℂ (Fin r₂)) E₂]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r₂)) E₂]
  {F₂ : M → Type*}
  [∀ x, NormedAddCommGroup (F₂ x)] [∀ x, NormedSpace ℂ (F₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q₂)) F₂)]
  [FiberBundle (EuclideanSpace ℂ (Fin q₂)) F₂]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q₂)) F₂]
  {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  {F : M → Type*}
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT2 : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MeasurableSpace M] [hBorel : BorelSpace M]
  [hE₁ : IsSmoothComplexBundle (n := n) (r := r₁) E₁]
  [hF₁ : IsSmoothComplexBundle (n := n) (r := q₁) F₁]
  [hE₂ : IsSmoothComplexBundle (n := n) (r := r₂) E₂]
  [hF₂ : IsSmoothComplexBundle (n := n) (r := q₂) F₂]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]

include hM hT2 hSC hC hBorel hE₁ hF₁ hE hF in
private theorem exists_projectedSymbolRealization {μ : Measure M}
    [IsSmoothPositiveMeasure (n := n) μ]
    (R₁ : QuantizationPresentation (n := n) (r := r₁) (q := q₁) E₁ F₁)
    (R : QuantizationPresentation (n := n) (r := r) (q := q) E F)
    (P₁ : PseudodifferentialOperator (n := n) (r := r₁) (q := q₁) E₁ F₁ μ 0)
    (s₁ : homogeneousGlobalSymbolSpace (n := n) (r := r₁) (q := q₁) E₁ F₁ 0)
    (hP₁class : P₁.principalSymbol = globalPrincipalSymbolClass E₁ F₁ 0
      (R₁.regularizedSymbol 0 s₁.val s₁.property.1 s₁.property.2))
    (a₁ : ∀ x, E x →ₗ[ℂ] E₁ x) (ha₁ : IsSmoothBundleMap (n := n) (r := r) (q := r₁) a₁)
    (b₁ : ∀ x, F₁ x →ₗ[ℂ] F x) (hb₁ : IsSmoothBundleMap (n := n) (r := q₁) (q := q) b₁) :
    ∃ (c : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0)
      (Q : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 0),
      (∀ x ξ v, c.val x ξ v = b₁ x (s₁.val x ξ (a₁ x v))) ∧
      Q.toLinearMap = (smoothSectionMap b₁ hb₁).comp (P₁.toLinearMap.comp
        (smoothSectionMap a₁ ha₁)) ∧
      Q.principalSymbol = globalPrincipalSymbolClass E F 0
        (R.regularizedSymbol 0 c.val c.property.1 c.property.2) := by
  classical
  let A₁ := smoothBundleMapOperator (μ := μ) a₁ ha₁
  let B₁ := smoothBundleMapOperator (μ := μ) b₁ hb₁
  obtain ⟨α₁, hα₁, hA₁class⟩ :=
    exists_homogeneousSymbol_smoothBundleMap (μ := μ) a₁ ha₁
  obtain ⟨β₁, hβ₁, hB₁class⟩ :=
    exists_homogeneousSymbol_smoothBundleMap (μ := μ) b₁ hb₁
  obtain ⟨RA₁⟩ := nonempty_quantizationPresentation
    (n := n) (r := r) (q := r₁) (E := E) (F := E₁)
  obtain ⟨RB₁⟩ := nonempty_quantizationPresentation
    (n := n) (r := q₁) (q := q) (E := F₁) (F := F)
  obtain ⟨RT₁⟩ := nonempty_quantizationPresentation
    (n := n) (r := r) (q := q₁) (E := E) (F := F₁)
  let t₁ : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q₁) E F₁ 0 :=
    ⟨globalSymbolComp s₁.val α₁.val, s₁.property.1.globalSymbolComp α₁.property.1,
      by simpa only [zero_add] using s₁.property.2.globalSymbolComp α₁.property.2⟩
  let c₁ : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0 :=
    ⟨globalSymbolComp β₁.val t₁.val, β₁.property.1.globalSymbolComp t₁.property.1,
      by simpa only [zero_add] using β₁.property.2.globalSymbolComp t₁.property.2⟩
  let T₁ : PseudodifferentialOperator (n := n) (r := r) (q := q₁) E F₁ μ 0 :=
    ⟨P₁.toLinearMap.comp A₁.toLinearMap, by
      simpa only [PseudodifferentialOperator.comp, zero_add] using
        (P₁.comp A₁).isPseudodifferentialOperator⟩
  let Q₁ : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 0 :=
    ⟨B₁.toLinearMap.comp T₁.toLinearMap, by
      simpa only [PseudodifferentialOperator.comp, zero_add] using
        (B₁.comp T₁).isPseudodifferentialOperator⟩
  have hT₁class := PseudodifferentialOperator.principalSymbol_eq_regularizedSymbol_of_comp
    RA₁ R₁ RT₁ α₁ s₁ t₁ A₁ P₁ T₁ (hA₁class RA₁) hP₁class rfl
      (fun _ _ _ ↦ rfl)
  have hQ₁class := PseudodifferentialOperator.principalSymbol_eq_regularizedSymbol_of_comp
    RT₁ RB₁ R t₁ β₁ c₁ T₁ B₁ Q₁ hT₁class (hB₁class RB₁) rfl
      (fun _ _ _ ↦ rfl)
  refine ⟨c₁, Q₁, ?_, rfl, hQ₁class⟩
  intro x ξ v
  change β₁.val x ξ (s₁.val x ξ (α₁.val x ξ v)) = _
  rw [hα₁, hβ₁]

variable {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [hLie : LieGroup IG ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  [hGM : MeasurableSpace G] [hGB : BorelSpace G] [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  (σE₁ : letI := modelTopology (EuclideanSpace ℂ (Fin r₁)) E₁
    EquivariantStructure G E₁)
  (σF₁ : letI := modelTopology (EuclideanSpace ℂ (Fin q₁)) F₁
    EquivariantStructure G F₁)
  (σE₂ : letI := modelTopology (EuclideanSpace ℂ (Fin r₂)) E₂
    EquivariantStructure G E₂)
  (σF₂ : letI := modelTopology (EuclideanSpace ℂ (Fin q₂)) F₂
    EquivariantStructure G F₂)
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE₁ : σE₁.IsSmooth (n := n) (r := r₁) IG)
  (hσF₁ : σF₁.IsSmooth (n := n) (r := q₁) IG)
  (hσE₂ : σE₂.IsSmooth (n := n) (r := r₂) IG)
  (hσF₂ : σF₂.IsSmooth (n := n) (r := q₂) IG)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

include hM hT2 hSC hC hBorel hE₁ hF₁ hE₂ hF₂ hE hF
  hLie hGC hGT hGM hGB hAction hσE₁ hσF₁ hσE₂ hσF₂ hσE hσF

omit hσE hσF in
private theorem exists_equivariantSymbolDirectSum_realization
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    (s₁ : homogeneousGlobalSymbolSpace (n := n) (r := r₁) (q := q₁) E₁ F₁ 0)
    (hi₁ : IsEllipticGlobalSymbol E₁ F₁ s₁.val)
    (hs₁ : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE₁ σF₁ g s₁.val x ξ = s₁.val x ξ)
    (s₂ : homogeneousGlobalSymbolSpace (n := n) (r := r₂) (q := q₂) E₂ F₂ 0)
    (hi₂ : IsEllipticGlobalSymbol E₂ F₂ s₂.val)
    (hs₂ : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE₂ σF₂ g s₂.val x ξ = s₂.val x ξ)
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0)
    (hi : IsEllipticGlobalSymbol E F s.val) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r₁)) E₁
    letI := modelTopology (EuclideanSpace ℂ (Fin q₁)) F₁
    letI := modelTopology (EuclideanSpace ℂ (Fin r₂)) E₂
    letI := modelTopology (EuclideanSpace ℂ (Fin q₂)) F₂
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := sumTopology (E := E₁) (F := E₂)
    letI := sumTopology (E := F₁) (F := F₂)
    ∀ (e : Iso (E₁ ×ᵇ E₂) E) (f : Iso (F₁ ×ᵇ F₂) F),
      ∀ (he₁ : IsSmoothBundleMap (n := n) (r := r₁) (q := r)
        (fun x ↦ (e.linearEquiv x).toLinearMap.comp (LinearMap.inl ℂ (E₁ x) (E₂ x))))
        (he₂ : IsSmoothBundleMap (n := n) (r := r₂) (q := r)
        (fun x ↦ (e.linearEquiv x).toLinearMap.comp (LinearMap.inr ℂ (E₁ x) (E₂ x)))),
      IsSmoothBundleMap (n := n) (r := q₁) (q := q)
        (fun x ↦ (f.linearEquiv x).toLinearMap.comp (LinearMap.inl ℂ (F₁ x) (F₂ x))) →
      IsSmoothBundleMap (n := n) (r := q₂) (q := q)
        (fun x ↦ (f.linearEquiv x).toLinearMap.comp (LinearMap.inr ℂ (F₁ x) (F₂ x))) →
      (∀ (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
        ∀ (u : E₁ x) (v : E₂ x),
          s.val x ξ (e.linearEquiv x (u, v)) =
            f.linearEquiv x (s₁.val x ξ u, s₂.val x ξ v)) →
      let p₁ := smoothSectionMap
        (fun x ↦ (LinearMap.fst ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap)
        (isSmoothBundleMap_sumInverse e.linearEquiv he₁ he₂).1
      let p₂ := smoothSectionMap
        (fun x ↦ (LinearMap.snd ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap)
        (isSmoothBundleMap_sumInverse e.linearEquiv he₁ he₂).2
      ∃ (R₁ : QuantizationPresentation (n := n) (r := r₁) (q := q₁) E₁ F₁)
        (R₂ : QuantizationPresentation (n := n) (r := r₂) (q := q₂) E₂ F₂)
        (R : QuantizationPresentation (n := n) (r := r) (q := q) E F)
        (P₁ : PseudodifferentialOperator (n := n) (r := r₁) (q := q₁) E₁ F₁ μ 0)
        (P₂ : PseudodifferentialOperator (n := n) (r := r₂) (q := q₂) E₂ F₂ μ 0)
        (Q : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 0),
        P₁.IsEquivariant IG σE₁ σF₁ hσE₁ hσF₁ ∧ P₁.IsElliptic ∧
        P₁.principalSymbol = globalPrincipalSymbolClass E₁ F₁ 0
          (R₁.regularizedSymbol 0 s₁.val s₁.property.1 s₁.property.2) ∧
        P₂.IsEquivariant IG σE₂ σF₂ hσE₂ hσF₂ ∧ P₂.IsElliptic ∧
        P₂.principalSymbol = globalPrincipalSymbolClass E₂ F₂ 0
          (R₂.regularizedSymbol 0 s₂.val s₂.property.1 s₂.property.2) ∧
        Q.IsElliptic ∧ Q.principalSymbol = globalPrincipalSymbolClass E F 0
          (R.regularizedSymbol 0 s.val s.property.1 s.property.2) ∧
        ∀ u x, (Q.toLinearMap u).val x = f.linearEquiv x
          ((P₁.toLinearMap (p₁ u)).val x, (P₂.toLinearMap (p₂ u)).val x) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r₁)) E₁
  let := modelTopology (EuclideanSpace ℂ (Fin q₁)) F₁
  let := modelTopology (EuclideanSpace ℂ (Fin r₂)) E₂
  let := modelTopology (EuclideanSpace ℂ (Fin q₂)) F₂
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := sumTopology (E := E₁) (F := E₂)
  let := sumTopology (E := F₁) (F := F₂)
  intro e f he₁ he₂ hf₁ hf₂ hsum
  -- Recover the original inverse projections from the specified smooth inclusions.
  have heInv := isSmoothBundleMap_sumInverse e.linearEquiv he₁ he₂
  let a₁ := fun x ↦ (LinearMap.fst ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap
  let a₂ := fun x ↦ (LinearMap.snd ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap
  let b₁ := fun x ↦ (f.linearEquiv x).toLinearMap.comp (LinearMap.inl ℂ (F₁ x) (F₂ x))
  let b₂ := fun x ↦ (f.linearEquiv x).toLinearMap.comp (LinearMap.inr ℂ (F₁ x) (F₂ x))
  let p₁ := smoothSectionMap a₁ heInv.1
  let p₂ := smoothSectionMap a₂ heInv.2
  obtain ⟨R₁⟩ := nonempty_quantizationPresentation
    (n := n) (r := r₁) (q := q₁) (E := E₁) (F := F₁)
  obtain ⟨P₁, hP₁g, hP₁class⟩ := PseudodifferentialOperator.exists_equivariant_principalSymbol
    (μ := μ) IG σE₁ σF₁ hσE₁ hσF₁ 0
    (globalPrincipalSymbolClass E₁ F₁ 0
      (R₁.regularizedSymbol 0 s₁.val s₁.property.1 s₁.property.2))
    (fun g ↦ (R₁.equivariant_regularizedSymbol_class_eq_iff
      IG σE₁ σF₁ hσE₁ hσF₁ R₁ 0 s₁ s₁ g).mpr (hs₁ g))
  have hP₁ : P₁.IsElliptic := ⟨_, hP₁class,
    (isEllipticFullGlobalSymbol_regularizedSymbol_iff R₁ 0 s₁.val
      s₁.property.1 s₁.property.2).mpr hi₁⟩
  obtain ⟨R₂⟩ := nonempty_quantizationPresentation
    (n := n) (r := r₂) (q := q₂) (E := E₂) (F := F₂)
  obtain ⟨P₂, hP₂g, hP₂class⟩ := PseudodifferentialOperator.exists_equivariant_principalSymbol
    (μ := μ) IG σE₂ σF₂ hσE₂ hσF₂ 0
    (globalPrincipalSymbolClass E₂ F₂ 0
      (R₂.regularizedSymbol 0 s₂.val s₂.property.1 s₂.property.2))
    (fun g ↦ (R₂.equivariant_regularizedSymbol_class_eq_iff
      IG σE₂ σF₂ hσE₂ hσF₂ R₂ 0 s₂ s₂ g).mpr (hs₂ g))
  have hP₂ : P₂.IsElliptic := ⟨_, hP₂class,
    (isEllipticFullGlobalSymbol_regularizedSymbol_iff R₂ 0 s₂.val
      s₂.property.1 s₂.property.2).mpr hi₂⟩
  obtain ⟨R⟩ := nonempty_quantizationPresentation
    (n := n) (r := r) (q := q) (E := E) (F := F)
  obtain ⟨c₁, Q₁, hc₁, hQ₁map, hQ₁class⟩ := exists_projectedSymbolRealization
    R₁ R P₁ s₁ hP₁class a₁ heInv.1 b₁ hf₁
  obtain ⟨c₂, Q₂, hc₂, hQ₂map, hQ₂class⟩ := exists_projectedSymbolRealization
    R₂ R P₂ s₂ hP₂class a₂ heInv.2 b₂ hf₂
  let Q := Q₁.add Q₂
  have hsymbol (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0) :
      (c₁ + c₂).val x ξ = s.val x ξ := by
    apply ContinuousLinearMap.ext
    intro v
    change c₁.val x ξ v + c₂.val x ξ v = s.val x ξ v
    rw [hc₁, hc₂]
    change f.linearEquiv x (s₁.val x ξ ((e.linearEquiv x).symm v).1, 0) +
      f.linearEquiv x (0, s₂.val x ξ ((e.linearEquiv x).symm v).2) = s.val x ξ v
    rw [← map_add]
    simpa only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
      LinearEquiv.apply_symm_apply] using
      (hsum x ξ hξ ((e.linearEquiv x).symm v).1 ((e.linearEquiv x).symm v).2).symm
  have hQclass : Q.principalSymbol = globalPrincipalSymbolClass E F 0
      (R.regularizedSymbol 0 s.val s.property.1 s.property.2) := by
    rw [Q₁.principalSymbol_add Q₂, hQ₁class, hQ₂class, ← map_add]
    have hreg : R.regularizedSymbol 0 c₁.val c₁.property.1 c₁.property.2 +
        R.regularizedSymbol 0 c₂.val c₂.property.1 c₂.property.2 =
        R.regularizedSymbol 0 (c₁ + c₂).val (c₁ + c₂).property.1 (c₁ + c₂).property.2 :=
      Subtype.ext (R.regularizedSymbolFunction_add c₁.val c₂.val).symm
    rw [hreg]
    exact (R.regularizedSymbol_class_eq_iff R 0 (c₁ + c₂).val s.val
      (c₁ + c₂).property.1 (c₁ + c₂).property.2 s.property.1 s.property.2).mpr hsymbol
  have hQ : Q.IsElliptic := ⟨_, hQclass,
    (isEllipticFullGlobalSymbol_regularizedSymbol_iff R 0 s.val
      s.property.1 s.property.2).mpr hi⟩
  have hQfiber (u : smoothSections (n := n) (r := r) E) (x : M) :
      (Q.toLinearMap u).val x = f.linearEquiv x
        ((P₁.toLinearMap (p₁ u)).val x, (P₂.toLinearMap (p₂ u)).val x) := by
    change (Q₁.toLinearMap u).val x + (Q₂.toLinearMap u).val x = _
    rw [hQ₁map, hQ₂map]
    change f.linearEquiv x ((P₁.toLinearMap (p₁ u)).val x, 0) +
      f.linearEquiv x (0, (P₂.toLinearMap (p₂ u)).val x) = _
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  exact ⟨R₁, R₂, R, P₁, P₂, Q, hP₁g, hP₁, hP₁class, hP₂g, hP₂, hP₂class, hQ, hQclass,
    hQfiber⟩

omit hM hT2 hSC hC [MeasurableSpace M] hBorel [LieGroup IG ∞ G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] hE₁ hF₁ hE₂ hF₂ hE hF hσF₁ hσF₂ hσF
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q₁)) F₁)]
  [FiberBundle (EuclideanSpace ℂ (Fin q₁)) F₁] [VectorBundle ℂ (EuclideanSpace ℂ (Fin q₁)) F₁]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q₂)) F₂)]
  [FiberBundle (EuclideanSpace ℂ (Fin q₂)) F₂] [VectorBundle ℂ (EuclideanSpace ℂ (Fin q₂)) F₂]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F] [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F] in
private theorem smoothSectionMap_sum_projections_equivariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin r₁)) E₁
    letI := modelTopology (EuclideanSpace ℂ (Fin r₂)) E₂
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := sumTopology (E := E₁) (F := E₂)
    ∀ (e : Iso (E₁ ×ᵇ E₂) E), e.IsEquivariant (σE₁.sum σE₂) σE →
      ∀ (h₁ : IsSmoothBundleMap (n := n) (r := r) (q := r₁)
        (fun x ↦ (LinearMap.fst ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap))
        (h₂ : IsSmoothBundleMap (n := n) (r := r) (q := r₂)
          (fun x ↦ (LinearMap.snd ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap)),
        let p₁ := smoothSectionMap _ h₁
        let p₂ := smoothSectionMap _ h₂
        let RE := σE.smoothSectionRepresentation IG hσE
        let RE₁ := σE₁.smoothSectionRepresentation IG hσE₁
        let RE₂ := σE₂.smoothSectionRepresentation IG hσE₂
        ∀ g u, (p₁ (RE g u), p₂ (RE g u)) = (RE₁ g (p₁ u), RE₂ g (p₂ u)) := by
  let := modelTopology (EuclideanSpace ℂ (Fin r₁)) E₁
  let := modelTopology (EuclideanSpace ℂ (Fin r₂)) E₂
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := sumTopology (E := E₁) (F := E₂)
  intro e heg h₁ h₂
  have hinverse (g : G) (x : M) (u : E x) :
      (e.linearEquiv (g • x)).symm (σE.linearMap g x u) =
        (σE₁.linearMap g x ((e.linearEquiv x).symm u).1,
          σE₂.linearMap g x ((e.linearEquiv x).symm u).2) := by
    apply (e.linearEquiv (g • x)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (σE.linearMap g x) ((e.linearEquiv x).apply_symm_apply u)).symm.trans
      (heg g x ((e.linearEquiv x).symm u)).symm
  intro p₁ p₂ RE RE₁ RE₂ g u
  apply Prod.ext
  · apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := MulAction.surjective g x
    change ((e.linearEquiv (g • y)).symm
      (σE.sectionLinearMap g u.val (g • y))).1 =
      σE₁.sectionLinearMap g (p₁ u).val (g • y)
    rw [σE.sectionLinearMap_smul, σE₁.sectionLinearMap_smul]
    exact congrArg Prod.fst (hinverse g y (u.val y))
  · apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := MulAction.surjective g x
    change ((e.linearEquiv (g • y)).symm
      (σE.sectionLinearMap g u.val (g • y))).2 =
      σE₂.sectionLinearMap g (p₂ u).val (g • y)
    rw [σE.sectionLinearMap_smul, σE₂.sectionLinearMap_smul]
    exact congrArg Prod.snd (hinverse g y (u.val y))

-- The same six independent bundles are tracked through four compositions and two L² decompositions.
/-- An actual smooth equivariant direct-sum decomposition adds the full symbol indices. -/
theorem equivariantHomogeneousAnalyticIndex_eq_add_of_directSum
    (s₁ : homogeneousGlobalSymbolSpace (n := n) (r := r₁) (q := q₁) E₁ F₁ 0)
    (hi₁ : IsEllipticGlobalSymbol E₁ F₁ s₁.val)
    (hs₁ : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE₁ σF₁ g s₁.val x ξ = s₁.val x ξ)
    (s₂ : homogeneousGlobalSymbolSpace (n := n) (r := r₂) (q := q₂) E₂ F₂ 0)
    (hi₂ : IsEllipticGlobalSymbol E₂ F₂ s₂.val)
    (hs₂ : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE₂ σF₂ g s₂.val x ξ = s₂.val x ξ)
    (s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0)
    (hi : IsEllipticGlobalSymbol E F s.val)
    (hs : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE σF g s.val x ξ = s.val x ξ) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r₁)) E₁
    letI := modelTopology (EuclideanSpace ℂ (Fin q₁)) F₁
    letI := modelTopology (EuclideanSpace ℂ (Fin r₂)) E₂
    letI := modelTopology (EuclideanSpace ℂ (Fin q₂)) F₂
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := sumTopology (E := E₁) (F := E₂)
    letI := sumTopology (E := F₁) (F := F₂)
    ∀ (e : Iso (E₁ ×ᵇ E₂) E) (f : Iso (F₁ ×ᵇ F₂) F),
      IsSmoothBundleMap (n := n) (r := r₁) (q := r)
        (fun x ↦ (e.linearEquiv x).toLinearMap.comp (LinearMap.inl ℂ (E₁ x) (E₂ x))) →
      IsSmoothBundleMap (n := n) (r := r₂) (q := r)
        (fun x ↦ (e.linearEquiv x).toLinearMap.comp (LinearMap.inr ℂ (E₁ x) (E₂ x))) →
      IsSmoothBundleMap (n := n) (r := q₁) (q := q)
        (fun x ↦ (f.linearEquiv x).toLinearMap.comp (LinearMap.inl ℂ (F₁ x) (F₂ x))) →
      IsSmoothBundleMap (n := n) (r := q₂) (q := q)
        (fun x ↦ (f.linearEquiv x).toLinearMap.comp (LinearMap.inr ℂ (F₁ x) (F₂ x))) →
      e.IsEquivariant (σE₁.sum σE₂) σE →
      f.IsEquivariant (σF₁.sum σF₂) σF →
      (∀ (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
        ∀ (u : E₁ x) (v : E₂ x),
          s.val x ξ (e.linearEquiv x (u, v)) =
            f.linearEquiv x (s₁.val x ξ u, s₂.val x ξ v)) →
      equivariantHomogeneousAnalyticIndex IG σE σF hσE hσF s hi hs =
        equivariantHomogeneousAnalyticIndex IG σE₁ σF₁ hσE₁ hσF₁ s₁ hi₁ hs₁ +
          equivariantHomogeneousAnalyticIndex IG σE₂ σF₂ hσE₂ hσF₂ s₂ hi₂ hs₂ := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r₁)) E₁
  let := modelTopology (EuclideanSpace ℂ (Fin q₁)) F₁
  let := modelTopology (EuclideanSpace ℂ (Fin r₂)) E₂
  let := modelTopology (EuclideanSpace ℂ (Fin q₂)) F₂
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := sumTopology (E := E₁) (F := E₂)
  let := sumTopology (E := F₁) (F := F₂)
  intro e f he₁ he₂ hf₁ hf₂ heg hfg hsum
  -- Recover the original inverse projections from the specified smooth inclusions.
  have heInv := isSmoothBundleMap_sumInverse e.linearEquiv he₁ he₂
  have hfInv := isSmoothBundleMap_sumInverse f.linearEquiv hf₁ hf₂
  let a₁ := fun x ↦ (LinearMap.fst ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap
  let a₂ := fun x ↦ (LinearMap.snd ℂ (E₁ x) (E₂ x)).comp (e.linearEquiv x).symm.toLinearMap
  let p₁ := smoothSectionMap a₁ heInv.1
  let p₂ := smoothSectionMap a₂ heInv.2
  let pF₁ := smoothSectionMap
    (fun x ↦ (LinearMap.fst ℂ (F₁ x) (F₂ x)).comp (f.linearEquiv x).symm.toLinearMap) hfInv.1
  let pF₂ := smoothSectionMap
    (fun x ↦ (LinearMap.snd ℂ (F₁ x) (F₂ x)).comp (f.linearEquiv x).symm.toLinearMap) hfInv.2
  -- All three realizations and both decompositions use one invariant measure.
  obtain ⟨μ, hμ, hμInvariant⟩ :=
    exists_invariant_smoothPositiveMeasure G IG (n := n) (M := M)
  let := hμ
  obtain ⟨h₁, h₁Inv⟩ := exists_invariant_smoothHermitianMetric IG σE₁ hσE₁
  obtain ⟨k₁, k₁Inv⟩ := exists_invariant_smoothHermitianMetric IG σF₁ hσF₁
  obtain ⟨h₂, h₂Inv⟩ := exists_invariant_smoothHermitianMetric IG σE₂ hσE₂
  obtain ⟨k₂, k₂Inv⟩ := exists_invariant_smoothHermitianMetric IG σF₂ hσF₂
  obtain ⟨h, hInv⟩ := exists_invariant_smoothHermitianMetric IG σE hσE
  obtain ⟨k, kInv⟩ := exists_invariant_smoothHermitianMetric IG σF hσF
  obtain ⟨R₁, R₂, R, P₁, P₂, Q, hP₁g, hP₁, hP₁class, hP₂g, hP₂, hP₂class, hQ, hQclass,
      hQfiber⟩ := exists_equivariantSymbolDirectSum_realization IG σE₁ σF₁ σE₂ σF₂ hσE₁ hσF₁
    hσE₂ hσF₂ μ s₁ hi₁ hs₁ s₂ hi₂ hs₂ s hi e f he₁ he₂ hf₁ hf₂ hsum
  -- The original inverse bundle maps intertwine the specified actions.
  let RE := σE.smoothSectionRepresentation IG hσE
  let RE₁ := σE₁.smoothSectionRepresentation IG hσE₁
  let RE₂ := σE₂.smoothSectionRepresentation IG hσE₂
  let RF := σF.smoothSectionRepresentation IG hσF
  let RF₁ := σF₁.smoothSectionRepresentation IG hσF₁
  let RF₂ := σF₂.smoothSectionRepresentation IG hσF₂
  have heSection := smoothSectionMap_sum_projections_equivariant IG σE₁ σE₂ σE
    hσE₁ hσE₂ hσE e heg heInv.1 heInv.2
  have hfSection := smoothSectionMap_sum_projections_equivariant IG σF₁ σF₂ σF
    hσF₁ hσF₂ hσF f hfg hfInv.1 hfInv.2
  have hQsection (u : smoothSections (n := n) (r := r) E) :
      (pF₁ (Q.toLinearMap u), pF₂ (Q.toLinearMap u)) =
        (P₁.toLinearMap (p₁ u), P₂.toLinearMap (p₂ u)) := by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      change ((f.linearEquiv x).symm ((Q.toLinearMap u).val x)).1 = _
      rw [hQfiber, LinearEquiv.symm_apply_apply]
    · apply Subtype.ext
      funext x
      change ((f.linearEquiv x).symm ((Q.toLinearMap u).val x)).2 = _
      rw [hQfiber, LinearEquiv.symm_apply_apply]
  have hFInjective : Function.Injective (fun u ↦ (pF₁ u, pF₂ u)) := by
    intro u v huv
    apply Subtype.ext
    funext x
    apply (f.linearEquiv x).symm.injective
    exact Prod.ext
      (congrArg (fun z ↦ z.1.val x) huv) (congrArg (fun z ↦ z.2.val x) huv)
  have hQg : Q.IsEquivariant IG σE σF hσE hσF := by
    intro g
    apply LinearMap.ext
    intro u
    apply hFInjective
    change (pF₁ (Q.toLinearMap (RE g u)), pF₂ (Q.toLinearMap (RE g u))) =
      (pF₁ (RF g (Q.toLinearMap u)), pF₂ (RF g (Q.toLinearMap u)))
    have he₁ : p₁ (RE g u) = RE₁ g (p₁ u) := congrArg Prod.fst (heSection g u)
    have he₂ : p₂ (RE g u) = RE₂ g (p₂ u) := congrArg Prod.snd (heSection g u)
    have hf₁ : pF₁ (Q.toLinearMap u) = P₁.toLinearMap (p₁ u) :=
      congrArg Prod.fst (hQsection u)
    have hf₂ : pF₂ (Q.toLinearMap u) = P₂.toLinearMap (p₂ u) :=
      congrArg Prod.snd (hQsection u)
    rw [hQsection, hfSection, he₁, he₂, hf₁, hf₂]
    exact Prod.ext
      (congrArg (fun L ↦ L (p₁ u)) (hP₁g g))
      (congrArg (fun L ↦ L (p₂ u)) (hP₂g g))
  -- The same decompositions extend to the native products of the original metric completions.
  obtain ⟨eL, heL⟩ := exists_l2Equiv_of_smoothBundleSum (μ := μ) e.linearEquiv he₁ he₂ h₁ h₂ h
  obtain ⟨fL, hfL⟩ := exists_l2Equiv_of_smoothBundleSum (μ := μ) f.linearEquiv hf₁ hf₂ k₁ k₂ k
  let ρ := h.l2ContRepresentation μ IG σE hσE hInv hμInvariant
  let τ := k.l2ContRepresentation μ IG σF hσF kInv hμInvariant
  let ρ₁ := h₁.l2ContRepresentation μ IG σE₁ hσE₁ h₁Inv hμInvariant
  let ρ₂ := h₂.l2ContRepresentation μ IG σE₂ hσE₂ h₂Inv hμInvariant
  let τ₁ := k₁.l2ContRepresentation μ IG σF₁ hσF₁ k₁Inv hμInvariant
  let τ₂ := k₂.l2ContRepresentation μ IG σF₂ hσF₂ k₂Inv hμInvariant
  let ρp := continuousRepresentationProd ρ₁ ρ₂
  let τp := continuousRepresentationProd τ₁ τ₂
  have hequiv (g : G) : eL.toContinuousLinearMap.comp (ρ g) =
      (ρp g).comp eL.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    exact l2Equiv_intertwines_of_smoothBundleSum IG σE₁ σE₂ σE hσE₁ hσE₂ hσE
      h₁ h₂ h h₁Inv h₂Inv hInv hμInvariant e.linearEquiv he₁ he₂ heg eL heL g
  have hfequiv (g : G) : fL.toContinuousLinearMap.comp (τ g) =
      (τp g).comp fL.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    exact l2Equiv_intertwines_of_smoothBundleSum IG σF₁ σF₂ σF hσF₁ hσF₂ hσF
      k₁ k₂ k k₁Inv k₂Inv kInv hμInvariant f.linearEquiv hf₁ hf₂ hfg fL hfL g
  let eR : ContRepresentation.Equiv ρ ρp := ContRepresentation.Equiv.mk eL hequiv
  let fR : ContRepresentation.Equiv τ τp := ContRepresentation.Equiv.mk fL hfequiv
  let L₁ := P₁.metricL2Extension h₁ k₁
  let L₂ := P₂.metricL2Extension h₂ k₂
  have hL₁g := (P₁.isEquivariant_iff_metricL2Extension_intertwines
    IG σE₁ σF₁ hσE₁ hσF₁ h₁ k₁ h₁Inv k₁Inv hμInvariant).mp hP₁g
  have hL₂g := (P₂.isEquivariant_iff_metricL2Extension_intertwines
    IG σE₂ σF₂ hσE₂ hσF₂ h₂ k₂ h₂Inv k₂Inv hμInvariant).mp hP₂g
  have hLp (g : G) : (L₁.prodMap L₂).comp (ρp g) = (τp g).comp (L₁.prodMap L₂) := by
    apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext (congrArg (fun T ↦ T z.1) (hL₁g g))
      (congrArg (fun T ↦ T z.2) (hL₂g g))
  have hρ₁ := h₁.continuous_l2ContRepresentation μ IG σE₁ hσE₁ h₁Inv hμInvariant
  have hρ₂ := h₂.continuous_l2ContRepresentation μ IG σE₂ hσE₂ h₂Inv hμInvariant
  have hτ₁ := k₁.continuous_l2ContRepresentation μ IG σF₁ hσF₁ k₁Inv hμInvariant
  have hτ₂ := k₂.continuous_l2ContRepresentation μ IG σF₂ hσF₂ k₂Inv hμInvariant
  have hρp := (hρ₁.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (hρ₂.comp (continuous_fst.prodMk continuous_snd.snd))
  have hτp := (hτ₁.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (hτ₂.comp (continuous_fst.prodMk continuous_snd.snd))
  obtain ⟨hFredp, hindexp⟩ := equivariantFredholmIndex_prod ρ₁ τ₁ ρ₂ τ₂ hρ₁ hτ₁ hρ₂ hτ₂
    L₁ L₂ hL₁g hL₂g (P₁.isFredholm_metricL2Extension h₁ k₁ hP₁)
      (P₂.isFredholm_metricL2Extension h₂ k₂ hP₂)
  -- The dense smooth core verifies the square for exactly this block operator.
  have hsquare : (L₁.prodMap L₂).comp eL.toContinuousLinearMap =
      fL.toContinuousLinearMap.comp (Q.metricL2Extension h k) := by
    apply DFunLike.coe_injective
    apply (h.denseRange_smoothToL2 μ).equalizer
      ((L₁.prodMap L₂).comp eL.toContinuousLinearMap).continuous
      (fL.toContinuousLinearMap.comp (Q.metricL2Extension h k)).continuous
    funext u
    change (L₁.prodMap L₂) (eL (h.smoothToL2 μ u)) =
      fL (Q.metricL2Extension h k (h.smoothToL2 μ u))
    rw [heL, Q.metricL2Extension_smooth, hfL]
    change (P₁.metricL2Extension h₁ k₁ (h₁.smoothToL2 μ (p₁ u)),
      P₂.metricL2Extension h₂ k₂ (h₂.smoothToL2 μ (p₂ u))) = _
    rw [P₁.metricL2Extension_smooth, P₂.metricL2Extension_smooth]
    exact Prod.ext
      (congrArg (k₁.smoothToL2 μ) (congrArg Prod.fst (hQsection u)).symm)
      (congrArg (k₂.smoothToL2 μ) (congrArg Prod.snd (hQsection u)).symm)
  rw [equivariantHomogeneousAnalyticIndex_eq IG σE σF hσE hσF s hi hs
    μ hμ h k hInv kInv hμInvariant R Q hQg hQ hQclass,
    equivariantHomogeneousAnalyticIndex_eq IG σE₁ σF₁ hσE₁ hσF₁ s₁ hi₁ hs₁
    μ hμ h₁ k₁ h₁Inv k₁Inv hμInvariant R₁ P₁ hP₁g hP₁ hP₁class,
    equivariantHomogeneousAnalyticIndex_eq IG σE₂ σF₂ hσE₂ hσF₂ s₂ hi₂ hs₂
    μ hμ h₂ k₂ h₂Inv k₂Inv hμInvariant R₂ P₂ hP₂g hP₂ hP₂class]
  unfold PseudodifferentialOperator.equivariantAnalyticIndex
  exact (equivariantFredholmIndex_eq_of_equiv ρ τ ρp τp _ _ hρp hτp eR fR
    (Q.metricL2Extension h k) (L₁.prodMap L₂) _ hLp hsquare _ hFredp).trans hindexp

end AtiyahSinger
