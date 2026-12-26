/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AveragedGradedSupportHomotopy
public import LeanPool.AtiyahSinger.Analysis.EquivariantProductCutoffAverage
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolKClass
public import LeanPool.AtiyahSinger.Geometry.CotangentMetricCompact
public import LeanPool.AtiyahSinger.Geometry.ProductCotangentMetricBounds

/-!
# The supported class of the averaged graded cutoff symbol

Public module ID: M0696.

The homogeneous tail of the native orbit average represents the same
equivariant supported class as the uncut Hermitian boundary. A compact
invariant control contains the boundary control and a metric sublevel set
covering the specified homogeneous-tail radius. On its complement, the
dominant factor and atlas coefficient remain fixed along inverse orbits,
giving a homotopy between the specified endpoint triples.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff TensorProduct


variable {VG VH G H : Type*}
  [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [NormedAddCommGroup VH] [NormedSpace ℝ VH]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [IsManifold 𝓘(ℝ, VG) ∞ G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace VH H]
  [IsManifold 𝓘(ℝ, VH) ∞ H]
  {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [MulAction G M] [ContinuousSMul G M] [MulAction H N] [ContinuousSMul H N]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  [ContMDiffSMul 𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ H N]
  (E₀ E₁ : SmoothFiniteComplexBundle (n := n) M)
  (F₀ F₁ : SmoothFiniteComplexBundle (n := m) N)
  (σ₀ : let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    EquivariantStructure G E₀.Fiber)
  (σ₁ : let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    EquivariantStructure G E₁.Fiber)
  (τ₀ : let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    EquivariantStructure H F₀.Fiber)
  (τ₁ : let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    EquivariantStructure H F₁.Fiber)


omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem product_cotangent_inverseOrbit_length
    (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N))
    (gInv : ∀ (a : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ)
    (kInv : ∀ (a : H) (y : N) (ξ : CotangentFiber (n := m) y),
      k.length (a • y) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨y, ξ⟩).snd = k.length y ξ) :
    let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    let : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    let : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    let : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    let : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    let : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
    let c := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
    let l (ξ : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] ℝ) :=
      (ξ.comp c.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    let r (ξ : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] ℝ) :=
      (ξ.comp c.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    let η (x : M × N) (ξ : CotangentFiber (n := n + m) x) (a : G × H) :=
      (cotangentDiffeomorphMap (Diffeomorph.smul (M := M × N)
      𝓘(ℝ, VG × VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) ∞ a).symm ⟨x, ξ⟩).snd
    ∀ (x : M × N) (ξ : CotangentFiber (n := n + m) x) (a : G × H),
      g.length (a⁻¹ • x).1 (l (η x ξ a)) = g.length x.1 (l ξ) ∧
      k.length (a⁻¹ • x).2 (r (η x ξ a)) = k.length x.2 (r ξ) :=
  product_cotangent_inverseOrbit_length_of_invariant_metrics g k gInv kInv

variable [CompactSpace G] [CompactSpace H]
  [MeasurableSpace (G × H)] [BorelSpace (G × H)]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  isFiniteRank_pullback

private theorem exists_invariant_control_of_length_bound
    {A X : Type*} [TopologicalSpace X] [SMul A X] (D B : Set X)
    (length factorLength : X → ℝ) (radius threshold : ℝ) (hradius : 0 < radius)
    (hD : IsCompact D) (hDInv : ∀ (a : A) z, a • z ∈ D ↔ z ∈ D)
    (hInv : ∀ (a : A) z, length (a • z) = length z)
    (hB : ∀ z ∈ B, length z = 0) (hcompact : ∀ R, IsCompact {z | length z ≤ R})
    (C : ℝ) (hC : 0 < C) (hbound : ∀ z, length z ≤ C * factorLength z) :
    ∃ K : Set X, IsCompact K ∧ (∀ (a : A) z, a • z ∈ K ↔ z ∈ K) ∧ D ⊆ K ∧ B ⊆ K ∧
      ∀ z ∉ K, radius ≤ length z ∧ threshold ≤ factorLength z := by
  let R := max radius (C * threshold)
  have hR : 0 < R := hradius.trans_le (le_max_left _ _)
  refine ⟨D ∪ {z | length z ≤ R}, hD.union (hcompact R), ?_, Set.subset_union_left, ?_, ?_⟩
  · exact fun a z ↦ (hDInv a z).or (congrArg (fun t ↦ t ≤ R) (hInv a z)).to_iff
  · exact fun z hz ↦ Or.inr ((hB z hz).le.trans hR.le)
  · intro z hz
    have hlarge : R < length z := lt_of_not_ge fun h ↦ hz (Or.inr h)
    refine ⟨(le_max_left _ _).trans hlarge.le, ?_⟩
    exact (mul_le_mul_iff_right₀ hC).mp
      ((le_max_right radius (C * threshold)).trans (hlarge.le.trans (hbound z)))

private theorem exists_invariant_control_of_product_metric_bound
    {A : Type*} (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N)) :
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let X := CotangentTotalSpace (n := n + m) (M := M × N)
    ∀ (h : SmoothCotangentMetric (n := n + m) (M := M × N)) [SMul A X]
      (D : Set X) (radius threshold : ℝ), 0 < radius → IsCompact D →
      (∀ (a : A) z, a • z ∈ D ↔ z ∈ D) →
      (∀ (a : A) (z : X), h.length (a • z).proj (a • z).snd = h.length z.proj z.snd) →
      ∃ K : Set X, IsCompact K ∧ (∀ (a : A) z, a • z ∈ K ↔ z ∈ K) ∧ D ⊆ K ∧
        {z | z.snd = 0} ⊆ K ∧ ∀ z ∉ K,
          let c := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
          let ξ := z.snd.comp c.symm.toContinuousLinearMap
          radius ≤ h.length z.proj z.snd ∧
            threshold ≤ g.length z.proj.1 (ξ.comp (ContinuousLinearMap.inl ℝ _ _)) +
              k.length z.proj.2 (ξ.comp (ContinuousLinearMap.inr ℝ _ _)) := by
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  intro X h _ D radius threshold hp hD hDInv hInv
  obtain ⟨C, hC, hbound⟩ := exists_product_cotangent_length_le g k h
  refine exists_invariant_control_of_length_bound D {z | z.snd = 0}
    (fun z ↦ h.length z.proj z.snd) _
    radius threshold hp hD hDInv hInv (fun z hz ↦ (h.length_eq_zero_iff z.proj z.snd).mpr hz)
    h.isCompact_sublevel C hC ?_
  intro z
  have hz := hbound z
  rw [cotangentProductHomeomorph_apply] at hz
  exact hz

private theorem dominant_factor
    {A : Type*} {P Q : Prop} (α β : A → ℝ) (l r R₁ R₂ : ℝ)
    (hlarge : 2 * max R₁ R₂ ≤ l + r)
    (hp : R₁ ≤ l → P) (hq : R₂ ≤ r → Q)
    (hα : r ≤ l → ∀ a, α a = 1) (hβ : l ≤ r → ∀ a, β a = 1) :
    (P ∧ ∀ a, α a = 1) ∨ (Q ∧ ∀ a, β a = 1) := by
  rcases le_total r l with hdom | hdom
  · exact Or.inl ⟨hp (by linarith [le_max_left R₁ R₂]), hα hdom⟩
  · exact Or.inr ⟨hq (by linarith [le_max_right R₁ R₂]), hβ hdom⟩

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [CompactSpace M] in
private theorem finiteDimensional_smoothBundle (S : SmoothFiniteComplexBundle (n := n) M)
    (x : M) : FiniteDimensional ℂ (S.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin S.rank)) S.Fiber x

-- Normalize the averaged homogeneous graded symbol and the original uncut boundary class.
/-- The actual averaged homogeneous graded symbol has the class of the uncut full boundary. -/
theorem exists_gradedCutoff_average_kClass_eq
    (p : GlobalSymbolFunction (n := n) E₀.Fiber E₁.Fiber)
    (pi : GlobalSymbolFunction (n := n) E₁.Fiber E₀.Fiber)
    (q : GlobalSymbolFunction (n := m) F₀.Fiber F₁.Fiber)
    (qi : GlobalSymbolFunction (n := m) F₁.Fiber F₀.Fiber)
    (hp : ∀ g : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ g p = p)
    (hpi : ∀ g : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₁ σ₀ g pi = pi)
    (hq : ∀ g : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ g q = q)
    (hqi : ∀ g : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₁ τ₀ g qi = qi)
    (C : QuantizationPresentation (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber)
    (D : QuantizationPresentation (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber)
    (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N))
    (gInv : ∀ (a : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ)
    (kInv : ∀ (a : H) (y : N) (ξ : CotangentFiber (n := m) y),
      k.length (a • y) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨y, ξ⟩).snd = k.length y ξ)
    (h₀ : SmoothHermitianMetric (n := n) (r := E₀.rank) E₀.Fiber)
    (h₁ : SmoothHermitianMetric (n := n) (r := E₁.rank) E₁.Fiber)
    (k₀ : SmoothHermitianMetric (n := m) (r := F₀.rank) F₀.Fiber)
    (k₁ : SmoothHermitianMetric (n := m) (r := F₁.rank) F₁.Fiber)
    (hpAdj : ∀ x ξ u v, h₁.pairing x (p x ξ u) v = h₀.pairing x u (pi x ξ v))
    (hqAdj : ∀ x ξ u v, k₁.pairing x (q x ξ u) v = k₀.pairing x u (qi x ξ v))
    (R₁ R₂ : ℝ) (_hR₁ : 0 < R₁) (_hR₂ : 0 < R₂)
    (hpBij : ∀ x ξ, R₁ ≤ g.length x ξ → Function.Bijective (p x ξ))
    (hqBij : ∀ x ξ, R₂ ≤ k.length x ξ → Function.Bijective (q x ξ))
    (ν : Measure (G × H)) [IsProbabilityMeasure ν] :
    let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    let i₀ (g : G × H) (x : M × N) :=
      LinearEquiv.ofBijective (σ₀.linearMap g.1 x.1) (σ₀.linearMap_bijective g.1 x.1)
    let i₁ (g : G × H) (x : M × N) :=
      LinearEquiv.ofBijective (σ₁.linearMap g.1 x.1) (σ₁.linearMap_bijective g.1 x.1)
    let j₀ (g : G × H) (x : M × N) :=
      LinearEquiv.ofBijective (τ₀.linearMap g.2 x.2) (τ₀.linearMap_bijective g.2 x.2)
    let j₁ (g : G × H) (x : M × N) :=
      LinearEquiv.ofBijective (τ₁.linearMap g.2 x.2) (τ₁.linearMap_bijective g.2 x.2)
    let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    let : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    let : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    let : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    let : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
    let := euclideanProductChartedSpace (n := n) (m := m) M N
    let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    let : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
    let c := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
    let l (ξ : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] ℝ) :=
      (ξ.comp c.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    let r (ξ : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] ℝ) :=
      (ξ.comp c.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    ∀ (S T : SmoothFiniteComplexBundle (n := n + m) (M × N))
      (σ : let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
        EquivariantStructure (G × H) S.Fiber)
      (τ : let := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
        EquivariantStructure (G × H) T.Fiber)
      (e : ∀ x : M × N, ((E₀.Fiber x.1 ⊗[ℂ] F₀.Fiber x.2) ×
        (E₁.Fiber x.1 ⊗[ℂ] F₁.Fiber x.2)) ≃ₗ[ℂ] S.Fiber x)
      (f : ∀ x : M × N, ((E₁.Fiber x.1 ⊗[ℂ] F₀.Fiber x.2) ×
        (E₀.Fiber x.1 ⊗[ℂ] F₁.Fiber x.2)) ≃ₗ[ℂ] T.Fiber x),
      (let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
       ∀ g x v, σ.linearMap g x (e x v) = e (g • x)
        (((TensorProduct.congr (i₀ g x) (j₀ g x)).prodCongr
          (TensorProduct.congr (i₁ g x) (j₁ g x))) v)) →
      (let := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
       ∀ g x v, τ.linearMap g x (f x v) = f (g • x)
        (((TensorProduct.congr (i₁ g x) (j₀ g x)).prodCongr
          (TensorProduct.congr (i₀ g x) (j₁ g x))) v)) →
      ∀ (_hσ : σ.IsSmooth (n := n + m) (r := S.rank) 𝓘(ℝ, VG × VH))
        (_hτ : τ.IsSmooth (n := n + m) (r := T.rank) 𝓘(ℝ, VG × VH)),
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (ε : ℝ) (_hε : 0 < ε), ε ≤ δ →
        let α (x : M × N) (ξ : CotangentFiber (n := n + m) x) : ℝ :=
          ∑ i, ∑ j, (C.patch i).productCutoffWeight (D.inputEndomorphism.patch j) ε x.1 x.2 ξ
        let β (x : M × N) (ξ : CotangentFiber (n := n + m) x) : ℝ :=
          ∑ i, ∑ j, (D.patch i).rightProductCutoffWeight (C.inputEndomorphism.patch j) ε x.2 x.1 ξ
        ∀ a : globalSymbolSpace (n := n + m) (r := S.rank) (q := T.rank) S.Fiber T.Fiber 1,
          (∀ x ξ v, a.val x ξ (e x v) = f x (reciprocalTensorSymbol
            ((α x ξ : ℂ) • (p x.1 (l ξ)).toLinearMap)
            ((α x ξ : ℂ) • (pi x.1 (l ξ)).toLinearMap)
            ((β x ξ : ℂ) • (q x.2 (r ξ)).toLinearMap)
            ((β x ξ : ℂ) • (qi x.2 (r ξ)).toLinearMap) v)) →
        ∀ h : SmoothCotangentMetric (n := n + m) (M := M × N),
          (∀ (z : G × H) (x : M × N) (ξ : CotangentFiber (n := n + m) x),
            h.length (z • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M × N)
              𝓘(ℝ, VG × VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) ∞ z) ⟨x, ξ⟩).snd =
                h.length x ξ) →
        ∀ (Rb : ℝ) (_hRb : 0 < Rb)
          (b : homogeneousGlobalSymbolSpace (n := n + m) (r := S.rank) (q := T.rank)
            S.Fiber T.Fiber 1)
          (hb : IsEllipticGlobalSymbol S.Fiber T.Fiber b.val)
          (hbEq : ∀ (z : G × H) (x : M × N) (ξ : CotangentFiber (n := n + m) x), ξ ≠ 0 →
            equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG × VH) σ τ z b.val x ξ = b.val x ξ),
          (∀ x ξ, Rb ≤ h.length x ξ → b.val x ξ =
            ∫ z, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG × VH) σ τ z a.val x ξ ∂ν) →
        let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
        let := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
        let := isFiniteRank_model (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
        let := isFiniteRank_model (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
        let := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
        let := contMDiffSMul_smoothCotangent
          (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
        let : ContinuousSMul (G × H) (CotangentTotalSpace (n := n + m) (M := M × N)) :=
          ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG × VH))
            (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))).prod 𝓘(ℝ, CotangentModel (n + m))) ∞
        let pr := cotangentProjection (n := n + m) (M := M × N)
        ∀ (d : CompactSupportTriple (pr *ᵖ S.Fiber) (pr *ᵖ T.Fiber))
          (hd : d.IsEquivariant (σ.pullback pr (fun _ _ ↦ rfl))
            (τ.pullback pr (fun _ _ ↦ rfl))),
          (∀ (z : (d.controlᶜ : Set (CotangentTotalSpace (n := n + m) (M := M × N)))) v,
            d.boundary.linearEquiv z (e z.val.proj v) = f z.val.proj
              (reciprocalTensorSymbol (p z.val.proj.1 (l z.val.snd)).toLinearMap
                (pi z.val.proj.1 (l z.val.snd)).toLinearMap
                (q z.val.proj.2 (r z.val.snd)).toLinearMap
                (qi z.val.proj.2 (r z.val.snd)).toLinearMap v)) →
          (EquivariantSupportBundleTriple.ofBoundary
            (FiniteBundle.ofFamily (pr *ᵖ S.Fiber)) (FiniteBundle.ofFamily (pr *ᵖ T.Fiber))
            d (σ.pullback pr (fun _ _ ↦ rfl)) (τ.pullback pr (fun _ _ ↦ rfl)) hd).kZeroClass =
              equivariantHomogeneousSymbolKClass 𝓘(ℝ, VG × VH) σ τ 1 b hb hbEq := by
  classical
  intro _ _ _ _ i₀ i₁ j₀ j₁ _ _ _ _ _ _ _ _ _ c l r S T σ τ e f he hf hσ hτ
  obtain ⟨δ₁, hδ₁, hδ₁one, hα⟩ := C.exists_productCutoffWeight_sum_eq_one D.inputEndomorphism g k
  obtain ⟨δ₂, hδ₂, _, hβ⟩ := D.exists_rightProductCutoffWeight_sum_eq_one C.inputEndomorphism k g
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁one, ?_⟩
  intro ε hε hεδ α β a ha h hInv Rb hRb b hb hbEq hbAve _ _ _ _ _ _ _ pr d hd hdFormula
  let B := ellipticSymbolTriple b.val b.property.1.continuous hb
  have hB := ellipticSymbolTriple_isEquivariant 𝓘(ℝ, VG × VH) σ τ
    b.val b.property.1.continuous hb hbEq
  obtain ⟨K, hK, hKInv, hdK, hBK, hlen⟩ :=
    exists_invariant_control_of_product_metric_bound (A := G × H) g k h
      d.control Rb (2 * max R₁ R₂) hRb d.isCompact_control hd.invariant_control
      (fun t z ↦ hInv t z.proj z.snd)
  let η (x : M × N) (ξ : CotangentFiber (n := n + m) x) (a : G × H) :=
    (cotangentDiffeomorphMap (Diffeomorph.smul (M := M × N)
    𝓘(ℝ, VG × VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) ∞ a).symm ⟨x, ξ⟩).snd
  have hlength := product_cotangent_inverseOrbit_length g k gInv kInv
  have horbit := equivariantGlobalSymbolLinearMap_product_weighted_reciprocalTensor
    E₀ E₁ F₀ F₁ σ₀ σ₁ τ₀ τ₁ p pi q qi hp hpi hq hqi S T σ τ e f he hf a.val α β ha
  let := finiteDimensional_smoothBundle S
  let := finiteDimensional_smoothBundle T
  let := finiteDimensional_smoothBundle E₀
  let := finiteDimensional_smoothBundle E₁
  let := finiteDimensional_smoothBundle F₀
  let := finiteDimensional_smoothBundle F₁
  let : ∀ z, FiniteDimensional ℂ ((pr *ᵖ S.Fiber) z) := fun z ↦
    finiteDimensional_smoothBundle S z.proj
  let : ∀ z, FiniteDimensional ℂ ((pr *ᵖ T.Fiber) z) := fun z ↦
    finiteDimensional_smoothBundle T z.proj
  refine equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic
    (FiniteBundle.ofFamily (pr *ᵖ S.Fiber)) (FiniteBundle.ofFamily (pr *ᵖ T.Fiber))
    (σ.pullback pr (fun _ _ ↦ rfl)) (τ.pullback pr (fun _ _ ↦ rfl)) d B hd hB ?_
  refine d.equivariantlyHomotopic_of_averagedGradedTensor B
    (σ.pullback pr (fun _ _ ↦ rfl)) (τ.pullback pr (fun _ _ ↦ rfl)) hd hB
    K hK hKInv hdK hBK
    (fun z ↦ e z.proj) (fun z ↦ f z.proj)
    (fun z ↦ h₀.toCore z.proj.1) (fun z ↦ h₁.toCore z.proj.1)
    (fun z ↦ k₀.toCore z.proj.2) (fun z ↦ k₁.toCore z.proj.2)
    (fun z ↦ (p z.proj.1 (l z.snd)).toLinearMap)
    (fun z ↦ (pi z.proj.1 (l z.snd)).toLinearMap)
    (fun z ↦ (q z.proj.2 (r z.snd)).toLinearMap)
    (fun z ↦ (qi z.proj.2 (r z.snd)).toLinearMap)
    (fun z ↦ hpAdj z.proj.1 (l z.snd)) (fun z ↦ hqAdj z.proj.2 (r z.snd))
    (fun z t ↦ equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG × VH) σ τ t a.val
      z.val.proj z.val.snd)
    (fun z ↦ (continuous_equivariantGlobalSymbol_apply 𝓘(ℝ, VG × VH) σ τ hσ hτ
      a z.val.proj z.val.snd).integrable_of_hasCompactSupport (μ := ν)
        (HasCompactSupport.of_compactSpace _))
    (fun z t ↦ α (t⁻¹ • z.val.proj) (η z.val.proj z.val.snd t))
    (fun z t ↦ β (t⁻¹ • z.val.proj) (η z.val.proj z.val.snd t)) ?_ ?_ ?_ ?_
  · intro z v
    exact (d.enlarge_apply K hK hdK z (e z.val.proj v)).trans
      (hdFormula ⟨z.val, fun hz ↦ z.property (hdK hz)⟩ v)
  · intro z v
    exact (B.enlarge_apply K hK hBK z v).trans
      ((ellipticSymbolTriple_boundary_apply b.val b.property.1.continuous hb
        ⟨z.val, fun hz ↦ z.property (hBK hz)⟩ v).trans
          (congrArg (fun L : S.Fiber z.val.proj →L[ℂ] T.Fiber z.val.proj ↦ L v)
            (hbAve _ _ (hlen _ z.property).1)))
  · exact fun z t v ↦ horbit t z.val.proj z.val.snd v
  · intro z
    refine dominant_factor _ _ _ _ R₁ R₂ (hlen _ z.property).2 (hpBij _ _) (hqBij _ _) ?_ ?_
    · exact fun hdom t ↦ hα ε hε (hεδ.trans (min_le_left _ _)) _ _ _
        ((hlength _ _ t).2.trans_le (hdom.trans_eq (hlength _ _ t).1.symm))
    · exact fun hdom t ↦ hβ ε hε (hεδ.trans (min_le_right _ _)) _ _ _
        ((hlength _ _ t).1.trans_le (hdom.trans_eq (hlength _ _ t).2.symm))

end AtiyahSinger
