/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentExternalTensorIso
public import LeanPool.AtiyahSinger.Geometry.SmoothSumBundleIso
public import LeanPool.AtiyahSinger.Geometry.SmoothFiniteComplexBundle
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenBundleGluing

/-!
# The prescribed native graded bundle on the product cotangent space

Public module ID: M1149.

The same two tensor factors and the same smooth sum equivalence determine an
actual isomorphism from the cotangent pullback of the original external sum.
The equality of total vectors records the exact given fiber map even before
unfolding the chosen inverse in the original cotangent homeomorphism.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct


attribute [local instance] tensorTopology isFiniteRank_tensor sumTopology isFiniteRank_sum
  isFiniteRank_pullback

universe fiber

private theorem exists_vectorPreservingPullbackIso_of_eq
    {X Y Z : Type*} [TopologicalSpace Z]
    {A : X → Type fiber} {B : Y → Type fiber}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)] [TopologicalSpace (TotalSpace Unit B)]
    {f g : Z → X} (p : Z → Y) (h : f = g)
    (hf : ∃ u : Iso (f *ᵖ A) (p *ᵖ B), ∀ z w, HEq (u.linearEquiv z w) w) :
    ∃ u : Iso (g *ᵖ A) (p *ᵖ B), ∀ z w, HEq (u.linearEquiv z w) w :=
  h ▸ hf

private theorem exists_pullbackIso_with_value_of_eq
    {X Y Z : Type*} [TopologicalSpace Z]
    {A : X → Type*} {B : Y → Type*}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)] [TopologicalSpace (TotalSpace Unit B)]
    {f g : Z → X} (p : Z → Y) (h : f = g)
    (val : Z → ∀ x, A x → TotalSpace Unit B)
    (hg : ∃ u : Iso (g *ᵖ A) (p *ᵖ B),
      ∀ z w, (⟨p z, u.linearEquiv z w⟩ : TotalSpace Unit B) = val z (g z) w) :
    ∃ u : Iso (f *ᵖ A) (p *ᵖ B),
      ∀ z w, (⟨p z, u.linearEquiv z w⟩ : TotalSpace Unit B) = val z (f z) w :=
  h.symm ▸ hg

private theorem exists_sumPullbackIso_of_components
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (c : C(Z, X)) (p : C(Z, Y)) (A₀ A₁ : FiniteBundle X) (B₀ B₁ : FiniteBundle Y)
    {G : Y → Type*} [∀ y, AddCommGroup (G y)] [∀ y, Module ℂ (G y)]
    [TopologicalSpace (TotalSpace Unit G)]
    (u₀ : Iso (A₀.pullback c).Fiber (B₀.pullback p).Fiber)
    (u₁ : Iso (A₁.pullback c).Fiber (B₁.pullback p).Fiber)
    (v : Iso (B₀.sum B₁).Fiber G) :
    ∃ U : Iso ((A₀.sum A₁).pullback c).Fiber (p *ᵖ G),
      ∀ z w, U.linearEquiv z w =
        v.linearEquiv (p z) (u₀.linearEquiv z w.1, u₁.linearEquiv z w.2) :=
  ⟨(sumPullbackIso c A₀ A₁).trans
    ((u₀.sum u₁).trans ((sumPullbackIso p B₀ B₁).symm.trans (v.pullback p))), fun _ _ ↦ rfl⟩

variable {n m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  (E₀ E₁ : SmoothFiniteComplexBundle (n := n) M)
  (F₀ F₁ : SmoothFiniteComplexBundle (n := m) N)

-- The comparison composes the actual tensor, pullback and sum topologies with the given e.
/-- The actual cotangent external sum maps by the same prescribed native sum equivalence. -/
theorem exists_cotangentGradedSumIso :
    letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := externalTensorFiberNormedAddCommGroup (r := E₀.rank) (s := F₀.rank)
      E₀.Fiber F₀.Fiber
    letI := externalTensorFiberNormedSpace (r := E₀.rank) (s := F₀.rank)
      E₀.Fiber F₀.Fiber
    letI := externalTensorTopology (r := E₀.rank) (s := F₀.rank)
      E₀.Fiber F₀.Fiber
    letI := externalTensorFiberBundle (n := n) (m := m) (r := E₀.rank) (s := F₀.rank)
      E₀.Fiber F₀.Fiber
    letI := externalTensorVectorBundle (n := n) (m := m) (r := E₀.rank) (s := F₀.rank)
      E₀.Fiber F₀.Fiber
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := E₀.rank) (s := F₀.rank)
      E₀.Fiber F₀.Fiber
    letI := externalTensorFiberNormedAddCommGroup (r := E₁.rank) (s := F₁.rank)
      E₁.Fiber F₁.Fiber
    letI := externalTensorFiberNormedSpace (r := E₁.rank) (s := F₁.rank)
      E₁.Fiber F₁.Fiber
    letI := externalTensorTopology (r := E₁.rank) (s := F₁.rank)
      E₁.Fiber F₁.Fiber
    letI := externalTensorFiberBundle (n := n) (m := m) (r := E₁.rank) (s := F₁.rank)
      E₁.Fiber F₁.Fiber
    letI := externalTensorVectorBundle (n := n) (m := m) (r := E₁.rank) (s := F₁.rank)
      E₁.Fiber F₁.Fiber
    letI := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := E₁.rank) (s := F₁.rank)
      E₁.Fiber F₁.Fiber
    ∀ (S : SmoothFiniteComplexBundle (n := n + m) (M × N))
      (e : ∀ x : M × N, (externalTensorFiber E₀.Fiber F₀.Fiber x ×
        externalTensorFiber E₁.Fiber F₁.Fiber x) ≃ₗ[ℂ] S.Fiber x)
      (_he₀ : IsSmoothBundleMap (n := n + m) (r := E₀.rank * F₀.rank) (q := S.rank)
        (fun x ↦ (e x).toLinearMap.comp (LinearMap.inl ℂ
          (externalTensorFiber E₀.Fiber F₀.Fiber x)
          (externalTensorFiber E₁.Fiber F₁.Fiber x))))
      (_he₁ : IsSmoothBundleMap (n := n + m) (r := E₁.rank * F₁.rank) (q := S.rank)
        (fun x ↦ (e x).toLinearMap.comp (LinearMap.inr ℂ
          (externalTensorFiber E₀.Fiber F₀.Fiber x)
          (externalTensorFiber E₁.Fiber F₁.Fiber x)))),
    letI := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
    let pM := cotangentProjection (n := n) (M := M)
    let pN := cotangentProjection (n := m) (M := N)
    let p := cotangentProjection (n := n + m) (M := M × N)
    let c := cotangentProductHomeomorph (n := n) (m := m) M N
    let A₀ : FiniteBundle
        (CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N)) :=
      ((FiniteBundle.ofFamily (pM *ᵖ E₀.Fiber)).pullback ContinuousMap.fst).tensor
      ((FiniteBundle.ofFamily (pN *ᵖ F₀.Fiber)).pullback ContinuousMap.snd)
    let A₁ : FiniteBundle
        (CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N)) :=
      ((FiniteBundle.ofFamily (pM *ᵖ E₁.Fiber)).pullback ContinuousMap.fst).tensor
      ((FiniteBundle.ofFamily (pN *ᵖ F₁.Fiber)).pullback ContinuousMap.snd)
    letI := A₀.totalTopology
    letI := A₁.totalTopology
    letI := (A₀.sum A₁).totalTopology
    ∃ U : Iso ((c : _ → _) *ᵖ (A₀.sum A₁).Fiber) (p *ᵖ S.Fiber),
      ∀ z w, (⟨z.proj, U.linearEquiv z w⟩ : TotalSpace Unit S.Fiber) =
        ⟨((c z).1.proj, (c z).2.proj), e ((c z).1.proj, (c z).2.proj) w⟩ := by
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := externalTensorFiberNormedAddCommGroup (r := E₀.rank) (s := F₀.rank)
    E₀.Fiber F₀.Fiber
  let := externalTensorFiberNormedSpace (r := E₀.rank) (s := F₀.rank)
    E₀.Fiber F₀.Fiber
  let := externalTensorTopology (r := E₀.rank) (s := F₀.rank)
    E₀.Fiber F₀.Fiber
  let := externalTensorFiberBundle (n := n) (m := m) (r := E₀.rank) (s := F₀.rank)
    E₀.Fiber F₀.Fiber
  let := externalTensorVectorBundle (n := n) (m := m) (r := E₀.rank) (s := F₀.rank)
    E₀.Fiber F₀.Fiber
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := E₀.rank) (s := F₀.rank)
    E₀.Fiber F₀.Fiber
  let := externalTensorFiberNormedAddCommGroup (r := E₁.rank) (s := F₁.rank)
    E₁.Fiber F₁.Fiber
  let := externalTensorFiberNormedSpace (r := E₁.rank) (s := F₁.rank)
    E₁.Fiber F₁.Fiber
  let := externalTensorTopology (r := E₁.rank) (s := F₁.rank)
    E₁.Fiber F₁.Fiber
  let := externalTensorFiberBundle (n := n) (m := m) (r := E₁.rank) (s := F₁.rank)
    E₁.Fiber F₁.Fiber
  let := externalTensorVectorBundle (n := n) (m := m) (r := E₁.rank) (s := F₁.rank)
    E₁.Fiber F₁.Fiber
  let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := E₁.rank) (s := F₁.rank)
    E₁.Fiber F₁.Fiber
  intro S e he₀ he₁ pM pN p c₀ A₀ A₁
  let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin (E₀.rank * F₀.rank)))
    (externalTensorFiber E₀.Fiber F₀.Fiber)
  let := modelTopology (EuclideanSpace ℂ (Fin (E₁.rank * F₁.rank)))
    (externalTensorFiber E₁.Fiber F₁.Fiber)
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin (E₀.rank * F₀.rank)))
    (externalTensorFiber E₀.Fiber F₀.Fiber)
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin (E₁.rank * F₁.rank)))
    (externalTensorFiber E₁.Fiber F₁.Fiber)
  let c : C(CotangentTotalSpace (n := n + m) (M := M × N),
      CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N)) :=
    { toFun := fun z ↦
        (⟨z.proj.1, (z.snd.comp EuclideanSpace.finAddEquivProd.symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin m)))⟩,
        ⟨z.proj.2, (z.snd.comp EuclideanSpace.finAddEquivProd.symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin m)))⟩)
      continuous_toFun := c₀.continuous.congr cotangentProductHomeomorph_apply }
  have hc : (c₀ : _ → _) = c := funext cotangentProductHomeomorph_apply
  let := A₀.totalTopology
  let := A₁.totalTopology
  let := (A₀.sum A₁).totalTopology
  let B₀ := FiniteBundle.ofFamily (externalTensorFiber E₀.Fiber F₀.Fiber)
  let B₁ := FiniteBundle.ofFamily (externalTensorFiber E₁.Fiber F₁.Fiber)
  have h₀ := exists_cotangentExternalTensorIso (n := n) (m := m)
    (r := E₀.rank) (s := F₀.rank) E₀.Fiber F₀.Fiber
  have h₁ := exists_cotangentExternalTensorIso (n := n) (m := m)
    (r := E₁.rank) (s := F₁.rank) E₁.Fiber F₁.Fiber
  change ∃ a : Iso ((c₀ : _ → _) *ᵖ A₀.Fiber) (p *ᵖ B₀.Fiber),
    ∀ z w, HEq (a.linearEquiv z w) w at h₀
  change ∃ a : Iso ((c₀ : _ → _) *ᵖ A₁.Fiber) (p *ᵖ B₁.Fiber),
    ∀ z w, HEq (a.linearEquiv z w) w at h₁
  have h₀c := exists_vectorPreservingPullbackIso_of_eq
    (A := A₀.Fiber) (B := B₀.Fiber) (p : _ → _) hc h₀
  have h₁c := exists_vectorPreservingPullbackIso_of_eq
    (A := A₁.Fiber) (B := B₁.Fiber) (p : _ → _) hc h₁
  let u₀ := h₀c.choose
  let u₁ := h₁c.choose
  have hu₀ := h₀c.choose_spec
  have hu₁ := h₁c.choose_spec
  have hNative := exists_sumBundleIso_of_smooth e he₀ he₁
  let v := hNative.choose
  have hv := hNative.choose_spec
  have hSum := exists_sumPullbackIso_of_components c p A₀ A₁ B₀ B₁ u₀ u₁ v
  refine exists_pullbackIso_with_value_of_eq (A := (A₀.sum A₁).Fiber) (B := S.Fiber) (p : _ → _) hc
    (fun _ x w ↦ ⟨(x.1.proj, x.2.proj), e (x.1.proj, x.2.proj) w⟩) ?_
  refine ⟨hSum.choose, ?_⟩
  intro z w
  apply congrArg (TotalSpace.mk z.proj)
  have hComponents : (u₀.linearEquiv z w.1, u₁.linearEquiv z w.2) = w :=
    Prod.ext (eq_of_heq (hu₀ z w.1)) (eq_of_heq (hu₁ z w.2))
  exact (hSum.choose_spec z w).trans
    ((congrArg (v.linearEquiv (p z)) hComponents).trans (hv (p z) w))

end AtiyahSinger
