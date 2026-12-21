/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantFullSymbolProduct
public import LeanPool.AtiyahSinger.Geometry.CotangentGradedSumIso
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentGradedSumIso
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportFunctoriality
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTransport

/-!
# The original external product in the specified native graded bundles

Public module ID: M0540.

Pull the actual full Hermitian product through the original cotangent product
homeomorphism, then conjugate by the same given smooth graded identifications.
The resulting native support triple has the exact uncut matrix and the original
independent-group external product class, with all original actions retained.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct


private def continuousMapWithFormula {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : X → Y) (h : ∀ x, f x = g x) : C(X, Y) :=
  ⟨g, f.continuous.congr h⟩

private theorem continuousMapWithFormula_eq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : X → Y) (h : ∀ x, f x = g x) :
    f = continuousMapWithFormula f g h :=
  ContinuousMap.ext h

private theorem congr_pullback_on_source_vector
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {E F : Y → Type*} {E' F' : X → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)] [TopologicalSpace (TotalSpace Unit F)]
    [∀ z, AddCommGroup (E' z)] [∀ z, Module ℂ (E' z)] [TopologicalSpace (TotalSpace Unit E')]
    [∀ z, AddCommGroup (F' z)] [∀ z, Module ℂ (F' z)] [TopologicalSpace (TotalSpace Unit F')]
    (D : CompactSupportTriple E F) (c : C(X, Y)) (hc : IsProperMap c)
    (U : Iso (c *ᵖ E) E') (V : Iso (c *ᵖ F) F')
    (z : ((D.pullback c hc).controlᶜ : Set X)) (v : E (c z)) :
    ((D.pullback c hc).congr U V).boundary.linearEquiv z (U.linearEquiv z v) =
      V.linearEquiv z (D.boundary.linearEquiv ⟨c z, z.property⟩ v) := by
  rw [CompactSupportTriple.congr_apply]
  change V.linearEquiv z ((D.pullback c hc).boundary.linearEquiv z
    ((U.linearEquiv z).symm (U.linearEquiv z v))) = _
  have hinv := (U.linearEquiv z).symm_apply_apply v
  exact (congrArg (fun w ↦ V.linearEquiv z ((D.pullback c hc).boundary.linearEquiv z w)) hinv).trans
    (congrArg (V.linearEquiv z) (CompactSupportTriple.pullback_apply D c hc z v))

private theorem exists_equivariant_pulled_support_transport
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (A : EquivariantSupportBundleTriple G Y) (c original : C(X, Y))
    (hc : ∀ (g : G) z, c (g • z) = g • c z) (cp : IsProperMap c)
    (horiginal : ∀ (g : G) z, original (g • z) = g • original z)
    (originalProper : IsProperMap original) (hmap : original = c)
    (S T : FiniteBundle X) (ρ : EquivariantStructure G S.Fiber)
    (τ : EquivariantStructure G T.Fiber)
    (originalClass : EquivariantSupportTripleKZero G Y) (hclass : A.kZeroClass = originalClass) :
    let B := A.pullback c hc cp
    ∀ (u : Iso B.1.source.Fiber S.Fiber) (v : Iso B.1.target.Fiber T.Fiber),
      u.IsEquivariant B.2.sourceAction ρ → v.IsEquivariant B.2.targetAction τ →
      ∀ (source : ∀ x, B.1.source.Fiber x → S.Fiber x)
        (target : ∀ x, B.1.target.Fiber x → T.Fiber x)
        (symbol : ∀ x, B.1.source.Fiber x → B.1.target.Fiber x),
        (∀ x w, u.linearEquiv x w = source x w) →
        (∀ x w, v.linearEquiv x w = target x w) →
        (∀ (x : (B.1.datum.controlᶜ : Set X)) w,
          A.1.datum.boundary.linearEquiv ⟨c x, x.property⟩ w = symbol x w) →
        ∃ d : CompactSupportTriple S.Fiber T.Fiber,
          ∃ h : d.IsEquivariant ρ τ,
            (∀ (x : (d.controlᶜ : Set X)) w,
              d.boundary.linearEquiv x (source x w) = target x (symbol x w)) ∧
            (EquivariantSupportBundleTriple.ofBoundary S T d ρ τ h).kZeroClass =
              equivariantSupportTripleKZeroPullback original horiginal originalProper
                originalClass := by
  intro B u v hu hv source target symbol hsource htarget hsymbol
  obtain ⟨h, hs⟩ := exists_equivariantSupportTransport B S T ρ τ u v hu hv
  let d := B.1.datum.congr u v
  refine ⟨d, h, ?_, ?_⟩
  · intro x w
    exact (congrArg (d.boundary.linearEquiv x) (hsource x w).symm).trans
      ((congr_pullback_on_source_vector A.1.datum c cp u v x w).trans
        ((htarget x _).trans (congrArg (target x) (hsymbol x w))))
  · have hpull := (equivariantSupportTripleKZeroPullback_apply c hc cp A).symm
    have heq := hs.trans (hpull.trans
      (congrArg (equivariantSupportTripleKZeroPullback c hc cp) hclass))
    subst original
    exact heq

private def equivariantPullbackComparisonCongr
    {G X Y Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    {A : Y → Type*} [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    {B : Z → Type*} [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [TopologicalSpace (TotalSpace Unit A)] [TopologicalSpace (TotalSpace Unit B)]
    (a a' : C(X, Y)) (b : C(X, Z)) (ρ : EquivariantStructure G A) (σ : EquivariantStructure G B)
    (ha : ∀ (g : G) x, a (g • x) = g • a x) (ha' : ∀ (g : G) x, a' (g • x) = g • a' x)
    (hb : ∀ (g : G) x, b (g • x) = g • b x) (h : a = a')
    (lift : TotalSpace Unit A → TotalSpace Unit B)
    (iso : ∃ u : Iso (a *ᵖ A) (b *ᵖ B),
      ∀ x v, (⟨b x, u.linearEquiv x v⟩ : TotalSpace Unit B) = lift ⟨a x, v⟩)
    (equivariant : PullbackComparisonIsEquivariant a b ρ σ ha hb lift) :
    { u : Iso (a' *ᵖ A) (b *ᵖ B) // u.IsEquivariant (ρ.pullback a' ha') (σ.pullback b hb) ∧
      ∀ x v, (⟨b x, u.linearEquiv x v⟩ : TotalSpace Unit B) = lift ⟨a' x, v⟩ } := by
  subst a'
  exact ⟨iso.choose, equivariant iso.choose iso.choose_spec, iso.choose_spec⟩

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
  (σ₀ : letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    EquivariantStructure G E₀.Fiber)
  (σ₁ : letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    EquivariantStructure G E₁.Fiber)
  (τ₀ : letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    EquivariantStructure H F₀.Fiber)
  (τ₁ : letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    EquivariantStructure H F₁.Fiber)


variable [CompactSpace G] [CompactSpace H]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  isFiniteRank_pullback tensorTopology isFiniteRank_tensor sumTopology isFiniteRank_sum

-- Compare the original nested pullback, tensor and native sum models without changing witnesses.
/-- The native Hermitian representative of the specified cotangent product class. -/
def HasEquivariantNativeHermitianSupport
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (p : globalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber 1)
    (pi : globalSymbolSpace (n := n) (r := E₁.rank) (q := E₀.rank) E₁.Fiber E₀.Fiber 1)
    (q : globalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber 1)
    (qi : globalSymbolSpace (n := m) (r := F₁.rank) (q := F₀.rank) F₁.Fiber F₀.Fiber 1) : Prop :=
    let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    let : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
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
    let := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    let := contMDiffSMul_smoothCotangent (n := n + m) (G := G × H)
      (M := M × N) 𝓘(ℝ, VG × VH)
    let : ContinuousSMul (G × H) (CotangentTotalSpace (n := n + m) (M := M × N)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG × VH))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))).prod 𝓘(ℝ, CotangentModel (n + m))) ∞
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    let := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    let := contMDiffSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    let : ContinuousSMul H (CotangentTotalSpace (n := m) (M := N)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VH))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, CotangentModel m)) ∞
    let : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
      MulAction.compHom _ (ContinuousMonoidHom.fst G H).toMonoidHom
    let : ContinuousSMul (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    let : MulAction (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
      MulAction.compHom _ (ContinuousMonoidHom.snd G H).toMonoidHom
    let : ContinuousSMul (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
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
    let := externalTensorFiberNormedAddCommGroup (r := E₁.rank) (s := F₀.rank)
      E₁.Fiber F₀.Fiber
    let := externalTensorFiberNormedSpace (r := E₁.rank) (s := F₀.rank)
      E₁.Fiber F₀.Fiber
    let := externalTensorTopology (r := E₁.rank) (s := F₀.rank)
      E₁.Fiber F₀.Fiber
    let := externalTensorFiberBundle (n := n) (m := m) (r := E₁.rank) (s := F₀.rank)
      E₁.Fiber F₀.Fiber
    let := externalTensorVectorBundle (n := n) (m := m) (r := E₁.rank) (s := F₀.rank)
      E₁.Fiber F₀.Fiber
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := E₁.rank) (s := F₀.rank)
      E₁.Fiber F₀.Fiber
    let := externalTensorFiberNormedAddCommGroup (r := E₀.rank) (s := F₁.rank)
      E₀.Fiber F₁.Fiber
    let := externalTensorFiberNormedSpace (r := E₀.rank) (s := F₁.rank)
      E₀.Fiber F₁.Fiber
    let := externalTensorTopology (r := E₀.rank) (s := F₁.rank)
      E₀.Fiber F₁.Fiber
    let := externalTensorFiberBundle (n := n) (m := m) (r := E₀.rank) (s := F₁.rank)
      E₀.Fiber F₁.Fiber
    let := externalTensorVectorBundle (n := n) (m := m) (r := E₀.rank) (s := F₁.rank)
      E₀.Fiber F₁.Fiber
    let := externalTensorIsSmoothComplexBundle (n := n) (m := m) (r := E₀.rank) (s := F₁.rank)
      E₀.Fiber F₁.Fiber
    ∀ (S T : SmoothFiniteComplexBundle (n := n + m) (M × N))
      (σ : letI := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
        EquivariantStructure (G × H) S.Fiber)
      (τ : letI := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
        EquivariantStructure (G × H) T.Fiber)
      (e : ∀ x : M × N, ((externalTensorFiber E₀.Fiber F₀.Fiber x) ×
        (externalTensorFiber E₁.Fiber F₁.Fiber x)) ≃ₗ[ℂ] S.Fiber x)
      (f : ∀ x : M × N, ((externalTensorFiber E₁.Fiber F₀.Fiber x) ×
        (externalTensorFiber E₀.Fiber F₁.Fiber x)) ≃ₗ[ℂ] T.Fiber x)
      (_he₀ : IsSmoothBundleMap (n := n + m) (r := E₀.rank * F₀.rank) (q := S.rank)
        (fun x ↦ (e x).toLinearMap.comp (LinearMap.inl ℂ
          (externalTensorFiber E₀.Fiber F₀.Fiber x)
          (externalTensorFiber E₁.Fiber F₁.Fiber x))))
      (_he₁ : IsSmoothBundleMap (n := n + m) (r := E₁.rank * F₁.rank) (q := S.rank)
        (fun x ↦ (e x).toLinearMap.comp (LinearMap.inr ℂ
          (externalTensorFiber E₀.Fiber F₀.Fiber x)
          (externalTensorFiber E₁.Fiber F₁.Fiber x))))
      (_hf₀ : IsSmoothBundleMap (n := n + m) (r := E₁.rank * F₀.rank) (q := T.rank)
        (fun x ↦ (f x).toLinearMap.comp (LinearMap.inl ℂ
          (externalTensorFiber E₁.Fiber F₀.Fiber x)
          (externalTensorFiber E₀.Fiber F₁.Fiber x))))
      (_hf₁ : IsSmoothBundleMap (n := n + m) (r := E₀.rank * F₁.rank) (q := T.rank)
        (fun x ↦ (f x).toLinearMap.comp (LinearMap.inr ℂ
          (externalTensorFiber E₁.Fiber F₀.Fiber x)
          (externalTensorFiber E₀.Fiber F₁.Fiber x)))),
    let := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin T.rank)) T.Fiber
    (∀ (z : G × H) (x : M × N) v, σ.linearMap z x (e x v) = e (z • x)
      (TensorProduct.map (σ₀.linearMap z.1 x.1) (τ₀.linearMap z.2 x.2) v.1,
        TensorProduct.map (σ₁.linearMap z.1 x.1) (τ₁.linearMap z.2 x.2) v.2)) →
    (∀ (z : G × H) (x : M × N) v, τ.linearMap z x (f x v) = f (z • x)
      (TensorProduct.map (σ₁.linearMap z.1 x.1) (τ₀.linearMap z.2 x.2) v.1,
        TensorProduct.map (σ₀.linearMap z.1 x.1) (τ₁.linearMap z.2 x.2) v.2)) →
    let pr := cotangentProjection (n := n + m) (M := M × N)
    let c : C(CotangentTotalSpace (n := n + m) (M := M × N),
        CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N)) :=
      ⟨cotangentProductHomeomorph (n := n) (m := m) M N,
        (cotangentProductHomeomorph (n := n) (m := m) M N).continuous⟩
    let hc := cotangentProductHomeomorph_equivariant (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    let cp := (cotangentProductHomeomorph (n := n) (m := m) M N).isProperMap
    let c₀ := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
    let l (ξ : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] ℝ) :=
      (ξ.comp c₀.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    let r (ξ : EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] ℝ) :=
      (ξ.comp c₀.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    ∃ d : CompactSupportTriple (pr *ᵖ S.Fiber) (pr *ᵖ T.Fiber),
      ∃ hd : d.IsEquivariant (σ.pullback pr (fun _ _ ↦ rfl))
          (τ.pullback pr (fun _ _ ↦ rfl)),
        (∀ (z : (d.controlᶜ : Set (CotangentTotalSpace (n := n + m) (M := M × N)))) v,
          d.boundary.linearEquiv z (e z.val.proj v) = f z.val.proj
            (reciprocalTensorSymbol (p.val z.val.proj.1 (l z.val.snd)).toLinearMap
              (pi.val z.val.proj.1 (l z.val.snd)).toLinearMap
              (q.val z.val.proj.2 (r z.val.snd)).toLinearMap
              (qi.val z.val.proj.2 (r z.val.snd)).toLinearMap v)) ∧
        (EquivariantSupportBundleTriple.ofBoundary
          (FiniteBundle.ofFamily (pr *ᵖ S.Fiber)) (FiniteBundle.ofFamily (pr *ᵖ T.Fiber)) d
          (σ.pullback pr (fun _ _ ↦ rfl)) (τ.pullback pr (fun _ _ ↦ rfl)) hd).kZeroClass =
            equivariantSupportTripleKZeroPullback c hc cp
              (equivariantSupportKZeroDifferentGroupExternalProduct
                (equivariantHomogeneousSymbolKClass 𝓘(ℝ, VG) σ₀ σ₁ 1 p₀ hp₀ hp₀Eq)
                (equivariantHomogeneousSymbolKClass 𝓘(ℝ, VH) τ₀ τ₁ 1 q₀ hq₀ hq₀Eq))

/-- The exact native uncut Hermitian boundary has the original cotangent product class. -/
theorem exists_equivariantNativeHermitianSupport_of_tail
    (p₀ : homogeneousGlobalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank)
      E₀.Fiber E₁.Fiber 1)
    (q₀ : homogeneousGlobalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank)
      F₀.Fiber F₁.Fiber 1)
    (hp₀ : IsEllipticGlobalSymbol E₀.Fiber E₁.Fiber p₀.val)
    (hq₀ : IsEllipticGlobalSymbol F₀.Fiber F₁.Fiber q₀.val)
    (hp₀Eq : ∀ (z : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p₀.val x ξ = p₀.val x ξ)
    (hq₀Eq : ∀ (z : H) (x : N) (ξ : CotangentFiber (n := m) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q₀.val x ξ = q₀.val x ξ)
    (p : globalSymbolSpace (n := n) (r := E₀.rank) (q := E₁.rank) E₀.Fiber E₁.Fiber 1)
    (pi : globalSymbolSpace (n := n) (r := E₁.rank) (q := E₀.rank) E₁.Fiber E₀.Fiber 1)
    (q : globalSymbolSpace (n := m) (r := F₀.rank) (q := F₁.rank) F₀.Fiber F₁.Fiber 1)
    (qi : globalSymbolSpace (n := m) (r := F₁.rank) (q := F₀.rank) F₁.Fiber F₀.Fiber 1)
    (hp : ∀ z : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₀ σ₁ z p.val = p.val)
    (hpi : ∀ z : G, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σ₁ σ₀ z pi.val = pi.val)
    (hq : ∀ z : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₀ τ₁ z q.val = q.val)
    (hqi : ∀ z : H, equivariantGlobalSymbolLinearMap 𝓘(ℝ, VH) τ₁ τ₀ z qi.val = qi.val)
    (g : SmoothCotangentMetric (n := n) (M := M))
    (k : SmoothCotangentMetric (n := m) (M := N))
    (gInv : ∀ (a : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := M)
        𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ a) ⟨x, ξ⟩).snd = g.length x ξ)
    (kInv : ∀ (a : H) (x : N) (ξ : CotangentFiber (n := m) x),
      k.length (a • x) (cotangentDiffeomorphMap (Diffeomorph.smul (M := N)
        𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ a) ⟨x, ξ⟩).snd = k.length x ξ)
    (R₁ R₂ : ℝ) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hpTail : ∀ x ξ, R₁ ≤ g.length x ξ → p.val x ξ = p₀.val x ξ)
    (hqTail : ∀ x ξ, R₂ ≤ k.length x ξ → q.val x ξ = q₀.val x ξ)
    (h₀ : SmoothHermitianMetric (n := n) (r := E₀.rank) E₀.Fiber)
    (h₁ : SmoothHermitianMetric (n := n) (r := E₁.rank) E₁.Fiber)
    (k₀ : SmoothHermitianMetric (n := m) (r := F₀.rank) F₀.Fiber)
    (k₁ : SmoothHermitianMetric (n := m) (r := F₁.rank) F₁.Fiber)
    (hpAdj : ∀ x ξ u v, h₁.pairing x (p.val x ξ u) v = h₀.pairing x u (pi.val x ξ v))
    (hqAdj : ∀ x ξ u v, k₁.pairing x (q.val x ξ u) v = k₀.pairing x u (qi.val x ξ v)) :
    HasEquivariantNativeHermitianSupport E₀ E₁ F₀ F₁ σ₀ σ₁ τ₀ τ₁
      p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq p pi q qi := by
  unfold HasEquivariantNativeHermitianSupport
  classical
  have hProduct := exists_equivariantFullSymbolProduct_of_tail E₀ E₁ F₀ F₁ σ₀ σ₁ τ₀ τ₁
    p₀ q₀ hp₀ hq₀ hp₀Eq hq₀Eq p pi q qi hp hpi hq hqi g k gInv kInv
    R₁ R₂ hR₁ hR₂ hpTail hqTail h₀ h₁ k₀ k₁ hpAdj hqAdj
  intro _ _ _ _ _ _ _ _
  let pM := cotangentProjection (n := n) (M := M)
  let pN := cotangentProjection (n := m) (M := N)
  let A₀ := FiniteBundle.ofFamily (pM *ᵖ E₀.Fiber)
  let A₁ := FiniteBundle.ofFamily (pM *ᵖ E₁.Fiber)
  let B₀ := FiniteBundle.ofFamily (pN *ᵖ F₀.Fiber)
  let B₁ := FiniteBundle.ofFamily (pN *ᵖ F₁.Fiber)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ S T σ τ e f he₀ he₁ hf₀ hf₁ _ _ _ _ he hf pr c hc cp _ l r
  let coordinates (z : CotangentTotalSpace (n := n + m) (M := M × N)) :
      CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N) :=
    (⟨z.proj.1, l z.snd⟩, ⟨z.proj.2, r z.snd⟩)
  have hCoordinates (z) : c z = coordinates z := cotangentProductHomeomorph_apply z
  let c' := continuousMapWithFormula c coordinates hCoordinates
  have hcMap : c = c' := continuousMapWithFormula_eq c coordinates hCoordinates
  let μProd : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M) ×
      CotangentTotalSpace (n := m) (M := N)) := Prod.mulAction
  have hc' (z : G × H) (x : CotangentTotalSpace (n := n + m) (M := M × N)) :=
    (hCoordinates (z • x)).symm.trans
      ((hc z x).trans (congrArg (fun y ↦ @SMul.smul _ _ μProd.toSMul z y) (hCoordinates x)))
  have cp' : IsProperMap c' := hcMap ▸ cp
  let S₀ := cotangentGradedTensorSum A₀ A₁ B₀ B₁
  let T₀ := cotangentGradedTensorSum A₁ A₀ B₀ B₁
  let := S₀.totalTopology
  let := T₀.totalTopology
  let ρ₀ := (σ₀.pullback pM (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.fst G H)
  let ρ₁ := (σ₁.pullback pM (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.fst G H)
  let κ₀ := (τ₀.pullback pN (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.snd G H)
  let κ₁ := (τ₁.pullback pN (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.snd G H)
  let ρS := cotangentGradedTensorSumAction A₀ A₁ B₀ B₁ ρ₀ ρ₁ κ₀ κ₁
  let ρT := cotangentGradedTensorSumAction A₁ A₀ B₀ B₁ ρ₁ ρ₀ κ₀ κ₁
  -- Both prescribed graded sums use the original tensor and pullback bundle topologies.
  let liftSource (w : TotalSpace Unit S₀.Fiber) : TotalSpace Unit S.Fiber :=
    ⟨(w.proj.1.proj, w.proj.2.proj), e (w.proj.1.proj, w.proj.2.proj) w.snd⟩
  let liftTarget (w : TotalSpace Unit T₀.Fiber) : TotalSpace Unit T.Fiber :=
    ⟨(w.proj.1.proj, w.proj.2.proj), f (w.proj.1.proj, w.proj.2.proj) w.snd⟩
  let sourceIso := exists_cotangentGradedSumIso E₀ E₁ F₀ F₁ S e he₀ he₁
  let targetIso := exists_cotangentGradedSumIso E₁ E₀ F₀ F₁ T f hf₀ hf₁
  have sourceEquivariant := cotangentGradedSumIso_isEquivariant (VG := VG) (VH := VH)
    E₀ E₁ F₀ F₁ σ₀ σ₁ τ₀ τ₁ S σ e he
  have targetEquivariant := cotangentGradedSumIso_isEquivariant (VG := VG) (VH := VH)
    E₁ E₀ F₀ F₁ σ₁ σ₀ τ₀ τ₁ T τ f hf
  let source := equivariantPullbackComparisonCongr
    (A := S₀.Fiber) (B := S.Fiber)
    c c' pr ρS σ hc hc' (fun _ _ ↦ rfl) hcMap liftSource sourceIso sourceEquivariant
  let target := equivariantPullbackComparisonCongr
    (A := T₀.Fiber) (B := T.Fiber)
    c c' pr ρT τ hc hc' (fun _ _ ↦ rfl) hcMap liftTarget targetIso targetEquivariant
  let U := source.val
  let V := target.val
  have hUequivariant := source.property.1
  have hVequivariant := target.property.1
  have hU := source.property.2
  have hV := target.property.2
  let D := hProduct.choose
  have hD := hProduct.choose_spec.2.choose
  have hDFormula := hProduct.choose_spec.2.choose_spec.1
  have hDClass := hProduct.choose_spec.2.choose_spec.2
  let A := EquivariantSupportBundleTriple.ofBoundary S₀ T₀ D ρS ρT hD
  have transported := exists_equivariant_pulled_support_transport A c' c hc' cp' hc cp hcMap
    (FiniteBundle.ofFamily (pr *ᵖ S.Fiber)) (FiniteBundle.ofFamily (pr *ᵖ T.Fiber))
    (σ.pullback pr (fun _ _ ↦ rfl)) (τ.pullback pr (fun _ _ ↦ rfl))
    _ hDClass U V hUequivariant hVequivariant
    (fun z w ↦ e z.proj w) (fun z w ↦ f z.proj w)
    (fun z w ↦ reciprocalTensorSymbol (p.val z.proj.1 (l z.snd)).toLinearMap
      (pi.val z.proj.1 (l z.snd)).toLinearMap (q.val z.proj.2 (r z.snd)).toLinearMap
      (qi.val z.proj.2 (r z.snd)).toLinearMap w)
    (fun z w ↦ TotalSpace.mk_injective (F := Unit) (E := S.Fiber) z.proj (hU z w))
    (fun z w ↦ TotalSpace.mk_injective (F := Unit) (E := T.Fiber) z.proj (hV z w))
    (fun z w ↦ LinearMap.congr_fun (hDFormula ⟨c' z.val, z.property⟩) w)
  exact transported

end AtiyahSinger
