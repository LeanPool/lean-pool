/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentProduct
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Geometry.SmoothFiniteComplexBundle
public import LeanPool.AtiyahSinger.Topology.EquivariantBundleTensor
public import LeanPool.AtiyahSinger.Topology.EquivariantPullbackMap
public import LeanPool.AtiyahSinger.Topology.EquivariantRestriction
public import LeanPool.AtiyahSinger.Topology.ModelBundleTopology

/-!
# Equivariance of the specified native cotangent graded sum

Public module ID: M1183.

The exact total-vector formula of the native sum isomorphism transports the
original four factor actions. Source actions are the original cotangent
projection pullbacks, independent-group restrictions, external pullbacks,
and tensor sum. The target is the original native action pulled to its
cotangent space. No new equivariant structure is substituted.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct

attribute [local instance] tensorTopology isFiniteRank_tensor sumTopology isFiniteRank_sum
  isFiniteRank_pullback


/-- Take the sum of the two matching parity tensor products over the product base. -/
@[reducible]
def cotangentGradedTensorSum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A₀ A₁ : FiniteBundle X) (B₀ B₁ : FiniteBundle Y) : FiniteBundle (X × Y) :=
  ((A₀.pullback ContinuousMap.fst).tensor (B₀.pullback ContinuousMap.snd)).sum
    ((A₁.pullback ContinuousMap.fst).tensor (B₁.pullback ContinuousMap.snd))

/-- The sum uses the two original product-base tensor actions. -/
def cotangentGradedTensorSumAction {K X Y : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction K X] [ContinuousSMul K X] [MulAction K Y] [ContinuousSMul K Y]
    (A₀ A₁ : FiniteBundle X) (B₀ B₁ : FiniteBundle Y)
    (ρ₀ : EquivariantStructure K A₀.Fiber) (ρ₁ : EquivariantStructure K A₁.Fiber)
    (κ₀ : EquivariantStructure K B₀.Fiber) (κ₁ : EquivariantStructure K B₁.Fiber) :
    EquivariantStructure K (cotangentGradedTensorSum A₀ A₁ B₀ B₁).Fiber := by
  let f : C(X × Y, X) := ContinuousMap.fst
  let g : C(X × Y, Y) := ContinuousMap.snd
  let := ((A₀.pullback f).tensor (B₀.pullback g)).totalTopology
  let := ((A₁.pullback f).tensor (B₁.pullback g)).totalTopology
  exact ((ρ₀.pullback f (fun _ _ ↦ rfl)).tensor (κ₀.pullback g (fun _ _ ↦ rfl))).sum
    ((ρ₁.pullback f (fun _ _ ↦ rfl)).tensor (κ₁.pullback g (fun _ _ ↦ rfl)))

private theorem cotangentGradedTensorSumAction_apply {K X Y : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction K X] [ContinuousSMul K X] [MulAction K Y] [ContinuousSMul K Y]
    (A₀ A₁ : FiniteBundle X) (B₀ B₁ : FiniteBundle Y)
    (ρ₀ : EquivariantStructure K A₀.Fiber) (ρ₁ : EquivariantStructure K A₁.Fiber)
    (κ₀ : EquivariantStructure K B₀.Fiber) (κ₁ : EquivariantStructure K B₁.Fiber)
    (g : K) (z : X × Y) (v : (cotangentGradedTensorSum A₀ A₁ B₀ B₁).Fiber z) :
    (cotangentGradedTensorSumAction A₀ A₁ B₀ B₁ ρ₀ ρ₁ κ₀ κ₁).linearMap g z v =
      (TensorProduct.map (ρ₀.linearMap g z.1) (κ₀.linearMap g z.2) v.1,
        TensorProduct.map (ρ₁.linearMap g z.1) (κ₁.linearMap g z.2) v.2) := rfl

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


/-- A specified map of total spaces determines equivariance of its pullback comparison. -/
abbrev PullbackComparisonIsEquivariant {K X Y Z : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
    [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z]
    {A : Y → Type*} {B : Z → Type*}
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [TopologicalSpace (TotalSpace Unit A)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [TopologicalSpace (TotalSpace Unit B)]
    (a : C(X, Y)) (b : C(X, Z)) (ρ : EquivariantStructure K A) (σ : EquivariantStructure K B)
    (ha : ∀ (k : K) x, a (k • x) = k • a x)
    (hb : ∀ (k : K) x, b (k • x) = k • b x)
    (lift : TotalSpace Unit A → TotalSpace Unit B) : Prop :=
  ∀ U : Iso (a *ᵖ A) (b *ᵖ B),
    (∀ x v, (⟨b x, U.linearEquiv x v⟩ : TotalSpace Unit B) = lift ⟨a x, v⟩) →
      U.IsEquivariant (ρ.pullback a ha) (σ.pullback b hb)

/-- The specified native sum isomorphism intertwines the original cotangent factor actions. -/
theorem cotangentGradedSumIso_isEquivariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin E₁.rank)) E₁.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F₁.rank)) F₁.Fiber
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    letI : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod G H
    letI : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    letI : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (X := M)
        (f := (ContinuousMonoidHom.fst G H).toMonoidHom)
        (ContinuousMonoidHom.fst G H).continuous
    letI : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    letI : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (X := N)
        (f := (ContinuousMonoidHom.snd G H).toMonoidHom)
        (ContinuousMonoidHom.snd G H).continuous
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    letI := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    letI := continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
      MulAction.compHom _ (ContinuousMonoidHom.fst G H).toMonoidHom
    letI : ContinuousSMul (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
      MulAction.continuousSMul_compHom (X := CotangentTotalSpace (n := n) (M := M))
        (f := (ContinuousMonoidHom.fst G H).toMonoidHom)
        (ContinuousMonoidHom.fst G H).continuous
    letI : MulAction (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
      MulAction.compHom _ (ContinuousMonoidHom.snd G H).toMonoidHom
    letI : ContinuousSMul (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
      MulAction.continuousSMul_compHom (X := CotangentTotalSpace (n := m) (M := N))
        (f := (ContinuousMonoidHom.snd G H).toMonoidHom)
        (ContinuousMonoidHom.snd G H).continuous
    ∀ (S : SmoothFiniteComplexBundle (n := n + m) (M × N))
      (σ : letI := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
        EquivariantStructure (G × H) S.Fiber)
      (e : ∀ x : M × N, ((E₀.Fiber x.1 ⊗[ℂ] F₀.Fiber x.2) ×
        (E₁.Fiber x.1 ⊗[ℂ] F₁.Fiber x.2)) ≃ₗ[ℂ] S.Fiber x),
    letI := modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
    (∀ (g : G × H) (x : M × N) v, σ.linearMap g x (e x v) = e (g • x)
      ((TensorProduct.map (σ₀.linearMap g.1 x.1) (τ₀.linearMap g.2 x.2) v.1,
        TensorProduct.map (σ₁.linearMap g.1 x.1) (τ₁.linearMap g.2 x.2) v.2))) →
    let pM := cotangentProjection (n := n) (M := M)
    let pN := cotangentProjection (n := m) (M := N)
    let p := cotangentProjection (n := n + m) (M := M × N)
    let c : C(CotangentTotalSpace (n := n + m) (M := M × N),
        CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N)) :=
      ⟨cotangentProductHomeomorph (n := n) (m := m) M N,
        (cotangentProductHomeomorph (n := n) (m := m) M N).continuous⟩
    let hc := cotangentProductHomeomorph_equivariant (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    let A₀ := FiniteBundle.ofFamily (pM *ᵖ E₀.Fiber)
    let A₁ := FiniteBundle.ofFamily (pM *ᵖ E₁.Fiber)
    let B₀ := FiniteBundle.ofFamily (pN *ᵖ F₀.Fiber)
    let B₁ := FiniteBundle.ofFamily (pN *ᵖ F₁.Fiber)
    let A := cotangentGradedTensorSum A₀ A₁ B₀ B₁
    letI := A.totalTopology
    let ρ₀ := (σ₀.pullback pM (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.fst G H)
    let ρ₁ := (σ₁.pullback pM (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.fst G H)
    let κ₀ := (τ₀.pullback pN (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.snd G H)
    let κ₁ := (τ₁.pullback pN (fun _ _ ↦ rfl)).restrict (ContinuousMonoidHom.snd G H)
    let ρ := cotangentGradedTensorSumAction A₀ A₁ B₀ B₁ ρ₀ ρ₁ κ₀ κ₁
    PullbackComparisonIsEquivariant c p ρ σ hc (fun _ _ ↦ rfl)
      (fun w ↦ ⟨(w.proj.1.proj, w.proj.2.proj),
        e (w.proj.1.proj, w.proj.2.proj) w.snd⟩) := by
  intro S σ e he pM pN p c hc A₀ A₁ B₀ B₁ A ρ₀ ρ₁ κ₀ κ₁ ρ
  unfold PullbackComparisonIsEquivariant
  intro U hU
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  let : IsManifold 𝓘(ℝ, VG × VH) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod G H
  let : MulAction (G × H) M :=
    MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
  let : MulAction (G × H) N :=
    MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
  let : MulAction G (CotangentTotalSpace (n := n) (M := M)) :=
    smoothCotangentMulAction 𝓘(ℝ, VG)
  let : MulAction H (CotangentTotalSpace (n := m) (M := N)) :=
    smoothCotangentMulAction 𝓘(ℝ, VH)
  let : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
    MulAction.compHom _ (ContinuousMonoidHom.fst G H).toMonoidHom
  let : MulAction (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
    MulAction.compHom _ (ContinuousMonoidHom.snd G H).toMonoidHom
  let : TopologicalSpace (TotalSpace Unit A.Fiber) := A.totalTopology
  let : TopologicalSpace (TotalSpace Unit S.Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin S.rank)) S.Fiber
  let : ContinuousSMul (G × H) M :=
    MulAction.continuousSMul_compHom (X := M)
      (f := (ContinuousMonoidHom.fst G H).toMonoidHom) (ContinuousMonoidHom.fst G H).continuous
  let : ContinuousSMul (G × H) N :=
    MulAction.continuousSMul_compHom (X := N)
      (f := (ContinuousMonoidHom.snd G H).toMonoidHom) (ContinuousMonoidHom.snd G H).continuous
  let := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) M N
  let : MulAction (G × H) (CotangentTotalSpace (n := n + m) (M := M × N)) :=
    smoothCotangentMulAction 𝓘(ℝ, VG × VH)
  let := continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
  let : ContinuousSMul (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
    MulAction.continuousSMul_compHom (X := CotangentTotalSpace (n := n) (M := M))
      (f := (ContinuousMonoidHom.fst G H).toMonoidHom) (ContinuousMonoidHom.fst G H).continuous
  let : ContinuousSMul (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
    MulAction.continuousSMul_compHom (X := CotangentTotalSpace (n := m) (M := N))
      (f := (ContinuousMonoidHom.snd G H).toMonoidHom) (ContinuousMonoidHom.snd G H).continuous
  -- Lift the source action to the original native total space via the same e.
  let lift (w : TotalSpace Unit A.Fiber) : TotalSpace Unit S.Fiber :=
    ⟨(w.proj.1.proj, w.proj.2.proj), e (w.proj.1.proj, w.proj.2.proj) w.snd⟩
  have hlift (g : G × H) (w : TotalSpace Unit A.Fiber) :
      lift ⟨g • w.proj, ρ.linearMap g w.proj w.snd⟩ =
        ⟨g • (lift w).proj, σ.linearMap g (lift w).proj (lift w).snd⟩ := by
    let x : M × N := (w.proj.1.proj, w.proj.2.proj)
    let v : (E₀.Fiber x.1 ⊗[ℂ] F₀.Fiber x.2) ×
        (E₁.Fiber x.1 ⊗[ℂ] F₁.Fiber x.2) := w.snd
    let output := TotalSpace.mk (F := Unit) (g • x)
      (E := S.Fiber)
    have hvalue := he g x v
    have hsum := cotangentGradedTensorSumAction_apply A₀ A₁ B₀ B₁ ρ₀ ρ₁ κ₀ κ₁ g w.proj w.snd
    exact (congrArg (fun v ↦ output (e (g • x) v)) hsum).trans (congrArg output hvalue.symm)
  exact Iso.isEquivariant_of_lift (E := A.Fiber) (F := S.Fiber)
    ρ σ c p hc (fun _ _ ↦ rfl) U lift hlift hU

end AtiyahSinger
