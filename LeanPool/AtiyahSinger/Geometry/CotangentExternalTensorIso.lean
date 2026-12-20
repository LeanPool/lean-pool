/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.ExternalTensorBundle
public import LeanPool.AtiyahSinger.Geometry.ProductCovectorCoordinates
public import LeanPool.AtiyahSinger.Topology.SupportTensorAction

/-!
# The original external tensor bundles under the cotangent product splitting

Public module ID: M1148.

The actual cotangent product homeomorphism identifies the product of the two
cotangent projection pullbacks with the projection pullback of the external
tensor bundle. Every comparison preserves each tensor vector; continuity uses
the original induced pullback and finite-rank tensor topologies.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct


attribute [local instance] tensorTopology isFiniteRank_tensor isFiniteRank_pullback

private theorem exists_pullback_iso_of_base_eq
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] (A : B → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)] [TopologicalSpace (TotalSpace Unit A)]
    {f g : C(X, B)} (h : f = g) :
    ∃ k : Iso (f *ᵖ A) (g *ᵖ A), ∀ x v, HEq (k.linearEquiv x v) v := by
  subst g
  exact ⟨Iso.refl _, fun _ _ ↦ HEq.rfl⟩

private theorem exists_pullback_three_to_two
    {X W Y P B : Type*}
    [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace B]
    (A : B → Type*) [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [TopologicalSpace (TotalSpace Unit A)]
    (f : C(Y, B)) (g : C(W, Y)) (h : C(X, W)) (p : C(P, B)) (q : C(X, P))
    (heq : f.comp (g.comp h) = p.comp q) :
    ∃ k : Iso (h *ᵖ (g *ᵖ (f *ᵖ A))) (q *ᵖ (p *ᵖ A)),
      ∀ x v, HEq (k.linearEquiv x v) v := by
  let first := pullbackCompIso (E := f *ᵖ A) g h
  let second := pullbackCompIso (E := A) f (g.comp h)
  let target := pullbackCompIso (E := A) p q
  obtain ⟨changeBase, hchangeBase⟩ := exists_pullback_iso_of_base_eq A heq
  refine ⟨first.trans (second.trans (changeBase.trans target.symm)), ?_⟩
  intro x v
  let w := changeBase.linearEquiv x (second.linearEquiv x (first.linearEquiv x v))
  have htarget : (target.linearEquiv x).symm w = w :=
    (congrArg (target.linearEquiv x).symm (pullbackCompIso_apply (E := A) p q x w)).symm.trans
      ((target.linearEquiv x).symm_apply_apply w)
  have hfirst := pullbackCompIso_apply (E := f *ᵖ A) g h x v
  have hsecond := pullbackCompIso_apply (E := A) f (g.comp h) x (first.linearEquiv x v)
  exact (heq_of_eq htarget).trans
    ((hchangeBase x _).trans ((heq_of_eq hsecond).trans (heq_of_eq hfirst)))

private theorem exists_pullback_tensor_iso_of_component_isos
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : X → Type*} {C D : Y → Type*}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [∀ y, AddCommGroup (C y)] [∀ y, Module ℂ (C y)]
    [TopologicalSpace (TotalSpace Unit C)] [IsFiniteRank C]
    [∀ y, AddCommGroup (D y)] [∀ y, Module ℂ (D y)]
    [TopologicalSpace (TotalSpace Unit D)] [IsFiniteRank D]
    (c : C(Z, X)) (p : C(Z, Y)) (u : Iso (c *ᵖ A) (p *ᵖ C)) (v : Iso (c *ᵖ B) (p *ᵖ D)) :
    ∃ a : Iso (c *ᵖ (fun x ↦ A x ⊗[ℂ] B x)) (p *ᵖ (fun y ↦ C y ⊗[ℂ] D y)),
      ∀ z w, a.linearEquiv z w = TensorProduct.congr (u.linearEquiv z) (v.linearEquiv z) w := by
  exact ⟨(pullbackTensorIso (E := A) (F := B) c).trans
    ((u.tensor v).trans (pullbackTensorIso (E := C) (F := D) p).symm), fun _ _ ↦ rfl⟩

private theorem tensorCongr_eq_self_of_heq {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (u : A ≃ₗ[ℂ] A) (v : B ≃ₗ[ℂ] B)
    (hu : ∀ w, HEq (u w) w) (hv : ∀ w, HEq (v w) w) (w : A ⊗[ℂ] B) :
    TensorProduct.congr u v w = w := by
  have hu' : u = LinearEquiv.refl ℂ A := LinearEquiv.ext (fun w ↦ eq_of_heq (hu w))
  have hv' : v = LinearEquiv.refl ℂ B := LinearEquiv.ext (fun w ↦ eq_of_heq (hv w))
  rw [hu', hv']
  exact LinearEquiv.congr_fun (TensorProduct.congr_refl_refl (R := ℂ) (M := A) (N := B)) w

variable {n m r s : ℕ} {M N : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  (E : M → Type*) (F : N → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [∀ y, NormedAddCommGroup (F y)] [∀ y, NormedSpace ℂ (F y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [FiberBundle (EuclideanSpace ℂ (Fin s)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s)) F]

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]

-- The original tensor and three iterated pullbacks require explicit dependent transports.
/-- The prescribed cotangent splitting preserves each original external tensor vector. -/
theorem exists_cotangentExternalTensorIso :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin s)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin s)) F
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    let pM := cotangentProjection (n := n) (M := M)
    let pN := cotangentProjection (n := m) (M := N)
    let p := cotangentProjection (n := n + m) (M := M × N)
    let c := cotangentProductHomeomorph (n := n) (m := m) M N
    letI := externalTensorTopology (r := r) (s := s) E F
    letI := modelTopology (EuclideanSpace ℂ (Fin (r * s))) (externalTensorFiber E F)
    let := tensorTopology (E := Prod.fst *ᵖ (pM *ᵖ E))
      (F := Prod.snd *ᵖ (pN *ᵖ F))
    ∃ a : Iso ((c : _ → _) *ᵖ (fun z :
        CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N) ↦
        ((Prod.fst : _ → CotangentTotalSpace (n := n) (M := M)) *ᵖ
          ((pM : _ → M) *ᵖ E)) z ⊗[ℂ]
        ((Prod.snd : _ → CotangentTotalSpace (n := m) (M := N)) *ᵖ
          ((pN : _ → N) *ᵖ F)) z))
      ((p : _ → M × N) *ᵖ (externalTensorFiber E F)),
      ∀ z v, HEq (a.linearEquiv z v) v := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin s)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin s)) F
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := externalTensorTopology (r := r) (s := s) E F
  have htop := modelTopology_externalTensor (r := r) (s := s) E F
  dsimp only
  rw [htop]
  let pM := cotangentProjection (n := n) (M := M)
  let pN := cotangentProjection (n := m) (M := N)
  let p := cotangentProjection (n := n + m) (M := M × N)
  let c₀ : C(CotangentTotalSpace (n := n + m) (M := M × N),
      CotangentTotalSpace (n := n) (M := M) × CotangentTotalSpace (n := m) (M := N)) :=
    ⟨cotangentProductHomeomorph (n := n) (m := m) M N,
      (cotangentProductHomeomorph (n := n) (m := m) M N).continuous⟩
  let fM : C(CotangentTotalSpace (n := n) (M := M) ×
      CotangentTotalSpace (n := m) (M := N), CotangentTotalSpace (n := n) (M := M)) :=
    ContinuousMap.fst
  let fN : C(CotangentTotalSpace (n := n) (M := M) ×
      CotangentTotalSpace (n := m) (M := N), CotangentTotalSpace (n := m) (M := N)) :=
    ContinuousMap.snd
  let qM : C(M × N, M) := ContinuousMap.fst
  let qN : C(M × N, N) := ContinuousMap.snd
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
  have hc : c₀ = c := ContinuousMap.ext cotangentProductHomeomorph_apply
  have hMmap : pM.comp (fM.comp c) = qM.comp p := rfl
  have hNmap : pN.comp (fN.comp c) = qN.comp p := rfl
  have hSource := exists_pullback_three_to_two E pM fM c qM p hMmap
  have hTarget := exists_pullback_three_to_two F pN fN c qN p hNmap
  let u := hSource.choose
  let v := hTarget.choose
  have hu := hSource.choose_spec
  have hv := hTarget.choose_spec
  let := tensorTopology (E := fM *ᵖ (pM *ᵖ E)) (F := fN *ᵖ (pN *ᵖ F))
  change ∃ a : Iso (c₀ *ᵖ (fun z ↦
      (fM *ᵖ (pM *ᵖ E)) z ⊗[ℂ] (fN *ᵖ (pN *ᵖ F)) z))
    (p *ᵖ (fun x ↦ (qM *ᵖ E) x ⊗[ℂ] (qN *ᵖ F) x)),
    ∀ z w, HEq (a.linearEquiv z w) w
  rw [hc]
  have hTensor := exists_pullback_tensor_iso_of_component_isos
    (A := fM *ᵖ (pM *ᵖ E)) (B := fN *ᵖ (pN *ᵖ F))
    (C := qM *ᵖ E) (D := qN *ᵖ F) c p u v
  refine ⟨hTensor.choose, ?_⟩
  intro z w
  have hinvariant := tensorCongr_eq_self_of_heq
    (A := E z.proj.1) (B := F z.proj.2) (u.linearEquiv z) (v.linearEquiv z) (hu z) (hv z) w
  exact heq_of_eq ((hTensor.choose_spec z w).trans hinvariant)


end AtiyahSinger
