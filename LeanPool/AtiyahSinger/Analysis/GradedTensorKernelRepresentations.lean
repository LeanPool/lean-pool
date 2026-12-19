/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.FiniteHilbertTensorCoordinates
public import LeanPool.AtiyahSinger.Analysis.GradedTensorGraphNaturality

/-!
# Full finite representations of the closed graded tensor kernel and cokernel

Public module ID: M0716.

The original even tensor inclusion and odd tensor quotient map identify the
whole kernel and actual cokernel. The four supplied finite coordinates give
the two ordered sums of tensor representations, with their complete actions.
The factor and adjoint graph assumptions preserve the actual product range,
so the cokernel comparison holds for every original quotient representative.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped TensorProduct

variable {G H₀ H₁ K₀ K₁ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  (P : H₀ →ₗ.[ℂ] H₁) (Q : K₀ →ₗ.[ℂ] K₁)

local notation "Even" =>
  WithLp 2 (HilbertTensorProduct H₀ K₀ × HilbertTensorProduct H₁ K₁)
local notation "Odd" =>
  WithLp 2 (HilbertTensorProduct H₁ K₀ × HilbertTensorProduct H₀ K₁)
local notation "KernelEven" =>
  WithLp 2 (HilbertTensorProduct P.ker Q.ker ×
    HilbertTensorProduct P.adjoint.ker Q.adjoint.ker)
local notation "KernelOdd" =>
  WithLp 2 (HilbertTensorProduct P.adjoint.ker Q.ker ×
    HilbertTensorProduct P.ker Q.adjoint.ker)

private def representationSumCoordinates (ρ σ : FiniteContinuousRepresentation G) :
    (Fin (ρ.dimension + σ.dimension) → ℂ) ≃ₗ[ℂ]
      (Fin ρ.dimension → ℂ) × (Fin σ.dimension → ℂ) :=
  ((ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin ρ.dimension ⊕ Fin σ.dimension ↦ ℂ)
    finSumFinEquiv.symm).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ
      (Fin ρ.dimension) (Fin σ.dimension) (fun _ ↦ ℂ))).toLinearEquiv

omit [IsTopologicalGroup G] in
private theorem representationSumCoordinates_intertwines {U V : Type*}
    (ρ σ : FiniteContinuousRepresentation G) (g : G)
    (v : Fin (ρ.dimension + σ.dimension) → ℂ)
    (c : (Fin ρ.dimension → ℂ) → U) (d : (Fin σ.dimension → ℂ) → V)
    (A : U → U) (B : V → V) (hc : ∀ w, c (ρ.representation g w) = A (c w))
    (hd : ∀ w, d (σ.representation g w) = B (d w)) :
    (c (representationSumCoordinates ρ σ ((ρ.directSum σ).representation g v)).1,
      d (representationSumCoordinates ρ σ ((ρ.directSum σ).representation g v)).2) =
      (A (c (representationSumCoordinates ρ σ v).1),
        B (d (representationSumCoordinates ρ σ v).2)) := by
  let s := representationSumCoordinates ρ σ
  have h : s ((ρ.directSum σ).representation g v) =
      (ρ.representation g (s v).1, σ.representation g (s v).2) := by
    change s (s.symm _) = _
    exact s.apply_symm_apply _
  exact (congrArg (fun w ↦ (c w.1, d w.2)) h).trans
    (Prod.ext (hc (s v).1) (hd (s v).2))

private def oddTensorAction
    (AH₀ : H₀ →L[ℂ] H₀) (AH₁ : H₁ →L[ℂ] H₁)
    (BK₀ : K₀ →L[ℂ] K₀) (BK₁ : K₁ →L[ℂ] K₁) : Odd →L[ℂ] Odd :=
  withLpTensorProdMap (hilbertTensorMap AH₁ BK₀) (hilbertTensorMap AH₀ BK₁)

omit [IsTopologicalGroup G] [CompleteSpace H₀] [CompleteSpace H₁] [CompleteSpace K₀]
  [CompleteSpace K₁] in
private theorem exists_tensorPair_coordinates
    (S₀ : Submodule ℂ H₀) (S₁ : Submodule ℂ H₁)
    (T₀ : Submodule ℂ K₀) (T₁ : Submodule ℂ K₁)
    (ρ₀ ρ₁ σ₀ σ₁ : FiniteContinuousRepresentation G)
    (A₀ : G → H₀ →L[ℂ] H₀) (A₁ : G → H₁ →L[ℂ] H₁)
    (B₀ : G → K₀ →L[ℂ] K₀) (B₁ : G → K₁ →L[ℂ] K₁)
    (e₀ : (Fin ρ₀.dimension → ℂ) ≃ₗ[ℂ] S₀)
    (e₁ : (Fin ρ₁.dimension → ℂ) ≃ₗ[ℂ] S₁)
    (f₀ : (Fin σ₀.dimension → ℂ) ≃ₗ[ℂ] T₀)
    (f₁ : (Fin σ₁.dimension → ℂ) ≃ₗ[ℂ] T₁)
    (he₀ : ∀ g v, (e₀ (ρ₀.representation g v)).val = A₀ g (e₀ v).val)
    (he₁ : ∀ g v, (e₁ (ρ₁.representation g v)).val = A₁ g (e₁ v).val)
    (hf₀ : ∀ g v, (f₀ (σ₀.representation g v)).val = B₀ g (f₀ v).val)
    (hf₁ : ∀ g v, (f₁ (σ₁.representation g v)).val = B₁ g (f₁ v).val) :
    let κ := (ρ₀.tensor σ₀).directSum (ρ₁.tensor σ₁)
    let incl (w : WithLp 2 (HilbertTensorProduct S₀ T₀ × HilbertTensorProduct S₁ T₁)) : Even :=
      WithLp.toLp 2 (hilbertTensorMap S₀.subtypeL T₀.subtypeL (WithLp.ofLp w).1,
        hilbertTensorMap S₁.subtypeL T₁.subtypeL (WithLp.ofLp w).2)
    ∃ c : (Fin κ.dimension → ℂ) ≃ₗ[ℂ]
        WithLp 2 (HilbertTensorProduct S₀ T₀ × HilbertTensorProduct S₁ T₁),
      ∀ g v, incl (c (κ.representation g v)) =
        WithLp.toLp 2 (hilbertTensorMap (A₀ g) (B₀ g) (WithLp.ofLp (incl (c v))).1,
          hilbertTensorMap (A₁ g) (B₁ g) (WithLp.ofLp (incl (c v))).2) := by
  let κ₀ := ρ₀.tensor σ₀
  let κ₁ := ρ₁.tensor σ₁
  obtain ⟨c₀, hc₀⟩ := exists_hilbertTensorSubspace_coordinates S₀ T₀ ρ₀ σ₀ A₀ B₀ e₀ f₀ he₀ hf₀
  obtain ⟨c₁, hc₁⟩ := exists_hilbertTensorSubspace_coordinates S₁ T₁ ρ₁ σ₁ A₁ B₁ e₁ f₁ he₁ hf₁
  refine ⟨((representationSumCoordinates κ₀ κ₁).trans (c₀.prodCongr c₁)).trans
    (WithLp.linearEquiv 2 ℂ _).symm, ?_⟩
  intro g v
  exact congrArg (WithLp.toLp 2) (representationSumCoordinates_intertwines κ₀ κ₁ g v
    (fun w ↦ hilbertTensorMap S₀.subtypeL T₀.subtypeL (c₀ w))
    (fun w ↦ hilbertTensorMap S₁.subtypeL T₁.subtypeL (c₁ w))
    (hilbertTensorMap (A₀ g) (B₀ g)) (hilbertTensorMap (A₁ g) (B₁ g)) (hc₀ g) (hc₁ g))

private theorem gradedTensorRange_le_comap
    (hPdense : Dense (P.domain : Set H₀)) (hQdense : Dense (Q.domain : Set K₀))
    (hPclosed : P.IsClosed) (hQclosed : Q.IsClosed)
    (A₀ : H₀ →L[ℂ] H₀) (A₁ : H₁ →L[ℂ] H₁)
    (B₀ : K₀ →L[ℂ] K₀) (B₁ : K₁ →L[ℂ] K₁)
    (hP : ∀ z, z ∈ P.graph → (A₀ z.1, A₁ z.2) ∈ P.graph)
    (hP' : ∀ z, z ∈ P.adjoint.graph → (A₁ z.1, A₀ z.2) ∈ P.adjoint.graph)
    (hQ : ∀ z, z ∈ Q.graph → (B₀ z.1, B₁ z.2) ∈ Q.graph)
    (hQ' : ∀ z, z ∈ Q.adjoint.graph → (B₁ z.1, B₀ z.2) ∈ Q.adjoint.graph) :
    let D := gradedTensorOperator P Q
    D.toFun.range ≤ D.toFun.range.comap (oddTensorAction A₀ A₁ B₀ B₁).toLinearMap := by
  let D := gradedTensorOperator P Q
  change D.toFun.range ≤ D.toFun.range.comap (oddTensorAction A₀ A₁ B₀ B₁).toLinearMap
  intro x hx
  rcases hx with ⟨u, hu⟩
  have hh := gradedTensorOperator_graph_map P Q hPdense hQdense hPclosed hQclosed
    A₀ A₁ B₀ B₁ hP hP' hQ hQ' (u.val, D u) (D.mem_graph_iff'.mpr ⟨u, rfl⟩)
  obtain ⟨v, hv⟩ := D.mem_graph_iff'.mp hh
  exact ⟨v, (congrArg Prod.snd hv).trans (congrArg (oddTensorAction A₀ A₁ B₀ B₁) hu)⟩

private theorem quotientCoordinates_intertwine {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (R : Submodule ℂ W) (c : U ≃ₗ[ℂ] V) (q : V ≃ₗ[ℂ] W ⧸ R)
    (ι : V → W) (hq : ∀ v, q v = R.mkQ (ι v)) (A : W →ₗ[ℂ] W)
    (hR : R ≤ R.comap A) (B : U → U) (hB : ∀ v, ι (c (B v)) = A (ι (c v)))
    (w : W) :
    (c.trans q) (B ((c.trans q).symm (R.mkQ w))) = R.mkQ (A w) := by
  let e := c.trans q
  let Q := R.mapQ R A hR
  have h (v : U) : e (B v) = Q (e v) := by
    change q (c (B v)) = Q (q (c v))
    rw [hq, hq]
    exact congrArg R.mkQ (hB v)
  rw [h, e.apply_symm_apply]
  rfl

omit [IsTopologicalGroup G] in
private theorem exists_gradedTensorCokernel_coordinates
    (hPdense : Dense (P.domain : Set H₀)) (hQdense : Dense (Q.domain : Set K₀))
    (hPclosed : P.IsClosed) (hQclosed : Q.IsClosed)
    (hPrange : IsClosed (P.toFun.range : Set H₁))
    (hQrange : IsClosed (Q.toFun.range : Set K₁))
    (A₀ : G → H₀ →L[ℂ] H₀) (A₁ : G → H₁ →L[ℂ] H₁)
    (B₀ : G → K₀ →L[ℂ] K₀) (B₁ : G → K₁ →L[ℂ] K₁)
    (hP : ∀ g z, z ∈ P.graph → (A₀ g z.1, A₁ g z.2) ∈ P.graph)
    (hP' : ∀ g z, z ∈ P.adjoint.graph → (A₁ g z.1, A₀ g z.2) ∈ P.adjoint.graph)
    (hQ : ∀ g z, z ∈ Q.graph → (B₀ g z.1, B₁ g z.2) ∈ Q.graph)
    (hQ' : ∀ g z, z ∈ Q.adjoint.graph → (B₁ g z.1, B₀ g z.2) ∈ Q.adjoint.graph)
    (ρ₀ ρ₁ σ₀ σ₁ : FiniteContinuousRepresentation G)
    (e₀ : (Fin ρ₀.dimension → ℂ) ≃ₗ[ℂ] P.ker)
    (e₁ : (Fin ρ₁.dimension → ℂ) ≃ₗ[ℂ] P.adjoint.ker)
    (f₀ : (Fin σ₀.dimension → ℂ) ≃ₗ[ℂ] Q.ker)
    (f₁ : (Fin σ₁.dimension → ℂ) ≃ₗ[ℂ] Q.adjoint.ker)
    (he₀ : ∀ g v, (e₀ (ρ₀.representation g v)).val = A₀ g (e₀ v).val)
    (he₁ : ∀ g v, (e₁ (ρ₁.representation g v)).val = A₁ g (e₁ v).val)
    (hf₀ : ∀ g v, (f₀ (σ₀.representation g v)).val = B₀ g (f₀ v).val)
    (hf₁ : ∀ g v, (f₁ (σ₁.representation g v)).val = B₁ g (f₁ v).val) :
    let χ := (ρ₁.tensor σ₀).directSum (ρ₀.tensor σ₁)
    let D := gradedTensorOperator P Q
    ∃ f : (Fin χ.dimension → ℂ) ≃ₗ[ℂ] (Odd ⧸ D.toFun.range),
      ∀ (g : G) (v : Odd), f (χ.representation g (f.symm (D.toFun.range.mkQ v))) =
        D.toFun.range.mkQ (WithLp.toLp 2
          (hilbertTensorMap (A₁ g) (B₀ g) (WithLp.ofLp v).1,
            hilbertTensorMap (A₀ g) (B₁ g) (WithLp.ofLp v).2)) := by
  classical
  let χ := (ρ₁.tensor σ₀).directSum (ρ₀.tensor σ₁)
  let D := gradedTensorOperator P Q
  let R := D.toFun.range
  obtain ⟨cO, hO⟩ := exists_tensorPair_coordinates P.adjoint.ker P.ker Q.ker Q.adjoint.ker
    ρ₁ ρ₀ σ₀ σ₁ A₁ A₀ B₀ B₁ e₁ e₀ f₀ f₁ he₁ he₀ hf₀ hf₁
  let iO (v : KernelOdd) : Odd :=
    WithLp.toLp 2 (hilbertTensorMap P.adjoint.ker.subtypeL Q.ker.subtypeL (WithLp.ofLp v).1,
      hilbertTensorMap P.ker.subtypeL Q.adjoint.ker.subtypeL (WithLp.ofLp v).2)
  let Ao (g : G) := oddTensorAction (A₀ g) (A₁ g) (B₀ g) (B₁ g)
  let q := LinearEquiv.ofBijective (gradedTensorCokernelMap P Q)
    (gradedTensorCokernelMap_decomposition P Q hPdense hQdense
      hPclosed hQclosed hPrange hQrange).2
  let f := cO.trans q
  refine ⟨f, ?_⟩
  have hR (g : G) : R ≤ R.comap (Ao g).toLinearMap :=
    gradedTensorRange_le_comap P Q hPdense hQdense hPclosed hQclosed
      (A₀ g) (A₁ g) (B₀ g) (B₁ g) (hP g) (hP' g) (hQ g) (hQ' g)
  intro g v
  have hq (w : KernelOdd) : q w = R.mkQ (iO w) := rfl
  have hintertwine (w : Fin χ.dimension → ℂ) :
      iO (cO (χ.representation g w)) = (Ao g).toLinearMap (iO (cO w)) :=
    hO g w
  change f (χ.representation g (f.symm (R.mkQ v))) = R.mkQ ((Ao g).toLinearMap v)
  have hAction := quotientCoordinates_intertwine
    (U := Fin χ.dimension → ℂ) (V := KernelOdd) (W := Odd)
    R cO q iO hq (Ao g).toLinearMap (hR g) (χ.representation g) hintertwine
  exact hAction v

-- Compare four finite tensor coordinate maps with the specified two full graph decompositions.
-- Human-verified.
-- - Kernels and cokernels of tensor products and truncation of products. The review covers the
--   theorem statement and its documented mathematical correspondence.
omit [IsTopologicalGroup G] in
/-- The complete graded kernel and actual quotient carry the original tensor representations. -/
theorem exists_gradedTensorKernelCokernel_coordinates
    (hPdense : Dense (P.domain : Set H₀)) (hQdense : Dense (Q.domain : Set K₀))
    (hPclosed : P.IsClosed) (hQclosed : Q.IsClosed)
    (hPrange : IsClosed (P.toFun.range : Set H₁))
    (hQrange : IsClosed (Q.toFun.range : Set K₁))
    (A₀ : G → H₀ →L[ℂ] H₀) (A₁ : G → H₁ →L[ℂ] H₁)
    (B₀ : G → K₀ →L[ℂ] K₀) (B₁ : G → K₁ →L[ℂ] K₁)
    (hP : ∀ g z, z ∈ P.graph → (A₀ g z.1, A₁ g z.2) ∈ P.graph)
    (hP' : ∀ g z, z ∈ P.adjoint.graph → (A₁ g z.1, A₀ g z.2) ∈ P.adjoint.graph)
    (hQ : ∀ g z, z ∈ Q.graph → (B₀ g z.1, B₁ g z.2) ∈ Q.graph)
    (hQ' : ∀ g z, z ∈ Q.adjoint.graph → (B₁ g z.1, B₀ g z.2) ∈ Q.adjoint.graph)
    (ρ₀ ρ₁ σ₀ σ₁ : FiniteContinuousRepresentation G)
    (e₀ : (Fin ρ₀.dimension → ℂ) ≃ₗ[ℂ] P.ker)
    (e₁ : (Fin ρ₁.dimension → ℂ) ≃ₗ[ℂ] P.adjoint.ker)
    (f₀ : (Fin σ₀.dimension → ℂ) ≃ₗ[ℂ] Q.ker)
    (f₁ : (Fin σ₁.dimension → ℂ) ≃ₗ[ℂ] Q.adjoint.ker)
    (he₀ : ∀ g v, (e₀ (ρ₀.representation g v)).val = A₀ g (e₀ v).val)
    (he₁ : ∀ g v, (e₁ (ρ₁.representation g v)).val = A₁ g (e₁ v).val)
    (hf₀ : ∀ g v, (f₀ (σ₀.representation g v)).val = B₀ g (f₀ v).val)
    (hf₁ : ∀ g v, (f₁ (σ₁.representation g v)).val = B₁ g (f₁ v).val) :
    let κ := (ρ₀.tensor σ₀).directSum (ρ₁.tensor σ₁)
    let χ := (ρ₁.tensor σ₀).directSum (ρ₀.tensor σ₁)
    let D := gradedTensorOperator P Q
    ∃ e : (Fin κ.dimension → ℂ) ≃ₗ[ℂ] D.ker,
      ∃ f : (Fin χ.dimension → ℂ) ≃ₗ[ℂ] (Odd ⧸ D.toFun.range),
        (∀ g v, (e (κ.representation g v)).val =
          WithLp.toLp 2
            (hilbertTensorMap (A₀ g) (B₀ g) (WithLp.ofLp (e v).val).1,
              hilbertTensorMap (A₁ g) (B₁ g) (WithLp.ofLp (e v).val).2)) ∧
        ∀ (g : G) (v : Odd), f (χ.representation g (f.symm (D.toFun.range.mkQ v))) =
          D.toFun.range.mkQ (WithLp.toLp 2
            (hilbertTensorMap (A₁ g) (B₀ g) (WithLp.ofLp v).1,
              hilbertTensorMap (A₀ g) (B₁ g) (WithLp.ofLp v).2)) := by
  classical
  obtain ⟨cE, hE⟩ := exists_tensorPair_coordinates P.ker P.adjoint.ker Q.ker Q.adjoint.ker
    ρ₀ ρ₁ σ₀ σ₁ A₀ A₁ B₀ B₁ e₀ e₁ f₀ f₁ he₀ he₁ hf₀ hf₁
  obtain ⟨f, hf⟩ := exists_gradedTensorCokernel_coordinates P Q
    hPdense hQdense hPclosed hQclosed hPrange hQrange A₀ A₁ B₀ B₁ hP hP' hQ hQ'
    ρ₀ ρ₁ σ₀ σ₁ e₀ e₁ f₀ f₁ he₀ he₁ hf₀ hf₁
  let iE := gradedTensorKernelInclusion P Q
  obtain ⟨hinj, hrange⟩ := gradedTensorKernelInclusion_decomposition P Q
    hPdense hQdense hPclosed hQclosed
  let k := (LinearEquiv.ofInjective iE.toLinearMap hinj).trans
    (LinearEquiv.ofEq _ _ hrange)
  exact ⟨cE.trans k, f, hE, hf⟩

end AtiyahSinger
