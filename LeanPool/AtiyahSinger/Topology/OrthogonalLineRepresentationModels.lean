/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.SphereHodgeIndex
public import LeanPool.AtiyahSinger.Topology.EquivariantRepresentationAction

/-!
# Fixed coordinates for the original determinant twist of O(1)

Public module ID: M1982.

Tensoring a fixed finite representation with the original determinant line
has the same vector coordinates, with action `det(A) • ρ(A)`. The actual
tensor bundle is identified with these coordinates by the left tensor unitor.
Its pure-vector formula and its class in the original representation ring
are part of the same model theorem, so the coordinate action cannot be
substituted for an unrelated one-dimensional character.

This is the standard character-twist construction, specialized to the original
O(1) determinant representation for the direct conjugation argument.
The bundle and representation-ring comparisons are project supplements to
Atiyah--Singer I, Section 2. No Bott generation or conjugation formula is used.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped TensorProduct

local notation "G" => Matrix.orthogonalGroup (Fin 1) ℝ

attribute [local instance] tensorTopology isFiniteRank_tensor trivialTopology isFiniteRank_trivial


/-- The original determinant tensor action in the same fixed vector coordinates as `ρ`. -/
def orthogonalLineDeterminantTwist (ρ : FiniteContinuousRepresentation G) :
    FiniteContinuousRepresentation G where
  dimension := ρ.dimension
  representation := ContRepresentation.ofMonoidHom
    { toFun A := (A.val.det : ℂ) • ρ.representation A
      map_one' := by
        ext v i
        simp
      map_mul' A B := by
        apply ContinuousLinearMap.ext
        intro v
        change ((A.val * B.val).det : ℂ) • ρ.representation (A * B) v =
          (A.val.det : ℂ) • ρ.representation A ((B.val.det : ℂ) • ρ.representation B v)
        rw [Matrix.det_mul, Complex.ofReal_mul, map_mul]
        change ((A.val.det : ℂ) * (B.val.det : ℂ)) •
          ρ.representation A (ρ.representation B v) =
            (A.val.det : ℂ) • ρ.representation A ((B.val.det : ℂ) • ρ.representation B v)
        rw [map_smul, smul_smul] }
  continuous_action :=
    (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst).matrix_det).smul ρ.continuous_action


private theorem finiteRepresentation_isEquivalent_of_linearEquiv {K : Type*} [Group K]
    [TopologicalSpace K] (ρ σ : FiniteContinuousRepresentation K)
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] (Fin σ.dimension → ℂ))
    (he : ∀ a v, e (ρ.representation a v) = σ.representation a (e v)) : ρ.IsEquivalent σ :=
  ⟨ContRepresentation.Equiv.mk e.toContinuousLinearEquiv
    (fun a ↦ ContinuousLinearMap.ext (he a))⟩

private theorem conjugated_action_intertwines {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : U ≃ₗ[ℂ] V) (l : U ≃ₗ[ℂ] W) (A : V →ₗ[ℂ] V) (B : U →ₗ[ℂ] U) (C : W →ₗ[ℂ] W)
    (h₁ : ∀ z, A (c z) = c (B z)) (h₂ : ∀ z, l (B z) = C (l z)) (w : V) :
    (c.symm.trans l) (A w) = C ((c.symm.trans l) w) := by
  obtain ⟨z, rfl⟩ := c.surjective w
  simp only [LinearEquiv.trans_apply, h₁, c.symm_apply_apply, h₂]

private theorem tensor_isEquivalent_of_coordinates {K : Type*} [Group K]
    [TopologicalSpace K] (δ ρ σ : FiniteContinuousRepresentation K)
    (l : ((Fin δ.dimension → ℂ) ⊗[ℂ] (Fin ρ.dimension → ℂ)) ≃ₗ[ℂ]
      (Fin σ.dimension → ℂ))
    (hmap : ∀ a, l.toLinearMap.comp
        (TensorProduct.map (δ.representation a).toLinearMap (ρ.representation a).toLinearMap) =
        (σ.representation a).toLinearMap.comp l.toLinearMap) : (δ.tensor ρ).IsEquivalent σ := by
  let c := FiniteContinuousRepresentation.tensorCoordinates δ.dimension ρ.dimension
  apply finiteRepresentation_isEquivalent_of_linearEquiv _ _ (c.symm.trans l)
  intro a w
  exact conjugated_action_intertwines c l ((δ.tensor ρ).representation a).toLinearMap
    (TensorProduct.map (δ.representation a).toLinearMap (ρ.representation a).toLinearMap)
    (σ.representation a).toLinearMap (FiniteContinuousRepresentation.tensor_apply_coordinates δ ρ a)
    (DFunLike.congr_fun (hmap a)) w

/-- The original determinant tensor bundle has the stated equivariant coordinates and K class. -/
theorem exists_orthogonalLineDeterminant_tensor_iso
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (ρ : FiniteContinuousRepresentation G) :
    ∃ e : Iso ((FiniteBundle.trivial X 1).tensor
        (FiniteBundle.trivial X ρ.dimension)).Fiber (FiniteBundle.trivial X ρ.dimension).Fiber,
      e.IsEquivariant
        ((EquivariantStructure.ofFiniteRepresentation
          (orthogonalDeterminantRepresentation 1)).tensor
          (EquivariantStructure.ofFiniteRepresentation ρ))
        (EquivariantStructure.ofFiniteRepresentation (orthogonalLineDeterminantTwist ρ)) ∧
      (∀ (x : X) (u : Fin 1 → ℂ) (v : Fin ρ.dimension → ℂ),
        e.linearEquiv x (u ⊗ₜ[ℂ] v) = u 0 • v) ∧
      finiteRepresentationClass (orthogonalLineDeterminantTwist ρ) =
        finiteRepresentationClass (orthogonalDeterminantRepresentation 1) *
          finiteRepresentationClass ρ := by
  classical
  let δ := orthogonalDeterminantRepresentation 1
  let σ := orthogonalLineDeterminantTwist ρ
  let J := FiniteBundle.trivial X ρ.dimension
  let T := (FiniteBundle.trivial X 1).tensor J
  let l : ((Fin 1 → ℂ) ⊗[ℂ] (Fin ρ.dimension → ℂ)) ≃ₗ[ℂ]
      (Fin ρ.dimension → ℂ) :=
    (TensorProduct.congr (LinearEquiv.piUnique ℂ (fun _ : Fin 1 ↦ ℂ))
      (LinearEquiv.refl ℂ (Fin ρ.dimension → ℂ))).trans
        (TensorProduct.lid ℂ (Fin ρ.dimension → ℂ))
  have hl (u : Fin 1 → ℂ) (v : Fin ρ.dimension → ℂ) :
      l (u ⊗ₜ[ℂ] v) = u 0 • v := rfl
  have hlinv (v : Fin ρ.dimension → ℂ) : l.symm v = (1 : Fin 1 → ℂ) ⊗ₜ[ℂ] v := rfl
  -- The same tensor unitor intertwines the actual determinant action, on all vectors.
  have hmap (A : G) :
      l.toLinearMap.comp
          (TensorProduct.map (δ.representation A).toLinearMap (ρ.representation A).toLinearMap) =
        (σ.representation A).toLinearMap.comp l.toLinearMap := by
    apply TensorProduct.ext'
    intro u v
    let du : Fin 1 → ℂ := δ.representation A u
    let rv := ρ.representation A v
    let a : ℂ := u (0 : Fin 1)
    have hscalar : du 0 = (A.val.det : ℂ) * a := rfl
    have hsmul : ((A.val.det : ℂ) * a) • rv = σ.representation A (a • v) := by
      change ((A.val.det : ℂ) * a) • rv = (A.val.det : ℂ) • ρ.representation A (a • v)
      rw [map_smul, smul_smul]
    have h := (hl du rv).trans ((congrArg (· • rv) hscalar).trans
      (hsmul.trans (congrArg (σ.representation A) (hl u v)).symm))
    exact (congrArg l (TensorProduct.map_tmul _ _ u v)).trans h
  -- Insertion is one pure-tensor generator in the original finite-sum total topology.
  have hins : Continuous (fun z : TotalSpace Unit J.Fiber ↦
      (⟨z.proj, l.symm z.snd⟩ : TotalSpace Unit T.Fiber)) := by
    let D := TotalSpace Unit (fun x : X ↦
      (Fin 1 → Fin 1 → ℂ) × (Fin 1 → J.Fiber x))
    let : TopologicalSpace D := TopologicalSpace.induced
      (fun z : D ↦ (z.proj,
        (fun k ↦ (⟨z.proj, z.snd.1 k⟩ : TotalSpace Unit (FiniteBundle.trivial X 1).Fiber)),
        (fun k ↦ (⟨z.proj, z.snd.2 k⟩ : TotalSpace Unit J.Fiber)))) inferInstance
    have hsum : Continuous (fun z : D ↦
        (⟨z.proj, ∑ k : Fin 1, z.snd.1 k ⊗ₜ[ℂ] z.snd.2 k⟩ : TotalSpace Unit T.Fiber)) :=
      continuous_iSup_rng (i := 1) continuous_coinduced_rng
    let q (z : TotalSpace Unit J.Fiber) : D := ⟨z.proj, fun _ ↦ 1, fun _ ↦ z.snd⟩
    have hq : Continuous q := by
      apply continuous_induced_rng.mpr
      refine (continuous_proj (E := J.Fiber)).prodMk
        ((continuous_pi ?_).prodMk (continuous_pi (fun _ ↦ continuous_id)))
      intro _
      exact continuous_induced_rng.mpr
        ((continuous_proj (E := J.Fiber)).prodMk continuous_const)
    apply (hsum.comp hq).congr
    intro z
    simp only [Function.comp_apply, q, Fin.sum_univ_one, hlinv]
  let insert : Hom J.Fiber T.Fiber :=
    { linearMap _ := l.symm.toLinearMap, continuous_total := hins }
  let i := insert.toIso (fun _ ↦ l.symm.bijective)
  let e := i.symm
  have heval (x : X) (w : T.Fiber x) : e.linearEquiv x w = l w := by
    apply l.symm.injective
    change (i.linearEquiv x) ((i.linearEquiv x).symm w) = l.symm (l w)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  have he : e.IsEquivariant
      ((EquivariantStructure.ofFiniteRepresentation δ).tensor
        (EquivariantStructure.ofFiniteRepresentation ρ))
      (EquivariantStructure.ofFiniteRepresentation σ) := by
    intro A x w
    change e.linearEquiv (A • x)
      (TensorProduct.map (δ.representation A).toLinearMap (ρ.representation A).toLinearMap w) =
        σ.representation A (e.linearEquiv x w)
    let t := TensorProduct.map (δ.representation A).toLinearMap (ρ.representation A).toLinearMap w
    exact (heval (A • x) t).trans ((DFunLike.congr_fun (hmap A) w).trans
      (congrArg (σ.representation A) (heval x w)).symm)
  -- The identical unitor also identifies the actual finite tensor representation class.
  have hclass := finiteRepresentationClass_eq_of_isEquivalent (δ.tensor ρ) σ
    (tensor_isEquivalent_of_coordinates δ ρ σ l hmap)
  refine ⟨e, he, ?_, ?_⟩
  · intro x u v
    exact (heval x (u ⊗ₜ[ℂ] v)).trans (hl u v)
  · change finiteRepresentationClass σ =
      representationMul G (finiteRepresentationClass δ) (finiteRepresentationClass ρ)
    rw [representationMul_finiteClass]
    exact hclass.symm

end AtiyahSinger
