/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143SectorHamiltonianClosure

/-! A self-adjoint realization on the literal occupation Hilbert completion,
transported through the proved coefficient-preserving number-sector unitary. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal LinearPMap
namespace AbPhLean.C143OccupationHamiltonian
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors
open C143OccupationSectorSum C143SectorHamiltonianClosure

section Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

/-- Concrete unitary pullback of a partially defined operator, including its domain. -/
def pullPMap (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F) : E →ₗ.[ℂ] E where
  domain := A.domain.comap e.toLinearMap
  toFun := {
    toFun := fun x => e.symm (A ⟨e x.val, x.property⟩)
    map_add' := by
      intro x y
      rw [← map_add e.symm, ← A.map_add]
      congr 2
      apply Subtype.ext
      exact e.map_add x.val y.val
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply]
      rw [← map_smul e.symm, ← A.map_smul]
      congr 2
      apply Subtype.ext
      exact e.map_smul c x.val }

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem pullPMap_mem_domain (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F) (x : E) :
    x ∈ (pullPMap e A).domain ↔ e x ∈ A.domain := Iff.rfl

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem pullPMap_apply (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F)
    (x : (pullPMap e A).domain) :
    pullPMap e A x = e.symm (A ⟨e x.val, x.property⟩) := rfl

/-- Self-adjointness survives this literal unitary domain transport. -/
theorem pullPMap_selfAdjoint (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (pullPMap e A) := by
  let R := pullPMap e A
  have hR : Dense (R.domain : Set E) :=
    hA.dense_domain.preimage e.toHomeomorph.isOpenMap
  have hAeq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hsymA : A.IsFormalAdjoint A := by
    simpa only [hAeq] using (LinearPMap.adjoint_isFormalAdjoint hA.dense_domain)
  have hsymR : R.IsFormalAdjoint R := by
    intro x y
    rw [← e.inner_map_map (R x) (y : E), ← e.inner_map_map (x : E) (R y)]
    simp only [R, pullPMap_apply, e.apply_symm_apply]
    exact hsymA ⟨e x.val, x.property⟩ ⟨e y.val, y.property⟩
  have hle : R ≤ R† := hsymR.le_adjoint hR
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply (LinearPMap.eq_of_le_of_domain_eq hle ?_).symm
  apply Submodule.ext
  intro x
  constructor
  · intro hx; exact hle.1 hx
  · intro hx
    let ψ : R†.domain := ⟨x, hx⟩
    have he : e x ∈ A†.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨e (R† ψ), ?_⟩
      intro χ
      let ξ : R.domain := ⟨e.symm χ.val, by
        change e (e.symm χ.val) ∈ A.domain
        simpa only [e.apply_symm_apply] using χ.property⟩
      have hid := LinearPMap.adjoint_isFormalAdjoint hR ψ ξ
      simpa only [R, pullPMap_apply, ξ, ψ, e.apply_symm_apply,
        ← e.inner_map_eq_flip] using hid
    change e x ∈ A.domain
    rwa [hAeq] at he
omit [CompleteSpace E] [CompleteSpace F] in
private theorem pullPMap_graph (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F) :
    ((pullPMap e A).graph : Set (E × E)) =
      (e.toHomeomorph.prodCongr e.toHomeomorph) ⁻¹' (A.graph : Set (F × F)) := by
  ext p
  obtain ⟨x, y⟩ := p
  change (x, y) ∈ (pullPMap e A).graph ↔ (e x, e y) ∈ A.graph
  rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z, hzx, hzy⟩
    refine ⟨⟨e z.val, z.property⟩, congrArg e hzx, ?_⟩
    simpa only [pullPMap_apply, e.apply_symm_apply] using congrArg e hzy
  · rintro ⟨z, hzx, hzy⟩
    change (z : F) = e x at hzx
    change A z = e y at hzy
    let w : (pullPMap e A).domain := ⟨x, by
      change e x ∈ A.domain
      rw [← hzx]
      exact z.property⟩
    refine ⟨w, rfl, ?_⟩
    have hw : (⟨e w.val, w.property⟩ : A.domain) = z := Subtype.ext hzx.symm
    rw [pullPMap_apply, hw, hzy, e.symm_apply_apply]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The unitary transport acts on both coordinates of the closed graph. -/
theorem pullPMap_closure (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F) (hc : A.IsClosable) :
    (pullPMap e A).IsClosable ∧ (pullPMap e A).closure = pullPMap e A.closure := by
  have hg : (pullPMap e A).graph.topologicalClosure = (pullPMap e A.closure).graph := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, pullPMap_graph, pullPMap_graph,
      ← Homeomorph.preimage_closure, ← hc.graph_closure_eq_closure_graph,
      Submodule.topologicalClosure_coe]
  have hP : (pullPMap e A).IsClosable := ⟨pullPMap e A.closure, hg⟩
  exact ⟨hP, LinearPMap.eq_of_eq_graph (hP.graph_closure_eq_closure_graph.symm.trans hg)⟩

end Pullback

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The concrete closed Hamiltonian on the completed unrestricted occupation space. -/
def occupationHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    Hilbert V →ₗ.[ℂ] Hilbert V := pullPMap sectorRepr (sectorHamiltonian G J U)

theorem occupationHamiltonian_selfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsSelfAdjoint (occupationHamiltonian G J U) :=
  pullPMap_selfAdjoint sectorRepr _ (sectorHamiltonian_selfAdjoint G J U)

/-- The exact maximal domain is stated using the actual occupation-to-sector coordinates. -/
theorem occupationHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ) (ψ : Hilbert V) :
    ψ ∈ (occupationHamiltonian G J U).domain ↔
      Summable (fun m => ‖sectorRepr ψ m‖^2 +
        ‖blockOperator m G J U (sectorRepr ψ m)‖^2) := by
  change sectorRepr ψ ∈ (sectorHamiltonian G J U).domain ↔ _
  rw [← SetLike.mem_coe, sectorHamiltonian_domain]
  rfl

/-- The self-adjoint occupation Hamiltonian has exactly the proved block action. -/
theorem occupationHamiltonian_sector_action (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ : (occupationHamiltonian G J U).domain) (m : ℕ) :
    sectorRepr (occupationHamiltonian G J U ψ) m =
      blockOperator m G J U (sectorRepr ψ.val m) := by
  change sectorRepr (sectorRepr.symm (sectorHamiltonian G J U
    ⟨sectorRepr ψ.val, ψ.property⟩)) m = _
  rw [LinearIsometryEquiv.apply_symm_apply, sectorHamiltonian_apply]

/-- The finite-sector Hamiltonian carried to the actual occupation space. -/
def finiteOccupationHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    Hilbert V →ₗ.[ℂ] Hilbert V := pullPMap sectorRepr (finiteHamiltonian G J U)

theorem finiteOccupationHamiltonian_closable (G : SimpleGraph (Option V)) (J U : ℝ) :
    (finiteOccupationHamiltonian G J U).IsClosable :=
  (pullPMap_closure sectorRepr (finiteHamiltonian G J U)
    (finiteHamiltonian_closable G J U)).1

/-- The constructed occupation realization is the closure of the actual finite-sector operator. -/
theorem occupationHamiltonian_eq_closure (G : SimpleGraph (Option V)) (J U : ℝ) :
    occupationHamiltonian G J U = (finiteOccupationHamiltonian G J U).closure :=
  (pullPMap_closure sectorRepr (finiteHamiltonian G J U)
    (finiteHamiltonian_closable G J U)).2.symm

end AbPhLean.C143OccupationHamiltonian
