/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143OccupationSectorSum
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The literal number blocks define a finite-sector Hamiltonian with a unique
self-adjoint closure on the explicitly maximal square-summability domain. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal LinearPMap
namespace AbPhLean.C143SectorHamiltonianClosure
open C143UncappedLadderCore C143OccupationHilbert C143LiteralNumberSectors
open C143OccupationSectorSum
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The Hilbert direct sum of the exact particle-number sectors. -/
abbrev SectorSum (V : Type u) [Fintype V] := lp (SectorHilbert V) 2

/-- Algebraic finite direct sum of the literal exact particle-number sectors. -/
def finiteDomain : Submodule ℂ (SectorSum V) where
  carrier := {f | {m | f m ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).subset (by
    intro m hm
    simp only [Set.mem_union, Set.mem_ofPred_eq] at *
    by_contra h
    push Not at h
    exact hm (by simp only [lp.coeFn_add, Pi.add_apply, h.1, h.2, add_zero]))
  smul_mem' c f hf := hf.subset (by
    intro m hm
    simp only [Set.mem_ofPred_eq] at *
    intro h
    exact hm (by simp [h]))

/-- Literal componentwise action on finite sector support. -/
def finiteAction (G : SimpleGraph (Option V)) (J U : ℝ) :
    finiteDomain (V := V) →ₗ[ℂ] SectorSum V where
  toFun f := ⟨fun m => blockOperator m G J U (f.val m), by
    apply memℓp_gen
    apply summable_of_hasFiniteSupport
    apply f.property.subset
    intro m hm hzero
    exact hm (by simp [hzero])⟩
  map_add' f g := by
    apply Subtype.ext
    funext m
    exact (blockOperator m G J U).map_add _ _
  map_smul' c f := by
    apply Subtype.ext
    funext m
    exact (blockOperator m G J U).map_smul c _

/-- The actual finite-sector Hamiltonian as a partially defined linear map. -/
def finiteHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    SectorSum V →ₗ.[ℂ] SectorSum V :=
  ⟨finiteDomain, finiteAction G J U⟩

@[simp] theorem finiteHamiltonian_apply (G : SimpleGraph (Option V)) (J U : ℝ)
    (f : (finiteHamiltonian G J U).domain) (m : ℕ) :
    finiteHamiltonian G J U f m = blockOperator m G J U (f.val m) := rfl

/-- Symmetry follows from the self-adjoint literal block matrices. -/
theorem finiteHamiltonian_symmetric (G : SimpleGraph (Option V)) (J U : ℝ) :
    (finiteHamiltonian G J U).IsFormalAdjoint (finiteHamiltonian G J U) := by
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  rw [finiteHamiltonian_apply, finiteHamiltonian_apply,
    ← ContinuousLinearMap.adjoint_inner_left,
    (blockOperator_selfAdjoint m G J U).adjoint_eq]

private theorem single_mem_finiteDomain (m : ℕ) (v : SectorHilbert V m) :
    lp.single 2 m v ∈ finiteDomain (V := V) := by
  change {k | (lp.single 2 m v : SectorSum V) k ≠ 0}.Finite
  refine (Set.finite_singleton m).subset ?_
  intro k hk
  exact Set.mem_singleton_iff.mpr
    (by_contra fun hkm => hk (lp.single_apply_ne 2 m v hkm))

/-- The actual finite-sector domain is norm-dense in the sector Hilbert sum. -/
theorem finiteHamiltonian_dense (G : SimpleGraph (Option V)) (J U : ℝ) :
    Dense ((finiteHamiltonian G J U).domain : Set (SectorSum V)) := by
  intro ψ
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) ψ)
  exact Filter.Eventually.of_forall fun s =>
    (finiteHamiltonian G J U).domain.sum_mem fun m _ =>
      single_mem_finiteDomain m (ψ m)

private theorem finiteHamiltonian_single (G : SimpleGraph (Option V)) (J U : ℝ)
    (m : ℕ) (v : SectorHilbert V m) :
    finiteHamiltonian G J U ⟨lp.single 2 m v, single_mem_finiteDomain m v⟩ =
      lp.single 2 m (blockOperator m G J U v) := by
  apply lp.ext
  funext k
  rw [finiteHamiltonian_apply]
  by_cases h : k = m
  · subst k
    simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ h, map_zero]

private theorem finiteAdjoint_apply (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ : (finiteHamiltonian G J U)†.domain) (m : ℕ) :
    ((finiteHamiltonian G J U)† ψ) m = blockOperator m G J U (ψ.val m) := by
  apply ext_inner_right ℂ
  intro v
  let x : (finiteHamiltonian G J U).domain :=
    ⟨lp.single 2 m v, single_mem_finiteDomain m v⟩
  have h := LinearPMap.adjoint_isFormalAdjoint (finiteHamiltonian_dense G J U) ψ x
  change ⟪(finiteHamiltonian G J U)† ψ, lp.single 2 m v⟫_ℂ =
    ⟪ψ.val, finiteHamiltonian G J U
      ⟨lp.single 2 m v, single_mem_finiteDomain m v⟩⟫_ℂ at h
  rw [finiteHamiltonian_single, lp.inner_single_right, lp.inner_single_right] at h
  rw [h, ← ContinuousLinearMap.adjoint_inner_left,
    (blockOperator_selfAdjoint m G J U).adjoint_eq]

/-- The distinguished self-adjoint sector Hamiltonian. -/
def sectorHamiltonian (G : SimpleGraph (Option V)) (J U : ℝ) :
    SectorSum V →ₗ.[ℂ] SectorSum V := (finiteHamiltonian G J U).closure

theorem finiteHamiltonian_closable (G : SimpleGraph (Option V)) (J U : ℝ) :
    (finiteHamiltonian G J U).IsClosable :=
  (LinearPMap.adjoint_isClosed (finiteHamiltonian_dense G J U)).isClosable.leIsClosable
    ((finiteHamiltonian_symmetric G J U).le_adjoint (finiteHamiltonian_dense G J U))

private theorem pair_mem_closure_of_block_action (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ χ : SectorSum V) (hχ : ∀ m, χ m = blockOperator m G J U (ψ m)) :
    (ψ, χ) ∈ (sectorHamiltonian G J U).graph := by
  change (ψ, χ) ∈ (finiteHamiltonian G J U).closure.graph
  rw [← (finiteHamiltonian_closable G J U).graph_closure_eq_closure_graph,
    ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  apply mem_closure_of_tendsto
    ((lp.hasSum_single (by norm_num) ψ).prodMk_nhds (lp.hasSum_single (by norm_num) χ))
  refine Filter.Eventually.of_forall fun s => ?_
  have h := (finiteHamiltonian G J U).graph.sum_mem (t := s) fun m _ => by
    have hmem := (finiteHamiltonian G J U).mem_graph
      ⟨lp.single 2 m (ψ m), single_mem_finiteDomain m (ψ m)⟩
    simpa only [finiteHamiltonian_single, ← hχ m] using hmem
  have hsum :
      (∑ m ∈ s, lp.single 2 m (ψ m), ∑ m ∈ s, lp.single 2 m (χ m)) =
        ∑ m ∈ s, (lp.single 2 m (ψ m), lp.single 2 m (χ m)) := by
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  change (∑ m ∈ s, lp.single 2 m (ψ m), ∑ m ∈ s, lp.single 2 m (χ m)) ∈
    (finiteHamiltonian G J U).graph
  rw [hsum]
  exact h

private theorem sectorHamiltonian_eq_adjoint (G : SimpleGraph (Option V)) (J U : ℝ) :
    sectorHamiltonian G J U = (finiteHamiltonian G J U)† := by
  let T := finiteHamiltonian G J U
  have hd := finiteHamiltonian_dense G J U
  have hc := finiteHamiltonian_closable G J U
  apply LinearPMap.eq_of_eq_graph
  change T.closure.graph = T†.graph
  rw [← hc.graph_closure_eq_closure_graph]
  apply le_antisymm
  · exact T.graph.topologicalClosure_minimal
      (LinearPMap.le_graph_of_le ((finiteHamiltonian_symmetric G J U).le_adjoint hd))
      (LinearPMap.adjoint_isClosed hd)
  · intro p hp
    obtain ⟨ψ, rfl⟩ := T†.mem_graph_iff'.mp hp
    rw [hc.graph_closure_eq_closure_graph]
    exact pair_mem_closure_of_block_action G J U ψ.val (T† ψ) (finiteAdjoint_apply G J U ψ)

/-- The closed operator acts by the unchanged literal matrix on every sector. -/
theorem sectorHamiltonian_apply (G : SimpleGraph (Option V)) (J U : ℝ)
    (ψ : (sectorHamiltonian G J U).domain) (m : ℕ) :
    sectorHamiltonian G J U ψ m = blockOperator m G J U (ψ.val m) := by
  revert ψ
  rw [sectorHamiltonian_eq_adjoint G J U]
  exact fun ψ => finiteAdjoint_apply G J U ψ m

theorem sectorHamiltonian_selfAdjoint (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsSelfAdjoint (sectorHamiltonian G J U) := by
  let T := finiteHamiltonian G J U
  let A := sectorHamiltonian G J U
  have hA : A = T† := sectorHamiltonian_eq_adjoint G J U
  have hdT : Dense (T.domain : Set (SectorSum V)) := finiteHamiltonian_dense G J U
  have hTA : T ≤ A := T.le_closure
  have hdA : Dense (A.domain : Set (SectorSum V)) := hdT.mono (fun _ hx => hTA.1 hx)
  have hsym : A.IsFormalAdjoint A := by
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro m
    rw [sectorHamiltonian_apply, sectorHamiltonian_apply,
      ← ContinuousLinearMap.adjoint_inner_left,
      (blockOperator_selfAdjoint m G J U).adjoint_eq]
  apply LinearPMap.isSelfAdjoint_def.mpr
  change A† = A
  apply le_antisymm _ (hsym.le_adjoint hdA)
  have hformal : T.IsFormalAdjoint A† := by
    intro x y
    have h := (LinearPMap.adjoint_isFormalAdjoint hdA).symm
      (Submodule.inclusion hTA.1 x) y
    simpa only [LinearPMap.apply_comp_inclusion hTA x, Submodule.coe_inclusion] using h
  calc
    A† ≤ T† := hformal.le_adjoint hdT
    _ = A := hA.symm

private theorem summable_component_norm_sq (ψ : SectorSum V) :
    Summable fun m => ‖ψ m‖ ^ 2 := by
  simpa using (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

/-- The closure domain is exactly the maximal graph-norm square-summability domain. -/
theorem sectorHamiltonian_domain (G : SimpleGraph (Option V)) (J U : ℝ) :
    ((sectorHamiltonian G J U).domain : Set (SectorSum V)) =
      {ψ | Summable fun m => ‖ψ m‖ ^ 2 + ‖blockOperator m G J U (ψ m)‖ ^ 2} := by
  ext ψ
  constructor
  · intro hψ
    let χ := sectorHamiltonian G J U ⟨ψ, hψ⟩
    refine (summable_component_norm_sq ψ).add ((summable_component_norm_sq χ).congr ?_)
    intro m
    change ‖sectorHamiltonian G J U ⟨ψ, hψ⟩ m‖ ^ 2 =
      ‖blockOperator m G J U (ψ m)‖ ^ 2
    rw [sectorHamiltonian_apply]
  · intro hψ
    have hsum : Summable fun m => ‖blockOperator m G J U (ψ m)‖ ^ 2 :=
      hψ.of_nonneg_of_le (fun _ => by positivity)
        (fun m => le_add_of_nonneg_left (by positivity))
    let χ : SectorSum V := ⟨fun m => blockOperator m G J U (ψ m),
      memℓp_gen (by simpa using hsum)⟩
    exact LinearPMap.mem_domain_of_mem_graph
      (pair_mem_closure_of_block_action G J U ψ χ (fun _ => rfl))

end AbPhLean.C143SectorHamiltonianClosure
