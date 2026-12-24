/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Sheaves.Presheaf

/-! # An adapted basis for a finite increasing filtration -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : ℕ → Submodule ℝ E}

theorem select_basis (m : Monotone U) (n : ℕ) :
    ∃ B : Set E, LinearIndepOn ℝ id B ∧ B ⊆ U n ∧
      ∀ k ≤ n, U k ≤ Submodule.span ℝ (B ∩ U k) := by
  induction n with
  | zero =>
    obtain ⟨B,h,b,l⟩ := exists_linearIndependent ℝ (U 0 : Set E)
    refine ⟨B,l,h,?_⟩
    intro k j
    obtain rfl := Nat.eq_zero_of_le_zero j
    rw [inter_eq_self_of_subset_left h,b,Submodule.span_eq]
  | succ n ih =>
    obtain ⟨B,l,h,k⟩ := ih
    have j : B ⊆ U (n+1) := h.trans (m (Nat.le_succ n))
    refine ⟨l.extend j,l.linearIndepOn_extend j,l.extend_subset j,?_⟩
    intro a i
    rcases i.eq_or_lt with rfl|p
    · rw [inter_eq_self_of_subset_left (l.extend_subset j),l.span_extend_eq_span j,
        Submodule.span_eq]
    exact (k a (Nat.le_of_lt_succ p)).trans
      (Submodule.span_mono (inter_subset_inter (l.subset_extend j) Subset.rfl))

variable [FiniteDimensional ℝ E]

/-- Indices start at zero. A vector entering at index n has weight n+1. -/
structure Weights (U : ℕ → Submodule ℝ E) where
  /-- A basis adapted to the increasing flag of subspaces. -/
  B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
  /-- The first filtration level assigned to each basis vector. -/
  level : Fin (Module.finrank ℝ E) → ℕ
  mem : ∀ i, B i ∈ U (level i)
  vanishes : ∀ n, ∀ v ∈ U n, ∀ i, n < level i → B.repr v i = 0

theorem weights_exist (m : Monotone U) {N : ℕ} (p : U N = ⊤) : Nonempty (Weights U) := by
  classical
  obtain ⟨B,l,_,q⟩ := select_basis m N
  have j : ⊤ ≤ Submodule.span ℝ (range (Subtype.val : B → E)) := by
    rw [Subtype.range_coe]
    exact (le_of_eq p.symm).trans ((q N le_rfl).trans (Submodule.span_mono inter_subset_left))
  let b := Module.Basis.mk (show LinearIndependent ℝ (Subtype.val : B → E) from l) j
  have : Finite B := (show LinearIndependent ℝ (Subtype.val : B → E) from l).finite
  let : Fintype B := Fintype.ofFinite B
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let A := b.reindex e
  have y (i) : ∃ n, A i ∈ U n := ⟨N,by rw [p]; trivial⟩
  refine ⟨A,fun i => Nat.find (y i),fun i => Nat.find_spec (y i),?_⟩
  intro n v hv i hi
  have l₁ := Nat.find_min (y i) hi
  have g : n ≤ N := (hi.trans_le (Nat.find_min' (y i) (show A i ∈ U N by rw [p]; trivial))).le
  have a : Submodule.span ℝ (B ∩ U n) ≤ LinearMap.ker (A.coord i) := by
    apply Submodule.span_le.mpr
    rintro z ⟨hz,h⟩
    have r : A (e ⟨z,hz⟩) = z := by simp [A,b]
    have t : e ⟨z,hz⟩ ≠ i := by
      intro f
      rw [f] at r
      exact l₁ (r.symm ▸ h)
    change A.coord i z = 0
    nth_rw 1 [← r]
    simp [Module.Basis.coord_apply,t]
  exact a (q n g hv)

end
end LiYau.Horizontal
