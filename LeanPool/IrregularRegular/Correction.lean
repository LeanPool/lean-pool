/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.ErrorBridge
public import LeanPool.IrregularRegular.DisjointMoves
public import LeanPool.IrregularRegular.Requests
public import LeanPool.IrregularRegular.Supply
import Mathlib.Tactic

/-! Deterministic combination of the available signed candidate pools and the lattice moves. -/

@[expose] public section

open Finset
open scoped Sym2

namespace IrregularRegular

/-- The edges of the specified type at the given realization of the labels. -/
noncomputable def candidatePool {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (r : Request) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => x ∈ edgeCandidateEvent G r.a r.b r.delete e

/-- The finite pool cardinal agrees with the random variable used in the lower tail. -/
theorem card_candidatePool_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (r : Request) :
    ((candidatePool G x r).card : ℝ) =
      ∑ e ∈ G.edgeFinset, (edgeCandidateEvent G r.a r.b r.delete e).indicator (1 : (V → ℝ) → ℝ) x :=
        by
  classical
  simp only [candidatePool, card_eq_sum_ones, sum_filter, Nat.cast_sum, Set.indicator, Pi.one_apply]
  apply sum_congr rfl
  intro e _
  split <;> simp

private def makeMove {V : Type*} (r : Request) (e : V × V) : SignedMove V :=
  ⟨e.1, e.2, r.a, r.b, r.delete⟩

private theorem align_move_lists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (R : List Request) (E : List (Sym2 V))
    (hm : List.Forall₂ (fun r e => e ∈ candidatePool G x r) R E) :
    ∃ M : List (SignedMove V), M.map SignedMove.edge = E ∧
      (∀ m ∈ M, IsCandidate G (thresholdGraph G x) m.u m.v m.a m.b m.present) ∧
      (∀ i, M.map (fun m => m.effect i) = R.map (fun r => r.effect i)) := by
  classical
  induction hm with
  | nil => exact ⟨[], rfl, by simp, fun _ => rfl⟩
  | @cons r e R E he _ ih =>
    obtain ⟨M, hE, hM, hi⟩ := ih
    let m := makeMove r (endpoints e)
    have hme : m.edge = e := endpoints_mk e
    have hmc : IsCandidate G (thresholdGraph G x) m.u m.v m.a m.b m.present :=
      (mem_filter.mp he).2
    refine ⟨m :: M, ?_, ?_, ?_⟩
    · simp only [List.map_cons, hme, hE]
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact hmc
      · exact hM n hn
    · intro i
      simp only [List.map_cons, hi i]
      rfl

/-- A threshold realization with candidate pools larger than `6d` times its
refined discrepancy has a spanning correction realizing the admissible target.
This is an internal deterministic implication, not the paper's main theorem. -/
theorem exact_from_pool_sizes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hG : G.IsRegularOfDegree d)
    (q : Fin (d + 1) → ℕ) (hq : Admissible d (Fintype.card V) q) (x : V → ℝ)
    (hsupply : ∀ r : Request, AllowedType d r.a r.b →
      6 * (d : ℝ) * refinedNorm G d q x < ((candidatePool G x r).card : ℝ)) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj), K ≤ G ∧
      ∀ i : Fin (d + 1), degreeCount K i.val = q i := by
  classical
  let H := thresholdGraph G x
  let z := degreeError H q
  obtain ⟨hz, hp⟩ := degreeError_conditions H (degree_le_of_spanning hG (thresholdGraph_le G x)) q
    hq
  obtain ⟨R, hR, hchange, hlength⟩ := list_of_discrepancy d hd z hz hp
  have hbound : (R.length : ℝ) ≤ 3 * refinedNorm G d q x := by
    have hh := refinedNorm_eq_coordinate_norm G hG q x
    rw [hh]
    push_cast
    exact_mod_cast hlength
  have hlt (r : Request) (hr : r ∈ R) : 2 * d * R.length < (candidatePool G x r).card := by
    have hh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * (d : ℝ) by positivity)
    have h₁ : 2 * (d : ℝ) * R.length < ((candidatePool G x r).card : ℝ) := by
      calc
        _ ≤ 2 * (d : ℝ) * (3 * refinedNorm G d q x) := hh
        _ = _ := by ring
        _ < _ := hsupply r (hR r hr)
    exact_mod_cast h₁
  obtain ⟨E, hE, hdE⟩ := exists_vertex_disjoint_candidates G hG (candidatePool G x)
    (fun r => filter_subset _ _) R hlt
  obtain ⟨M, hM, hC, heff⟩ := align_move_lists G x R E hE
  rw [← hM, List.pairwise_map] at hdE
  obtain ⟨K, iK, hK, hKo⟩ := realize_disjoint_moves G H (thresholdGraph_le G x) M hC hdE
  refine ⟨K, iK, hK, fun i => ?_⟩
  have hh := hKo i.val
  rw [heff, hchange] at hh
  simp only [truncateVec, Nat.le_of_lt_succ i.isLt, ite_eq_left, z, degreeError, i.isLt,
    dite_eq_left, Fin.eta] at hh
  omega

end IrregularRegular
