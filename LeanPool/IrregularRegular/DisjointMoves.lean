/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.EdgeMove
import Mathlib.Tactic

/-! Deterministic realization of a list of vertex-disjoint signed moves. -/

public section

open Finset
open scoped Sym2

namespace IrregularRegular

/-- An oriented presentation of a signed edge request. `present` is true for deletion. -/
structure SignedMove (V : Type*) where
  /-- The first endpoint of the proposed edge. -/
  u : V
  /-- The second endpoint of the proposed edge. -/
  v : V
  /-- The first requested degree with the edge excluded. -/
  a : ℕ
  /-- The second requested degree with the edge excluded. -/
  b : ℕ
  /-- Whether the edge is present before the move. -/
  present : Bool

/-- The unordered pair of vertices of a move. -/
@[expose] def SignedMove.edge {V : Type*} (m : SignedMove V) : Sym2 V := s(m.u, m.v)

/-- The integer change in degree class `i` stipulated by a signed move. -/
@[expose] def SignedMove.effect {V : Type*} (m : SignedMove V) (i : ℕ) : ℤ :=
  if m.present then -edgeMove m.a m.b i else edgeMove m.a m.b i

private theorem candidate_after_toggle {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel H.Adj] (e m : SignedMove V)
    (h : ∀ w, w ∈ e.edge → w ∉ m.edge) :
    IsCandidate G (toggleCandidate H e.u e.v e.present) m.u m.v m.a m.b m.present ↔
      IsCandidate G H m.u m.v m.a m.b m.present := by
  have hu₁ : m.u ≠ e.u := fun he => h e.u (Sym2.mem_mk_left _ _) (he ▸ Sym2.mem_mk_left m.u m.v)
  have hu₂ : m.u ≠ e.v := fun he => h e.v (Sym2.mem_mk_right _ _) (he ▸ Sym2.mem_mk_left m.u m.v)
  have hv₁ : m.v ≠ e.u := fun he => h e.u (Sym2.mem_mk_left _ _) (he ▸ Sym2.mem_mk_right m.u m.v)
  have hv₂ : m.v ≠ e.v := fun he => h e.v (Sym2.mem_mk_right _ _) (he ▸ Sym2.mem_mk_right m.u m.v)
  have hl : (toggleCandidate H e.u e.v e.present).neighborFinset m.u = H.neighborFinset m.u := by
    ext w
    simpa only [SimpleGraph.mem_neighborFinset] using toggleCandidate_adj_of_ne H e.u e.v m.u w hu₁
      hu₂ e.present
  have hr : (toggleCandidate H e.u e.v e.present).neighborFinset m.v = H.neighborFinset m.v := by
    ext w
    simpa only [SimpleGraph.mem_neighborFinset] using toggleCandidate_adj_of_ne H e.u e.v m.v w hv₁
      hv₂ e.present
  simp only [IsCandidate, hl, hr, toggleCandidate_adj_of_ne H e.u e.v m.u m.v hu₁ hu₂ e.present]

/-- A list of vertex-disjoint candidates can all be applied, and their
histogram changes sum with no interaction. -/
theorem realize_disjoint_moves {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel H.Adj] (hH : H ≤ G)
    (moves : List (SignedMove V))
    (hm : ∀ m ∈ moves, IsCandidate G H m.u m.v m.a m.b m.present)
    (hd : moves.Pairwise (fun e m => ∀ w, w ∈ e.edge → w ∉ m.edge)) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj), K ≤ G ∧ ∀ i,
      (degreeCount K i : ℤ) - degreeCount H i = (moves.map fun m => m.effect i).sum := by
  induction moves generalizing H with
  | nil => exact ⟨H, inferInstance, hH, fun i => by simp⟩
  | cons e moves ih =>
    obtain ⟨hdis, hpair⟩ := List.pairwise_cons.mp hd
    have he := hm e (by simp)
    let H' := toggleCandidate H e.u e.v e.present
    have hH' : H' ≤ G := toggleCandidate_le hH he.1 e.present
    have hm' (m : SignedMove V) (hmM : m ∈ moves) : IsCandidate G H' m.u m.v m.a m.b m.present :=
      (candidate_after_toggle G H e m (hdis m hmM)).2 (hm m (List.mem_cons_of_mem _ hmM))
    obtain ⟨K, instK, hK, heq⟩ := ih H' hH' hm' hpair
    refine ⟨K, instK, hK, fun i => ?_⟩
    have h₁ : (degreeCount H' i : ℤ) - degreeCount H i = e.effect i :=
      toggleCandidate_hist G H e.u e.v e.a e.b i e.present he
    have h₂ := heq i
    simp only [List.map_cons, List.sum_cons]
    linarith only [h₁, h₂]

end IrregularRegular
