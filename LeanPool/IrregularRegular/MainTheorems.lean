/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Reduction
public import LeanPool.IrregularRegular.EdgeAtom
import Mathlib.Tactic

/-! Theorem 2.1 and its additive-one consequence. -/

public section
namespace IrregularRegular
universe u

/-- Theorem 2.1 of Cao, Tang and Wu: exact realization of each admissible
histogram over the full range of degrees in the paper. -/
theorem exact_degree_histogram (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      N ≤ Fintype.card V → 2 ≤ d →
      (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      G.IsRegularOfDegree d →
      ∀ q : Fin (d + 1) → ℕ, Admissible d (Fintype.card V) q →
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          H ≤ G ∧ ∀ i : Fin (d + 1), degreeCount H i.val = q i := by
  obtain ⟨c, hc, hlocal⟩ := edge_atom_bound.{u}
  obtain ⟨N, hN⟩ := uniform_scale_budget ε (c / 2) hε (by positivity)
  refine ⟨N, ?_⟩
  intro V _ G _ d hn hd hr hG q hq
  classical
  obtain ⟨hm, hB, hgap, hbudget⟩ := hN (Fintype.card V) d hn hd hr
  exact exact_of_local_bound G d hd hG q hq c _ _ hm hB rfl
    (fun r h e he => hlocal G d hd hG r.a r.b h r.delete e he) hgap hbudget

/-- A spanning subgraph exists with all degree classes within one of the mean. -/
theorem degree_histogram_within_one (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      N ≤ Fintype.card V → 2 ≤ d →
      (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      G.IsRegularOfDegree d →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ ∀ i : Fin (d + 1),
          |(degreeCount H i.val : ℝ) - (Fintype.card V : ℝ) / (d + 1 : ℕ)| ≤ 1 := by
  obtain ⟨N, hN⟩ := exact_degree_histogram.{u} ε hε
  refine ⟨N, ?_⟩
  intro V _ G _ d hn hd hr hG
  by_cases hv : Nonempty V
  · obtain ⟨v⟩ := hv
    have hcard : d + 1 ≤ Fintype.card V := by
      have h := G.degree_lt_card_verts v
      rw [hG.degree_eq] at h
      omega
    obtain ⟨q, hq⟩ := exists_admissible d (Fintype.card V) (by omega) hcard
    obtain ⟨H, hDec, hHG, hcount⟩ := hN V G d hn hd hr hG q hq
    refine ⟨H, hDec, hHG, fun i => ?_⟩
    rw [hcount i]
    exact hq.2.2 i
  · have : IsEmpty V := not_nonempty_iff.mp hv
    refine ⟨G, inferInstance, le_rfl, fun i => ?_⟩
    simp [degreeCount]

end IrregularRegular
