/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Assembly
public import LeanPool.IrregularRegular.ScaleBudget
public import LeanPool.IrregularRegular.Parity
import Mathlib.Tactic

/-! This module passes the signed edge-atom estimate to the global supply and
correction argument. `MainTheorems.lean` discharges its local input using
`edge_atom_bound` from `EdgeAtom.lean`. -/

public section

open Finset MeasureTheory
open scoped Sym2

namespace IrregularRegular

/-- The edge-count consequence of regularity. -/
theorem twice_card_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) :
    (2 : ℝ) * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp_rw [hG.degree_eq] at h
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  exact_mod_cast h.symm

/-- Summing the fixed-edge lower bounds gives the required pool mean. -/
theorem supplyMean_of_local_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hG : G.IsRegularOfDegree d)
    (r : Request) (c : ℝ)
    (h : ∀ e ∈ G.edgeFinset,
      c / (d : ℝ) ^ 4 ≤ (labelMeasure V).real (edgeCandidateEvent G r.a r.b r.delete e)) :
    (c / 2) * (Fintype.card V : ℝ) / (d : ℝ) ^ 3 ≤ supplyMean G r := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hedge := twice_card_edges G hG
  unfold supplyMean
  calc
    _ = (G.edgeFinset.card : ℝ) * (c / (d : ℝ) ^ 4) := by
      have he : (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) / 2 := by
        linarith only [hedge]
      rw [he]
      field_simp [hd0]
    _ = ∑ _e ∈ G.edgeFinset, c / (d : ℝ) ^ 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum h

/-- Conditional reduction to the exact unsigned statement. The extra input is
precisely the uniform edge-atom estimate; this is a development lemma only. -/
theorem exact_of_local_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d) (hG : G.IsRegularOfDegree d)
    (q : Fin (d + 1) → ℕ) (hq : Admissible d (Fintype.card V) q)
    (c m B : ℝ) (hm : 0 < m) (hB : 0 < B)
    (hmEq : m = (c / 2) * (Fintype.card V : ℝ) / (d : ℝ) ^ 3)
    (hlocal : ∀ r : Request, AllowedType d r.a r.b → ∀ e ∈ G.edgeFinset,
      c / (d : ℝ) ^ 4 ≤ (labelMeasure V).real (edgeCandidateEvent G r.a r.b r.delete e))
    (hgap : 6 * (d : ℝ) * B < m / 2)
    (hbudget : (2 * (d : ℝ) * ((d : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
          (d : ℝ) * ((d : ℝ) + 1))) / B +
        (4 * (d : ℝ)) * (4 * ((2 * d * (d + 1) ^ 2 : ℕ) : ℝ) / m) < 1) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧
      ∀ i : Fin (d + 1), degreeCount H i.val = q i := by
  apply exact_from_supplyMean G hd hG q hq m B hm hB _ hgap hbudget
  intro r hr
  rw [hmEq]
  exact supplyMean_of_local_bound G hd hG r c (hlocal r (allowed_of_mem_requestTypes r hr hd))

end IrregularRegular
