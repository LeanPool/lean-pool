/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayResidualAssembly
public import LeanPool.ErdosNesetril.Certificate.ReplayUpperBlock
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonPredicate

/-! Express both kinds of checked certificate contributions as sparse lists.
The final assembly uses their verified evaluations and the residual row
identity. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- One degree identity with its supplied multiplier. -/
def degreeReplayTerms (row : WeightedRow) : ℚ × ReplayTerms :=
  (-row.weight, row.terms.toList.map fun (k, c) => (k, (c : ℚ)))

theorem replayTermsTable_degreeReplayTerms (row : WeightedRow) :
    replayTermsTable (degreeReplayTerms row).2 = rowTable row.terms := rfl

theorem evaluate_replayBlockTerms {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) (t : Pattern → ℝ) :
    evaluate (replayTermsTable (replayBlockTerms q keys)) t =
      evaluate (replayBlockTable q keys) t := by
  unfold evaluate
  apply Finset.sum_congr rfl
  intro K _
  rw [coefficient_replayTermsTable, coefficient_replayBlockTerms]
  rfl

theorem degreeReplayTerms_zero {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (rows : List WeightedRow)
    (h : ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 := by
  rw [List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
  simp only [Function.comp_apply, replayTermsTable_degreeReplayTerms, h row hr, mul_zero]

end EN.Certificate
