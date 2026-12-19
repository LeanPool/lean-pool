/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualCoverage

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.AssemblyComposedWindow


universe u

/-- The consecutive input lists used by the specified residual collection window. -/
noncomputable def windowEntries (atom : ℕ → ReplayTerms) (start count : ℕ) : List ReplayTerms :=
  List.ofFn fun i : Fin count => atom (start + i.val)

/-- Concatenate the input pattern rows belonging to the specified residual window. -/
noncomputable def sourceWindow (atom : ℕ → ReplayTerms) (start count : ℕ) : ReplayTerms :=
  (windowEntries atom start count).flatten

theorem sourceWindow_append (atom : ℕ → ReplayTerms) (start left right : ℕ) :
    sourceWindow atom start (left + right) =
      sourceWindow atom start left ++ sourceWindow atom (start + left) right := by
  unfold sourceWindow windowEntries
  rw [List.ofFn_add]
  simp only [List.flatten_append, Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

theorem sourceWindow_one (atom : ℕ → ReplayTerms) (start : ℕ) :
    sourceWindow atom start 1 = atom start := by
  simp [sourceWindow, windowEntries, List.ofFn_succ]

/-- Evaluate a weighted row list in the host graph after multiplying by its scale. -/
noncomputable def evalWeighted {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (term : ℚ × ReplayTerms) :
      ℝ :=
  (term.1 : ℝ) * evaluate (replayTermsTable term.2) (fun K => tK K H w D)

end EN.Certificate.ReplayResidualRows.AssemblyComposedWindow
end
