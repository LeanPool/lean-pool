/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PeelWindow
public import LeanPool.LayerRelations.LayerOracle
public import LeanPool.LayerRelations.OrbitCertificate

/-!
# Computing the exact orbit parameters

Use Boolean powers of the finite transition table to test equality at two levels. The bound
counts calls to the comparison oracle and limits the indices in each query.
-/

@[expose] public section

namespace NP13

theorem analyse {Q B : Type} [Fintype Q] [DecidableEq Q] [DecidableEq B]
    {k : ℕ} (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B) :
    let n := Fintype.card Q
    let a := PeriodPeel.solve (n.choose 2) (max 1 (n - 2) * n.choose 2) (equal φ u h)
    a.1 ≤ max 1 (n - 2) * n.choose 2 ∧ 0 < a.2 ∧
    Nat.card (Set.range (At φ h)) = a.1 + a.2 ∧
    ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i + e) ↔ a.1 ≤ i ∧ a.2 ∣ e) := by
  obtain ⟨s, d, r, _, rep⟩ := solve_spec φ u h _ (equal_ok φ u h)
  exact ⟨s, d, r, rep⟩

theorem query_bound (M T : ℕ) :
    PeriodPeel.Queries T M.factorial (T + M * (M + 1) / 2) (PeriodPeel.solve M T) ∧
    T + M.factorial < 2 ^ (max T (M * M) + 1) :=
  ⟨PeriodPeel.solve_queries M T, PeriodPeel.index_bound M T⟩

end NP13
