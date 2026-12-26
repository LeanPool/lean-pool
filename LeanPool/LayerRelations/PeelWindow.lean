/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PeelQueries
public import LeanPool.LayerRelations.LayerSolve

/-!
# Bounding the indices used by the solver

A finite interface for oracle implementations and a bound on the binary length of all
requested layer indices.
-/

@[expose] public section

namespace PeriodPeel

/-- A polynomial number of bits suffices for both absolute indices. -/
theorem index_bound (M T : ℕ) : T + M.factorial < 2 ^ (max T (M * M) + 1) := by
  have t : T < 2 ^ max T (M * M) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have f : M.factorial ≤ 2 ^ max T (M * M) := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_right T (M * M)))
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.factorial_le_pow M)
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) M)
  rw [Nat.pow_succ]
  omega

/-- Only positive shifts up to M! and starting indices up to T matter.
    No condition is imposed on queries comparing an index to itself. -/
theorem solve_eq_window {eqb : Compare} {s P M T : ℕ}
    (bound : s ≤ T) (pos : 0 < P) (dvd : P ∣ M.factorial)
    (ok : ∀ i e, i ≤ T → 0 < e → e ≤ M.factorial →
      (eqb i (i + e) = true ↔ s ≤ i ∧ P ∣ e)) :
    solve M T eqb = (s, P) := by
  let model (i j : ℕ) : Bool := if i = j then eqb i j else decide (s ≤ i ∧ P ∣ (j - i))
  have full (i e : ℕ) (he : 0 < e) :
      model i (i + e) = true ↔ s ≤ i ∧ P ∣ e := by
    unfold model
    rw [ite_eq_right (by omega : i ≠ i + e), Nat.add_sub_cancel_left,
      decide_eq_true_eq]
  refine Eq.trans ((solve_queries M T).congr (x := eqb) (y := model) ?_)
    (solve_eq bound pos dvd full)
  intro i j left ord right
  by_cases h : i = j
  · unfold model
    rw [ite_eq_left h]
  · have same := (ok i (j - i) left (by omega) (by omega)).trans (full i (j - i) (by omega)).symm
    rw [Nat.add_sub_of_le ord] at same
    exact Bool.eq_iff_iff.mpr same

end PeriodPeel

namespace NP13

/-- Full specification from a comparison implementation correct only on
    the finite window needed by the algorithm. -/
theorem solve_spec_window {Q C : Type} [Fintype Q] {k : ℕ}
    (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → C)
    (eqb : ℕ → ℕ → Bool)
    (ok : ∀ i j, i ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 →
      i < j → j ≤ i + ((Fintype.card Q).choose 2).factorial →
      (eqb i j = true ↔ At φ h i = At φ h j)) :
    let a := solve (Fintype.card Q) eqb
    a.1 ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 ∧
    0 < a.2 ∧ R φ h = a.1 + a.2 ∧
    (∀ m : ℕ, (∀ q : ℕ, 0 < q → q ≤ (Fintype.card Q).choose 2 → q ∣ m) → a.2 ∣ m) ∧
    ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i + e) ↔ a.1 ≤ i ∧ a.2 ∣ e) := by
  obtain ⟨s, d, bound, pos, card, dvd, rep⟩ := classify φ u h
  have exactPair : solve (Fintype.card Q) eqb = (s, d) := by
    apply PeriodPeel.solve_eq_window bound pos
    · exact dvd _ (fun _ hq le => Nat.dvd_factorial hq le)
    · intro i e hi he upper
      exact (ok _ _ hi (by omega) (Nat.add_le_add_left upper i)).trans (rep i e he)
  rw [exactPair]
  exact ⟨bound, pos, card, dvd, rep⟩

end NP13
