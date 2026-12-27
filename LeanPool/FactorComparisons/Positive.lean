/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Absence
public import LeanPool.FactorComparisons.MarkerState
public import LeanPool.FactorComparisons.PowerAtoms

/-!
# Table answers at positive lengths

A prefix of positive length. Translate marker avoidance into the six offset predicates, then
reduce all widths of at least four.
-/

@[expose] public section

namespace MarkerExact
open FactorBound.PowerTests

/-- Marker avoidance from a track record and the suffix tests. -/
def free (t : Track) (emptyX emptyZ fits : Prop) : Prop :=
  ¬ (t.zero = true ∧ emptyX) ∧
    (if t.carry then t.hit = true ∧ emptyX ∧ emptyZ else t.near = true → fits)

/-- The alignment or joint avoidance test from the six digit predicates. -/
def predicate (v : Node) (same emptyX emptyY emptyZ fitsX fitsY : Prop) : Prop :=
  (v.equal = true ∧ same) ∨
  (v.future = false ∧ free v.left emptyX emptyZ fitsX ∧ free v.right emptyY emptyZ fitsY)

/-- One Boolean test indexed by two offsets and the appended length. -/
def table (v : Node) (Q x y z : ℕ) : Prop :=
  predicate v (x = y) (x = 0) (y = 0) (z = 0) (x+z≤Q) (y+z≤Q)

/-- Agreement of two nodes at every index of this table. -/
def tableEq (u v : Node) (Q : ℕ) :=
  ∀ x < Q, ∀ y < Q, ∀ z < Q, (table u Q x y z ↔ table v Q x y z)

lemma table_clip (u v : Node) (Q : ℕ) : tableEq u v Q ↔ tableEq u v (min Q 4) := by
  rcases le_total Q 4 with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact atoms_forall_iff h le_rfl fun a b c d e f =>
    predicate u a b c d e f ↔ predicate v a b c d e f

variable {Q L a b n x y z : ℕ}

lemma small_offset (hL : 0 < L) (hx : x < Q) (a : ℕ) :
    (Q * a + x) % (Q * L) = Q * (a % L) + x := by
  have h := Nat.mul_le_mul_left Q (Nat.mod_lt a hL)
  rw [Nat.mul_succ] at h
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (by omega)]

lemma match_offset (hL : 0 < L) (hx : x < Q) (hy : y < Q) (a b : ℕ) :
    (Q * a + x) % (Q * L) = (Q * b + y) % (Q * L) ↔ (a % L = b % L ∧ x = y) := by
  rw [small_offset hL hx, small_offset hL hy]
  constructor
  · intro h
    have e := congrArg (· % Q) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
    subst y
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (Nat.add_right_cancel h), rfl⟩
  · rintro ⟨e, rfl⟩
    rw [e]

lemma slack (hx : x < Q) (hz : z < Q) {t : ℕ} :
    Q * t + x + z ≤ Q * L ↔
      (if L ≤ t then t = L ∧ x = 0 ∧ z = 0 else t + 1 = L → x + z ≤ Q) := by
  have hQ : 0 < Q := by omega
  split
  · by_cases h : t = L
    · subst t; omega
    have u := (Nat.mul_lt_mul_left hQ).mpr (show L<t by omega)
    omega
  · by_cases h : t+1 = L
    · subst L; rw [Nat.mul_succ]; omega
    have u := Nat.mul_le_mul_left Q (show t+2≤L by omega)
    rw [Nat.mul_add, Nat.mul_two] at u
    omega

lemma no_marker (hL : 0 < L) (hx : x < Q) (hz : z < Q) (hn : 0 < n) (a : ℕ) :
    avoids (Q * L) (Q * a + x) (Q * n + z) ↔
      n < L ∧ free (track L a n) (x = 0) (z = 0) (x + z ≤ Q) := by
  have hQ : 0 < Q := by omega
  have len := Nat.mul_pos hQ hn
  rw [avoids_iff (Nat.mul_pos hQ hL) (by omega), small_offset hL hx,
    ← Nat.add_assoc, Nat.add_right_comm _ x, ← Nat.mul_add, slack hx hz]
  have nz : Q*(a%L)+x ≠ 0 ↔ ¬ (a%L = 0 ∧ x = 0) := by
    simp [Nat.ne_of_gt hQ]
  rw [nz]
  by_cases h : n < L
  · have lo := Nat.mod_lt a hL
    have r : (a+n)%L = (a%L+n)%L := by rw [Nat.mod_add_mod]
    simp only [h, true_and, free, track, decide_eq_true_eq, Nat.mod_eq_of_lt h, r]
    by_cases u : L ≤ a%L+n
    · rw [ite_eq_left u, ite_eq_left u, Nat.mod_eq_sub_mod u,
          Nat.mod_eq_of_lt (by omega : a%L+n-L<L)]
      omega
    · rw [ite_eq_right u, ite_eq_right u, Nat.mod_eq_of_lt (Nat.lt_of_not_ge u)]
  · split <;> omega

theorem positive_table (hL : 0 < L) (hx : x < Q) (hy : y < Q)
    (hz : z < Q) (hn : 0 < n) (a b : ℕ) :
    (∀ i < Q * n + z, mark (Q * L) (Q * a + x + i) = mark (Q * L) (Q * b + y + i)) ↔
      table (state L a b n) Q x y z := by
  rw [equality, match_offset hL hx hy, no_marker hL hx hz hn, no_marker hL hy hz hn]
  simp only [table, predicate, state, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  tauto

end MarkerExact
