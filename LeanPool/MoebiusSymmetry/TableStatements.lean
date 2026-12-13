/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Frozen statements, milestone M5 (Section 5 of the note, Theorem 10)

Frozen on 2026-12-11 (commit 410ba1f), before any proof. The statement and the
definitions are unchanged since; only the proof body and the helpers in namespace
`MoebiusSymmetry.Table` were added, the same day. Rule 5 of `ONBOARDING_PROMPT.md`: a
frozen statement that turns out false is dropped and reported, never silently
edited.

What is formalized is the proof of Theorem 10 given its inputs: from the facts
below, the table of `M(n)` follows. The inputs are hypotheses (fields of
`TableHyp`), each cited:

* `reduction`: Klein's classification of finite Möbius groups together with
  Theorem 4 (cyclic or dihedral holomorphic part gives order at most `4n`;
  otherwise the group is conjugate to one of the seven polyhedral groups). The
  bound itself is proved in M2 (`theorem4_long`, `theorem4_short`) for normal forms.
* `sharp`: Theorem 8, proved in M3 (`sharp_group_card`, `sharp_group_preserves`).
* `odd_order`: Corollary 6, proved in M4 (`cor6_no_odd_rotation`): an element of odd
  order `k` gives `k ≤ n`; the tetrahedral and octahedral types contain elements of
  order 3, the icosahedral ones elements of order 5.
* `obs1` to `obs4`: Lemma 11 (1)-(4), which uses the invariant theory of the
  polyhedral groups (Klein, Goursat, Molien). Not in Mathlib; cited.
* `exist_Td`, `exist_Oh`, `exist_Ih`: Lemma 12. Its proof uses Gröbner basis
  computations (the three explicit curves) and Bertini's theorem (Jouanolou,
  Th. 6.3) for the linear systems. Not in Mathlib; cited.

`Occ n k` reads "some curve as in Section 1, of bidegree `(n, n)`, has a finite
subgroup of `G_C` of order `k`", and `Poly n t` reads "some such curve has a
finite subgroup of `G_C` conjugate to the polyhedral group of type `t`".
`M(n)` is `maxOrder Occ n`, the supremum of the occurring orders.
-/

@[expose] public section

namespace MoebiusSymmetry

/-- The seven finite subgroups of `O(3)` with polyhedral rotation part. -/
inductive PolyType
  | T | Th | Td | O | Oh | I | Ih
  deriving DecidableEq

namespace PolyType

/-- Group orders `12, 24, 24, 24, 48, 60, 120`. -/
def order : PolyType → ℕ
  | T => 12 | Th => 24 | Td => 24 | O => 24 | Oh => 48 | I => 60 | Ih => 120

/-- An odd element order present in the group: `3` (tetrahedral and octahedral types,
rotation part `A₄` or `S₄`) or `5` (icosahedral types, rotation part `A₅`). -/
def oddOrder : PolyType → ℕ
  | I => 5 | Ih => 5 | _ => 3

/-- The type contains a conjugate of the icosahedral rotation group `I`. -/
def hasI : PolyType → Bool
  | I => true | Ih => true | _ => false

end PolyType

/-- `S = {6a + 10b : a, b ≥ 0}`. -/
def InS (n : ℕ) : Prop := ∃ a b : ℕ, n = 6 * a + 10 * b

/-- `E = {6, 10, 12, 16, 18, 20, 22, 24, 26, 28}`. -/
def tableE : Finset ℕ := {6, 10, 12, 16, 18, 20, 22, 24, 26, 28}

/-- The cited inputs of the proof of Theorem 10. -/
structure TableHyp (Occ : ℕ → ℕ → Prop) (Poly : ℕ → PolyType → Prop) : Prop where
  /-- Klein's classification and Theorem 4. -/
  reduction : ∀ n k : ℕ, 2 ≤ n → Occ n k → k ≤ 4 * n ∨ ∃ t, Poly n t ∧ k = t.order
  /-- A polyhedral subgroup is a finite subgroup of its order. -/
  poly_occ : ∀ n t, Poly n t → Occ n t.order
  /-- Theorem 8. -/
  sharp : ∀ n : ℕ, 2 ≤ n → Occ n (4 * n)
  /-- Corollary 6 (an element of odd order `k` forces `k ≤ n`). -/
  odd_order : ∀ n t, Poly n t → t.oddOrder ≤ n
  /-- Lemma 11 (1): each of the seven types contains a conjugate of `T`, so `n ≠ 5`. -/
  obs1 : ∀ t, ¬ Poly 5 t
  /-- Lemma 11 (2). -/
  obs2 : ∀ n t, Poly n t → t.hasI = true → InS n ∨ (15 ≤ n ∧ InS (n - 15))
  /-- Lemma 11 (3). -/
  obs3 : ∀ n, Poly n .Ih → Even n ∧ InS n
  /-- Lemma 11 (4). -/
  obs4 : ∀ n, Poly n .Oh → Even n
  /-- Lemma 12, `n = 3`. -/
  exist_Td : Poly 3 .Td
  /-- Lemma 12, `O_h` for every even `n ≥ 4`. -/
  exist_Oh : ∀ n : ℕ, 4 ≤ n → Even n → Poly n .Oh
  /-- Lemma 12, `I_h` for every `n ∈ S`, `n ≥ 6`. -/
  exist_Ih : ∀ n : ℕ, 6 ≤ n → InS n → Poly n .Ih

/-- `M(n)`: the largest order of a finite subgroup of `G_C`, over all curves of
bidegree `(n, n)`. -/
noncomputable def maxOrder (Occ : ℕ → ℕ → Prop) (n : ℕ) : ℕ := sSup {k | Occ n k}

/-! ## Proof helpers (added after freezing) -/

namespace Table

lemma inS_small {n : ℕ} (h : InS n) (hn : n < 30) : n = 0 ∨ n ∈ tableE := by
  obtain ⟨a, b, rfl⟩ := h
  obtain rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  all_goals
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  all_goals first | omega | simp [tableE]

lemma inS_of_mem {n : ℕ} (hn : n ∈ tableE) : InS n := by
  simp only [tableE, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨1, 0, rfl⟩, ⟨0, 1, rfl⟩, ⟨2, 0, rfl⟩, ⟨1, 1, rfl⟩, ⟨3, 0, rfl⟩, ⟨0, 2, rfl⟩,
    ⟨2, 1, rfl⟩, ⟨4, 0, rfl⟩, ⟨1, 2, rfl⟩, ⟨3, 1, rfl⟩]

lemma range_of_mem {n : ℕ} (hn : n ∈ tableE) : 6 ≤ n ∧ n ≤ 28 := by
  simp only [tableE, Finset.mem_insert, Finset.mem_singleton] at hn
  omega

lemma maxOrder_eq {Occ : ℕ → ℕ → Prop} {n m : ℕ} (hm : Occ n m)
    (hub : ∀ k, Occ n k → k ≤ m) : maxOrder Occ n = m :=
  le_antisymm (csSup_le ⟨m, hm⟩ hub) (le_csSup ⟨m, hub⟩ hm)

lemma upper {Occ : ℕ → ℕ → Prop} {Poly : ℕ → PolyType → Prop} (hyp : TableHyp Occ Poly)
    {n m : ℕ} (hn : 2 ≤ n) (h4 : 4 * n ≤ m) (hpoly : ∀ t, Poly n t → t.order ≤ m) :
    ∀ k, Occ n k → k ≤ m := by
  intro k hk
  rcases hyp.reduction n k hn hk with h | ⟨t, ht, rfl⟩
  · omega
  · exact hpoly t ht

end Table

open Table in
/-- Theorem 10: `M(2) = 8`, `M(3) = 24`, `M(4) = M(8) = 48`, `M(n) = 120` for
`n ∈ E`, and `M(n) = 4n` for every other `n ≥ 5`. -/
theorem thm10_table {Occ : ℕ → ℕ → Prop} {Poly : ℕ → PolyType → Prop}
    (hyp : TableHyp Occ Poly) :
    maxOrder Occ 2 = 8 ∧ maxOrder Occ 3 = 24 ∧ maxOrder Occ 4 = 48 ∧ maxOrder Occ 8 = 48 ∧
      (∀ n ∈ tableE, maxOrder Occ n = 120) ∧
      (∀ n : ℕ, 5 ≤ n → n ∉ tableE → n ≠ 8 → maxOrder Occ n = 4 * n) := by
  have hord : ∀ t : PolyType, t.order ≤ 120 := by intro t; cases t <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine maxOrder_eq (hyp.sharp 2 le_rfl) (upper hyp le_rfl le_rfl fun t ht => ?_)
    have h5 := hyp.odd_order 2 t ht
    cases t <;> simp [PolyType.oddOrder] at h5
  · refine maxOrder_eq (hyp.poly_occ 3 .Td hyp.exist_Td)
      (upper hyp (by omega) (by omega) fun t ht => ?_)
    have h5 := hyp.odd_order 3 t ht
    cases t
    · decide
    · decide
    · decide
    · decide
    · exact absurd (hyp.obs4 3 ht) (by decide)
    · simp [PolyType.oddOrder] at h5
    · simp [PolyType.oddOrder] at h5
  · refine maxOrder_eq (hyp.poly_occ 4 .Oh (hyp.exist_Oh 4 le_rfl ⟨2, rfl⟩))
      (upper hyp (by omega) (by omega) fun t ht => ?_)
    have h5 := hyp.odd_order 4 t ht
    cases t <;> first | decide | simp [PolyType.oddOrder] at h5
  · refine maxOrder_eq (hyp.poly_occ 8 .Oh (hyp.exist_Oh 8 (by omega) ⟨4, rfl⟩))
      (upper hyp (by omega) (by omega) fun t ht => ?_)
    have h8 : ¬ InS 8 := fun h => by
      rcases inS_small h (by omega) with h | h
      · omega
      · simp [tableE] at h
    cases t
    · decide
    · decide
    · decide
    · decide
    · decide
    · rcases hyp.obs2 8 .I ht rfl with h | ⟨h, -⟩
      · exact absurd h h8
      · omega
    · exact absurd (hyp.obs3 8 ht).2 h8
  · intro n hn
    have hr := range_of_mem hn
    refine maxOrder_eq (hyp.poly_occ n .Ih (hyp.exist_Ih n hr.1 (inS_of_mem hn)))
      (upper hyp (by omega) (by show 4 * n ≤ 120; omega) fun t _ => hord t)
  · intro n hn5 hnE hn8
    refine maxOrder_eq (hyp.sharp n (by omega)) (upper hyp (by omega) le_rfl fun t ht => ?_)
    have hn5' : n ≠ 5 := by rintro rfl; exact hyp.obs1 t ht
    have hsmall : ∀ {k : ℕ}, InS k → k < 30 → 5 ≤ k → k ∉ tableE → False := by
      intro k hk hk30 hk5 hkE
      rcases inS_small hk hk30 with h | h
      · omega
      · exact hkE h
    cases t
    · change 12 ≤ 4 * n; omega
    · change 24 ≤ 4 * n; omega
    · change 24 ≤ 4 * n; omega
    · change 24 ≤ 4 * n; omega
    · change 48 ≤ 4 * n
      have he := Nat.even_iff.mp (hyp.obs4 n ht)
      by_contra hlt
      have : n = 6 ∨ n = 10 := by omega
      rcases this with rfl | rfl <;> exact hnE (by simp [tableE])
    · change 60 ≤ 4 * n
      rcases hyp.obs2 n .I ht rfl with h | ⟨h, -⟩
      · by_contra hlt
        exact hsmall h (by omega) hn5 hnE
      · omega
    · change 120 ≤ 4 * n
      by_contra hlt
      exact hsmall (hyp.obs3 n ht).2 (by omega) hn5 hnE

end MoebiusSymmetry
