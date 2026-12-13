/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.Statements
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Frozen statements, milestone M4 (Corollary 6 of the note, `small`)

Frozen on 2026-12-11 (commit 9e63595), before any proof. The statements are
unchanged since; only proof bodies and the helpers in namespace
`MoebiusSymmetry.Small` were added, the same day. Rule 5 of `ONBOARDING_PROMPT.md`: a
frozen statement that turns out false is dropped and reported, never silently
edited.

Corollary 6: a finite subgroup of `G_C` contains no element of odd order `N > n`;
for `n = 2` the holomorphic part is never `A₄`, `S₄`, `A₅` and `|F| ≤ 8`; for
`n = 3, 4` it is never `A₅` and `|F| ≤ 48`.

What is cited, not formalized (as in M2): Klein's classification of finite Möbius
groups (hypothesis `hklein`), the conjugation of a holomorphic element of order `N`
to `z ↦ ζ z` (which turns `cor6_no_odd_rotation` into a statement about group
elements), and the geometric form of Theorem 4 (hypothesis `hthm4`, whose
algebraic core is `theorem4_long` and `theorem4_short`).

* `cor6_no_odd_rotation`: a rotation `z ↦ ζ z` of odd order `N` preserving the
  curve has `N ≤ n`.
* `cor6_odd_order_holomorphic`: an element of odd order lies in the kernel of any
  parity character `G →* ℤˣ`, so it is holomorphic.
* `cor6_no_polyhedral`: if every element of odd order of `H` has order at most
  `n`, then `H` is not `A₄` or `S₄` when `n ≤ 2`, and not `A₅` when `n ≤ 4`.
* `cor6_bound`: the resulting order bounds `8` (`n = 2`) and `48` (`n ≤ 4`).
-/

@[expose] public section

namespace MoebiusSymmetry

open MvPolynomial
open CurveSymmetry (BPoly rotate)

/-! ## Proof helpers (added after freezing) -/

namespace Small

open Equiv

/-- A 3-cycle in `S₄`. -/
def s4three : Perm (Fin 4) := swap 0 1 * swap 1 2

/-- A 5-cycle in `S₅`. -/
def s5five : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

lemma s4three_mem : s4three ∈ alternatingGroup (Fin 4) := by
  rw [Perm.mem_alternatingGroup, s4three, Perm.sign_mul, Perm.sign_swap (by decide),
    Perm.sign_swap (by decide)]
  rfl

lemma s5five_mem : s5five ∈ alternatingGroup (Fin 5) := by
  rw [Perm.mem_alternatingGroup, s5five, Perm.sign_mul, Perm.sign_mul, Perm.sign_mul,
    Perm.sign_swap (by decide), Perm.sign_swap (by decide), Perm.sign_swap (by decide),
    Perm.sign_swap (by decide)]
  rfl

/-- An element of order 3 in `A₄`. -/
def a4three : alternatingGroup (Fin 4) := ⟨s4three, s4three_mem⟩

/-- An element of order 5 in `A₅`. -/
def a5five : alternatingGroup (Fin 5) := ⟨s5five, s5five_mem⟩

lemma orderOf_s4three : orderOf s4three = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · ext x; fin_cases x <;> rfl
  · intro h
    have := congrArg (fun f : Perm (Fin 4) => f 0) h
    exact absurd this (by decide)

lemma orderOf_a4three : orderOf a4three = 3 := by
  rw [← Subgroup.orderOf_coe]; exact orderOf_s4three

lemma orderOf_a5five : orderOf a5five = 5 := by
  rw [← Subgroup.orderOf_coe]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · ext x; fin_cases x <;> rfl
  · intro h
    have := congrArg (fun f : Perm (Fin 5) => f 0) h
    exact absurd this (by decide)

lemma card_s4 : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

lemma card_a4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  have h := two_mul_card_alternatingGroup (α := Fin 4)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card]
  have : (Nat.factorial 4) = 24 := rfl
  omega

end Small

/-- Corollary 6, first claim, algebraic form: no rotation of odd order `N > n`. -/
theorem cor6_no_odd_rotation {n N : ℕ} {P : BPoly} (hP : Standing n P)
    {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P)
    (hodd : Odd N) : N ≤ n := by
  by_contra h
  obtain ⟨hev, -⟩ := lemma2_long hP hζ hrot (by omega)
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Corollary 6: an element of odd order is holomorphic (it lies in the kernel of
the parity character). -/
theorem cor6_odd_order_holomorphic {G : Type*} [Group G] (φ : G →* ℤˣ) {g : G}
    (hg : Odd (orderOf g)) : φ g = 1 := by
  have h1 : φ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (φ g) with h | h
  · exact h
  · rw [h, hg.neg_one_pow] at h1
    exact absurd h1 (by decide)

/-- Corollary 6: exclusion of the polyhedral holomorphic parts. -/
theorem cor6_no_polyhedral {H : Type*} [Group H] {n : ℕ}
    (hodd : ∀ h : H, Odd (orderOf h) → orderOf h ≤ n) :
    (n ≤ 2 → IsEmpty (H ≃* alternatingGroup (Fin 4)) ∧ IsEmpty (H ≃* Equiv.Perm (Fin 4))) ∧
      (n ≤ 4 → IsEmpty (H ≃* alternatingGroup (Fin 5))) := by
  refine ⟨fun hn => ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩, fun hn => ⟨fun e => ?_⟩⟩
  · have h := hodd (e.symm Small.a4three)
    rw [MulEquiv.orderOf_eq, Small.orderOf_a4three] at h
    exact absurd (h (by decide)) (by omega)
  · have h := hodd (e.symm Small.s4three)
    rw [MulEquiv.orderOf_eq, Small.orderOf_s4three] at h
    exact absurd (h (by decide)) (by omega)
  · have h := hodd (e.symm Small.a5five)
    rw [MulEquiv.orderOf_eq, Small.orderOf_a5five] at h
    exact absurd (h (by decide)) (by omega)

/-- Corollary 6: `|F| ≤ 8` for `n = 2` and `|F| ≤ 48` for `n ≤ 4`. -/
theorem cor6_bound {F : Type*} [Group F] [_hF : Finite F] (H : Subgroup F) (hidx : H.index ≤ 2)
    {n : ℕ}
    (hklein : IsCyclic H ∨ (∃ k : ℕ, Nonempty (H ≃* DihedralGroup k)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 4)) ∨ Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 5)))
    (hthm4 : (IsCyclic H ∨ ∃ k : ℕ, Nonempty (H ≃* DihedralGroup k)) → Nat.card F ≤ 4 * n)
    (hodd : ∀ h : H, Odd (orderOf h) → orderOf h ≤ n) :
    (n = 2 → Nat.card F ≤ 8) ∧ (n ≤ 4 → Nat.card F ≤ 48) := by
  have hF : Nat.card F ≤ 2 * Nat.card H := by
    rw [← H.card_mul_index]
    calc Nat.card H * H.index ≤ Nat.card H * 2 := Nat.mul_le_mul_left _ hidx
      _ = 2 * Nat.card H := by ring
  have hpoly := cor6_no_polyhedral hodd
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have h45 := hpoly.1 (by omega)
    have h5 := hpoly.2 (by omega)
    rcases hklein with hc | hd | he | he | he
    · have := hthm4 (Or.inl hc); omega
    · have := hthm4 (Or.inr hd); omega
    · obtain ⟨e⟩ := he; exact (h45.1.false e).elim
    · obtain ⟨e⟩ := he; exact (h45.2.false e).elim
    · obtain ⟨e⟩ := he; exact (h5.false e).elim
  · have h5 := hpoly.2 hn
    rcases hklein with hc | hd | he | he | he
    · have := hthm4 (Or.inl hc); omega
    · have := hthm4 (Or.inr hd); omega
    · obtain ⟨e⟩ := he
      have := (Nat.card_congr e.toEquiv).trans Small.card_a4; omega
    · obtain ⟨e⟩ := he
      have := (Nat.card_congr e.toEquiv).trans Small.card_s4; omega
    · obtain ⟨e⟩ := he; exact (h5.false e).elim

end MoebiusSymmetry
