/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Basic

/-!
# Coordinates of the Clifford algebra

Multivectors over `ℝ^κ` with coefficients in a commutative ring `R` are functions
`x : Finset κ → R` (the coefficient of `e_I`). For a linear order on `κ`, the Clifford product of
the Euclidean form is `e_I e_J = (-1)^{ν(I, J)} e_{I △ J}` with
`ν(I, J) = #{(i, j) ∈ I × J : i > j}` (`SoS.Clifford.inv`, `SoS.Clifford.mul`).

* `SoS.Clifford.mul_assoc`: the product is associative, since `ν` is bilinear modulo `2` in the
  indicators of its arguments, with `△` as addition.
* The reversal `x_tilde_I = (-1)^{|I|(|I|-1)/2} x_I` (`SoS.Clifford.rev`) reverses products, and the
  scalar part of `x_tilde y` is `∑_I x_I y_I` (`SoS.Clifford.mul_rev_apply_empty`), so
  `‖x‖² = ∑_I x_I²` (`SoS.Clifford.normSq`) is the scalar part of `x_tilde x`.
* Vectors `u` (`SoS.Clifford.vec`) have `u u = ‖u‖²`.
-/

@[expose] public section

namespace SoS

open Finset

namespace Clifford

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {R : Type*} [CommRing R]

/-- `ν(I, J) = #{(i, j) ∈ I × J : i > j}`. -/
def inv (I J : Finset κ) : ℕ := ((I ×ˢ J).filter fun p ↦ p.2 < p.1).card

/-- The **Clifford product** `(x y)_L = ∑_{I △ J = L} (-1)^{ν(I, J)} x_I y_J`. -/
noncomputable def mul (x y : Finset κ → R) : Finset κ → R :=
  fun L ↦ ∑ I, (-1) ^ inv I (symmDiff I L) * x I * y (symmDiff I L)

/-- The unit `e_∅`. -/
noncomputable def one : Finset κ → R := fun I ↦ if I = ∅ then 1 else 0

/-- The **reversal** `x_tilde_I = (-1)^{|I|(|I|-1)/2} x_I`. -/
noncomputable def rev (x : Finset κ → R) : Finset κ → R :=
  fun I ↦ (-1) ^ (I.card * (I.card - 1) / 2) * x I

/-- The vector `∑ⱼ uⱼ e_{j}`. -/
noncomputable def vec (u : κ → R) : Finset κ → R := fun I ↦ ∑ j, if I = {j} then u j else 0

/-- The squared norm `‖x‖² = ∑_I x_I²` of the coefficients. -/
noncomputable def normSq (x : Finset κ → R) : R := ∑ I, x I ^ 2

/-! ### Parity of `ν` -/

section Parity

omit [Fintype κ]

private lemma sum_symmDiff_add_two_mul {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ a ∈ symmDiff s t, f a + 2 * ∑ a ∈ s ∩ t, f a = ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have hu : symmDiff s t ∪ s ∩ t = s ∪ t := symmDiff_sup_inf s t
  have hd : Disjoint (symmDiff s t) (s ∩ t) := disjoint_symmDiff_inf s t
  rw [← sum_union_inter, ← hu, sum_union hd, two_mul]
  ring

private lemma inv_eq_sum (I J : Finset κ) :
    inv I J = ∑ i ∈ I, ∑ j ∈ J, if j < i then 1 else 0 := by
  rw [inv, card_filter, sum_product]

private lemma inv_symmDiff_left (A A' B : Finset κ) :
    inv (symmDiff A A') B + 2 * inv (A ∩ A') B = inv A B + inv A' B := by
  simp only [inv_eq_sum]
  exact sum_symmDiff_add_two_mul _ _ _

private lemma inv_symmDiff_right (A B B' : Finset κ) :
    inv A (symmDiff B B') + 2 * inv A (B ∩ B') = inv A B + inv A B' := by
  simp only [inv_eq_sum]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_symmDiff_add_two_mul _ _ _

private lemma two_mul_inv_self_add_card (I : Finset κ) : 2 * inv I I + #I = #I * #I := by
  have h1 : inv I I = ∑ i ∈ I, ∑ j ∈ I, if i < j then 1 else 0 := by
    rw [inv_eq_sum, sum_comm]
  have h2 : #I = ∑ i ∈ I, ∑ j ∈ I, if i = j then 1 else 0 := by simp
  have h3 : #I * #I = ∑ i ∈ I, ∑ j ∈ I, 1 := by simp
  rw [two_mul]
  nth_rw 1 [inv_eq_sum]
  rw [h1, h3, h2, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.not_gt]

private lemma inv_self (I : Finset κ) : inv I I = #I * (#I - 1) / 2 := by
  have h := two_mul_inv_self_add_card I
  have h' : #I * (#I - 1) = 2 * inv I I := by
    rw [Nat.mul_sub_one]
    omega
  rw [h', Nat.mul_div_cancel_left _ two_pos]

private lemma empty_symmDiff (I : Finset κ) : symmDiff ∅ I = I := bot_symmDiff I

private lemma symmDiff_empty (I : Finset κ) : symmDiff I ∅ = I := symmDiff_bot I

private lemma inv_empty_left (J : Finset κ) : inv ∅ J = 0 := by
  simp [inv]

private lemma inv_singleton (j k : κ) : inv {j} {k} = if k < j then 1 else 0 := by
  rw [inv_eq_sum, sum_singleton, sum_singleton]

/-! ### Signs `(-1)^ν` -/

private lemma neg_one_pow_inv_symmDiff_left (A A' B : Finset κ) :
    (-1 : R) ^ inv (symmDiff A A') B = (-1) ^ inv A B * (-1) ^ inv A' B := by
  rw [← pow_add, ← inv_symmDiff_left, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_inv_symmDiff_right (A B B' : Finset κ) :
    (-1 : R) ^ inv A (symmDiff B B') = (-1) ^ inv A B * (-1) ^ inv A B' := by
  rw [← pow_add, ← inv_symmDiff_right, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_inv_mul_self (A B : Finset κ) :
    (-1 : R) ^ inv A B * (-1) ^ inv A B = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The parity identity `ν(I, J) + ν(I △ J, N) ≡ ν(J, N) + ν(I, J △ N)` behind associativity. -/
private lemma neg_one_pow_inv_assoc (I J N : Finset κ) :
    (-1 : R) ^ inv (symmDiff I J) N * (-1) ^ inv I J =
      (-1) ^ inv I (symmDiff J N) * (-1) ^ inv J N := by
  rw [neg_one_pow_inv_symmDiff_left, neg_one_pow_inv_symmDiff_right]
  ring

/-- The parity identity behind the reversal, with `ν(K, K) = |K|(|K|-1)/2`. -/
private lemma neg_one_pow_inv_rev (I J : Finset κ) :
    (-1 : R) ^ inv (symmDiff I J) (symmDiff I J) * (-1) ^ inv I J =
      (-1) ^ inv J I * (-1) ^ inv J J * (-1) ^ inv I I := by
  rw [neg_one_pow_inv_symmDiff_left, neg_one_pow_inv_symmDiff_right,
    neg_one_pow_inv_symmDiff_right]
  linear_combination ((-1 : R) ^ inv I I * (-1) ^ inv J I * (-1) ^ inv J J) *
    neg_one_pow_inv_mul_self (R := R) I J

end Parity

/-! ### Vectors -/

private lemma sum_vec_mul (u : κ → R) (F : Finset κ → R) :
    ∑ I, vec u I * F I = ∑ j, u j * F {j} := by
  simp only [vec, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private lemma mul_vec_vec_apply (u : κ → R) (L : Finset κ) :
    mul (vec u) (vec u) L =
      ∑ j, ∑ k, if L = symmDiff {j} {k} then (-1) ^ inv {j} {k} * u j * u k else 0 := by
  have h : mul (vec u) (vec u) L =
      ∑ I, vec u I * ((-1) ^ inv I (symmDiff I L) * vec u (symmDiff I L)) :=
    sum_congr rfl fun _ _ ↦ by ring
  rw [h, sum_vec_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [vec, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hiff : symmDiff {j} L = {k} ↔ L = symmDiff {j} {k} := by
    constructor
    · intro h
      rw [← h, symmDiff_symmDiff_cancel_left]
    · intro h
      rw [h, symmDiff_symmDiff_cancel_left]
  by_cases hk : symmDiff {j} L = {k}
  · rw [ite_eq_left hk, ite_eq_left (hiff.1 hk), hk]
    ring
  · rw [ite_eq_right hk, ite_eq_right (mt hiff.2 hk)]
    ring

protected theorem mul_assoc (x y z : Finset κ → R) : mul (mul x y) z = mul x (mul y z) := by
  funext M
  simp only [mul, sum_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun I _ ↦ ?_
  refine (Fintype.sum_bijective (symmDiff I) (symmDiff_right_involutive I).bijective _ _
    fun J ↦ ?_).symm
  have hN : symmDiff J (symmDiff I M) = symmDiff (symmDiff I J) M := by
    rw [symmDiff_left_comm, symmDiff_assoc]
  have hM : symmDiff I M = symmDiff J (symmDiff (symmDiff I J) M) := by
    rw [symmDiff_assoc, symmDiff_left_comm, symmDiff_symmDiff_cancel_left]
  rw [symmDiff_symmDiff_cancel_left, hN, hM]
  generalize symmDiff (symmDiff I J) M = N
  linear_combination (-(x I * y J * z N)) * neg_one_pow_inv_assoc (R := R) I J N

protected theorem mul_smul (c : R) (x y : Finset κ → R) : mul x (c • y) = c • mul x y := by
  funext L
  simp only [mul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

protected theorem smul_mul (c : R) (x y : Finset κ → R) : mul (c • x) y = c • mul x y := by
  funext L
  simp only [mul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

protected theorem one_mul (x : Finset κ → R) : mul one x = x := by
  funext L
  rw [mul, Fintype.sum_eq_single ∅]
  · simp [one, inv_empty_left, empty_symmDiff]
  · intro I hI
    simp [one, hI]

/-- Ring homomorphisms of the coefficients commute with the product. -/
protected theorem map_mul {S : Type*} [CommRing S] (f : R →+* S) (x y : Finset κ → R) :
    (fun I ↦ f (mul x y I)) = mul (fun I ↦ f (x I)) (fun I ↦ f (y I)) := by
  funext L
  simp only [mul, map_sum, map_mul, map_pow, map_neg, map_one]

/-- The reversal reverses products. -/
theorem rev_mul (x y : Finset κ → R) : rev (mul x y) = mul (rev y) (rev x) := by
  funext L
  simp only [rev, mul, mul_sum]
  refine Fintype.sum_bijective (symmDiff · L) (symmDiff_left_involutive L).bijective _ _
    fun I ↦ ?_
  rw [symmDiff_symmDiff_cancel_right]
  obtain ⟨J, rfl⟩ : ∃ J, L = symmDiff I J :=
    ⟨symmDiff I L, (symmDiff_symmDiff_cancel_left _ _).symm⟩
  rw [symmDiff_symmDiff_cancel_left, ← inv_self, ← inv_self, ← inv_self]
  linear_combination (x I * y J) * neg_one_pow_inv_rev (R := R) I J

/-- The scalar part of `x_tilde y` is `∑_I x_I y_I`. -/
theorem mul_rev_apply_empty (x y : Finset κ → R) : mul (rev x) y ∅ = ∑ I, x I * y I := by
  simp only [mul, rev]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [symmDiff_empty, inv_self, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

theorem normSq_eq (x : Finset κ → R) : normSq x = mul (rev x) x ∅ := by
  rw [mul_rev_apply_empty, normSq]
  simp only [sq]

/-- `u u = ‖u‖²` for a vector `u`. -/
theorem mul_vec_self (u : κ → R) : mul (vec u) (vec u) = (∑ j, u j ^ 2) • one := by
  funext L
  rw [mul_vec_vec_apply, Pi.smul_apply, one, smul_eq_mul]
  by_cases hL : L = ∅
  · subst hL
    rw [ite_eq_left rfl, mul_one]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [eq_comm (a := (∅ : Finset κ)), inv_singleton, sq]
  · rw [ite_eq_right hL, mul_zero, ← Fintype.sum_prod_type']
    refine sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp ↦ ?_) (fun _ ↦ mem_univ _)
      Prod.swap_swap
    · obtain ⟨j, k⟩ := p
      simp only [Prod.swap_prod_mk, symmDiff_comm ({k} : Finset κ) {j}]
      by_cases h : L = symmDiff {j} {k}
      · have hjk : j ≠ k := by
          rintro rfl
          exact hL (h.trans (symmDiff_self _))
        rw [ite_eq_left h, ite_eq_left h, inv_singleton, inv_singleton]
        rcases hjk.lt_or_gt with hlt | hlt
        · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt]
          ring
        · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt]
          ring
      · rw [ite_eq_right h, ite_eq_right h, add_zero]
    · obtain ⟨j, k⟩ := p
      intro hswap
      apply hp
      have hjk : k = j := congrArg Prod.fst hswap
      subst hjk
      exact ite_eq_right fun h ↦ hL (h.trans (symmDiff_self _))

end Clifford

end SoS
