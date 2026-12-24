/-
Copyright (c) 2026 Sohan Bhat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohan Bhat
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Four conjectures of Merca on the number of divisors modulo 4

Source: M. Merca, *Families of Ramanujan-Type Congruences Modulo 4 for the Number of Divisors*,
Axioms 11 (2022), no. 7, 342, doi 10.3390/axioms11070342, Conjectures 2, 3, 4 and 5.

For an odd prime `p` and `r ∈ {1, 3, 5, 7}`, the paper defines `B r p` as the set of `β < p²`
with `σ₀(8(p²n + β) + r) ≡ 0 (mod 4)` for all `n ≥ 0`.

Main results of this file:

* `Merca.mem_B_iff`: `β ∈ B r p` exactly when `8β + r = p * m` with `p ∤ m`, and `m` is not
  `1` modulo `8` or not a square modulo `p`.
* `Merca.ncard_B`: `|B r p| = (p - 1) / 2` if `p ≡ r (mod 8)` and `p - 1` otherwise, for every
  `r ∈ {1, 3, 5, 7}`.
* `Merca.conjecture3`: Conjecture 3 is true.
* `Merca.conjecture2_false`: Conjecture 2 is false as printed, at `p = 109`.
  `Merca.conjecture2_corrected` gives the true formula.
* `Merca.conjecture4_false`: Conjecture 4 is false for every `r`.
* `Merca.conjecture5`: Conjecture 5 is true.

The proofs use Dirichlet's theorem on primes in arithmetic progressions from Mathlib
(`Nat.forall_exists_prime_gt_and_eq_mod`).
-/

@[expose] public section

namespace Merca

open Finset

/-! ### Parity of the number of divisors -/

theorem factorization_even_of_odd_card {M : ℕ} (hM : M ≠ 0) (h : Odd M.divisors.card) (q : ℕ) :
    Even (M.factorization q) := by
  rw [Nat.card_divisors hM] at h
  by_cases hq : q ∈ M.primeFactors
  · have hodd : Odd (M.factorization q + 1) :=
      h.of_dvd_nat (Finset.dvd_prod_of_mem (fun x => M.factorization x + 1) hq)
    rcases Nat.even_or_odd (M.factorization q) with he | ho
    · exact he
    · exact absurd hodd (Nat.not_odd_iff_even.mpr ho.add_one)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
    rw [hq]; exact ⟨0, rfl⟩

theorem isSquare_of_factorization_even {M : ℕ} (hM : M ≠ 0)
    (h : ∀ q, Even (M.factorization q)) : IsSquare M := by
  refine ⟨∏ q ∈ M.primeFactors, q ^ (M.factorization q / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun q _ => ?_
  change q ^ M.factorization q = q ^ (M.factorization q / 2) * q ^ (M.factorization q / 2)
  rw [← pow_add]
  congr 1
  obtain ⟨k, hk⟩ := h q
  omega

theorem odd_card_divisors_iff {M : ℕ} (hM : M ≠ 0) : Odd M.divisors.card ↔ IsSquare M := by
  constructor
  · intro h
    exact isSquare_of_factorization_even hM (factorization_even_of_odd_card hM h)
  · rintro ⟨t, rfl⟩
    have ht : t ≠ 0 := by rintro rfl; simp at hM
    rw [Nat.card_divisors hM]
    refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun q _ => ?_
    have hq : (t * t).factorization q = t.factorization q + t.factorization q := by
      simp [Nat.factorization_mul ht ht]
    rw [hq]
    exact ⟨t.factorization q, by ring⟩

theorem even_card_divisors_of_not_isSquare {M : ℕ} (hM : M ≠ 0) (h : ¬ IsSquare M) :
    Even M.divisors.card := by
  rcases Nat.even_or_odd M.divisors.card with he | ho
  · exact he
  · exact absurd ((odd_card_divisors_iff hM).mp ho) h

theorem card_divisors_prime {q : ℕ} (hq : q.Prime) : q.divisors.card = 2 := by
  rw [hq.divisors, Finset.card_pair hq.one_lt.ne]

theorem four_dvd_card_divisors_prime_mul {p M : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hM : M ≠ 0)
    (hsq : ¬ IsSquare M) : 4 ∣ (p * M).divisors.card := by
  rw [Nat.Coprime.card_divisors_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM),
    card_divisors_prime hp]
  obtain ⟨k, hk⟩ := even_card_divisors_of_not_isSquare hM hsq
  rw [hk]; exact ⟨k, by ring⟩

theorem card_divisors_prime_mul_sq {p y : ℕ} (hp : p.Prime) (hy : ¬ p ∣ y) (hy0 : y ≠ 0) :
    (p * y ^ 2).divisors.card % 4 = 2 := by
  have hc : Nat.Coprime p (y ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hy)
  rw [Nat.Coprime.card_divisors_mul hc, card_divisors_prime hp]
  obtain ⟨k, hk⟩ := (odd_card_divisors_iff (pow_ne_zero 2 hy0)).mpr ⟨y, sq y⟩
  rw [hk]; omega

theorem card_divisors_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ^ 2 * q).divisors.card = 6 := by
  have hc : Nat.Coprime (p ^ 2) q := Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hne)
  have h3 : (p ^ 2).divisors.card = 3 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  rw [Nat.Coprime.card_divisors_mul hc, card_divisors_prime hq, h3]

/-- If `4` does not divide the number of divisors of `N`, then `N` is a square or a prime
times a square. -/
theorem isSquare_or_prime_mul_isSquare {N : ℕ} (hN : N ≠ 0) (h : ¬ 4 ∣ N.divisors.card) :
    IsSquare N ∨ ∃ q, q.Prime ∧ q ∣ N ∧ IsSquare (N / q) := by
  by_cases hall : ∀ q, Even (N.factorization q)
  · exact Or.inl (isSquare_of_factorization_even hN hall)
  · right
    obtain ⟨q, hq⟩ := not_forall.mp hall
    have hqodd : Odd (N.factorization q) := Nat.not_even_iff_odd.mp hq
    have hq0 : N.factorization q ≠ 0 := by
      intro h0; rw [h0] at hq; exact hq ⟨0, rfl⟩
    have hqmem : q ∈ N.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hq0
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqd : q ∣ N := Nat.dvd_of_mem_primeFactors hqmem
    refine ⟨q, hqp, hqd, ?_⟩
    have hNq : N / q ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hqd) hqp.pos
      omega
    apply isSquare_of_factorization_even hNq
    intro q'
    rw [Nat.factorization_div hqd, hqp.factorization]
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    by_cases hqq : q' = q
    · subst hqq
      simp only [Finsupp.single_eq_same]
      obtain ⟨k, hk⟩ := hqodd
      exact ⟨k, by omega⟩
    · have hs : (Finsupp.single q 1 : ℕ →₀ ℕ) q' = 0 := by
        simp [Ne.symm hqq]
      rw [hs, Nat.sub_zero]
      by_contra hodd
      have hodd' : Odd (N.factorization q') := Nat.not_even_iff_odd.mp hodd
      have hq'0 : N.factorization q' ≠ 0 := by
        intro h0; rw [h0] at hodd; exact hodd ⟨0, rfl⟩
      have hq'mem : q' ∈ N.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hq'0
      apply h
      rw [Nat.card_divisors hN]
      have hsub : ({q, q'} : Finset ℕ) ⊆ N.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hqmem
        · rw [Finset.mem_singleton.mp hx]; exact hq'mem
      refine Dvd.dvd.trans ?_
        (Finset.prod_dvd_prod_of_subset _ _ (fun x => N.factorization x + 1) hsub)
      rw [Finset.prod_pair (Ne.symm hqq)]
      obtain ⟨a, ha⟩ := hqodd
      obtain ⟨b, hb⟩ := hodd'
      rw [ha, hb]
      exact ⟨(a + 1) * (b + 1), by ring⟩

/-! ### Primes `q ≡ 1 (mod 8)` are of the form `u² - 8w²` -/

theorem sq_eq_two_mul_sq : ∀ (y x : ℕ), x ^ 2 = 2 * y ^ 2 → y = 0 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x h
    by_contra hy
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (Dvd.intro _ h.symm)
    obtain ⟨x1, rfl⟩ := hx2
    have h' : y ^ 2 = 2 * x1 ^ 2 := by nlinarith
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (Dvd.intro _ h'.symm)
    obtain ⟨y1, rfl⟩ := hy2
    have h'' : x1 ^ 2 = 2 * y1 ^ 2 := by nlinarith
    have : y1 = 0 := ih y1 (by omega) x1 h''
    subst this; simp at hy

theorem prime_eq_sq_sub_eight_sq {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1) :
    ∃ u w : ℕ, q + 8 * w ^ 2 = u ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  obtain ⟨a, ha⟩ : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  have ha' : a * a = 2 := ha.symm
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.sqrt q := ⟨_, rfl⟩
  have hk1 : k ^ 2 ≤ q := by rw [hk]; exact Nat.sqrt_le' q
  have hk2 : q < (k + 1) ^ 2 := by rw [hk]; exact Nat.lt_succ_sqrt' q
  have hcard : (Finset.univ : Finset (ZMod q)).card <
      ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    nlinarith
  obtain ⟨⟨x1, y1⟩, h1, ⟨x2, y2⟩, h2, hne, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun xy : ℕ × ℕ => ((xy.1 : ZMod q) - a * (xy.2 : ZMod q)))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  simp only [Finset.mem_product, Finset.mem_range] at h1 h2
  simp only at hf
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (x1 : ℤ) - x2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = (y1 : ℤ) - y2 := ⟨_, rfl⟩
  have hXb : X ^ 2 ≤ (k : ℤ) ^ 2 := by
    apply sq_le_sq' <;> (rw [hX]; omega)
  have hYb : Y ^ 2 ≤ (k : ℤ) ^ 2 := by
    apply sq_le_sq' <;> (rw [hY]; omega)
  have hkq : (k : ℤ) ^ 2 ≤ q := by exact_mod_cast hk1
  have hdvd : (q : ℤ) ∣ X ^ 2 - 2 * Y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e : ((x1 : ZMod q) - x2) = a * ((y1 : ZMod q) - y2) := by linear_combination hf
    rw [hX, hY]
    push_cast
    rw [e]
    linear_combination ((y1 : ZMod q) - y2) ^ 2 * ha'
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hnotsq : ∀ Z : ℤ, Z ^ 2 ≠ q := by
    intro Z hZ
    apply Irreducible.not_isSquare hq
    refine ⟨Z.natAbs, ?_⟩
    have : ((Z.natAbs * Z.natAbs : ℕ) : ℤ) = q := by
      push_cast; rw [← sq, sq_abs]; exact hZ
    exact_mod_cast this.symm
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : m ≤ 1 := by
    by_contra hc; have hc' := not_le.mp hc; nlinarith [sq_nonneg Y]
  have hm2 : -2 ≤ m := by
    by_contra hc; have hc' := not_le.mp hc; nlinarith [sq_nonneg X]
  have hmain : 2 * Y ^ 2 = X ^ 2 + q := by
    interval_cases m
    · -- m = -2
      exfalso
      have hX0 : X ^ 2 = 0 := by nlinarith [sq_nonneg X]
      exact hnotsq Y (by nlinarith)
    · linarith
    · -- m = 0
      exfalso
      have hnat : X.natAbs ^ 2 = 2 * Y.natAbs ^ 2 := by
        have : ((X.natAbs ^ 2 : ℕ) : ℤ) = ((2 * Y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast; rw [sq_abs, sq_abs]; linarith
        exact_mod_cast this
      have hY0 : Y.natAbs = 0 := sq_eq_two_mul_sq _ _ hnat
      have hY0' : Y = 0 := Int.natAbs_eq_zero.mp hY0
      have hX0 : X = 0 := by
        have : X ^ 2 = 0 := by rw [hY0'] at hm; linarith
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      apply hne
      have e1 : x1 = x2 := by omega
      have e2 : y1 = y2 := by omega
      rw [e1, e2]
    · -- m = 1
      exfalso
      have hY0 : Y ^ 2 = 0 := by nlinarith [sq_nonneg Y]
      exact hnotsq X (by nlinarith)
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (X + 2 * Y).natAbs := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (X + Y).natAbs := ⟨_, rfl⟩
  have huv : u ^ 2 = q + 2 * v ^ 2 := by
    have : ((u ^ 2 : ℕ) : ℤ) = ((q + 2 * v ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hu, hv, Int.natAbs_sq, Int.natAbs_sq]; linarith
    exact_mod_cast this
  have hveven : v % 2 = 0 := by
    by_contra hvo
    have h1 : v ^ 2 % 8 = 1 := by
      have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
    have h2 : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
      have : u % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]
      interval_cases (u % 8) <;> simp
    omega
  obtain ⟨w, hw⟩ : ∃ w, v = 2 * w := ⟨v / 2, by omega⟩
  refine ⟨u, w, ?_⟩
  rw [huv, hw]; ring

/-! ### The sets `B r p` -/

/-- Definition 1 of Merca's paper: the set of `β < p²` with
`σ₀(8(p²n + β) + r) ≡ 0 (mod 4)` for all `n ≥ 0`. -/
def B (r p : ℕ) : Set ℕ :=
  {β | β < p ^ 2 ∧ ∀ n : ℕ, 4 ∣ (8 * (p ^ 2 * n + β) + r).divisors.card}

theorem coprime_eight_of_odd {c : ℕ} (h : c % 2 = 1) : Nat.Coprime c 8 := by
  have h2 : Nat.Coprime c 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have h8 := Nat.Coprime.pow_right 3 h2
  norm_num at h8
  exact h8

theorem coprime_eight_mul_sq {c p : ℕ} (hp : p.Prime) (hodd : c % 2 = 1) (hpc : ¬ p ∣ c) :
    Nat.Coprime c (8 * p ^ 2) :=
  Nat.Coprime.mul_right (coprime_eight_of_odd hodd)
    (Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc).symm)

/-- Dirichlet's theorem: a prime in the class of `c` modulo `m`, written as `c + m * n`. -/
theorem exists_prime_eq_add_mul {c m : ℕ} (hm : m ≠ 0) (hc : Nat.Coprime c m) (lb : ℕ) :
    ∃ q n : ℕ, q.Prime ∧ lb < q ∧ q = c + m * n := by
  have : NeZero m := ⟨hm⟩
  have hu : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hc
  obtain ⟨q, hq1, hq2, hq3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (max lb c)
  have hmod : q ≡ c [MOD m] := (ZMod.natCast_eq_natCast_iff q c m).mp hq3
  have hcq : c ≤ q := le_of_lt (lt_of_le_of_lt (le_max_right lb c) hq1)
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hcq).mp hmod.symm
  exact ⟨q, n, hq2, lt_of_le_of_lt (le_max_left lb c) hq1, by omega⟩

theorem odd_of_mul_odd {a b : ℕ} (h : (a * b) % 2 = 1) : b % 2 = 1 := by
  by_contra hb
  have hb0 : b % 2 = 0 := by omega
  have h1 := Nat.mul_mod a b 2
  rw [hb0] at h1
  simp at h1
  omega

theorem mul_self_mod_eight {t : ℕ} (h : t % 2 = 1) : t * t % 8 = 1 := by
  have h8 : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> simp [Nat.mul_mod, h]

theorem dvd_of_mem_B {r p β : ℕ} (hp : p.Prime) (hr : r % 2 = 1) (h : β ∈ B r p) :
    p ∣ 8 * β + r := by
  by_contra hpc
  have hco := coprime_eight_mul_sq hp (c := 8 * β + r) (by omega) hpc
  have hm : 8 * p ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 hp.ne_zero)
  obtain ⟨q, n, hq, -, hqn⟩ := exists_prime_eq_add_mul hm hco 0
  have h4 := h.2 n
  have he : 8 * (p ^ 2 * n + β) + r = q := by rw [hqn]; ring
  rw [he, card_divisors_prime hq] at h4
  omega

theorem not_sq_dvd_of_mem_B {r p β : ℕ} (hp : p.Prime) (hr : r % 2 = 1) (h : β ∈ B r p) :
    ¬ p ^ 2 ∣ 8 * β + r := by
  rintro ⟨m, hm⟩
  have hmodd : m % 2 = 1 := odd_of_mul_odd (a := p ^ 2) (by rw [← hm]; omega)
  obtain ⟨q, n, hq, hlt, hqn⟩ :=
    exists_prime_eq_add_mul (m := 8) (by norm_num) (coprime_eight_of_odd hmodd) p
  have hne : p ≠ q := by omega
  have h4 := h.2 n
  have he : 8 * (p ^ 2 * n + β) + r = p ^ 2 * q := by
    have h1 : 8 * (p ^ 2 * n + β) + r = 8 * p ^ 2 * n + (8 * β + r) := by ring
    rw [h1, hm, hqn]; ring
  rw [he, card_divisors_sq_mul_prime hp hq hne] at h4
  omega

theorem not_isSquare_of_mem_B {r p β m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : β ∈ B r p)
    (hm : 8 * β + r = p * m) (hpm : ¬ p ∣ m) (h8 : m % 8 = 1) :
    ¬ IsSquare (m : ZMod p) := by
  rintro ⟨s, hs⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hcop : Nat.Coprime 8 p := (coprime_eight_of_odd hpodd).symm
  obtain ⟨t0, ht8, htp⟩ := Nat.chineseRemainder hcop 1 s.val
  obtain ⟨t, ht⟩ : ∃ t, t = t0 + 8 * p * m := ⟨_, rfl⟩
  have htm : m ≤ t := by
    have := Nat.mul_le_mul_right m hp.pos
    rw [ht]; nlinarith
  have hmt : m ≤ t * t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0] at htm; omega
    · calc m ≤ t := htm
        _ = t * 1 := (mul_one t).symm
        _ ≤ t * t := Nat.mul_le_mul_left t h0
  -- modulo 8
  have ht8' : t % 8 = 1 := by
    have h1 : t0 % 8 = 1 := ht8
    have h2 : t = t0 + 8 * (p * m) := by rw [ht]; ring
    omega
  have hd8 : 8 ∣ t * t - m := by
    have := mul_self_mod_eight (t := t) (by omega)
    omega
  -- modulo p
  have hcast : ((t * t : ℕ) : ZMod p) = (m : ZMod p) := by
    have e1 : (t0 : ZMod p) = s := by
      have := (ZMod.natCast_eq_natCast_iff t0 s.val p).mpr htp
      rw [this, ZMod.natCast_zmod_val]
    rw [hs, ht]
    push_cast
    rw [e1, ZMod.natCast_self]
    ring
  have hdp : p ∣ t * t - m :=
    (Nat.modEq_iff_dvd' hmt).mp ((ZMod.natCast_eq_natCast_iff _ _ p).mp hcast).symm
  obtain ⟨n, hn⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd8 hdp
  have htt : t * t = 8 * p * n + m := by omega
  have hpt : ¬ p ∣ t := by
    intro hd
    have h1 : p ∣ 8 * p * n + m := by rw [← htt]; exact Dvd.dvd.mul_right hd t
    exact hpm ((Nat.dvd_add_right ⟨8 * n, by ring⟩).mp h1)
  have ht0 : t ≠ 0 := by rintro rfl; exact hpt (dvd_zero p)
  have h4 := h.2 n
  have he : 8 * (p ^ 2 * n + β) + r = p * t ^ 2 := by
    have h1 : 8 * (p ^ 2 * n + β) + r = 8 * p ^ 2 * n + (8 * β + r) := by ring
    rw [h1, hm, sq t, htt]; ring
  rw [he] at h4
  have := card_divisors_prime_mul_sq hp hpt ht0
  omega

theorem mem_B_of {r p β m : ℕ} (hp : p.Prime) (hr : r % 2 = 1) (hβ : β < p ^ 2)
    (hm : 8 * β + r = p * m) (hpm : ¬ p ∣ m)
    (hns : m % 8 ≠ 1 ∨ ¬ IsSquare (m : ZMod p)) : β ∈ B r p := by
  refine ⟨hβ, fun n => ?_⟩
  have he : 8 * (p ^ 2 * n + β) + r = p * (8 * p * n + m) := by
    have h1 : 8 * (p ^ 2 * n + β) + r = 8 * p ^ 2 * n + (8 * β + r) := by ring
    rw [h1, hm]; ring
  rw [he]
  have hmodd : m % 2 = 1 := odd_of_mul_odd (a := p) (by rw [← hm]; omega)
  have hM0 : 8 * p * n + m ≠ 0 := by omega
  have hpM : ¬ p ∣ 8 * p * n + m :=
    fun hd => hpm ((Nat.dvd_add_right ⟨8 * n, by ring⟩).mp hd)
  refine four_dvd_card_divisors_prime_mul hp hpM hM0 ?_
  rintro ⟨t, ht⟩
  rcases hns with h8 | hsq
  · have h2 : 8 * p * n + m = 8 * (p * n) + m := by ring
    have htodd : t % 2 = 1 := by
      by_contra hc
      obtain ⟨t', rfl⟩ : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
      have h3 : 2 * t' * (2 * t') = 2 * (2 * t' * t') := by ring
      omega
    have := mul_self_mod_eight htodd
    omega
  · apply hsq
    refine ⟨(t : ZMod p), ?_⟩
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) ht
    push_cast at h1
    rw [ZMod.natCast_self] at h1
    simpa using h1

/-- Membership in `B r p`, for an odd prime `p` and odd `r`: `p` divides `8β + r` exactly
once, and the cofactor `m` is not `1` modulo `8` or not a square modulo `p`. -/
theorem mem_B_iff {r p β : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : r % 2 = 1) :
    β ∈ B r p ↔ β < p ^ 2 ∧ ∃ m, 8 * β + r = p * m ∧ ¬ p ∣ m ∧
      (m % 8 ≠ 1 ∨ ¬ IsSquare (m : ZMod p)) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := dvd_of_mem_B hp hr h
    have hpm : ¬ p ∣ m := by
      rintro ⟨k, rfl⟩
      exact not_sq_dvd_of_mem_B hp hr h ⟨k, by rw [hm]; ring⟩
    refine ⟨h.1, m, hm, hpm, ?_⟩
    by_cases h8 : m % 8 = 1
    · exact Or.inr (not_isSquare_of_mem_B hp hp2 h hm hpm h8)
    · exact Or.inl h8
  · rintro ⟨hβ, m, hm, hpm, hns⟩
    exact mem_B_of hp hr hβ hm hpm hns

/-! ### Conjecture 5 is true -/

/-- **Merca, Conjecture 5.** If `n` is not a triangular number minus a square, then
`σ₀(8n + 1) ≡ 0 (mod 4)`. -/
theorem conjecture5 (n : ℕ) (h : ¬ ∃ k m : ℕ, n + m ^ 2 = k * (k + 1) / 2) :
    4 ∣ (8 * n + 1).divisors.card := by
  by_contra h4
  apply h
  have key : ∃ U W : ℕ, 8 * n + 1 + 8 * W ^ 2 = U ^ 2 := by
    rcases isSquare_or_prime_mul_isSquare (N := 8 * n + 1) (by omega) h4 with
      ⟨t, ht⟩ | ⟨q, hq, hqd, ⟨s, hs⟩⟩
    · exact ⟨t, 0, by rw [ht]; ring⟩
    · have hN : 8 * n + 1 = q * (s * s) := by
        rw [← hs]; exact (Nat.mul_div_cancel' hqd).symm
      have hsodd : s % 2 = 1 := by
        by_contra hc
        obtain ⟨s', rfl⟩ : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
        have h3 : q * (2 * s' * (2 * s')) = 2 * (q * (2 * s' * s')) := by ring
        omega
      have hs8 : s * s % 8 = 1 := mul_self_mod_eight hsodd
      have hq8 : q % 8 = 1 := by
        have h1 : (q * (s * s)) % 8 = 1 := by rw [← hN]; omega
        rw [Nat.mul_mod, hs8] at h1
        omega
      obtain ⟨u, w, huw⟩ := prime_eq_sq_sub_eight_sq hq hq8
      refine ⟨u * s, w * s, ?_⟩
      have h3 : (u * s) ^ 2 = u ^ 2 * (s * s) := by ring
      rw [hN, h3, ← huw]; ring
  obtain ⟨U, W, hUW⟩ := key
  have hUodd : U % 2 = 1 := by
    by_contra hc
    obtain ⟨U', rfl⟩ : 2 ∣ U := Nat.dvd_of_mod_eq_zero (by omega)
    have h3 : (2 * U') ^ 2 = 2 * (2 * U' ^ 2) := by ring
    omega
  obtain ⟨k, rfl⟩ : ∃ k, U = 2 * k + 1 := ⟨U / 2, by omega⟩
  refine ⟨k, W, ?_⟩
  have h2 : k * (k + 1) = 2 * (n + W ^ 2) := by nlinarith [hUW]
  rw [h2]; omega

/-! ### Counting `B r p` -/

/-- An odd prime `p` has `(p - 1) / 2` non-squares modulo `p`. -/
theorem ncard_not_isSquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    {x : ZMod p | ¬ IsSquare x}.ncard = (p - 1) / 2 := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hsum := quadraticChar_sum_zero hchar
  have hval : ∀ a : ZMod p, quadraticChar (ZMod p) a =
      (if a ≠ 0 ∧ IsSquare a then (1 : ℤ) else 0) - (if ¬ IsSquare a then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h0 : IsSquare (0 : ZMod p) := ⟨0, by simp⟩
      simp [h0]
    · by_cases hs : IsSquare a
      · rw [(quadraticChar_one_iff_isSquare ha).mpr hs]
        simp [ha, hs]
      · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs]
        simp [hs]
  simp_rw [hval] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hsum
  have hunion : (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ IsSquare a) ∪
      (Finset.univ.filter fun a : ZMod p => ¬ IsSquare a) = Finset.univ.erase 0 := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact h
      · rintro rfl
        exact h ⟨0, by simp⟩
    · intro h
      by_cases hs : IsSquare a
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr hs
  have hdisj : Disjoint (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ IsSquare a)
      (Finset.univ.filter fun a : ZMod p => ¬ IsSquare a) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    exact h2 h1.2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    at hcard
  have hset : {x : ZMod p | ¬ IsSquare x} =
      ↑(Finset.univ.filter fun a : ZMod p => ¬ IsSquare a) := by
    ext x; simp
  rw [hset, Set.ncard_coe_finset]
  have heq : ((Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ IsSquare a).card : ℤ) =
      ((Finset.univ.filter fun a : ZMod p => ¬ IsSquare a).card : ℤ) := by linarith
  have heq' : (Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ IsSquare a).card =
      (Finset.univ.filter fun a : ZMod p => ¬ IsSquare a).card := by exact_mod_cast heq
  omega

theorem ncard_ne_zero {p : ℕ} [Fact p.Prime] : {x : ZMod p | x ≠ 0}.ncard = p - 1 := by
  classical
  have hset : {x : ZMod p | x ≠ 0} = ↑((Finset.univ : Finset (ZMod p)).erase 0) := by
    ext x; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card]

theorem mul_mul_mod_eight {p r : ℕ} (hp : p % 2 = 1) (hr : r < 8) :
    (p * ((r * p) % 8)) % 8 = r := by
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.mul_mod p ((r * p) % 8) 8, Nat.mod_mod, Nat.mul_mod r p 8]
  rcases h8 with h | h | h | h <;> rw [h] <;> omega

theorem mod_eight_cancel {p m r : ℕ} (hp : p % 2 = 1) (h : (p * m) % 8 = r % 8) :
    m % 8 = (r * p) % 8 := by
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.mul_mod] at h
  rw [Nat.mul_mod r p 8]
  rcases h8 with h' | h' | h' | h' <;> rw [h'] at h ⊢ <;> omega

theorem eight_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (8 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((8 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h3 : p ∣ 2 ^ 3 := by norm_num; exact h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h3))

/-- The size of `B r p` for every odd prime `p` and every `r ∈ {1, 3, 5, 7}`. -/
theorem ncard_B {r p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) :
    (B r p).ncard = if p % 8 = r then (p - 1) / 2 else p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hrodd : r % 2 = 1 := by rcases hr with rfl | rfl | rfl | rfl <;> rfl
  have hr8 : r < 8 := by rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have h8 := eight_ne_zero_zmod hp hp2
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = (r * p) % 8 := ⟨_, rfl⟩
  have hm0lt : m0 < 8 := by rw [hm0]; exact Nat.mod_lt _ (by norm_num)
  have hpm0 : (p * m0) % 8 = r := by rw [hm0]; exact mul_mul_mod_eight hpodd hr8
  have hm0one : m0 = 1 ↔ p % 8 = r := by
    rw [hm0]; rcases hr with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨β0, hβ0⟩ : ∃ β0, 8 * β0 + r = p * m0 := ⟨(p * m0 - r) / 8, by omega⟩
  have hβ0lt : β0 < p := by
    have h1 : p * m0 ≤ p * 7 := Nat.mul_le_mul_left p (by omega)
    omega
  -- `B r p` is the image of an explicit set of indices `j < p`
  have hB : B r p = (fun j : ℕ => β0 + p * j) ''
      {j : ℕ | j < p ∧ ((m0 + 8 * j : ℕ) : ZMod p) ≠ 0 ∧
        (m0 ≠ 1 ∨ ¬ IsSquare ((m0 + 8 * j : ℕ) : ZMod p))} := by
    ext β
    rw [mem_B_iff hp hp2 hrodd]
    constructor
    · rintro ⟨hβ, m, hm, hpm, hns⟩
      have hm8 : m % 8 = m0 := by
        rw [hm0]; exact mod_eight_cancel hpodd (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, m = m0 + 8 * j := ⟨m / 8, by omega⟩
      rw [sq] at hβ
      have h1 : p * (m0 + 8 * j) < p * (8 * p) := by
        have h2 : p * (8 * p) = 8 * (p * p) := by ring
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left h1
      have h3 : p * (m0 + 8 * j) = p * m0 + 8 * (p * j) := by ring
      refine ⟨j, ⟨by omega, ?_, ?_⟩, by change β0 + p * j = β; omega⟩
      · rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpm
      · rcases hns with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
    · rintro ⟨j, ⟨hj, hx0, hns⟩, rfl⟩
      have h2 : p * (j + 1) = p * j + p := by ring
      have h1 : p * j + p ≤ p * p := by
        rw [← h2]; exact Nat.mul_le_mul_left p hj
      refine ⟨by change β0 + p * j < p ^ 2; rw [sq]; omega, m0 + 8 * j, ?_, ?_, ?_⟩
      · change 8 * (β0 + p * j) + r = p * (m0 + 8 * j)
        have h3 : 8 * (β0 + p * j) + r = (8 * β0 + r) + 8 * (p * j) := by ring
        rw [h3, hβ0]; ring
      · rw [← ZMod.natCast_eq_zero_iff]; exact hx0
      · rcases hns with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
  have hginj : Function.Injective (fun j : ℕ => β0 + p * j) := by
    intro a b hab
    have hab' : β0 + p * a = β0 + p * b := hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  rw [hB, Set.ncard_image_of_injective _ hginj]
  -- move the index set to `ZMod p`
  have hinj : Set.InjOn (fun j : ℕ => ((m0 + 8 * j : ℕ) : ZMod p))
      {j : ℕ | j < p ∧ ((m0 + 8 * j : ℕ) : ZMod p) ≠ 0 ∧
        (m0 ≠ 1 ∨ ¬ IsSquare ((m0 + 8 * j : ℕ) : ZMod p))} := by
    intro a ha b hb hab
    have hab' : ((m0 + 8 * a : ℕ) : ZMod p) = ((m0 + 8 * b : ℕ) : ZMod p) := hab
    push_cast at hab'
    have h1 : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ h8 (add_left_cancel hab')
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h2
    exact h2
  have himg : (fun j : ℕ => ((m0 + 8 * j : ℕ) : ZMod p)) ''
      {j : ℕ | j < p ∧ ((m0 + 8 * j : ℕ) : ZMod p) ≠ 0 ∧
        (m0 ≠ 1 ∨ ¬ IsSquare ((m0 + 8 * j : ℕ) : ZMod p))} =
      {x : ZMod p | x ≠ 0 ∧ (m0 ≠ 1 ∨ ¬ IsSquare x)} := by
    ext x
    constructor
    · rintro ⟨j, ⟨-, hq⟩, rfl⟩
      exact hq
    · intro hq
      have hx : ((m0 + 8 * ((x - m0) * 8⁻¹).val : ℕ) : ZMod p) = x := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_comm (x - (m0 : ZMod p)), ← mul_assoc,
          mul_inv_cancel₀ h8, one_mul]
        ring
      refine ⟨((x - m0) * 8⁻¹).val, ⟨ZMod.val_lt _, ?_⟩, hx⟩
      rw [hx]; exact hq
  rw [← Set.InjOn.ncard_image hinj, himg]
  by_cases h1 : m0 = 1
  · have hT : {x : ZMod p | x ≠ 0 ∧ (m0 ≠ 1 ∨ ¬ IsSquare x)} = {x : ZMod p | ¬ IsSquare x} := by
      ext x
      constructor
      · rintro ⟨-, h | h⟩
        · exact absurd h1 h
        · exact h
      · intro h
        exact ⟨fun h0 => h (h0 ▸ ⟨0, by simp⟩), Or.inr h⟩
    rw [hT, ncard_not_isSquare hp2]
    split_ifs with h
    · rfl
    · exact absurd (hm0one.mp h1) h
  · have hT : {x : ZMod p | x ≠ 0 ∧ (m0 ≠ 1 ∨ ¬ IsSquare x)} = {x : ZMod p | x ≠ 0} := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h1⟩⟩
    rw [hT, ncard_ne_zero]
    split_ifs with h
    · exact absurd (hm0one.mpr h) h1
    · rfl

/-! ### Conjectures 2, 3 and 4 -/

/-- **Merca, Conjecture 3.** For `r ∈ {3, 5, 7}` and every odd prime `p`,
`|B r p| = (p - 1) / 2` if `p ≡ r (mod 8)` and `p - 1` otherwise. -/
theorem conjecture3 {r p : ℕ} (hr : r = 3 ∨ r = 5 ∨ r = 7) (hp : p.Prime) (hp2 : p ≠ 2) :
    (B r p).ncard = if p % 8 = r then (p - 1) / 2 else p - 1 :=
  ncard_B hp hp2 (Or.inr hr)

/-- The corrected form of Conjecture 2: the same formula holds for `r = 1`. -/
theorem conjecture2_corrected {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (B 1 p).ncard = if p % 8 = 1 then (p - 1) / 2 else p - 1 :=
  ncard_B hp hp2 (Or.inl rfl)

/-- **Merca, Conjecture 2 is false as printed.** The conjecture gives `|B 1 p| = (p - 1) / 2`
when `p - 1` is not cubefree. For `p = 109` the number `p - 1 = 108` is divisible by `3 ^ 3`,
but `|B 1 109| = 108`. -/
theorem conjecture2_false :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (∃ d : ℕ, d ≠ 1 ∧ d ^ 3 ∣ p - 1) ∧
      (B 1 p).ncard = p - 1 ∧ p - 1 ≠ (p - 1) / 2 := by
  have h109 : Nat.Prime 109 := by norm_num
  refine ⟨109, h109, by norm_num, ⟨3, by norm_num, by norm_num⟩, ?_, by norm_num⟩
  rw [conjecture2_corrected h109 (by norm_num)]
  norm_num

theorem not_mem_B {r p β : ℕ} (hp : p.Prime) (hr : r % 2 = 1)
    (h : ¬ (β < p ^ 2 ∧ p ∣ 8 * β + r ∧ ¬ p ^ 2 ∣ 8 * β + r)) : β ∉ B r p :=
  fun hb => h ⟨hb.1, dvd_of_mem_B hp hr hb, not_sq_dvd_of_mem_B hp hr hb⟩

theorem eq_of_prime_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp h

/-- A prime cube gives a counterexample to Conjecture 4. If `8n + r = p ^ 3` for a prime `p`,
then `8n + r` has exactly four divisors, and `n` lies in no set `B r q`. -/
theorem prime_cube_counterexample {r n p : ℕ} (hp : p.Prime) (hr : r % 2 = 1)
    (h : 8 * n + r = p ^ 3) :
    (8 * n + r).divisors.card = 4 ∧ ∀ q : ℕ, q.Prime → n ∉ B r q := by
  constructor
  · rw [h, Nat.divisors_prime_pow hp]
    simp
  · intro q hq
    refine not_mem_B hq hr ?_
    rintro ⟨-, hd, hnd⟩
    rw [h] at hd hnd
    have hqp := eq_of_prime_dvd_prime hq hp (hq.dvd_of_dvd_pow hd)
    subst hqp
    exact hnd (pow_dvd_pow _ (by norm_num))

/-- **Merca, Conjecture 4 is false for every `r`.** The four numbers `8n + r` are
`17 ^ 3`, `11 ^ 3`, `5 ^ 3` and `7 ^ 3`. None is the exception `n = 3` that the conjecture
allows for `r = 3`. -/
theorem conjecture4_false :
    ((8 * 614 + 1).divisors.card = 4 ∧ ∀ p : ℕ, p.Prime → 614 ∉ B 1 p) ∧
    ((8 * 166 + 3).divisors.card = 4 ∧ ∀ p : ℕ, p.Prime → 166 ∉ B 3 p) ∧
    ((8 * 15 + 5).divisors.card = 4 ∧ ∀ p : ℕ, p.Prime → 15 ∉ B 5 p) ∧
    ((8 * 42 + 7).divisors.card = 4 ∧ ∀ p : ℕ, p.Prime → 42 ∉ B 7 p) :=
  ⟨prime_cube_counterexample (p := 17) (by norm_num) (by norm_num) (by norm_num),
    prime_cube_counterexample (p := 11) (by norm_num) (by norm_num) (by norm_num),
    prime_cube_counterexample (p := 5) (by norm_num) (by norm_num) (by norm_num),
    prime_cube_counterexample (p := 7) (by norm_num) (by norm_num) (by norm_num)⟩

end Merca
