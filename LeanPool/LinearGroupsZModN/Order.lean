/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LinearGroupsZModN.LocalLift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.ZMod.LocalRing
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Totient

/-!
# The orders of `GL(n, ℤ/N)` and `SL(n, ℤ/N)`

For every matrix size `n` and every modulus `N ≥ 1`,

  `|GL(n, ℤ/N)| = N ^ (n²) * ∏_{p ∣ N} ∏_{i = 1}^{n} (1 - p⁻ⁱ)`,
  `|SL(n, ℤ/N)| = N ^ (n² - 1) * ∏_{p ∣ N} ∏_{i = 2}^{n} (1 - p⁻ⁱ)`   (`n ≥ 1`),

with the products over the primes dividing `N`. In particular
`|SL(2, ℤ/N)| = N³ ∏_{p ∣ N} (1 - p⁻²)`. These are classical formulas; they are proved here in
three steps.

* **Prime powers.** Reduction `ℤ/pᵉ → ℤ/p` is a surjective local homomorphism with kernel of
  order `pᵉ⁻¹`, so `LeanPool.LinearGroupsZModN.LocalLift` gives
  `|GL(n, ℤ/pᵉ)| = p ^ ((e - 1) n²) |GL(n, 𝔽_p)|` and
  `|SL(n, ℤ/pᵉ)| = p ^ ((e - 1) (n² - 1)) |SL(n, 𝔽_p)|`.
* **Coprime moduli.** The Chinese remainder theorem `ℤ/ab ≃ ℤ/a × ℤ/b` and the product
  decompositions of `GL` and `SL` make both orders multiplicative in the modulus.
* **Closed forms.** Mathlib's order `∏_{i < n} (pⁿ - pⁱ)` of `GL(n, 𝔽_p)` and the totient
  `|(ℤ/N)ˣ| = N ∏_{p ∣ N} (1 - p⁻¹)` give the products above.

## Main results

* `card_GL_zmod_prime_pow`, `card_SL_zmod_prime_pow`: the prime-power step, for any finite
  index type.
* `card_GL_zmod_mul`, `card_SL_zmod_mul`: multiplicativity for coprime moduli.
* `card_GL_zmod_eq_prod`, `card_SL_zmod_eq_prod`: the orders as products over the primes
  dividing `N`, in `ℕ`.
* `card_GL_zmod`, `card_SL_zmod`: the closed forms in `ℚ`.
* `card_SL_two_zmod`, `card_SL_two_zmod_mul_prod`: the case `n = 2`, in `ℚ` and cleared of
  denominators in `ℕ`.
-/

@[expose] public section

namespace LeanPool.LinearGroupsZModN

open Matrix

section PrimePower

variable {n : Type*} [Fintype n] [DecidableEq n] {p e : ℕ} [hp : Fact p.Prime]

/-- The kernel of reduction `ℤ/pᵉ → ℤ/p` has `pᵉ⁻¹` elements. -/
theorem card_ker_castHom_pow (he : e ≠ 0) :
    Nat.card (RingHom.ker (ZMod.castHom (dvd_pow_self p he) (ZMod p))) = p ^ (e - 1) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h := card_eq_card_ker_mul _ (ZMod.castHom_surjective (dvd_pow_self p he))
  rw [Nat.card_zmod, Nat.card_zmod] at h
  apply Nat.eq_of_mul_eq_mul_right hp.out.pos
  rw [← h, ← pow_succ, Nat.sub_one_add_one he]

/-- **`GL` at a prime power:** `|GL(n, ℤ/pᵉ)| = p ^ ((e - 1) n²) |GL(n, 𝔽_p)|` for `e ≥ 1`. -/
theorem card_GL_zmod_prime_pow (he : e ≠ 0) :
    Nat.card (GL n (ZMod (p ^ e))) =
      p ^ ((e - 1) * (Fintype.card n * Fintype.card n)) * Nat.card (GL n (ZMod p)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have := ZMod.isLocalHom_castHom_pow (n := p) he
  rw [card_GL_of_isLocalHom _ (ZMod.castHom_surjective (dvd_pow_self p he)),
    card_ker_castHom_pow he, ← pow_mul]

/-- **`SL` at a prime power:** `|SL(n, ℤ/pᵉ)| = p ^ ((e - 1) (n² - 1)) |SL(n, 𝔽_p)|` for `e ≥ 1`
and a nonempty index type. -/
theorem card_SL_zmod_prime_pow [Nonempty n] (he : e ≠ 0) :
    Nat.card (SpecialLinearGroup n (ZMod (p ^ e))) =
      p ^ ((e - 1) * (Fintype.card n * Fintype.card n - 1)) *
        Nat.card (SpecialLinearGroup n (ZMod p)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have := ZMod.isLocalHom_castHom_pow (n := p) he
  have h := card_SL_mul_of_isLocalHom (n := n) _ (ZMod.castHom_surjective (dvd_pow_self p he))
  rw [card_ker_castHom_pow he] at h
  have hn : Fintype.card n * Fintype.card n =
      (Fintype.card n * Fintype.card n - 1) + 1 := by
    have := Fintype.card_pos (α := n)
    have : 1 ≤ Fintype.card n * Fintype.card n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [hn, pow_succ, ← pow_mul, mul_right_comm] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h

end PrimePower

section Multiplicative

variable (n : Type*) [Fintype n] [DecidableEq n] {a b : ℕ}

/-- **Multiplicativity of `|GL|`:** `|GL(n, ℤ/ab)| = |GL(n, ℤ/a)| |GL(n, ℤ/b)|` for coprime
`a` and `b`, by the Chinese remainder theorem. -/
theorem card_GL_zmod_mul (h : a.Coprime b) :
    Nat.card (GL n (ZMod (a * b))) = Nat.card (GL n (ZMod a)) * Nat.card (GL n (ZMod b)) := by
  rw [← Nat.card_prod, Nat.card_congr ((Units.mapEquiv
    (ZMod.chineseRemainder h).mapMatrix.toMulEquiv).trans
      (GeneralLinearGroup.prodEquiv n (ZMod a) (ZMod b))).toEquiv]

/-- **Multiplicativity of `|SL|`:** `|SL(n, ℤ/ab)| = |SL(n, ℤ/a)| |SL(n, ℤ/b)|` for coprime
`a` and `b`, by the Chinese remainder theorem. -/
theorem card_SL_zmod_mul (h : a.Coprime b) :
    Nat.card (SpecialLinearGroup n (ZMod (a * b))) =
      Nat.card (SpecialLinearGroup n (ZMod a)) * Nat.card (SpecialLinearGroup n (ZMod b)) := by
  rw [← Nat.card_prod, Nat.card_congr ((SpecialLinearGroup.mapEquiv n
    (ZMod.chineseRemainder h)).trans (SpecialLinearGroup.prodEquiv n (ZMod a) (ZMod b))).toEquiv]

/-- Over the zero ring `ℤ/1`, the general linear group is trivial. -/
theorem card_GL_zmod_one : Nat.card (GL n (ZMod 1)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- Over the zero ring `ℤ/1`, the special linear group is trivial. -/
theorem card_SL_zmod_one : Nat.card (SpecialLinearGroup n (ZMod 1)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩, inferInstance⟩

end Multiplicative

section ClosedForm

variable {n N : ℕ}

/-- The order of `GL(n, 𝔽_p)`, from `Matrix.card_GL_field`. -/
private theorem card_GL_zmod_prime (n p : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  have h := card_GL_field (𝔽 := ZMod p) n
  rw [ZMod.card] at h
  exact h

/-- **`|GL(n, ℤ/N)|` as a product over the primes dividing `N`:**
`|GL(n, ℤ/N)| = ∏_{p ∣ N} p ^ ((v_p(N) - 1) n²) ∏_{i < n} (pⁿ - pⁱ)` for `N ≥ 1`. -/
theorem card_GL_zmod_eq_prod (hN : N ≠ 0) :
    Nat.card (GL (Fin n) (ZMod N)) =
      ∏ p ∈ N.primeFactors,
        p ^ ((N.factorization p - 1) * (n * n)) * ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  rw [Nat.multiplicative_factorization (fun N ↦ Nat.card (GL (Fin n) (ZMod N)))
    (fun _ _ h ↦ card_GL_zmod_mul _ h) (card_GL_zmod_one _) hN, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [card_GL_zmod_prime_pow (Finsupp.mem_support_iff.mp
    (Nat.support_factorization N ▸ hp)), card_GL_zmod_prime, Fintype.card_fin]

/-- **`|SL(n, ℤ/N)|` as a product over the primes dividing `N`:**
`|SL(n, ℤ/N)| = ∏_{p ∣ N} p ^ ((v_p(N) - 1) (n² - 1)) |SL(n, 𝔽_p)|` for `N ≥ 1` and `n ≥ 1`. -/
theorem card_SL_zmod_eq_prod [NeZero n] (hN : N ≠ 0) :
    Nat.card (SpecialLinearGroup (Fin n) (ZMod N)) =
      ∏ p ∈ N.primeFactors, p ^ ((N.factorization p - 1) * (n * n - 1)) *
        Nat.card (SpecialLinearGroup (Fin n) (ZMod p)) := by
  rw [Nat.multiplicative_factorization (fun N ↦ Nat.card (SpecialLinearGroup (Fin n) (ZMod N)))
    (fun _ _ h ↦ card_SL_zmod_mul _ h) (card_SL_zmod_one _) hN, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [card_SL_zmod_prime_pow (Finsupp.mem_support_iff.mp
    (Nat.support_factorization N ▸ hp)), Fintype.card_fin]

/-- Reindexing a product over `Fin n` of a function of `i + 1` as a product over `[1, n]`. -/
theorem prod_Icc_one_eq_prod_range (f : ℕ → ℚ) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- The order of `GL(n, 𝔽_p)` in the form `p ^ (n²) ∏_{i = 1}^{n} (1 - p⁻ⁱ)`. -/
theorem prod_pow_sub_pow_eq (p : ℕ) (hp : p ≠ 0) :
    ((∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) : ℕ) : ℚ) =
      (p : ℚ) ^ (n * n) * ∏ i ∈ Finset.Icc 1 n, (1 - ((p : ℚ) ^ i)⁻¹) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i ↦ ((p ^ n - p ^ i : ℕ) : ℚ)),
    prod_Icc_one_eq_prod_range, ← Finset.prod_range_reflect, pow_mul,
    show ((p : ℚ) ^ n) ^ n = ∏ _i ∈ Finset.range n, (p : ℚ) ^ n by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.mp hi
  have hpow : (p : ℚ) ^ n = p ^ (n - 1 - i) * p ^ (i + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [Nat.cast_sub (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (by omega)), Nat.cast_pow,
    Nat.cast_pow, hpow]
  field_simp

/-- `N` as the product of its prime-power factors, in `ℚ`. -/
theorem cast_eq_prod_primeFactors (hN : N ≠ 0) :
    (N : ℚ) = ∏ p ∈ N.primeFactors, (p : ℚ) ^ N.factorization p := by
  exact_mod_cast Nat.prod_primeFactors_pow_factorization hN

/-- **The order of `GL(n, ℤ/N)`:** `|GL(n, ℤ/N)| = N ^ (n²) ∏_{p ∣ N} ∏_{i = 1}^{n} (1 - p⁻ⁱ)`
for every `n` and every `N ≥ 1`. -/
theorem card_GL_zmod (hN : N ≠ 0) :
    (Nat.card (GL (Fin n) (ZMod N)) : ℚ) =
      (N : ℚ) ^ (n * n) * ∏ p ∈ N.primeFactors, ∏ i ∈ Finset.Icc 1 n, (1 - ((p : ℚ) ^ i)⁻¹) := by
  rw [card_GL_zmod_eq_prod hN, Nat.cast_prod, cast_eq_prod_primeFactors hN, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hv : N.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp)
  rw [Nat.cast_mul, prod_pow_sub_pow_eq p hp0, Nat.cast_pow, ← mul_assoc, ← pow_add, ← pow_mul,
    show (N.factorization p - 1) * (n * n) + n * n = N.factorization p * (n * n) by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_one_add_one hv]]

/-- The product over `[1, n]` splits off its first factor. -/
theorem prod_Icc_one_eq_mul (hn : n ≠ 0) (f : ℕ → ℚ) :
    ∏ i ∈ Finset.Icc 1 n, f i = f 1 * ∏ i ∈ Finset.Icc 2 n, f i := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.one_le_iff_ne_zero.mpr hn), Finset.prod_cons,
    ← Finset.Icc_add_one_left_eq_Ioc]
  rfl

/-- **The order of `SL(n, ℤ/N)`:**
`|SL(n, ℤ/N)| = N ^ (n² - 1) ∏_{p ∣ N} ∏_{i = 2}^{n} (1 - p⁻ⁱ)` for every `n ≥ 1` and every
`N ≥ 1`. -/
theorem card_SL_zmod [NeZero n] (hN : N ≠ 0) :
    (Nat.card (SpecialLinearGroup (Fin n) (ZMod N)) : ℚ) =
      (N : ℚ) ^ (n * n - 1) *
        ∏ p ∈ N.primeFactors, ∏ i ∈ Finset.Icc 2 n, (1 - ((p : ℚ) ^ i)⁻¹) := by
  have : NeZero N := ⟨hN⟩
  have h := card_SL_mul_card_units (n := Fin n) (R := ZMod N)
  rw [Nat.card_eq_fintype_card (α := (ZMod N)ˣ), ZMod.card_units_eq_totient] at h
  have hq : (Nat.card (SpecialLinearGroup (Fin n) (ZMod N)) : ℚ) * (N.totient : ℚ) =
      Nat.card (GL (Fin n) (ZMod N)) := by exact_mod_cast h
  rw [card_GL_zmod hN, Nat.totient_eq_mul_prod_factors] at hq
  simp_rw [prod_Icc_one_eq_mul (NeZero.ne n), pow_one, Finset.prod_mul_distrib] at hq
  have hA : ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
      have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast h2)
      linarith
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hnn : n * n = (n * n - 1) + 1 := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [hnn, pow_succ] at hq
  apply mul_right_cancel₀ (mul_ne_zero hN' hA)
  exact hq.trans (by ac_rfl)

/-- **The order of `SL(2, ℤ/N)`:** `|SL(2, ℤ/N)| = N³ ∏_{p ∣ N} (1 - p⁻²)` for `N ≥ 1`. -/
theorem card_SL_two_zmod (hN : N ≠ 0) :
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod N)) : ℚ) =
      (N : ℚ) ^ 3 * ∏ p ∈ N.primeFactors, (1 - ((p : ℚ) ^ 2)⁻¹) := by
  simpa using card_SL_zmod (n := 2) hN

/-- **The order of `SL(2, ℤ/N)`, cleared of denominators:**
`|SL(2, ℤ/N)| ∏_{p ∣ N} p² = N³ ∏_{p ∣ N} (p² - 1)` for `N ≥ 1`. -/
theorem card_SL_two_zmod_mul_prod (hN : N ≠ 0) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod N)) * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [card_SL_two_zmod hN, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Nat.cast_sub hp1]
  field_simp
  push_cast
  ring

end ClosedForm

end LeanPool.LinearGroupsZModN
