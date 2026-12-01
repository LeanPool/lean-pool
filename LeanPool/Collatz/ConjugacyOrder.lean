/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/

module

public import LeanPool.Collatz.Lagarias
public import LeanPool.Collatz.BernsteinFormula
public import LeanPool.Collatz.AutoconjugacyOmega

/-!
# The order of the 3x+1 conjugacy map modulo `2^k`

Reference: D. J. Bernstein and J. C. Lagarias, *The 3x+1 conjugacy map*, Canad. J. Math. **48**
(1996), 1154–1169.

Let `Q : ℤ₂ → ℤ₂` be Lagarias' conjugacy map (`Collatz.TwoAdic.Q`) and `Φ = Q⁻¹ = Qequiv.symm`.
Both are solenoidal, so they induce permutations of `ℤ/2^k`: `qPerm k = Q mod 2^k`
(built from `parityVec`) and `σ_k = Φ mod 2^k = (qPerm k)⁻¹` (`sigma k`).

Main results:
* The congruence obtained by reducing Lemma 5.1 modulo `2^(n+1)`, in the direct form
  `conj_add_two_pow_mul_dvd` for `Φ`, the inverse-map form `Q_add_two_pow_mul_dvd`, and the
  finite form `parityVec_add_two_pow`: `Q_(n+1)(x + 2^n) ≡ Q_(n+1)(x) + 2^n`.
* **Lemma 5.1** (top bits of `Φ`), `conj_top_bits`: for `z = y + 2^n m`,
  `Φ z - Φ y - (z - y) ≡ 2^(n+1) pop_(n-1)(y) m (mod 2^(n+2))`; the `Q`-side form is
  `Q_add_pow_mul`.
* **Theorem 5.1** (telescoping), `conj_telescope`.
* The population-count parity in the proof of Corollary 5.1(ii), `conj_pop_sum_even`.
* **Theorem 3.1** (stability of inert cycles): `conj_inert_stable` (2-adic) and
  `sigma_inert_stable` (for `σ_n` on `ℤ/2^n`).
* **Corollary 3.1a**: `orderOf_qPerm : orderOf (qPerm k) = 2^(k-4)` for `k ≥ 6`, likewise
  `orderOf_qPerm_inv`; in 2-adic form `conj_iterate_dvd` (`Φ^(2^(k-4)) ≡ id mod 2^k`) and
  `conj_iterate_five` (`Φ^(2^(k-5)) 5 ≢ 5 mod 2^k`); cycle form `minimalPeriod_sigma_five`.
* Table 2.2 gives cycle counts at finite levels. The Lean classification by representatives
  derives that for every `k ≥ 6` the odd residues carry exactly three cycles of length
  `2^(k-4)`, those of `5`, `9`, and `41` (`minimalPeriod_sigma_long`,
  `sigma_long_cycles_distinct`, `sigma_pow_res_mod_two`, `sigma_long_odd_cycles`).

Proof route. The paper proves Lemma 5.1 from Bernstein's formula for `Φ`. We prove the
analogous congruence for `Q` directly from the dynamics of `T`
(`T^n (y + 2^n m) = T^n y + 3^s m`, `Q v ≡ v (mod 4)`, `3^s ≡ 1 + 2s (mod 4)`) and transfer it to
`Φ` through `Q ∘ Φ = id`; the correction count `#{i < n | T^i (Φ y) odd}` equals the number of
`1` bits of `y mod 2^n` (`oddCount2_eq_onesBefore`). The telescoping, population-count parity,
and inert-cycle stability are proved for maps satisfying this congruence (`TopBits`) and the
parity-flip condition (`ParityFlip`), then instantiated for `Q` and `Φ`. In the stability proof the
half-length `q` of the level-`n` cycle may be any even number (the paper has `q = 2^(j-1)`).
Base cases (levels 6, 7, 8) are `decide +kernel` checks of `parityVec` on small numbers.
-/

@[expose] public section

namespace Collatz.ConjugacyOrder

open Collatz.TwoAdic PadicInt Finset

/-! ## 2-adic helpers -/

lemma two_pow_ne_zero (n : ℕ) : (2 : ℤ_[2]) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero

lemma dvd_of_two_pow_mul {n k : ℕ} {a : ℤ_[2]} (h : (2 : ℤ_[2]) ^ (n + k) ∣ 2 ^ n * a) :
    (2 : ℤ_[2]) ^ k ∣ a := by
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (two_pow_ne_zero n)).1 h

lemma not_two_dvd_one : ¬ (2 : ℤ_[2]) ∣ 1 := by
  rw [two_dvd_iff, map_one]; exact one_ne_zero

lemma not_pow_succ_dvd_pow (n : ℕ) : ¬ (2 : ℤ_[2]) ^ (n + 1) ∣ 2 ^ n := by
  intro h
  exact not_two_dvd_one (dvd_of_two_pow_mul (k := 1) (by simpa using h))

/-- Congruence of natural numbers mod `2^n`, seen in `ℤ₂`. -/
lemma natCast_dvd_iff (n a b : ℕ) :
    (2 : ℤ_[2]) ^ n ∣ (a : ℤ_[2]) - b ↔ a % 2 ^ n = b % 2 ^ n := by
  have hk := PadicInt.ker_toZModPow (p := 2) n
  simp only [Nat.cast_ofNat] at hk
  rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_sub, map_natCast, map_natCast,
    sub_eq_zero, ZMod.natCast_eq_natCast_iff']

/-- Every 2-adic integer is congruent mod `2^k` to a natural number `< 2^k`. -/
lemma exists_nat_dvd (x : ℤ_[2]) (k : ℕ) : ∃ r : ℕ, r < 2 ^ k ∧ (2 : ℤ_[2]) ^ k ∣ x - r := by
  refine ⟨x.appr k, appr_lt x k, ?_⟩
  have := Ideal.mem_span_singleton.1 (appr_spec k x)
  exact_mod_cast this

lemma par_add_one (w : ℤ_[2]) : par (w + 1) + par w = 1 := by
  unfold par
  rw [map_add, map_one]
  generalize toZMod w = z
  fin_cases z <;> decide

/-! ## The conjugacy map `Q` modulo `2^(n+2)` -/

lemma Q_sub_self_dvd (v : ℤ_[2]) : (4 : ℤ_[2]) ∣ Q v - v := by
  obtain ⟨r, hr, hd⟩ := exists_nat_dvd v 2
  have h1 : (2 : ℤ_[2]) ^ 2 ∣ Q v - Q r := (pow_dvd_Q_sub_iff 2 v r).2 hd
  have h2 : Q (r : ℤ_[2]) = ((parityVec 2 r : ℕ) : ℤ_[2]) + 2 ^ 2 * Q (T^[2] r) := by
    rw [Q_partial _ 2, S_natCast]
  have h3 : parityVec 2 r = r := by
    norm_num at hr
    interval_cases r <;> decide
  rw [h3] at h2
  rw [show (4 : ℤ_[2]) = 2 ^ 2 by norm_num,
    show Q v - v = (Q v - Q r) + 2 ^ 2 * Q (T^[2] r) - (v - r) by rw [h2]; ring]
  exact dvd_sub (dvd_add h1 (dvd_mul_right _ _)) hd

lemma three_pow_dvd (s : ℕ) : (4 : ℤ_[2]) ∣ 3 ^ s - 1 - 2 * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨3 * c + s, by push_cast; linear_combination 3 * hc⟩

/-- **Top bits of `Q`** (the `Q`-side form of Bernstein–Lagarias, Lemma 5.1): if `z = y + 2^n m`,
then `Q z - Q y ≡ (z - y) + 2^(n+1) s m (mod 2^(n+2))`, where `s` is the number of odd terms among
`y, T y, …, T^(n-1) y`. -/
theorem Q_add_pow_mul (n : ℕ) (y m : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (n + 2) ∣
      Q (y + 2 ^ n * m) - Q y - 2 ^ n * m - 2 ^ (n + 1) * (oddCount2 n y : ℤ_[2]) * m := by
  have hS : S n (y + 2 ^ n * m) = S n y := S_eq_of_dvd ⟨m, by ring⟩
  have hT := T_iterate_affine y m n n le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hT
  obtain ⟨a, ha⟩ := Q_sub_self_dvd (T^[n] y + 3 ^ oddCount2 n y * m)
  obtain ⟨b, hb⟩ := Q_sub_self_dvd (T^[n] y)
  obtain ⟨c, hc⟩ := three_pow_dvd (oddCount2 n y)
  rw [Q_partial (y + 2 ^ n * m) n, Q_partial y n, hS, hT]
  refine ⟨a - b + c * m, ?_⟩
  linear_combination (2 : ℤ_[2]) ^ n * ha - 2 ^ n * hb + 2 ^ n * m * hc

/-- Parity flip for the odd-step counter. -/
theorem oddCount2_flip (N : ℕ) (a b : ℤ_[2]) (h : (2 : ℤ_[2]) ^ (N + 1) ∣ a - b - 2 ^ N) :
    Odd (oddCount2 (N + 1) a + oddCount2 (N + 1) b) := by
  obtain ⟨t, ht⟩ := h
  have ha : a = b + 2 ^ N * (1 + 2 * t) := by linear_combination ht
  have h1 : oddCount2 N a = oddCount2 N b := by
    unfold oddCount2
    refine sum_congr rfl (fun i hi => ?_)
    rw [ha, par_iterate_affine b (1 + 2 * t) (mem_range.1 hi)]
  have hT := T_iterate_affine b (1 + 2 * t) N N le_rfl
  rw [Nat.sub_self, pow_zero, one_mul, ← ha] at hT
  obtain ⟨c, hc⟩ := three_pow_dvd (oddCount2 N b)
  have e : T^[N] a = (T^[N] b + 1) + 2 * ((oddCount2 N b + 2 * c) * (1 + 2 * t) + t) := by
    rw [hT]; linear_combination (1 + 2 * t) * hc
  have h2 : par (T^[N] a) + par (T^[N] b) = 1 := by
    rw [e, par_add_two_mul, par_add_one]
  rw [oddCount2_succ, oddCount2_succ, h1]
  exact ⟨oddCount2 N b, by omega⟩

/-! ## The abstract mechanism for telescoping, population-count parity, and stability

We work with any `f : ℤ₂ → ℤ₂` satisfying the "top bits" congruence
`f (y + 2^n m) ≡ f y + 2^n m + 2^(n+1) c_n(y) m (mod 2^(n+2))` (hypothesis `hK`), and
the parity flip of `c` used in the proof of Corollary 5.1(ii) (hypothesis `hF`).
Both `Q` and its inverse `Φ = Qequiv.symm` satisfy them. -/

section Generic

variable {f : ℤ_[2] → ℤ_[2]} {c : ℕ → ℤ_[2] → ℕ}

/-- The key congruence: `f(y + 2^n m) ≡ f y + 2^n m + 2^(n+1) c_n(y) m (mod 2^(n+2))`. -/
def TopBits (f : ℤ_[2] → ℤ_[2]) (c : ℕ → ℤ_[2] → ℕ) : Prop :=
  ∀ (n : ℕ) (y m : ℤ_[2]),
    (2 : ℤ_[2]) ^ (n + 2) ∣ f (y + 2 ^ n * m) - f y - 2 ^ n * m - 2 ^ (n + 1) * (c n y : ℤ_[2]) * m

/-- The parity flip: if `a ≡ b + 2^N (mod 2^(N+1))` then `c_(N+1)(a) + c_(N+1)(b)` is odd. -/
def ParityFlip (c : ℕ → ℤ_[2] → ℕ) : Prop :=
  ∀ (N : ℕ) (a b : ℤ_[2]), (2 : ℤ_[2]) ^ (N + 1) ∣ a - b - 2 ^ N → Odd (c (N + 1) a + c (N + 1) b)

/-- The lower-modulus consequence of the top-bit congruence:
`f(y + 2^n m) ≡ f y + 2^n m (mod 2^(n+1))`. -/
lemma TopBits.dbl (hK : TopBits f c) (n : ℕ) (y m : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (n + 1) ∣ f (y + 2 ^ n * m) - f y - 2 ^ n * m := by
  have h1 : (2 : ℤ_[2]) ^ (n + 1) ∣ 2 ^ (n + 2) := pow_dvd_pow 2 (by omega)
  have h2 : (2 : ℤ_[2]) ^ (n + 1) ∣ 2 ^ (n + 1) * (c n y : ℤ_[2]) * m := by
    rw [mul_assoc]; exact dvd_mul_right _ _
  have := dvd_add (h1.trans (hK n y m)) h2
  rwa [sub_add_cancel] at this

lemma TopBits.dbl' (hK : TopBits f c) {n : ℕ} {a b m : ℤ_[2]}
    (h : (2 : ℤ_[2]) ^ (n + 1) ∣ a - b - 2 ^ n * m) :
    (2 : ℤ_[2]) ^ (n + 1) ∣ f a - f b - 2 ^ n * m := by
  obtain ⟨t, ht⟩ := h
  have ha : a = b + 2 ^ n * (m + 2 * t) := by linear_combination ht
  obtain ⟨u, hu⟩ := hK.dbl n b (m + 2 * t)
  rw [ha]
  exact ⟨u + t, by linear_combination hu⟩

lemma TopBits.dbl_iter (hK : TopBits f c) {n : ℕ} {a b m : ℤ_[2]}
    (h : (2 : ℤ_[2]) ^ (n + 1) ∣ a - b - 2 ^ n * m) :
    ∀ p : ℕ, (2 : ℤ_[2]) ^ (n + 1) ∣ f^[p] a - f^[p] b - 2 ^ n * m
  | 0 => h
  | p + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hK.dbl' (hK.dbl_iter h p)

/-- Period doubling: if `f^p ≡ id (mod 2^n)` then `f^(2p) ≡ id (mod 2^(n+1))`. -/
lemma TopBits.period_double (hK : TopBits f c) {n p : ℕ}
    (h : ∀ x, (2 : ℤ_[2]) ^ n ∣ f^[p] x - x) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (n + 1) ∣ f^[2 * p] x - x := by
  obtain ⟨e, he⟩ := h x
  have h1 : (2 : ℤ_[2]) ^ (n + 1) ∣ f^[p] x - x - 2 ^ n * e := by rw [he]; simp
  obtain ⟨u, hu⟩ := hK.dbl_iter h1 p
  rw [two_mul, Function.iterate_add_apply]
  exact ⟨u + e, by linear_combination hu + he⟩

/-- An inert cycle at level `N+1` closes up one level higher. -/
lemma TopBits.inert_double (hK : TopBits f c) {N q : ℕ} {x : ℤ_[2]}
    (h : (2 : ℤ_[2]) ^ (N + 1) ∣ f^[q] x - x - 2 ^ N) :
    (2 : ℤ_[2]) ^ (N + 1) ∣ f^[2 * q] x - x := by
  obtain ⟨u, hu⟩ := hK.dbl_iter (m := 1) (by simpa using h) q
  obtain ⟨v, hv⟩ := h
  rw [two_mul, Function.iterate_add_apply]
  exact ⟨u + v + 1, by linear_combination hu + hv⟩

/-- **Theorem 5.1** (Bernstein–Lagarias), abstract form. If `f^p x ≡ x + 2^n (mod 2^(n+1))`
(the cycle of `x` at level `n+1` is inert over a cycle of length `p` at level `n`), then
`f^(2p) x ≡ x + 2^(n+1) (1 + N) (mod 2^(n+2))` with `N = ∑_{i<p} c_n(f^i x)`. -/
theorem TopBits.telescope (hK : TopBits f c) {n p : ℕ} {x : ℤ_[2]}
    (h : (2 : ℤ_[2]) ^ (n + 1) ∣ f^[p] x - x - 2 ^ n) :
    (2 : ℤ_[2]) ^ (n + 2) ∣ f^[2 * p] x - x - 2 ^ (n + 1) -
      2 ^ (n + 1) * ((∑ i ∈ range p, c n (f^[i] x) : ℕ) : ℤ_[2]) := by
  -- `D i = f^(i+p) x - f^i x`
  have hD : ∀ i, (2 : ℤ_[2]) ^ (n + 1) ∣ f^[i + p] x - f^[i] x - 2 ^ n := by
    intro i
    have := hK.dbl_iter (m := 1) (a := f^[p] x) (b := x) (by simpa using h) i
    rw [Function.iterate_add_apply]; simpa using this
  have hstep : ∀ i, (2 : ℤ_[2]) ^ (n + 2) ∣ (f^[i + 1 + p] x - f^[i + 1] x) -
      (f^[i + p] x - f^[i] x) - 2 ^ (n + 1) * (c n (f^[i] x) : ℤ_[2]) := by
    intro i
    obtain ⟨t, ht⟩ := hD i
    have e : f^[i + p] x = f^[i] x + 2 ^ n * (1 + 2 * t) := by linear_combination ht
    obtain ⟨u, hu⟩ := hK n (f^[i] x) (1 + 2 * t)
    rw [show i + 1 + p = (i + p) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', e]
    exact ⟨u + (c n (f^[i] x) : ℤ_[2]) * t, by linear_combination hu⟩
  have hsum : ∀ j, (2 : ℤ_[2]) ^ (n + 2) ∣ (f^[j + p] x - f^[j] x) - (f^[0 + p] x - f^[0] x) -
      2 ^ (n + 1) * ((∑ i ∈ range j, c n (f^[i] x) : ℕ) : ℤ_[2]) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := dvd_add ih (hstep j)
      rw [sum_range_succ, Nat.cast_add]
      convert this using 1; ring
  have h2 : (2 : ℤ_[2]) ^ (n + 2) ∣ 2 * (f^[p] x - x - 2 ^ n) := by
    rw [show (2 : ℤ_[2]) ^ (n + 2) = 2 * 2 ^ (n + 1) by ring]
    exact mul_dvd_mul_left 2 h
  have := dvd_add (hsum p) h2
  rw [two_mul, Function.iterate_add_apply]
  convert this using 1
  simp only [zero_add, Function.iterate_zero, id, Function.iterate_add_apply]
  ring

/-- A sum of `q` odd numbers is even iff `q` is even. -/
lemma even_sum_odd {g : ℕ → ℕ} : ∀ q : ℕ, (∀ i < q, Odd (g i)) →
    (Even (∑ i ∈ range q, g i) ↔ Even q)
  | 0, _ => by simp
  | q + 1, h => by
    rw [sum_range_succ, Nat.even_add, even_sum_odd q (fun i hi => h i (by omega)),
      Nat.even_add_one]
    have := h q (by omega)
    rw [← Nat.not_even_iff_odd] at this
    tauto

/-- Abstract population-count parity from the proof of Corollary 5.1(ii).
If the cycle of `x` at level `N+1` is inert over an even period `q`,
then `∑_{i<2q} c_(N+1)(f^i x)` is even. -/
theorem TopBits.sum_even (hK : TopBits f c) (hF : ParityFlip c) {N q : ℕ} (hq : Even q)
    {x : ℤ_[2]} (h0 : (2 : ℤ_[2]) ^ (N + 1) ∣ f^[q] x - x - 2 ^ N) :
    Even (∑ i ∈ range (2 * q), c (N + 1) (f^[i] x)) := by
  have hs : ∀ i, (2 : ℤ_[2]) ^ (N + 1) ∣ f^[q + i] x - f^[i] x - 2 ^ N := by
    intro i
    have := hK.dbl_iter (m := 1) (a := f^[q] x) (b := x) (by simpa using h0) i
    rw [Nat.add_comm q i, Function.iterate_add_apply]; simpa using this
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  refine (even_sum_odd q (fun i _ => ?_)).2 hq
  rw [add_comm]
  exact hF N _ _ (hs i)

/-- **Theorem 3.1** (Bernstein–Lagarias), abstract form: if `q` is even (the cycle at level
`N+1` has length `2q ≥ 4`), the cycle of `x` is inert at level `N+1`
(`f^q x ≡ x + 2^N mod 2^(N+1)`) and at level `N+2` (`f^(2q) x ≡ x + 2^(N+1) mod 2^(N+2)`),
then it is inert at level `N+3`: `f^(4q) x ≡ x + 2^(N+2) (mod 2^(N+3))`. -/
theorem TopBits.inert_step (hK : TopBits f c) (hF : ParityFlip c) {N q : ℕ} (hq : Even q)
    {x : ℤ_[2]} (h0 : (2 : ℤ_[2]) ^ (N + 1) ∣ f^[q] x - x - 2 ^ N)
    (h1 : (2 : ℤ_[2]) ^ (N + 2) ∣ f^[2 * q] x - x - 2 ^ (N + 1)) :
    (2 : ℤ_[2]) ^ (N + 3) ∣ f^[2 * (2 * q)] x - x - 2 ^ (N + 2) := by
  have ht := hK.telescope (n := N + 1) (p := 2 * q) h1
  obtain ⟨e, he⟩ := hK.sum_even hF hq h0
  rw [he] at ht
  have h2 : (2 : ℤ_[2]) ^ (N + 3) ∣ 2 ^ (N + 2) * (((e + e : ℕ)) : ℤ_[2]) :=
    ⟨e, by push_cast; ring⟩
  have := dvd_add ht h2
  rwa [sub_add_cancel] at this

/-- Two-step induction: a cycle that is inert at levels 6 and 7 with length 4 at level 6
stays inert forever. -/
theorem TopBits.inert_all (hK : TopBits f c) (hF : ParityFlip c) {x : ℤ_[2]}
    (h6 : (2 : ℤ_[2]) ^ 6 ∣ f^[2] x - x - 2 ^ 5)
    (h7 : (2 : ℤ_[2]) ^ 7 ∣ f^[4] x - x - 2 ^ 6) :
    ∀ k, 6 ≤ k → (2 : ℤ_[2]) ^ k ∣ f^[2 ^ (k - 5)] x - x - 2 ^ (k - 1) := by
  have key : ∀ j, (2 : ℤ_[2]) ^ (j + 5 + 1) ∣ f^[2 ^ (j + 1)] x - x - 2 ^ (j + 5) ∧
      (2 : ℤ_[2]) ^ (j + 5 + 2) ∣ f^[2 * 2 ^ (j + 1)] x - x - 2 ^ (j + 5 + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h6, h7⟩
    | succ j ih =>
      have hq : Even (2 ^ (j + 1)) := (Nat.even_pow' (by omega)).2 even_two
      have h3 := hK.inert_step hF hq ih.1 ih.2
      refine ⟨?_, ?_⟩
      · rw [show j + 1 + 5 + 1 = j + 5 + 2 by omega, show j + 1 + 5 = j + 5 + 1 by omega,
          show 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) by ring]
        exact ih.2
      · rw [show j + 1 + 5 + 2 = j + 5 + 3 by omega, show j + 1 + 5 + 1 = j + 5 + 2 by omega,
          show 2 * 2 ^ (j + 1 + 1) = 2 * (2 * 2 ^ (j + 1)) by ring]
        exact h3
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  rw [show j + 6 - 5 = j + 1 by omega, show j + 6 - 1 = j + 5 by omega]
  exact (key j).1

end Generic

/-! ## Instances: `Q` and `Φ = Q⁻¹` -/

theorem Q_topBits : TopBits Q oddCount2 := Q_add_pow_mul

theorem oddCount2_parityFlip : ParityFlip oddCount2 := oddCount2_flip

/-- Notation: `Φ = Q⁻¹`, the inverse 3x+1 conjugacy map. -/
local notation "Φ" => (DFunLike.coe (Qequiv.symm : ℤ_[2] ≃ᵢ ℤ_[2]))

lemma Q_Phi (y : ℤ_[2]) : Q (Φ y) = y := Qequiv.apply_symm_apply y

lemma Phi_Q (x : ℤ_[2]) : Φ (Q x) = x := Qequiv.symm_apply_apply x

lemma Q_iter_Phi (m : ℕ) (y : ℤ_[2]) : Q^[m] (Φ^[m] y) = y :=
  Function.LeftInverse.iterate (fun y => Q_Phi y) m y

lemma Phi_iter_Q (m : ℕ) (x : ℤ_[2]) : Φ^[m] (Q^[m] x) = x :=
  Function.LeftInverse.iterate (fun x => Phi_Q x) m x

lemma Phi_dvd_iff (k : ℕ) (a b : ℤ_[2]) :
    (2 : ℤ_[2]) ^ k ∣ Φ a - Φ b ↔ (2 : ℤ_[2]) ^ k ∣ a - b := by
  rw [← pow_dvd_Q_sub_iff, Q_Phi, Q_Phi]

lemma Q_iter_dvd (k : ℕ) : ∀ (m : ℕ) {a b : ℤ_[2]}, (2 : ℤ_[2]) ^ k ∣ a - b →
    (2 : ℤ_[2]) ^ k ∣ Q^[m] a - Q^[m] b
  | 0, _, _, h => h
  | m + 1, _, _, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (pow_dvd_Q_sub_iff k _ _).2 (Q_iter_dvd k m h)

lemma Phi_iter_dvd (k : ℕ) : ∀ (m : ℕ) {a b : ℤ_[2]}, (2 : ℤ_[2]) ^ k ∣ a - b →
    (2 : ℤ_[2]) ^ k ∣ Φ^[m] a - Φ^[m] b
  | 0, _, _, h => h
  | m + 1, _, _, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Phi_dvd_iff k _ _).2 (Phi_iter_dvd k m h)

/-- The correction count for `Φ`: `c_n(y) = #{i < n | T^i (Φ y) odd}`, which is the number of
`1` bits of `y mod 2^n` (`oddCount2_eq_onesBefore`). -/
noncomputable def cPhi (n : ℕ) (y : ℤ_[2]) : ℕ := oddCount2 n (Φ y)

theorem Phi_topBits : TopBits Φ cPhi := by
  intro n y m
  obtain ⟨M, hM⟩ : (2 : ℤ_[2]) ^ n ∣ Φ (y + 2 ^ n * m) - Φ y :=
    (Phi_dvd_iff n _ _).2 ⟨m, by ring⟩
  have hZ : Φ (y + 2 ^ n * m) = Φ y + 2 ^ n * M := by linear_combination hM
  have hk := Q_add_pow_mul n (Φ y) M
  rw [← hZ, Q_Phi, Q_Phi] at hk
  have hk1 : (2 : ℤ_[2]) ^ (n + 1) ∣ 2 ^ n * (m - M) := by
    have h1 : (2 : ℤ_[2]) ^ (n + 1) ∣ 2 ^ (n + 2) := pow_dvd_pow 2 (by omega)
    have h2 : (2 : ℤ_[2]) ^ (n + 1) ∣ 2 ^ (n + 1) * (oddCount2 n (Φ y) : ℤ_[2]) * M := by
      rw [mul_assoc]; exact dvd_mul_right _ _
    have := dvd_add (h1.trans hk) h2
    convert this using 1; ring
  obtain ⟨d, hd⟩ := dvd_of_two_pow_mul (n := n) (k := 1) hk1
  obtain ⟨u, hu⟩ := hk
  unfold cPhi
  rw [hZ]
  exact ⟨-u - (oddCount2 n (Φ y) : ℤ_[2]) * (d + M), by
    linear_combination (-1 : ℤ_[2]) * hu - 2 ^ (n + 1) * (oddCount2 n (Φ y) : ℤ_[2]) * hd⟩

theorem Phi_parityFlip : ParityFlip cPhi := by
  intro N a b h
  have := Phi_topBits.dbl' (m := 1) (by simpa using h)
  exact oddCount2_flip N _ _ (by simpa using this)

/-! ## Lemma 5.1 and its lower-modulus consequences -/

/-- The inverse-map form of the lower-modulus consequence of Lemma 5.1 for `Q = Φ⁻¹`. -/
theorem Q_add_two_pow_mul_dvd (n : ℕ) (y m : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (n + 1) ∣ Q (y + 2 ^ n * m) - Q y - 2 ^ n * m := Q_topBits.dbl n y m

/-- The congruence for `Φ` obtained by reducing Lemma 5.1 modulo `2^(n+1)`. -/
theorem conj_add_two_pow_mul_dvd (n : ℕ) (y m : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (n + 1) ∣ Qequiv.symm (y + 2 ^ n * m) - Qequiv.symm y - 2 ^ n * m :=
  Phi_topBits.dbl n y m

lemma oddCount2_eq_onesBefore (n : ℕ) (x : ℤ_[2]) :
    oddCount2 n x = onesBefore (bits (Q x)) n := by
  rw [← paritySeq_eq]
  unfold oddCount2 onesBefore paritySeq
  rw [card_filter]
  refine sum_congr rfl (fun i _ => ?_)
  rcases par_cases (T^[i] x) with h | h <;> simp [h]

/-- **Lemma 5.1** (Bernstein–Lagarias, top bits of `Φ`), for the 3x+1 map (`a = 3`, `b = 1`):
if `z = y + 2^n m`, then
`Φ z - Φ y - (z - y) ≡ 2^(n+1) pop_(n-1)(y) m (mod 2^(n+2))`, where
`pop_(n-1)(y) = onesBefore (bits y) n` counts the `1` bits of `y mod 2^n`
(and `m ≡ bit_n y + bit_n z (mod 2)`). -/
theorem conj_top_bits (n : ℕ) (y m : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (n + 2) ∣ Qequiv.symm (y + 2 ^ n * m) - Qequiv.symm y - 2 ^ n * m -
      2 ^ (n + 1) * (onesBefore (bits y) n : ℤ_[2]) * m := by
  have := Phi_topBits n y m
  unfold cPhi at this
  rwa [oddCount2_eq_onesBefore, Q_Phi] at this

lemma parityVec_sub_Q (k v : ℕ) : (2 : ℤ_[2]) ^ k ∣ ((parityVec k v : ℕ) : ℤ_[2]) - Q v :=
  ⟨-Q (T^[k] (v : ℤ_[2])), by rw [Q_partial (v : ℤ_[2]) k, S_natCast]; ring⟩

/-- The finite inverse-map form of the lower-modulus consequence of Lemma 5.1. -/
theorem parityVec_add_two_pow (n x : ℕ) :
    parityVec (n + 1) (x + 2 ^ n) = (parityVec (n + 1) x + 2 ^ n) % 2 ^ (n + 1) := by
  have h1 := parityVec_sub_Q (n + 1) (x + 2 ^ n)
  have h2 := Q_topBits.dbl n x 1
  have h3 := parityVec_sub_Q (n + 1) x
  push_cast at h1
  simp only [mul_one] at h2
  have key : (2 : ℤ_[2]) ^ (n + 1) ∣
      ((parityVec (n + 1) (x + 2 ^ n) : ℕ) : ℤ_[2]) -
        ((parityVec (n + 1) x + 2 ^ n : ℕ) : ℤ_[2]) := by
    convert dvd_sub (dvd_add h1 h2) h3 using 1; push_cast; ring
  rw [natCast_dvd_iff, Nat.mod_eq_of_lt (parityVec_lt _ _)] at key
  exact key

/-! ## Transfer between `Q mod 2^k` and `Q` -/

lemma parityVec_iter_dvd (k : ℕ) : ∀ (m t : ℕ),
    (2 : ℤ_[2]) ^ k ∣ (((parityVec k)^[m] t : ℕ) : ℤ_[2]) - Q^[m] (t : ℤ_[2])
  | 0, t => by simp
  | m + 1, t => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := parityVec_sub_Q k ((parityVec k)^[m] t)
    have h2 := (pow_dvd_Q_sub_iff k _ _).2 (parityVec_iter_dvd k m t)
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this

lemma Q_base {k m t s : ℕ} (h : (parityVec k)^[m] t = s) :
    (2 : ℤ_[2]) ^ k ∣ Q^[m] (t : ℤ_[2]) - s := by
  have := parityVec_iter_dvd k m t
  rw [h] at this
  rw [← neg_sub]; exact (dvd_neg).2 this

lemma Phi_base {k m t s : ℕ} (h : (parityVec k)^[m] t = s) :
    (2 : ℤ_[2]) ^ k ∣ Φ^[m] (s : ℤ_[2]) - t := by
  have := Phi_iter_dvd k m (Q_base h)
  rw [Phi_iter_Q] at this
  rw [← neg_sub]; exact (dvd_neg).2 this

/-! ## `Q mod 2^k` as a permutation -/

/-- `Q mod 2^k`, the 3x+1 conjugacy map `Q_k` as a permutation of `ℤ/2^k`
(Bernstein–Lagarias write `Φ̂_k`); its inverse is `Φ_k = Φ mod 2^k`. -/
noncomputable def qPerm (k : ℕ) : Equiv.Perm (Fin (2 ^ k)) :=
  Equiv.ofBijective _ (parityVec_bijective k)

lemma qPerm_apply_val (k : ℕ) (r : Fin (2 ^ k)) : (qPerm k r : ℕ) = parityVec k r := rfl

lemma qPerm_pow_val (k : ℕ) : ∀ (m : ℕ) (r : Fin (2 ^ k)),
    ((qPerm k ^ m) r : ℕ) = (parityVec k)^[m] r
  | 0, r => by simp
  | m + 1, r => by
    rw [pow_succ', Equiv.Perm.mul_apply, qPerm_apply_val, qPerm_pow_val k m r,
      Function.iterate_succ_apply']

theorem qPerm_pow_eq_one_iff (k m : ℕ) :
    qPerm k ^ m = 1 ↔ ∀ x : ℤ_[2], (2 : ℤ_[2]) ^ k ∣ Q^[m] x - x := by
  constructor
  · intro h x
    obtain ⟨r, hr, hd⟩ := exists_nat_dvd x k
    have h1 := Q_iter_dvd k m hd
    have h2 := parityVec_iter_dvd k m r
    have h3 : (parityVec k)^[m] r = r := by
      have := qPerm_pow_val k m ⟨r, hr⟩
      rw [h, Equiv.Perm.one_apply] at this
      exact this.symm
    rw [h3] at h2
    have := dvd_sub (dvd_sub h1 h2) hd
    convert this using 1; ring
  · intro h
    refine Equiv.ext fun r => Fin.ext ?_
    rw [Equiv.Perm.one_apply, qPerm_pow_val]
    have hv : (parityVec k)^[m] r < 2 ^ k := by rw [← qPerm_pow_val]; exact Fin.isLt _
    have := dvd_add (parityVec_iter_dvd k m r) (h ((r : ℕ) : ℤ_[2]))
    rw [sub_add_sub_cancel, natCast_dvd_iff, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt r.isLt] at this
    exact this

lemma parityVec_six_iter_four : ∀ r : Fin (2 ^ 6), (parityVec 6)^[4] r = r := by decide +kernel

lemma qPerm_six_pow_four : qPerm 6 ^ 4 = 1 :=
  Equiv.ext fun r => Fin.ext (by
    rw [qPerm_pow_val, Equiv.Perm.one_apply]; exact parityVec_six_iter_four r)

/-- `Q^(2^(k-4)) ≡ id (mod 2^k)` for `k ≥ 6`. -/
theorem Q_iterate_dvd : ∀ k, 6 ≤ k → ∀ x : ℤ_[2], (2 : ℤ_[2]) ^ k ∣ Q^[2 ^ (k - 4)] x - x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact (qPerm_pow_eq_one_iff 6 4).1 qPerm_six_pow_four
  | succ k hk ih =>
    intro x
    have := Q_topBits.period_double ih x
    rwa [show 2 * 2 ^ (k - 4) = 2 ^ (k + 1 - 4) by
      rw [← pow_succ']; congr 1; omega] at this

/-! ## The cycle of `5` -/

lemma Q_five_six : (2 : ℤ_[2]) ^ 6 ∣ Q^[2] 5 - 5 - 2 ^ 5 := by
  have h := Q_base (k := 6) (m := 2) (t := 5) (s := 37) (by decide +kernel)
  push_cast at h
  convert h using 1; ring

lemma Q_five_seven : (2 : ℤ_[2]) ^ 7 ∣ Q^[4] 5 - 5 - 2 ^ 6 := by
  have h := Q_base (k := 7) (m := 4) (t := 5) (s := 69) (by decide +kernel)
  push_cast at h
  convert h using 1; ring

lemma Phi_five_six : (2 : ℤ_[2]) ^ 6 ∣ Φ^[2] 5 - 5 - 2 ^ 5 := by
  have h := Phi_base (k := 6) (m := 2) (t := 37) (s := 5) (by decide +kernel)
  push_cast at h
  convert h using 1; ring

lemma Phi_five_seven : (2 : ℤ_[2]) ^ 7 ∣ Φ^[4] 5 - 5 - 2 ^ 6 := by
  have h := Phi_base (k := 7) (m := 4) (t := 69) (s := 5) (by decide +kernel)
  push_cast at h
  convert h using 1; ring

/-- The cycle of `5` under `Q` is inert at every level `k ≥ 6`. -/
theorem Q_five_inert : ∀ k, 6 ≤ k → (2 : ℤ_[2]) ^ k ∣ Q^[2 ^ (k - 5)] 5 - 5 - 2 ^ (k - 1) :=
  Q_topBits.inert_all oddCount2_parityFlip Q_five_six Q_five_seven

/-- The cycle of `5` under `Φ` is inert at every level `k ≥ 6`:
`Φ^(2^(k-5)) 5 ≡ 5 + 2^(k-1) (mod 2^k)`. -/
theorem conj_five_inert : ∀ k, 6 ≤ k →
    (2 : ℤ_[2]) ^ k ∣ Qequiv.symm^[2 ^ (k - 5)] 5 - 5 - 2 ^ (k - 1) :=
  Phi_topBits.inert_all Phi_parityFlip Phi_five_six Phi_five_seven

lemma not_dvd_of_inert {k : ℕ} (hk : 1 ≤ k) {a b : ℤ_[2]}
    (h : (2 : ℤ_[2]) ^ k ∣ a - b - 2 ^ (k - 1)) : ¬ (2 : ℤ_[2]) ^ k ∣ a - b := by
  intro h'
  have h3 := dvd_sub h' h
  rw [sub_sub_cancel] at h3
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact not_pow_succ_dvd_pow j (by simpa using h3)

/-! ## Main results -/

/-- **Corollary 3.1a** (Bernstein–Lagarias): for `k ≥ 6`, the 3x+1 conjugacy map modulo `2^k`
has order exactly `2^(k-4)` as a permutation of `ℤ/2^k`. -/
theorem orderOf_qPerm {k : ℕ} (hk : 6 ≤ k) : orderOf (qPerm k) = 2 ^ (k - 4) := by
  have e : k - 4 = (k - 5) + 1 := by omega
  rw [e]
  apply orderOf_eq_prime_pow
  · intro h
    exact not_dvd_of_inert (by omega) (Q_five_inert k hk) ((qPerm_pow_eq_one_iff k _).1 h 5)
  · rw [← e]; exact (qPerm_pow_eq_one_iff k _).2 (Q_iterate_dvd k hk)

/-- **Corollary 3.1a** for `Φ_k = (Q mod 2^k)⁻¹`. -/
theorem orderOf_qPerm_inv {k : ℕ} (hk : 6 ≤ k) : orderOf (qPerm k)⁻¹ = 2 ^ (k - 4) := by
  rw [orderOf_inv, orderOf_qPerm hk]

/-- 2-adic form of Corollary 3.1a, upper bound: `Φ^(2^(k-4)) x ≡ x (mod 2^k)` for all
`x ∈ ℤ₂`, `k ≥ 6`. -/
theorem conj_iterate_dvd {k : ℕ} (hk : 6 ≤ k) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ k ∣ Qequiv.symm^[2 ^ (k - 4)] x - x := by
  have h := Q_iterate_dvd k hk (Φ^[2 ^ (k - 4)] x)
  rw [Q_iter_Phi] at h
  rw [← neg_sub]; exact (dvd_neg).2 h

/-- 2-adic form of Corollary 3.1a, sharpness: `Φ^(2^(k-5)) 5 ≢ 5 (mod 2^k)` for `k ≥ 6`. -/
theorem conj_iterate_five {k : ℕ} (hk : 6 ≤ k) :
    ¬ (2 : ℤ_[2]) ^ k ∣ Qequiv.symm^[2 ^ (k - 5)] 5 - 5 :=
  not_dvd_of_inert (by omega) (conj_five_inert k hk)

/-- **Theorem 3.1** (Bernstein–Lagarias, stability of inert cycles), 2-adic form. Let the cycle
of `x` at level `n` have length `2q ≥ 4` (`q` even). If it is inert at level `n`
(`Φ^q x ≡ x + 2^(n-1) mod 2^n`) and at level `n+1` (`Φ^(2q) x ≡ x + 2^n mod 2^(n+1)`), then it
is inert at level `n+2`: `Φ^(4q) x ≡ x + 2^(n+1) (mod 2^(n+2))`.
(Stated for any even `q`; no assumption that `2q` is the exact cycle length is needed.) -/
theorem conj_inert_stable {n q : ℕ} (hn : 1 ≤ n) (hq : Even q) {x : ℤ_[2]}
    (h0 : (2 : ℤ_[2]) ^ n ∣ Qequiv.symm^[q] x - x - 2 ^ (n - 1))
    (h1 : (2 : ℤ_[2]) ^ (n + 1) ∣ Qequiv.symm^[2 * q] x - x - 2 ^ n) :
    (2 : ℤ_[2]) ^ (n + 2) ∣ Qequiv.symm^[2 * (2 * q)] x - x - 2 ^ (n + 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0
  exact Phi_topBits.inert_step Phi_parityFlip hq h0 h1

/-- **Theorem 5.1** (Bernstein–Lagarias), 2-adic form for the 3x+1 map: if
`Φ^p x ≡ x + 2^n (mod 2^(n+1))` (the cycle at level `n+1` is inert over period `p`), then
`Φ^(2p) x ≡ x + 2^(n+1) (1 + N) (mod 2^(n+2))`, with `N = ∑_{i<p} pop_(n-1)(Φ^i x)`. So the
cycle at level `n+2` is inert iff `N` is even, i.e. `e_(n+1)[2p] - e_(n+1)[0] ≡ 1 + N`. -/
theorem conj_telescope {n p : ℕ} {x : ℤ_[2]}
    (h : (2 : ℤ_[2]) ^ (n + 1) ∣ Qequiv.symm^[p] x - x - 2 ^ n) :
    (2 : ℤ_[2]) ^ (n + 2) ∣ Qequiv.symm^[2 * p] x - x - 2 ^ (n + 1) -
      2 ^ (n + 1) * ((∑ i ∈ range p, onesBefore (bits (Qequiv.symm^[i] x)) n : ℕ) : ℤ_[2]) := by
  have := Phi_topBits.telescope h
  unfold cPhi at this
  simp only [oddCount2_eq_onesBefore, Q_Phi] at this
  exact this

/-- Population-count parity in Bernstein–Lagarias's proof of Corollary 5.1(ii).
If the cycle at level `N+1` is inert over an even period `q`,
then `∑_{i<2q} pop_N(Φ^i x)` is even. -/
theorem conj_pop_sum_even {N q : ℕ} (hq : Even q) {x : ℤ_[2]}
    (h0 : (2 : ℤ_[2]) ^ (N + 1) ∣ Qequiv.symm^[q] x - x - 2 ^ N) :
    Even (∑ i ∈ range (2 * q), onesBefore (bits (Qequiv.symm^[i] x)) (N + 1)) := by
  have := Phi_topBits.sum_even Phi_parityFlip hq h0
  unfold cPhi at this
  simp only [oddCount2_eq_onesBefore, Q_Phi] at this
  exact this

/-! ## Theorem 3.1 for the finite permutations `σ_n` -/

/-- `σ_n = Φ mod 2^n`, the permutation of `ℤ/2^n` induced by `Φ`. -/
noncomputable def sigma (n : ℕ) : Equiv.Perm (Fin (2 ^ n)) := (qPerm n)⁻¹

/-- The residue of `x` mod `2^n`. -/
def res (n x : ℕ) : Fin (2 ^ n) := ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

lemma sigma_pow_val_dvd (n m : ℕ) (s : Fin (2 ^ n)) :
    (2 : ℤ_[2]) ^ n ∣ (((sigma n ^ m) s : ℕ) : ℤ_[2]) - Φ^[m] ((s : ℕ) : ℤ_[2]) := by
  have hu : (qPerm n ^ m) ((sigma n ^ m) s) = s := by
    rw [sigma, inv_pow]; exact Equiv.apply_symm_apply _ _
  have h1 : (parityVec n)^[m] ((sigma n ^ m) s : ℕ) = s := by rw [← qPerm_pow_val, hu]
  have := Phi_base h1
  rw [← neg_sub]; exact (dvd_neg).2 this

/-- `σ_n^m (x mod 2^n) = y mod 2^n` iff `Φ^m x ≡ y (mod 2^n)`. -/
lemma sigma_pow_res_iff' (n m x y : ℕ) :
    (sigma n ^ m) (res n x) = res n y ↔
      (2 : ℤ_[2]) ^ n ∣ Qequiv.symm^[m] (x : ℤ_[2]) - y := by
  have h1 := sigma_pow_val_dvd n m (res n x)
  have h2 : (2 : ℤ_[2]) ^ n ∣ Φ^[m] ((x % 2 ^ n : ℕ) : ℤ_[2]) - Φ^[m] (x : ℤ_[2]) :=
    Phi_iter_dvd n m ((natCast_dvd_iff _ _ _).2 (Nat.mod_mod _ _))
  have hv := ((sigma n ^ m) (res n x)).isLt
  rw [Fin.ext_iff, show ((res n y) : ℕ) = y % 2 ^ n from rfl,
    ← Nat.mod_eq_of_lt hv, ← natCast_dvd_iff]
  rw [show (((sigma n ^ m) (res n x) : ℕ) : ℤ_[2]) - (y : ℤ_[2]) =
      ((((sigma n ^ m) (res n x) : ℕ) : ℤ_[2]) - Φ^[m] ((x % 2 ^ n : ℕ) : ℤ_[2]) +
        (Φ^[m] ((x % 2 ^ n : ℕ) : ℤ_[2]) - Φ^[m] (x : ℤ_[2]))) +
      (Φ^[m] (x : ℤ_[2]) - y) by ring]
  exact dvd_add_right (dvd_add h1 h2)

lemma sigma_pow_res_iff (n m x d : ℕ) :
    (sigma n ^ m) (res n x) = res n (x + d) ↔
      (2 : ℤ_[2]) ^ n ∣ Qequiv.symm^[m] (x : ℤ_[2]) - x - d := by
  rw [sigma_pow_res_iff', Nat.cast_add, sub_add_eq_sub_sub]

/-- The cycle of `x` under `σ_n` is *inert* with half-length `q` when
`σ_n^q (x) = x + 2^(n-1)`; for `q = 2^(j-1)` with `2^j = |σ_n(x)|` this says that the
cycle at level `n` is twice as long as the one at level `n-1` (`minimalPeriod_sigma`). -/
def IsInert (n q x : ℕ) : Prop := (sigma n ^ q) (res n x) = res n (x + 2 ^ (n - 1))

/-- **Theorem 3.1** (Bernstein–Lagarias), finite form: if `|σ_n(x)| ≥ 4` (`q` even) and the
cycles of `x` at levels `n` and `n+1` are inert, then so is the cycle at level `n+2`. -/
theorem sigma_inert_stable {n q x : ℕ} (hn : 1 ≤ n) (hq : Even q) (h0 : IsInert n q x)
    (h1 : IsInert (n + 1) (2 * q) x) : IsInert (n + 2) (2 * (2 * q)) x := by
  unfold IsInert at *
  rw [sigma_pow_res_iff] at *
  push_cast at *
  exact conj_inert_stable hn hq h0 h1

/-- An inert cycle of half-length `2^i` at level `N+1` has length exactly `2^(i+1)`. -/
theorem minimalPeriod_sigma {N i x : ℕ} (h : IsInert (N + 1) (2 ^ i) x) :
    Function.minimalPeriod (sigma (N + 1)) (res (N + 1) x) = 2 ^ (i + 1) := by
  unfold IsInert at h
  rw [sigma_pow_res_iff] at h
  push_cast at h
  have hp : Function.IsPeriodicPt (sigma (N + 1)) (2 ^ (i + 1)) (res (N + 1) x) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow]
    have := (sigma_pow_res_iff (N + 1) (2 ^ (i + 1)) x 0).2
    simp only [add_zero, Nat.cast_zero, sub_zero] at this
    apply this
    rw [show 2 ^ (i + 1) = 2 * 2 ^ i by ring]
    exact Phi_topBits.inert_double h
  have hnp : ¬ Function.IsPeriodicPt (sigma (N + 1)) (2 ^ i) (res (N + 1) x) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow]
    intro h'
    have := (sigma_pow_res_iff (N + 1) (2 ^ i) x 0).1 (by simpa using h')
    simp only [Nat.cast_zero, sub_zero] at this
    have h3 := dvd_sub this h
    rw [sub_sub_cancel] at h3
    exact not_pow_succ_dvd_pow N h3
  exact Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two
    (fun hd => hnp (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hd))
    (Function.isPeriodicPt_iff_minimalPeriod_dvd.1 hp)

/-- The cycle of `5` under `σ_k` is inert for every `k ≥ 6`. -/
theorem sigma_five_inert {k : ℕ} (hk : 6 ≤ k) : IsInert k (2 ^ (k - 5)) 5 := by
  unfold IsInert
  rw [sigma_pow_res_iff]
  push_cast
  exact conj_five_inert k hk

/-- **Corollary 3.1a**, cycle form: for `k ≥ 6` the cycle of `5` under `σ_k = Φ mod 2^k` has
length `2^(k-4)` (at level 6 it is `{5, 17, 37, 49}`). -/
theorem minimalPeriod_sigma_five {k : ℕ} (hk : 6 ≤ k) :
    Function.minimalPeriod (sigma k) (res k 5) = 2 ^ (k - 4) := by
  obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
  rw [minimalPeriod_sigma (sigma_five_inert hk)]
  congr 1; omega

/-! ## The three long odd cycles

At level 6 the odd residues have exactly three cycles of length 4 under `σ_6`, those of
`5`, `9` and `41`. The cycle of `5` is inert at levels 6 and 7; the cycles of `9` and `41` are
split at level 6 but inert at levels 7 and 8. Theorem 3.1 then shows that all three stay inert,
and every odd cycle of maximal length `2^(k-4)` at level `k` lies over one of them. -/

lemma TopBits.point_double {f : ℤ_[2] → ℤ_[2]} {c : ℕ → ℤ_[2] → ℕ} (hK : TopBits f c)
    {n p : ℕ} {x : ℤ_[2]} (h : (2 : ℤ_[2]) ^ n ∣ f^[p] x - x) :
    (2 : ℤ_[2]) ^ (n + 1) ∣ f^[2 * p] x - x := by
  obtain ⟨e, he⟩ := h
  have h1 : (2 : ℤ_[2]) ^ (n + 1) ∣ f^[p] x - x - 2 ^ n * e := by rw [he]; simp
  obtain ⟨u, hu⟩ := hK.dbl_iter h1 p
  rw [two_mul, Function.iterate_add_apply]
  exact ⟨u + e, by linear_combination hu + he⟩

/-- Theorem 3.1 iterated from an arbitrary starting level `N+1`. -/
theorem TopBits.inert_from {f : ℤ_[2] → ℤ_[2]} {c : ℕ → ℤ_[2] → ℕ} (hK : TopBits f c)
    (hF : ParityFlip c) {N q : ℕ} (hq : Even q) {x : ℤ_[2]}
    (ha : (2 : ℤ_[2]) ^ (N + 1) ∣ f^[q] x - x - 2 ^ N)
    (hb : (2 : ℤ_[2]) ^ (N + 2) ∣ f^[2 * q] x - x - 2 ^ (N + 1)) :
    ∀ j, (2 : ℤ_[2]) ^ (N + j + 1) ∣ f^[2 ^ j * q] x - x - 2 ^ (N + j) := by
  have key : ∀ j, (2 : ℤ_[2]) ^ (N + j + 1) ∣ f^[2 ^ j * q] x - x - 2 ^ (N + j) ∧
      (2 : ℤ_[2]) ^ (N + j + 2) ∣ f^[2 * (2 ^ j * q)] x - x - 2 ^ (N + j + 1) := by
    intro j
    induction j with
    | zero => simpa using ⟨ha, hb⟩
    | succ j ih =>
      have hq' : Even (2 ^ j * q) := hq.mul_left _
      have h3 := hK.inert_step hF hq' ih.1 ih.2
      refine ⟨?_, ?_⟩
      · rw [show 2 ^ (j + 1) * q = 2 * (2 ^ j * q) by ring,
          show N + (j + 1) + 1 = N + j + 2 by omega, show N + (j + 1) = N + j + 1 by omega]
        exact ih.2
      · rw [show 2 * (2 ^ (j + 1) * q) = 2 * (2 * (2 ^ j * q)) by ring,
          show N + (j + 1) + 2 = N + j + 3 by omega, show N + (j + 1) + 1 = N + j + 2 by omega]
        exact h3
  exact fun j => (key j).1

lemma inert_ge_seven {c : ℕ}
    (h7 : (2 : ℤ_[2]) ^ 7 ∣ Φ^[4] (c : ℤ_[2]) - c - 2 ^ 6)
    (h8 : (2 : ℤ_[2]) ^ 8 ∣ Φ^[8] (c : ℤ_[2]) - c - 2 ^ 7) :
    ∀ k, 7 ≤ k → (2 : ℤ_[2]) ^ k ∣ Φ^[2 ^ (k - 5)] (c : ℤ_[2]) - c - 2 ^ (k - 1) := by
  have H := Phi_topBits.inert_from Phi_parityFlip (N := 6) (q := 4) (by decide) h7 h8
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = 6 + j + 1 := ⟨k - 7, by omega⟩
  rw [show 2 ^ (6 + j + 1 - 5) = 2 ^ j * 4 by
      rw [show 6 + j + 1 - 5 = j + 2 by omega, pow_add]; norm_num,
    show 6 + j + 1 - 1 = 6 + j by omega]
  exact H j

lemma Phi_base_inert {k m t c : ℕ} (h : (parityVec k)^[m] t = c) (e : t = c + 2 ^ (k - 1)) :
    (2 : ℤ_[2]) ^ k ∣ Φ^[m] (c : ℤ_[2]) - c - 2 ^ (k - 1) := by
  have h' := Phi_base h
  rw [e] at h'
  push_cast at h'
  convert h' using 1; ring

lemma long_inert (c : ℕ) (hc : c = 5 ∨ c = 9 ∨ c = 41) :
    ∀ k, 7 ≤ k → (2 : ℤ_[2]) ^ k ∣ Φ^[2 ^ (k - 5)] (c : ℤ_[2]) - c - 2 ^ (k - 1) := by
  rcases hc with rfl | rfl | rfl
  · exact inert_ge_seven (Phi_base_inert (k := 7) (t := 69) (by decide +kernel) rfl)
      (Phi_base_inert (k := 8) (t := 133) (by decide +kernel) rfl)
  · exact inert_ge_seven (Phi_base_inert (k := 7) (t := 73) (by decide +kernel) rfl)
      (Phi_base_inert (k := 8) (t := 137) (by decide +kernel) rfl)
  · exact inert_ge_seven (Phi_base_inert (k := 7) (t := 105) (by decide +kernel) rfl)
      (Phi_base_inert (k := 8) (t := 169) (by decide +kernel) rfl)

/-- `x` lies (mod `2^k`) on the `Φ`-orbit of `c`. -/
def InOrbit (k c : ℕ) (x : ℤ_[2]) : Prop := ∃ m, (2 : ℤ_[2]) ^ k ∣ x - Φ^[m] (c : ℤ_[2])

/-- An inert cycle at level `k+1` contains both lifts of its level-`k` cycle. -/
lemma inOrbit_succ {k c : ℕ} (hk : 5 ≤ k) {x : ℤ_[2]}
    (hc : (2 : ℤ_[2]) ^ (k + 1) ∣ Φ^[2 ^ (k + 1 - 5)] (c : ℤ_[2]) - c - 2 ^ (k + 1 - 1))
    (h : InOrbit k c x) : InOrbit (k + 1) c x := by
  obtain ⟨m, t, ht⟩ := h
  rw [show k + 1 - 1 = k by omega] at hc
  have hs := eq_par_add_shift t
  rcases par_cases t with hp | hp
  · rw [hp] at hs
    push_cast at hs
    exact ⟨m, shift t, by rw [ht, pow_succ]; linear_combination (2 : ℤ_[2]) ^ k * hs⟩
  · rw [hp] at hs
    push_cast at hs
    refine ⟨m + 2 ^ (k + 1 - 5), ?_⟩
    obtain ⟨u, hu⟩ := Phi_topBits.dbl_iter (n := k) (m := 1)
      (a := Φ^[2 ^ (k + 1 - 5)] (c : ℤ_[2])) (b := c) (by simpa using hc) m
    rw [Function.iterate_add_apply]
    exact ⟨shift t - u, by linear_combination ht - hu + (2 : ℤ_[2]) ^ k * hs⟩

lemma base_six : ∀ r < 64, r % 2 = 1 → (parityVec 6)^[2] r ≠ r →
    ∃ m < 4, (parityVec 6)^[m] r = 5 ∨ (parityVec 6)^[m] r = 9 ∨ (parityVec 6)^[m] r = 41 := by
  decide +kernel

lemma not_two_dvd_natCast {r : ℕ} (hr : r % 2 = 1) : ¬ (2 : ℤ_[2]) ∣ (r : ℤ_[2]) := by
  intro h
  have := (natCast_dvd_iff 1 r 0).1 (by simpa using h)
  omega

/-- Every odd `x` whose `Φ`-cycle mod `2^k` has the maximal length `2^(k-4)` lies on the orbit
of `5`, `9` or `41` mod `2^k`. -/
theorem long_odd_cases : ∀ k, 6 ≤ k → ∀ x : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ x →
    ¬ (2 : ℤ_[2]) ^ k ∣ Φ^[2 ^ (k - 5)] x - x → InOrbit k 5 x ∨ InOrbit k 9 x ∨ InOrbit k 41 x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x hx hnot
    have hnot2 : ¬ (2 : ℤ_[2]) ^ 6 ∣ Φ^[2] x - x := hnot
    obtain ⟨r, hr, hd⟩ := exists_nat_dvd x 6
    have hr2 : r % 2 = 1 := by
      by_contra h0
      apply hx
      have h1 : (2 : ℤ_[2]) ^ 1 ∣ (r : ℤ_[2]) - ((0 : ℕ) : ℤ_[2]) :=
        (natCast_dvd_iff 1 r 0).2 (by omega)
      have := dvd_add ((pow_dvd_pow 2 (by norm_num : 1 ≤ 6)).trans hd) h1
      simpa using this
    have hne : (parityVec 6)^[2] r ≠ r := by
      intro h
      apply hnot2
      have h1 := Phi_base h
      have h2 := Phi_iter_dvd 6 2 hd
      have := dvd_sub (dvd_add h2 h1) hd
      convert this using 1; ring
    obtain ⟨m, -, hm⟩ := base_six r (by simpa using hr) hr2 hne
    have conv : ∀ c : ℕ, (parityVec 6)^[m] r = c → InOrbit 6 c x := fun c hc => ⟨m, by
      have := dvd_sub hd (Phi_base hc)
      convert this using 1; ring⟩
    rcases hm with h | h | h
    · exact Or.inl (conv 5 h)
    · exact Or.inr (Or.inl (conv 9 h))
    · exact Or.inr (Or.inr (conv 41 h))
  | succ k hk ih =>
    intro x hx hnot
    have hnot' : ¬ (2 : ℤ_[2]) ^ k ∣ Φ^[2 ^ (k - 5)] x - x := by
      intro h
      apply hnot
      have := Phi_topBits.point_double h
      rwa [show 2 * 2 ^ (k - 5) = 2 ^ (k + 1 - 5) by
        rw [← pow_succ']; congr 1; omega] at this
    have H : ∀ c : ℕ, (c = 5 ∨ c = 9 ∨ c = 41) → InOrbit k c x → InOrbit (k + 1) c x :=
      fun c hc => inOrbit_succ (by omega) (long_inert c hc (k + 1) (by omega))
    rcases ih x hx hnot' with h | h | h
    · exact Or.inl (H 5 (by norm_num) h)
    · exact Or.inr (Or.inl (H 9 (by norm_num) h))
    · exact Or.inr (Or.inr (H 41 (by norm_num) h))

lemma minimalPeriod_sigma_of {n i x : ℕ}
    (h1 : (2 : ℤ_[2]) ^ n ∣ Φ^[2 ^ (i + 1)] (x : ℤ_[2]) - x)
    (h2 : ¬ (2 : ℤ_[2]) ^ n ∣ Φ^[2 ^ i] (x : ℤ_[2]) - x) :
    Function.minimalPeriod (sigma n) (res n x) = 2 ^ (i + 1) := by
  have hp : ∀ p, Function.IsPeriodicPt (sigma n) p (res n x) ↔
      (2 : ℤ_[2]) ^ n ∣ Φ^[p] (x : ℤ_[2]) - x := by
    intro p
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow, sigma_pow_res_iff']
  exact Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two
    (fun hd => h2 ((hp _).1 (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hd)))
    (Function.isPeriodicPt_iff_minimalPeriod_dvd.1 ((hp _).2 h1))

lemma not_fix_six {t c : ℕ} (h : (parityVec 6)^[2] t = c) (hne : t % 64 ≠ c % 64) :
    ¬ (2 : ℤ_[2]) ^ 6 ∣ Φ^[2] (c : ℤ_[2]) - c := by
  intro h'
  have := dvd_sub (Phi_base h) h'
  rw [sub_sub_sub_cancel_left, ← neg_sub] at this
  exact hne ((natCast_dvd_iff 6 t c).1 ((dvd_neg).1 this))

/-- The cycles of `5`, `9` and `41` under `σ_k` have length `2^(k-4)` for every `k ≥ 6`. -/
theorem minimalPeriod_sigma_long {k c : ℕ} (hk : 6 ≤ k) (hc : c = 5 ∨ c = 9 ∨ c = 41) :
    Function.minimalPeriod (sigma k) (res k c) = 2 ^ (k - 4) := by
  rw [show k - 4 = (k - 5) + 1 by omega]
  apply minimalPeriod_sigma_of
  · rw [show k - 5 + 1 = k - 4 by omega]; exact conj_iterate_dvd hk _
  · rcases Nat.lt_or_ge k 7 with h7 | h7
    · obtain rfl : k = 6 := by omega
      rcases hc with rfl | rfl | rfl
      · exact not_fix_six (t := 37) (by decide +kernel) (by decide)
      · exact not_fix_six (t := 25) (by decide +kernel) (by decide)
      · exact not_fix_six (t := 57) (by decide +kernel) (by decide)
    · exact not_dvd_of_inert (by omega) (long_inert c hc k h7)

lemma parityVec_six_iter_lt {d : ℕ} (hd : d < 64) : ∀ j, (parityVec 6)^[j] d < 64
  | 0 => hd
  | j + 1 => by rw [Function.iterate_succ_apply']; exact parityVec_lt _ 6

/-- The cycles of `5`, `9` and `41` under `σ_k` are pairwise distinct. -/
theorem sigma_long_cycles_distinct {k : ℕ} (hk : 6 ≤ k) (m : ℕ) :
    (sigma k ^ m) (res k 5) ≠ res k 9 ∧ (sigma k ^ m) (res k 5) ≠ res k 41 ∧
      (sigma k ^ m) (res k 9) ≠ res k 41 := by
  have key : ∀ c d : ℕ, c < 64 → d < 64 → (∀ b < 4, (parityVec 6)^[b] d ≠ c) →
      (sigma k ^ m) (res k c) ≠ res k d := by
    intro c d hc hd hb h
    rw [sigma_pow_res_iff'] at h
    have h6 := (pow_dvd_pow 2 hk).trans h
    have h1 := Q_iter_dvd 6 m h6
    rw [Q_iter_Phi] at h1
    have h2 := parityVec_iter_dvd 6 m d
    have h3 : (2 : ℤ_[2]) ^ 6 ∣ (((parityVec 6)^[m] d : ℕ) : ℤ_[2]) - (c : ℕ) := by
      have := dvd_sub h2 h1
      convert this using 1; ring
    have hper : Function.IsPeriodicPt (parityVec 6) 4 d := parityVec_six_iter_four ⟨d, hd⟩
    rw [natCast_dvd_iff, show (2 : ℕ) ^ 6 = 64 from rfl, ← hper.iterate_mod_apply m,
      Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (parityVec_six_iter_lt hd _)] at h3
    exact hb (m % 4) (Nat.mod_lt _ (by norm_num)) h3
  exact ⟨key 5 9 (by norm_num) (by norm_num) (by decide +kernel),
    key 5 41 (by norm_num) (by norm_num) (by decide +kernel),
    key 9 41 (by norm_num) (by norm_num) (by decide +kernel)⟩

lemma Phi_iter_sub_dvd_two : ∀ (m : ℕ) (y : ℤ_[2]), (2 : ℤ_[2]) ∣ Φ^[m] y - y
  | 0, y => by simp
  | m + 1, y => by
    rw [Function.iterate_succ_apply']
    have h := Phi_topBits.dbl 0 0 (Φ^[m] y)
    simp only [pow_zero, one_mul, zero_add, pow_one, Qequiv_symm_zero, sub_zero] at h
    have := dvd_add h (Phi_iter_sub_dvd_two m y)
    rwa [sub_add_sub_cancel] at this

/-- `σ_k` preserves parity, so the odd residues are a union of cycles. -/
theorem sigma_pow_res_mod_two {k : ℕ} (hk : 1 ≤ k) (m x : ℕ) :
    ((sigma k ^ m) (res k x) : ℕ) % 2 = x % 2 := by
  have h1 : (2 : ℤ_[2]) ^ k ∣ (((sigma k ^ m) (res k x) : ℕ) : ℤ_[2]) -
      Φ^[m] ((x % 2 ^ k : ℕ) : ℤ_[2]) := sigma_pow_val_dvd k m (res k x)
  have h2 := Phi_iter_sub_dvd_two m ((x % 2 ^ k : ℕ) : ℤ_[2])
  have h3 : (2 : ℤ_[2]) ^ 1 ∣ (((sigma k ^ m) (res k x) : ℕ) : ℤ_[2]) -
      ((x % 2 ^ k : ℕ) : ℤ_[2]) := by
    have := dvd_add ((pow_dvd_pow 2 hk).trans h1) (by simpa using h2)
    rwa [sub_add_sub_cancel] at this
  rw [natCast_dvd_iff, pow_one, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))] at h3
  exact h3

/-- The classification by representatives, derived from the cycle lifting results.
Bernstein and Lagarias report finite-level counts in Table 2.2. For `k ≥ 6`, every odd
residue whose `σ_k`-cycle has the maximal length `2^(k-4)` lies on the cycle of `5`, `9` or
`41`. Together with `minimalPeriod_sigma_long`, `sigma_long_cycles_distinct` and
`sigma_pow_res_mod_two`, the odd residues mod `2^k` carry exactly three cycles of length
`2^(k-4)`. -/
theorem sigma_long_odd_cycles {k r : ℕ} (hk : 6 ≤ k) (hr : r % 2 = 1)
    (h : Function.minimalPeriod (sigma k) (res k r) = 2 ^ (k - 4)) :
    ∃ c ∈ ({5, 9, 41} : Finset ℕ), ∃ m, (sigma k ^ m) (res k c) = res k r := by
  have hnp : ¬ (2 : ℤ_[2]) ^ k ∣ Φ^[2 ^ (k - 5)] (r : ℤ_[2]) - r := by
    intro hd
    have hp : Function.IsPeriodicPt (sigma k) (2 ^ (k - 5)) (res k r) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [Equiv.Perm.iterate_eq_pow, sigma_pow_res_iff']
      exact hd
    have hle := Nat.le_of_dvd (by positivity) (Function.isPeriodicPt_iff_minimalPeriod_dvd.1 hp)
    rw [h, show k - 4 = (k - 5) + 1 by omega, pow_succ] at hle
    have hpos : 0 < 2 ^ (k - 5) := by positivity
    generalize 2 ^ (k - 5) = P at hle hpos
    omega
  have conv : ∀ c m : ℕ, (2 : ℤ_[2]) ^ k ∣ (r : ℤ_[2]) - Φ^[m] (c : ℤ_[2]) →
      (sigma k ^ m) (res k c) = res k r := by
    intro c m hm
    rw [sigma_pow_res_iff', ← neg_sub]
    exact (dvd_neg).2 hm
  rcases long_odd_cases k hk r (not_two_dvd_natCast hr) hnp with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨5, by simp, m, conv 5 m hm⟩
  · exact ⟨9, by simp, m, conv 9 m hm⟩
  · exact ⟨41, by simp, m, conv 41 m hm⟩

end Collatz.ConjugacyOrder

/-! ## Axioms -/
