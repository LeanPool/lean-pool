/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.GrassmannSupport.Definitions
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Lemma

/-!
# Arithmetic of Gaussian binomial coefficients

Natural-number identities for the recursively defined Gaussian binomial coefficient
`gaussBinom q a b` and the subspace-intersection counts `tailCount q n k d r s`:

* `gaussBinom_zero_right`, `gaussBinom_succ_succ`, `gaussBinom_eq_zero_of_lt`, `gaussBinom_pos` —
  basic recursion and support properties;
* `gaussBinom_absorption` — the Gaussian absorption identity
  `(q^b - 1) · [a choose b]_q = (q^a - 1) · [a - 1 choose b - 1]_q`;
* `gaussBinom_mul_prod` — the basis-counting product identity
  `[a choose b]_q · ∏_{i<b} (q^b - q^i) = ∏_{i<b} (q^a - q^i)`;
* `tailCount` and `tailCount_diag_pos` — the closed-form count `C_{r, s}` and positivity on
  the diagonal `r = s`.
-/

@[expose] public section

namespace GrassmannMinSupport

/-! ## Basic Recursion and Support -/

/-- `[a choose 0]_q = 1`. -/
theorem gaussBinom_zero_right (q a : ℕ) : gaussBinom q a 0 = 1 := by
  cases a <;> rfl

/-- The `q`-Pascal recursion `[a + 1 choose b + 1]_q = [a choose b]_q + q^(b + 1) [a choose b +
  1]_q`. -/
theorem gaussBinom_succ_succ (q a b : ℕ) :
    gaussBinom q (a + 1) (b + 1) = gaussBinom q a b + q ^ (b + 1) * gaussBinom q a (b + 1) :=
  rfl

/-- `[a choose b]_q = 0` when `b > a`. -/
theorem gaussBinom_eq_zero_of_lt {q a b : ℕ} (h : a < b) : gaussBinom q a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ b =>
      have hb : a < b := Nat.lt_of_succ_lt_succ h
      have hb1 : a < b + 1 := Nat.lt_succ_of_lt hb
      rw [gaussBinom_succ_succ, ih hb, ih hb1]
      simp

/-- `[a choose a]_q = 1`. -/
theorem gaussBinom_self (q a : ℕ) : gaussBinom q a a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [gaussBinom_succ_succ, ih, gaussBinom_eq_zero_of_lt (Nat.lt_succ_self a)]
    simp

/-- `[a choose b]_q > 0` whenever `b ≤ a`. -/
theorem gaussBinom_pos (q : ℕ) {a b : ℕ} (h : b ≤ a) : 0 < gaussBinom q a b := by
  induction a generalizing b with
  | zero =>
    have hb : b = 0 := Nat.eq_zero_of_le_zero h
    subst hb
    simp [gaussBinom_zero_right]
  | succ a ih =>
    cases b with
    | zero => simp [gaussBinom_zero_right]
    | succ b =>
      rw [gaussBinom_succ_succ]
      have hpos : 0 < gaussBinom q a b := ih (Nat.le_of_succ_le_succ h)
      omega

/-! ## `q`-Integers, Normalization, Absorption, and Basis-Counting Product -/

/-- The `q`-integer `[m]_q = ∑_{j < m} q^j`. -/
private def qNat (q m : ℕ) : ℕ :=
  (Finset.range m).sum (fun j => q ^ j)

private lemma qNat_pos (q m : ℕ) (hm : 1 ≤ m) : 0 < qNat q m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [qNat, Finset.sum_range_succ']
    simp

private lemma qNat_add (q a b : ℕ) :
    qNat q (a + b) = qNat q a + q ^ a * qNat q b := by
  induction b with
  | zero => simp [qNat]
  | succ b ih =>
    have hq1 : qNat q (a + (b + 1)) = qNat q (a + b) + q ^ (a + b) := by
      rw [← Nat.add_assoc]
      exact Finset.sum_range_succ (fun j => q ^ j) (a + b)
    have hq2 : qNat q (b + 1) = qNat q b + q ^ b :=
      Finset.sum_range_succ (fun j => q ^ j) b
    rw [hq1, ih, hq2, pow_add]
    ring

private lemma qNat_mul_pred (q m : ℕ) (hq : 1 ≤ q) :
    (q - 1) * qNat q m = q ^ m - 1 := by
  induction m with
  | zero => simp [qNat]
  | succ m ih =>
    have hq1 : qNat q (m + 1) = qNat q m + q ^ m := Finset.sum_range_succ (fun j => q ^ j) m
    have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hqm1 : q ^ m ≤ q ^ (m + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [hq1, mul_add, ih, Nat.sub_mul, one_mul, ← pow_succ']
    omega

private lemma prod_qNat_eq_zero_of_lt {q a b : ℕ} (h : a < b) :
    (Finset.range b).prod (fun i => qNat q (a - i)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
  simp [qNat]

private lemma gaussBinom_mul_qNat_prod (q a b : ℕ) :
    gaussBinom q a b * (Finset.range b).prod (fun i => qNat q (i + 1)) =
      (Finset.range b).prod (fun i => qNat q (a - i)) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [gaussBinom_zero_right]
    | succ b =>
      rw [gaussBinom_eq_zero_of_lt (Nat.succ_pos b), prod_qNat_eq_zero_of_lt (Nat.succ_pos b)]
      simp
  | succ a ih =>
    cases b with
    | zero => simp [gaussBinom_zero_right]
    | succ b =>
      by_cases hba : b ≤ a
      · have h1 :
            (Finset.range (b + 1)).prod (fun i => qNat q (i + 1)) =
              (Finset.range b).prod (fun i => qNat q (i + 1)) * qNat q (b + 1) :=
          Finset.prod_range_succ _ b
        have h2 :
            (Finset.range (b + 1)).prod (fun i => qNat q (a + 1 - i)) =
              qNat q (a + 1) * (Finset.range b).prod (fun i => qNat q (a - i)) := by
          rw [Finset.prod_range_succ']
          simp [Nat.succ_sub_succ_eq_sub, mul_comm]
        have h3 :
            (Finset.range (b + 1)).prod (fun i => qNat q (a - i)) =
              (Finset.range b).prod (fun i => qNat q (a - i)) * qNat q (a - b) :=
          Finset.prod_range_succ _ b
        have hadd : (b + 1) + (a - b) = a + 1 := by omega
        calc
          gaussBinom q (a + 1) (b + 1) * (Finset.range (b + 1)).prod (fun i => qNat q (i + 1))
              = gaussBinom q a b * (Finset.range (b + 1)).prod (fun i => qNat q (i + 1)) +
                  q ^ (b + 1) * (gaussBinom q a (b + 1) *
                    (Finset.range (b + 1)).prod (fun i => qNat q (i + 1))) := by
                rw [gaussBinom_succ_succ]
                ring
          _ = (gaussBinom q a b * (Finset.range b).prod (fun i => qNat q (i + 1))) * qNat q
            (b + 1) +
                q ^ (b + 1) * (Finset.range (b + 1)).prod (fun i => qNat q (a - i)) := by
                rw [ih (b + 1), h1]
                ring
          _ = (Finset.range b).prod (fun i => qNat q (a - i)) * qNat q (b + 1) +
                q ^ (b + 1) * ((Finset.range b).prod (fun i => qNat q (a - i)) * qNat q (a - b))
                  := by
                rw [ih b, h3]
          _ = (Finset.range b).prod (fun i => qNat q (a - i)) *
                (qNat q (b + 1) + q ^ (b + 1) * qNat q (a - b)) := by
                ring
          _ = (Finset.range b).prod (fun i => qNat q (a - i)) * qNat q (a + 1) := by
                rw [← qNat_add, hadd]
          _ = (Finset.range (b + 1)).prod (fun i => qNat q (a + 1 - i)) := by
                rw [h2, mul_comm]
      · have hlt : a + 1 < b + 1 := by omega
        rw [gaussBinom_eq_zero_of_lt hlt, prod_qNat_eq_zero_of_lt hlt]
        simp

/-- Gaussian absorption identity:
`(q ^ b - 1) * [a choose b]_q = (q ^ a - 1) * [a - 1 choose b - 1]_q` for `1 ≤ q` and `1 ≤ b ≤
  a`. -/
theorem gaussBinom_absorption {q : ℕ} (hq : 1 ≤ q) {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (q ^ b - 1) * gaussBinom q a b = (q ^ a - 1) * gaussBinom q (a - 1) (b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hP_pos : 0 < (Finset.range b').prod (fun i => qNat q (i + 1)) := by
    clear hb hba
    induction b' with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact Nat.mul_pos ih (qNat_pos q (k + 1) (by omega))
  have hqNat_eq : qNat q (b' + 1) * gaussBinom q (a' + 1) (b' + 1) =
      qNat q (a' + 1) * gaussBinom q a' b' := by
    apply Nat.eq_of_mul_eq_mul_right hP_pos
    calc
      qNat q (b' + 1) * gaussBinom q (a' + 1) (b' + 1) *
          (Finset.range b').prod (fun i => qNat q (i + 1))
          = gaussBinom q (a' + 1) (b' + 1) *
              ((Finset.range b').prod (fun i => qNat q (i + 1)) * qNat q (b' + 1)) := by ring
      _ = gaussBinom q (a' + 1) (b' + 1) *
              (Finset.range (b' + 1)).prod (fun i => qNat q (i + 1)) := by
            rw [← Finset.prod_range_succ]
      _ = (Finset.range (b' + 1)).prod (fun i => qNat q (a' + 1 - i)) :=
            gaussBinom_mul_qNat_prod q (a' + 1) (b' + 1)
      _ = qNat q (a' + 1) * (Finset.range b').prod (fun i => qNat q (a' - i)) := by
            rw [Finset.prod_range_succ']
            simp [Nat.succ_sub_succ_eq_sub, mul_comm]
      _ = qNat q (a' + 1) * (gaussBinom q a' b' *
              (Finset.range b').prod (fun i => qNat q (i + 1))) := by
            rw [gaussBinom_mul_qNat_prod]
      _ = qNat q (a' + 1) * gaussBinom q a' b' *
              (Finset.range b').prod (fun i => qNat q (i + 1)) := by ring
  calc
    (q ^ (b' + 1) - 1) * gaussBinom q (a' + 1) (b' + 1)
        = (q - 1) * (qNat q (b' + 1) * gaussBinom q (a' + 1) (b' + 1)) := by
          rw [← qNat_mul_pred q (b' + 1) hq, mul_assoc]
    _ = (q - 1) * (qNat q (a' + 1) * gaussBinom q a' b') := by rw [hqNat_eq]
    _ = (q ^ (a' + 1) - 1) * gaussBinom q a' b' := by
          rw [← mul_assoc, qNat_mul_pred q (a' + 1) hq]

private lemma prod_pow_sub_pow {q c b : ℕ} (hq : 1 ≤ q) (hbc : b ≤ c) :
    (Finset.range b).prod (fun i => q ^ c - q ^ i) =
      (Finset.range b).prod (fun i => q ^ i * (q - 1)) *
        (Finset.range b).prod (fun i => qNat q (c - i)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hic : i ≤ c := le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hbc)
  rw [mul_assoc, qNat_mul_pred q (c - i) hq, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
    Nat.add_sub_cancel' hic]

/-- Basis-counting product identity:
`[a choose b]_q · ∏_{i < b} (q^b - q^i) = ∏_{i < b} (q^a - q^i)` for `1 ≤ q` and `b ≤ a`. -/
theorem gaussBinom_mul_prod {q : ℕ} (hq : 1 ≤ q) {a b : ℕ} (hb : b ≤ a) :
    gaussBinom q a b * (Finset.range b).prod (fun i => q ^ b - q ^ i) =
      (Finset.range b).prod (fun i => q ^ a - q ^ i) := by
  have hrefl :
      (Finset.range b).prod (fun i => qNat q (b - i)) =
        (Finset.range b).prod (fun i => qNat q (i + 1)) := by
    clear hb
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.prod_range_succ', Finset.prod_range_succ]
      simp [Nat.succ_sub_succ_eq_sub, ih]
  rw [prod_pow_sub_pow hq le_rfl, prod_pow_sub_pow hq hb, hrefl]
  calc
    gaussBinom q a b *
        ((Finset.range b).prod (fun i => q ^ i * (q - 1)) *
          (Finset.range b).prod (fun i => qNat q (i + 1)))
        = (Finset.range b).prod (fun i => q ^ i * (q - 1)) *
            (gaussBinom q a b * (Finset.range b).prod (fun i => qNat q (i + 1))) := by ring
    _ = (Finset.range b).prod (fun i => q ^ i * (q - 1)) *
            (Finset.range b).prod (fun i => qNat q (a - i)) := by
          rw [gaussBinom_mul_qNat_prod]

/-! ## Closed-Form Subspace-Intersection Count -/

/-- The closed-form count `C_{r, s}`: the number of `k`-subspaces `Y` of `𝔽_q^n` containing a
fixed `d`-subspace `A` with `dim (X ∩ Y) = s`, where `X` is a fixed `k`-subspace with
`dim (A ∩ X) = r`. It vanishes unless `r ≤ s ≤ (k - d) + r`. -/
def tailCount (q n k d r s : ℕ) : ℕ :=
  if r ≤ s ∧ s ≤ k - d + r then
    q ^ ((k - s) * (k - d + r - s)) * gaussBinom q (k - r) (s - r) *
      gaussBinom q (n - k - d + r) (k - d + r - s)
  else 0

/-- The diagonal entry `C_{r, r}` is strictly positive whenever `1 ≤ q`, `2 * k ≤ n`, `d ≤ k`. -/
theorem tailCount_diag_pos {q n k d r : ℕ} (hq : 1 ≤ q) (hn : 2 * k ≤ n) (hd : d ≤ k) :
    0 < tailCount q n k d r r := by
  have hcond : r ≤ r ∧ r ≤ k - d + r := ⟨le_rfl, Nat.le_add_left r (k - d)⟩
  simp only [tailCount, hcond, and_self, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel,
    gaussBinom_zero_right, mul_one]
  have h1 : 0 < q ^ ((k - r) * (k - d)) := Nat.pow_pos (by omega)
  have h2 : 0 < gaussBinom q (n - k - d + r) (k - d) := gaussBinom_pos q (by omega)
  exact Nat.mul_pos h1 h2

end GrassmannMinSupport
