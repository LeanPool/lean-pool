/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Data.Nat.GCD.BigOperators

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
public import LeanPool.LargePrimeGaps.Defs

/-!
# Lemma 2.1(a): prime powers dividing a block

For integers `l ≤ m`, the block `B = (m - l, m]` and `κ ≥ 1`, the paper puts
`P_κ = {p > l prime : p ^ κ ∣ b for some b ∈ B}` (`PowDvdBlock`) and `N_κ^{≤ Y} = #(P_κ ∩ (l, Y])`
(`powDvdBlockCount`).

* `powDvdBlock_iff`: `p ∈ P_κ ↔ m mod p ^ κ < l` (Lemma 2.1(a), second equivalence).
* `prime_pow_dvd_choose_iff`: for a prime `p > l` and `κ ≥ 1`, `p ^ κ ∣ C(m, l)` iff `p ^ κ`
  divides an element of the block (Lemma 2.1(a), first equivalence).

The remaining statements of Lemma 2.1 (`v_p = #{κ : p ∈ P_κ}`, `κ < K`, and part (b)) are proved
inside `mass_inequality` (`Section2/Mass.lean`), where they are used.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real

/-- `p ∈ P_κ` in the paper: a prime `p > l` whose `κ`-th power divides an element of
`(m - l, m]`. -/
def PowDvdBlock (m l κ p : ℕ) : Prop := p.Prime ∧ l < p ∧ ∃ b ∈ Ioc (m - l) m, p ^ κ ∣ b

/-- `P_κ` membership is decidable. -/
instance (m l κ p : ℕ) : Decidable (PowDvdBlock m l κ p) := by unfold PowDvdBlock; infer_instance

/-- `N_κ^{≤ Y}` in the paper: the number of `p ∈ P_κ` with `p ≤ Y`, that is `#(P_κ ∩ (l, Y])`. -/
noncomputable def powDvdBlockCount (m l κ : ℕ) (Y : ℝ) : ℕ :=
  ((Iic ⌊Y⌋₊).filter (PowDvdBlock m l κ)).card

/-- **Lemma 2.1(a)**: for `l ≤ m`, `p ^ κ` divides an element of `(m - l, m]` iff
`m mod p ^ κ < l`. -/
theorem exists_dvd_block_iff {m l q : ℕ} (hlm : l ≤ m) :
    (∃ b ∈ Ioc (m - l) m, q ∣ b) ↔ m % q < l := by
  constructor
  · rintro ⟨b, hb, ⟨c, rfl⟩⟩
    rw [mem_Ioc] at hb
    have h : m = q * c + (m - q * c) := by omega
    rw [h, Nat.mul_add_mod]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · intro h
    have hle : m % q ≤ m := Nat.mod_le _ _
    exact ⟨m - m % q, mem_Ioc.2 ⟨by omega, by omega⟩, Nat.dvd_sub_mod m⟩

/-- **Lemma 2.1(a)**, second equivalence: `p ∈ P_κ ↔ p > l` prime and `m mod p ^ κ < l`. -/
theorem powDvdBlock_iff {m l κ p : ℕ} (hlm : l ≤ m) :
    PowDvdBlock m l κ p ↔ p.Prime ∧ l < p ∧ m % p ^ κ < l := by
  rw [PowDvdBlock, exists_dvd_block_iff hlm]

/-- If a prime power divides a product and the prime divides at most one factor, the prime power
divides one factor. -/
theorem exists_pow_dvd_of_pow_dvd_prod {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (g : ι → ℕ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, p ∣ g i → p ∣ g j → i = j) → p ^ k ∣ ∏ i ∈ s, g i →
      ∃ i ∈ s, p ^ k ∣ g i := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    rw [prod_empty, Nat.dvd_one] at h
    exact absurd h (Nat.one_lt_pow (by omega) hp.one_lt).ne'
  | insert a s ha ih =>
    intro huniq h
    rw [prod_insert ha] at h
    by_cases hpa : p ∣ g a
    · have hcop : Nat.Coprime (p ^ k) (∏ i ∈ s, g i) := by
        refine Nat.Coprime.pow_left k (Nat.coprime_prod_right_iff.2 fun j hj => ?_)
        refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hpj => ?_
        have := huniq a (mem_insert_self a s) j (mem_insert_of_mem hj) hpa hpj
        exact ha (this ▸ hj)
      exact ⟨a, mem_insert_self a s, hcop.dvd_of_dvd_mul_right h⟩
    · have hcop : Nat.Coprime (p ^ k) (g a) :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)
      obtain ⟨i, hi, hdvd⟩ := ih (fun i hi j hj => huniq i (mem_insert_of_mem hi) j
        (mem_insert_of_mem hj)) (hcop.dvd_of_dvd_mul_left h)
      exact ⟨i, mem_insert_of_mem hi, hdvd⟩

/-- **Prime powers of the binomial are prime powers of entries.** For a prime `p > l`, `k ≥ 1`
and `l ≤ m`: `p ^ k ∣ C(m, l)` iff `p ^ k` divides one of `m, m - 1, …, m - l + 1`. -/
theorem prime_pow_dvd_choose_iff {m l p k : ℕ} (hp : p.Prime) (hl : l < p) (hlm : l ≤ m)
    (hk : 1 ≤ k) : p ^ k ∣ m.choose l ↔ ∃ i < l, p ^ k ∣ m - i := by
  have hcop : Nat.Coprime (p ^ k) l.factorial :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
      absurd ((Nat.Prime.dvd_factorial hp).1 h) (by omega))
  have hdesc : m.descFactorial l = ∏ i ∈ range l, (m - i) := Nat.descFactorial_eq_prod_range m l
  have hfc : m.descFactorial l = l.factorial * m.choose l :=
    Nat.descFactorial_eq_factorial_mul_choose m l
  constructor
  · intro h
    have h1 : p ^ k ∣ ∏ i ∈ range l, (m - i) := by
      rw [← hdesc, hfc]
      exact Dvd.dvd.mul_left h _
    obtain ⟨i, hi, hdvd⟩ := exists_pow_dvd_of_pow_dvd_prod hp hk (fun i => m - i) (range l)
      (fun i hi j hj hpi hpj => by
        rw [mem_range] at hi hj
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have h2 : p ∣ (m - i) - (m - j) := Nat.dvd_sub hpi hpj
          have h3 : (m - i) - (m - j) = j - i := by omega
          rw [h3] at h2
          exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
        · have h2 : p ∣ (m - j) - (m - i) := Nat.dvd_sub hpj hpi
          have h3 : (m - j) - (m - i) = i - j := by omega
          rw [h3] at h2
          exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)) h1
    exact ⟨i, mem_range.1 hi, hdvd⟩
  · rintro ⟨i, hi, hdvd⟩
    have h1 : p ^ k ∣ l.factorial * m.choose l := by
      rw [← hfc, hdesc]
      exact hdvd.trans (dvd_prod_of_mem (fun i => m - i) (mem_range.2 hi))
    exact hcop.dvd_of_dvd_mul_left h1

end LargePrimeGaps
