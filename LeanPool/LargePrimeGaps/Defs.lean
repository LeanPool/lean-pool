/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Algebra.BigOperators.Associated

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Definitions

The objects that occur in the statements of the paper, *Gaps between integers with a large prime
factor*. Throughout, `log` is `Real.log` and `log₂ = log ∘ log`.

* `superfactorial d = sf(d) = ∏_{j ≤ d} j!`.
* `largestPrimeFactor n = P(n)`, the largest prime factor of `n` (`0` for `n ≤ 1`, where the paper
  has `P(1) = 1`; no statement depends on this value).
* `runLargestPrime x h = P(x (x+1) ⋯ (x+h-1))`, the function of Theorem 1.1.
* `blockLargestPrime m l = P(B)` for the block `B = (m - l, m]`, the function of Theorem A.
* `runLargestPrimeWithPower j u k = P_j(u, k)`, the function of Sander's theorem (Theorem 5.2).
* `bigFactorSeq k i = n_{i+1}` (the positive integers with a prime factor `> k`, indexed from
  `0`), `shoreyGap k = f_Sh(k)` and `erdosGap k = f_E(k)`, Shorey's and Erdős's gap functions
  (§1.1). Both are valued in `ℕ∞`, so that an unbounded supremum is `⊤` and a bound
  `shoreyGap k ≠ ⊤ ∧ …` is honest.
* `logRatio`, `logLogRatio`, `nodeCount`, `lambdaParam`, `exponentCutoff`: the quantities `K`,
  `β`, `N`, `Λ`, `J*` of Theorem A.

The second half of the file collects elementary properties of these functions.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real

/-! ### Superfactorial -/

/-- The superfactorial, `sf(d) = ∏_{j ≤ d} j!` in the paper (§1.5). -/
def superfactorial (d : ℕ) : ℕ := ∏ j ∈ Finset.range (d + 1), j.factorial

/-- `sf(d) > 0`. -/
theorem superfactorial_pos (d : ℕ) : 0 < superfactorial d :=
  Finset.prod_pos fun j _ => j.factorial_pos

/-- `sf(d + 1) = sf(d) (d + 1)!`. -/
theorem superfactorial_succ (d : ℕ) :
    superfactorial (d + 1) = superfactorial d * (d + 1).factorial := by
  simp only [superfactorial]
  rw [prod_range_succ]

/-- `sf(d) = sf(d - 1) d!`. -/
theorem superfactorial_eq_pred_mul (d : ℕ) :
    superfactorial d = superfactorial (d - 1) * d.factorial := by
  rcases d with _ | d
  · simp [superfactorial]
  · rw [superfactorial_succ]
    simp

/-! ### Largest prime factors (paper, §1.2) -/

/-- The largest prime factor of `n` (`0` if there is none); `P(n)` in the paper. -/
noncomputable def largestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The largest prime factor of the run `x (x+1) ⋯ (x+h-1)`; `P(x, h)` in the paper. -/
noncomputable def runLargestPrime (x h : ℕ) : ℕ := largestPrimeFactor (∏ i ∈ range h, (x + i))

/-- The largest prime factor of `∏_{b ∈ B} b` for the block `B = (m - l, m]` of the `l`
integers ending at `m` (`0` if there is none); `P(B)` in the paper (§1.2 before Theorem A). -/
noncomputable def blockLargestPrime (m l : ℕ) : ℕ := largestPrimeFactor (∏ b ∈ Ioc (m - l) m, b)

/-- The largest prime `p` such that `p ^ j` divides one of `u, u+1, …, u+k` (`0` if there is
none); Sander's `P_j(u, k)` in the paper (Theorem 5.2). -/
noncomputable def runLargestPrimeWithPower (j u k : ℕ) : ℕ :=
  ((range (k + 1)).biUnion fun i => (u + i).primeFactors.filter fun p => p ^ j ∣ u + i).sup id

/-! ### The gap functions (paper, §1.1) -/

/-- `n` is a positive integer with a prime factor `> k` (the integers `n_i` of the paper). -/
def HasPrimeFactorAbove (k n : ℕ) : Prop := 0 < n ∧ ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n

/-- The positive integers with a prime factor `> k`, in increasing order, indexed from `0`:
`bigFactorSeq k i` is `n_{i+1}` in the paper. -/
noncomputable def bigFactorSeq (k : ℕ) : ℕ → ℕ := Nat.nth (HasPrimeFactorAbove k)

/-- **Shorey's gap function**, `f_Sh(k)` in the paper: `max_{i ≥ 1} (n_{i+1} - n_i)`, as a
supremum in `ℕ∞` (`⊤` if the gaps are unbounded). -/
noncomputable def shoreyGap (k : ℕ) : ℕ∞ :=
  ⨆ i : ℕ, ((bigFactorSeq k (i + 1) - bigFactorSeq k i : ℕ) : ℕ∞)

/-- **Erdős's gap function**, `f_E(k)` in the paper: the least `f` such that any `f` consecutive
integers, each greater than `k`, have a product with a prime factor `> k`; as an infimum in
`ℕ∞` (`⊤` if there is no such `f`). -/
noncomputable def erdosGap (k : ℕ) : ℕ∞ :=
  ⨅ (f : ℕ) (_ : ∀ x : ℕ, k < x → ∃ i < f, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ x + i), (f : ℕ∞)

/-! ### The quantities of Theorem A (paper, Theorem A) -/

/-- `K` in the paper: `log m / log l`. -/
noncomputable def logRatio (m l : ℕ) : ℝ := log m / log l

/-- `β` in the paper: `log₂ m / log l`. -/
noncomputable def logLogRatio (m l : ℕ) : ℝ := log (log m) / log l

/-- `N` in the paper, the number of nodes: `⌊log m / (1 + (1 + 2β) log l)⌋`. -/
noncomputable def nodeCount (m l : ℕ) : ℕ := ⌊log m / (1 + (1 + 2 * logLogRatio m l) * log l)⌋₊

/-- `Λ` in the paper: `log (2 e² log m / ε)`. -/
noncomputable def lambdaParam (m : ℕ) (ε : ℝ) : ℝ := log (2 * exp 2 * log m / ε)

/-- `J*` in the paper, the cutoff for the exponents `κ`:
`⌈s + 2 + 2K log (2K) / log l + ((2K²Λ + 4) / log l) ^ (1/2)⌉`, `s = K - N`. -/
noncomputable def exponentCutoff (m l : ℕ) (ε : ℝ) : ℕ :=
  ⌈(logRatio m l - nodeCount m l) + 2 + 2 * logRatio m l * log (2 * logRatio m l) / log l +
    √((2 * logRatio m l ^ 2 * lambdaParam m ε + 4) / log l)⌉₊

/-! ### Elementary properties of `P(n)`, `P(x, h)` and the gap functions -/

/-- A prime factor of `n ≠ 0` is at most `P(n)`. -/
theorem le_largestPrimeFactor {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) :
    p ≤ largestPrimeFactor n :=
  le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

/-- `x (x + 1) ⋯ (x + h - 1) ≠ 0` for `x ≥ 1`. -/
theorem prod_add_ne_zero {x : ℕ} (hx : 1 ≤ x) (h : ℕ) : ∏ i ∈ range h, (x + i) ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => by omega

/-- A prime dividing an element of the block is at most `P(x, h)`. -/
theorem le_runLargestPrime {p x h i : ℕ} (hx : 1 ≤ x) (hp : p.Prime) (hi : i < h)
    (hpi : p ∣ x + i) :
    p ≤ runLargestPrime x h :=
  le_largestPrimeFactor hp (hpi.trans (dvd_prod_of_mem _ (mem_range.2 hi))) (prod_add_ne_zero hx h)

/-- If `P(n) > 0`, then `P(n)` is a prime factor of `n`. -/
theorem largestPrimeFactor_prime_dvd {n : ℕ} (hn : 0 < largestPrimeFactor n) :
    (largestPrimeFactor n).Prime ∧ largestPrimeFactor n ∣ n := by
  have hne : n.primeFactors.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    simp [largestPrimeFactor, he] at hn
  obtain ⟨p, hp, hpeq⟩ := exists_mem_eq_sup _ hne id
  rw [Nat.mem_primeFactors] at hp
  have : largestPrimeFactor n = p := hpeq
  rw [this]
  exact ⟨hp.1, hp.2.1⟩

/-- If `P(x, h) > k`, some element of the block has a prime factor `> k`. -/
theorem exists_prime_of_lt_runLargestPrime {x h k : ℕ} (hk : k < runLargestPrime x h) :
    ∃ i < h, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ x + i := by
  obtain ⟨hp, hpd⟩ := largestPrimeFactor_prime_dvd (show 0 < runLargestPrime x h by omega)
  obtain ⟨i, hi, hpi⟩ := hp.prime.exists_mem_finset_dvd hpd
  exact ⟨i, mem_range.1 hi, runLargestPrime x h, hp, hk, hpi⟩

/-- Infinitely many positive integers have a prime factor `> k`. -/
theorem hasPrimeFactorAbove_infinite (k : ℕ) : (Set.ofPred (HasPrimeFactorAbove k)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (k + 1)
  refine ⟨q * (a + 1), ⟨Nat.mul_pos hq.pos a.succ_pos, q, hq, by omega, dvd_mul_right _ _⟩, ?_⟩
  nlinarith [hq.two_le]

/-- If every `f` consecutive integers `> k` contain a multiple of a prime `> k`, then
`f_Sh(k) ≤ f` (paper: take `x = n_i + 1`). -/
theorem shoreyGap_le {k f : ℕ}
    (hf : ∀ x : ℕ, k < x → ∃ i < f, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ x + i) : shoreyGap k ≤ f := by
  have hinf := hasPrimeFactorAbove_infinite k
  refine iSup_le fun i => ?_
  unfold bigFactorSeq
  obtain ⟨ha0, q, hq, hkq, hqa⟩ := Nat.nth_mem_of_infinite hinf i
  have hka : k < Nat.nth (HasPrimeFactorAbove k) i := lt_of_lt_of_le hkq (Nat.le_of_dvd ha0 hqa)
  obtain ⟨j, hj, p, hp, hkp, hpj⟩ := hf (Nat.nth (HasPrimeFactorAbove k) i + 1) (by omega)
  have hmem : HasPrimeFactorAbove k (Nat.nth (HasPrimeFactorAbove k) i + 1 + j) :=
      ⟨by omega, p, hp, hkp, hpj⟩
  have hle : Nat.nth (HasPrimeFactorAbove k) (i + 1) ≤
      Nat.nth (HasPrimeFactorAbove k) i + 1 + j := by
    by_contra hcon
    have := Nat.le_nth_of_lt_nth_succ (not_le.1 hcon) hmem
    omega
  exact_mod_cast
      (by omega : Nat.nth (HasPrimeFactorAbove k) (i + 1) - Nat.nth (HasPrimeFactorAbove k) i ≤ f)

/-- If every `f` consecutive integers `> k` contain a multiple of a prime `> k`, then
`f_E(k) ≤ f`. -/
theorem erdosGap_le {k f : ℕ}
    (hf : ∀ x : ℕ, k < x → ∃ i < f, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ x + i) : erdosGap k ≤ f :=
  iInf₂_le f hf

/-- `P_j(x, h - 1) ≤ P(x, h)`: Sander's block `x, …, x + (h-1)` is ours. -/
theorem runLargestPrimeWithPower_le_runLargestPrime {j x h : ℕ} (hx : 1 ≤ x) (hh : 1 ≤ h) :
    runLargestPrimeWithPower j x (h - 1) ≤ runLargestPrime x h := by
  refine Finset.sup_le fun p hp => ?_
  simp only [mem_biUnion, mem_range, mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨i, hi, ⟨hp, hpi, -⟩, -⟩ := hp
  exact le_runLargestPrime hx hp (by omega) hpi

/-- The block of `ST76` with `n = x - 1` is ours. -/
theorem prod_Icc_sub_one_add_eq {x : ℕ} (hx : 1 ≤ x) (h : ℕ) :
    ∏ i ∈ Icc 1 h, (x - 1 + i) = ∏ i ∈ range h, (x + i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]
    congr 1
    omega

/-- `blockLargestPrime (x + h - 1) h = P(x, h)`. -/
theorem blockLargestPrime_eq_runLargestPrime {x : ℕ} (hx : 1 ≤ x) (h : ℕ) :
    blockLargestPrime (x + h - 1) h = runLargestPrime x h := by
  have hI : Ioc (x + h - 1 - h) (x + h - 1) = Ico x (x + h) := by
    ext b
    simp only [mem_Ioc, mem_Ico]
    omega
  unfold blockLargestPrime runLargestPrime largestPrimeFactor
  rw [hI, prod_Ico_eq_prod_range, show x + h - x = h by omega]

/-- `x (x+1) ⋯ n = k! C(n, k)` for `x = n - k + 1`. -/
theorem prod_eq_factorial_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    ∏ i ∈ range k, (n - k + 1 + i) = k.factorial * n.choose k := by
  rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hkn]

end LargePrimeGaps
