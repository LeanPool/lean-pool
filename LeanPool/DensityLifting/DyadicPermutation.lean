/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.DensityLifting.Defs
public import LeanPool.DensityLifting.WeakDLI
public import LeanPool.DensityLifting.ContinuumEmbedding

/-!
# DyadicPermutation: Disproof of Problem 3.26 via Permutation of `{2^m : m ≥ 1}`

This module formalizes the dyadic permutation and the uncountability conclusion
in Theorem 2 of [Le’s research note]. The construction answers [Problem 3.26] of Das, Ghosh,
and Aziz, using Le’s growth characterization and Cantor-series injection.

## Contents
- The ratio permutation `sigma : ℕ → ℕ` on `ℕ≥1`:
  `σ(3j + 1) = 2j + 1`, `σ(3j + 2) = 4j + 2`, `σ(3j + 3) = 4j + 4`,
  inducing a bijection `n ↦ dyadicQ n = 2^(σ(n))` from `{n ≥ 1}` onto `{2^m : m ≥ 1}`
  (`sigma_bijOn`, `dyadicQ_bijOn`).
- Construction of `dyadicSeq : ArithmeticSequence` with ratios `dyadicQ`.
- Proof of uniform 2-step exponential growth `2 * N_k < N_{k+2}` for all `k`
  (`two_mul_blockStart_lt_add_two`), yielding `¬ WeaklyDLI dyadicSeq` by Theorem 1(1).
- Proof that `D = {3j : j ∈ ℕ}` is infinite, `q`-divergent, and satisfies
  `w_k / N_{k+1} → 0` along `D` (`dyadicSeq_hasDensityZero_triples`), yielding
  an explicit continuum embedding into `t^s_{(d_n)}(𝕋) ∩ t_{(a_k)}(𝕋)` and
  `¬ Countable {x // x ∈ StatisticallyCharacterized dyadicSeq}` by Theorem 1(2)–(3).

[Le’s research note]: https://github.com/linh-math-proofs/das-ghosh-aziz-2501-13626-q326/blob/0cb712a6b386d5cb1a8cdd29a1b706413676c2e7/RESEARCH_NOTE.pdf
[Problem 3.26]: https://arxiv.org/html/2501.13626v2#S3.SS3
-/

@[expose] public section

namespace DasGhoshAziz2501Q326

open scoped BigOperators

/-! ## Permutation `σ : ℕ≥1 → ℕ≥1` and Ratios `q_n = 2^{σ(n)}` -/

/-- The exponent permutation `σ` on `ℕ≥1` (with unused `σ 0 = 0`):
- `σ(3j + 1) = 2j + 1`
- `σ(3j + 2) = 4j + 2`
- `σ(3j + 3) = 4j + 4` -/
def sigma (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 =>
    let j := k / 3
    match k % 3 with
    | 0 => 2 * j + 1
    | 1 => 4 * j + 2
    | _ => 4 * j + 4

/-- Explicit inverse of `σ` on `ℕ≥1` (with unused `0 ↦ 0`):
- odd `2j + 1 ↦ 3j + 1`
- `4j + 2 ↦ 3j + 2`
- `4j + 4 ↦ 3j + 3` -/
def sigmaInv (m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m' + 1 =>
    if m % 2 = 1 then
      3 * (m' / 2) + 1
    else if m % 4 = 2 then
      3 * (m / 4) + 2
    else
      3 * (m / 4 - 1) + 3

theorem sigma_three_mul_add_one (j : ℕ) : sigma (3 * j + 1) = 2 * j + 1 := by
  unfold sigma
  have hdiv : (3 * j) / 3 = j := by omega
  have hmod : (3 * j) % 3 = 0 := by omega
  simp [hdiv, hmod]

theorem sigma_three_mul_add_two (j : ℕ) : sigma (3 * j + 2) = 4 * j + 2 := by
  have heq : 3 * j + 2 = (3 * j + 1) + 1 := by omega
  rw [heq]
  unfold sigma
  have hdiv : (3 * j + 1) / 3 = j := by omega
  have hmod : (3 * j + 1) % 3 = 1 := by omega
  simp [hdiv, hmod]

theorem sigma_three_mul_add_three (j : ℕ) : sigma (3 * j + 3) = 4 * j + 4 := by
  have heq : 3 * j + 3 = (3 * j + 2) + 1 := by omega
  rw [heq]
  unfold sigma
  have hdiv : (3 * j + 2) / 3 = j := by omega
  have hmod : (3 * j + 2) % 3 = 2 := by omega
  simp [hdiv, hmod]

theorem sigma_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sigma n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [sigma]
    split <;> omega

theorem sigmaInv_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ sigmaInv m := by
  cases m with
  | zero => omega
  | succ m' =>
    simp only [sigmaInv]
    split_ifs <;> omega

theorem sigmaInv_sigma {n : ℕ} (hn : 1 ≤ n) : sigmaInv (sigma n) = n := by
  cases n with
  | zero => omega
  | succ k =>
    set j := k / 3
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · have hk : k + 1 = 3 * j + 1 := by omega
      rw [hk, sigma_three_mul_add_one]
      have hodd : (2 * j + 1) % 2 = 1 := by omega
      have hdiv : (2 * j) / 2 = j := by omega
      simp [sigmaInv, hodd, hdiv]
    · have hk : k + 1 = 3 * j + 2 := by omega
      rw [hk, sigma_three_mul_add_two]
      have hsucc : 4 * j + 2 = (4 * j + 1) + 1 := by omega
      rw [hsucc]
      have h1' : (4 * j + 1 + 1) % 2 ≠ 1 := by omega
      have h2' : (4 * j + 1 + 1) % 4 = 2 := by omega
      have hdiv : (4 * j + 1 + 1) / 4 = j := by omega
      simp [sigmaInv, h1', h2', hdiv]
    · have hk : k + 1 = 3 * j + 3 := by omega
      rw [hk, sigma_three_mul_add_three]
      have hsucc : 4 * j + 4 = (4 * j + 3) + 1 := by omega
      rw [hsucc]
      have h1' : (4 * j + 3 + 1) % 2 ≠ 1 := by omega
      have h2' : (4 * j + 3 + 1) % 4 ≠ 2 := by omega
      have hdiv : (4 * j + 3 + 1) / 4 = j + 1 := by omega
      simp [sigmaInv, h1', h2', hdiv]

theorem sigma_sigmaInv {m : ℕ} (hm : 1 ≤ m) : sigma (sigmaInv m) = m := by
  cases m with
  | zero => omega
  | succ m' =>
    by_cases hodd : (m' + 1) % 2 = 1
    · have hval : sigmaInv (m' + 1) = 3 * (m' / 2) + 1 := by
        simp [sigmaInv, hodd]
      rw [hval, sigma_three_mul_add_one]
      omega
    · by_cases hmod4 : (m' + 1) % 4 = 2
      · have hval : sigmaInv (m' + 1) = 3 * ((m' + 1) / 4) + 2 := by
          simp [sigmaInv, hodd, hmod4]
        rw [hval, sigma_three_mul_add_two]
        omega
      · have hval : sigmaInv (m' + 1) = 3 * ((m' + 1) / 4 - 1) + 3 := by
          simp [sigmaInv, hodd, hmod4]
        rw [hval, sigma_three_mul_add_three]
        omega

/-- `σ` is a bijection from `ℕ≥1` onto `ℕ≥1`. -/
theorem sigma_bijOn : Set.BijOn sigma (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨fun n hn => sigma_pos hn, ?_, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ h
    have h1 := congrArg sigmaInv h
    rwa [sigmaInv_sigma hn₁, sigmaInv_sigma hn₂] at h1
  · intro m hm
    exact ⟨sigmaInv m, sigmaInv_pos hm, sigma_sigmaInv hm⟩

/-- The permuted dyadic ratio sequence `q_n = 2^{σ(n)}` (`n ≥ 1`, unused `q_0 = 0`). -/
def dyadicQ (n : ℕ) : ℕ :=
  if n = 0 then 0 else 2 ^ sigma n

theorem dyadicQ_succ (k : ℕ) : dyadicQ (k + 1) = 2 ^ sigma (k + 1) := by
  simp [dyadicQ]

theorem dyadicQ_ge_two (k : ℕ) : 2 ≤ dyadicQ (k + 1) := by
  rw [dyadicQ_succ]
  have hs : 1 ≤ sigma (k + 1) := sigma_pos (by omega)
  have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs
  simpa using h

/-- `n ↦ dyadicQ n` is a bijection from `{n ≥ 1}` onto `{2^m : m ≥ 1}`. -/
theorem dyadicQ_bijOn :
    Set.BijOn dyadicQ (Set.Ici 1) {m : ℕ | ∃ e : ℕ, 1 ≤ e ∧ m = 2 ^ e} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hne : n ≠ 0 := by
      have : 1 ≤ n := hn
      omega
    exact ⟨sigma n, sigma_pos hn, by simp [dyadicQ, hne]⟩
  · intro n₁ hn₁ n₂ hn₂ h
    have hne1 : n₁ ≠ 0 := by have : 1 ≤ n₁ := hn₁; omega
    have hne2 : n₂ ≠ 0 := by have : 1 ≤ n₂ := hn₂; omega
    simp only [dyadicQ, hne1, hne2, ↓reduceIte] at h
    have hs : sigma n₁ = sigma n₂ := Nat.pow_right_injective (by omega : 2 ≤ 2) h
    exact sigma_bijOn.injOn hn₁ hn₂ hs
  · rintro m ⟨e, he, rfl⟩
    refine ⟨sigmaInv e, sigmaInv_pos he, ?_⟩
    have hne : sigmaInv e ≠ 0 := by have := sigmaInv_pos he; omega
    simp [dyadicQ, hne, sigma_sigmaInv he]

/-! ## Construction of `dyadicSeq : ArithmeticSequence` -/

/-- The arithmetic sequence `a_0 = 1`, `a_{k+1} = a_k * dyadicQ (k + 1)`. -/
def dyadicA : ℕ → ℕ
  | 0 => 1
  | k + 1 => dyadicA k * dyadicQ (k + 1)

theorem dyadic_blockStart_lt_succ (k : ℕ) :
    blockStart dyadicQ k < blockStart dyadicQ (k + 1) := by
  rw [blockStart_succ]
  have h := dyadicQ_ge_two k
  omega

theorem dyadic_blockStart_strictMono : StrictMono (blockStart dyadicQ) :=
  strictMono_nat_of_lt_succ dyadic_blockStart_lt_succ

theorem dyadic_le_blockStart (k : ℕ) : k ≤ blockStart dyadicQ k := by
  induction k with
  | zero => simp [blockStart_zero]
  | succ k ih =>
    rw [blockStart_succ]
    have h := dyadicQ_ge_two k
    omega

theorem dyadic_exists_block (n : ℕ) :
    ∃ k : ℕ, blockStart dyadicQ k ≤ n ∧ n < blockStart dyadicQ (k + 1) := by
  have hex : ∃ m : ℕ, n < blockStart dyadicQ m := ⟨n + 1, by
    have := dyadic_le_blockStart (n + 1); omega⟩
  classical
  set m : ℕ := Nat.find hex
  have hm_gt : n < blockStart dyadicQ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hmeq : m = 0 := by omega
    rw [hmeq, blockStart_zero] at hm_gt
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot := Nat.find_min hex (by omega : m - 1 < m)
    omega
  · have hsucc : m - 1 + 1 = m := by omega
    rwa [hsucc]

theorem dyadic_block_unique {n k₁ k₂ : ℕ}
    (h1 : blockStart dyadicQ k₁ ≤ n ∧ n < blockStart dyadicQ (k₁ + 1))
    (h2 : blockStart dyadicQ k₂ ≤ n ∧ n < blockStart dyadicQ (k₂ + 1)) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : blockStart dyadicQ (k₁ + 1) ≤ blockStart dyadicQ k₂ :=
      dyadic_blockStart_strictMono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have : blockStart dyadicQ (k₂ + 1) ≤ blockStart dyadicQ k₁ :=
      dyadic_blockStart_strictMono.monotone (Nat.succ_le_of_lt hgt)
    omega

/-- The canonical block sequence `d_n = r * a_k` for `n = N_k + r - 1`. -/
noncomputable def dyadicD (n : ℕ) : ℕ :=
  let k := Classical.choose (dyadic_exists_block n)
  (n - blockStart dyadicQ k + 1) * dyadicA k

/-- The counterexample `ArithmeticSequence` from Theorem 2. -/
noncomputable def dyadicSeq : ArithmeticSequence where
  a := dyadicA
  q := dyadicQ
  d := dyadicD
  a_zero := rfl
  q_ge_two := dyadicQ_ge_two
  a_step := fun _ => rfl
  d_block := by
    intro k r hr1 hr2
    set n := blockStart dyadicQ k + r - 1
    have hmem : blockStart dyadicQ k ≤ n ∧ n < blockStart dyadicQ (k + 1) := by
      rw [blockStart_succ]
      omega
    have hk_eq : Classical.choose (dyadic_exists_block n) = k :=
      dyadic_block_unique (Classical.choose_spec (dyadic_exists_block n)) hmem
    unfold dyadicD
    dsimp only
    rw [hk_eq]
    have hr_eq : n - blockStart dyadicQ k + 1 = r := by omega
    rw [hr_eq]
  d_covers := by
    intro n
    set k := Classical.choose (dyadic_exists_block n)
    have hspec : blockStart dyadicQ k ≤ n ∧ n < blockStart dyadicQ (k + 1) :=
      Classical.choose_spec (dyadic_exists_block n)
    refine ⟨k, n - blockStart dyadicQ k + 1, by omega, ?_, ?_⟩
    · have hhi := hspec.2
      rw [blockStart_succ] at hhi
      omega
    · have hlo := hspec.1
      omega

theorem dyadicSeq_q : dyadicSeq.q = dyadicQ := rfl

/-! ## Failure of Weak DLI (`g = 2`, `N_k < (1/2) N_{k+2}`) -/

/-- Sum of powers of 2: `∑_{m ∈ Ico 1 M} 2^m = 2^M - 2` for `M ≥ 1`. -/
private lemma sum_Ico_two_pow (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Ico 1 M, 2 ^ m) + 2 = 2 ^ M := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le hM with h1 | hgt
    · have hM0 : M = 0 := by omega
      subst hM0
      simp
    · have hM1 : 1 ≤ M := by omega
      rw [Finset.sum_Ico_succ_top hM1]
      have hih := ih hM1
      rw [pow_succ]
      omega

/-- For `k = 3j + r` with `r ∈ {1, 2}` (i.e. `k % 3 ≠ 0`), every preceding index `i < k`
satisfies `σ(i + 1) < σ(k + 1)`. -/
private lemma sigma_lt_of_lt_not_dvd_three {k i : ℕ} (hk : k % 3 ≠ 0) (hi : i < k) :
    sigma (i + 1) < sigma (k + 1) := by
  set j := k / 3
  set t := i / 3
  have hk_rem : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hi_rem : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hsk : sigma (k + 1) = 4 * j + 2 * (k % 3) := by
    rcases hk_rem with h1 | h2
    · have hkeq : k + 1 = 3 * j + 2 := by omega
      rw [hkeq, sigma_three_mul_add_two, h1]
    · have hkeq : k + 1 = 3 * j + 3 := by omega
      rw [hkeq, sigma_three_mul_add_three, h2]
  rw [hsk]
  rcases hi_rem with h0 | h1 | h2
  · have hieq : i + 1 = 3 * t + 1 := by omega
    rw [hieq, sigma_three_mul_add_one]
    omega
  · have hieq : i + 1 = 3 * t + 2 := by omega
    rw [hieq, sigma_three_mul_add_two]
    omega
  · have hieq : i + 1 = 3 * t + 3 := by omega
    rw [hieq, sigma_three_mul_add_three]
    omega

/-- Whenever `k ≢ 0 (mod 3)`, `N_k < w_k`, hence `2 N_k < N_{k+1}`. -/
theorem blockStart_lt_blockLen_of_mod_three_ne_zero {k : ℕ} (hk : k % 3 ≠ 0) :
    blockStart dyadicQ k < dyadicQ (k + 1) - 1 := by
  have hsk_pos : 1 ≤ sigma (k + 1) := sigma_pos (by omega)
  -- Every `i ∈ range k` has `σ(i+1) ∈ Ico 1 (σ(k+1))`, and `i ↦ σ(i+1)` is injective.
  let f : ℕ → ℕ := fun i => sigma (i + 1)
  have hf_inj : Set.InjOn f (Finset.range k : Set ℕ) := by
    intro i₁ _ i₂ _ h
    have h1 := sigma_bijOn.injOn (by simp : 1 ≤ i₁ + 1) (by simp : 1 ≤ i₂ + 1) h
    omega
  have hf_maps : Finset.image f (Finset.range k) ⊆ Finset.Ico 1 (sigma (k + 1)) := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    exact ⟨sigma_pos (by omega), sigma_lt_of_lt_not_dvd_three hk hi⟩
  have hsum_le :
      ∑ i ∈ Finset.range k, 2 ^ sigma (i + 1) ≤ ∑ m ∈ Finset.Ico 1 (sigma (k + 1)), 2 ^ m := by
    calc
      ∑ i ∈ Finset.range k, 2 ^ sigma (i + 1)
          = ∑ m ∈ Finset.image f (Finset.range k), 2 ^ m := by
        rw [Finset.sum_image hf_inj]
      _ ≤ ∑ m ∈ Finset.Ico 1 (sigma (k + 1)), 2 ^ m :=
        Finset.sum_le_sum_of_subset hf_maps
  have hN_le : blockStart dyadicQ k ≤ ∑ i ∈ Finset.range k, 2 ^ sigma (i + 1) := by
    unfold blockStart
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dyadicQ_succ]
    exact Nat.sub_le _ _
  have hgeom := sum_Ico_two_pow (sigma (k + 1)) hsk_pos
  rw [dyadicQ_succ]
  omega

/-- Uniform 2-step exponential growth: `2 * N_k < N_{k+2}` for every `k : ℕ`. -/
theorem two_mul_blockStart_lt_add_two (k : ℕ) :
    2 * blockStart dyadicQ k < blockStart dyadicQ (k + 2) := by
  by_cases hk : k % 3 ≠ 0
  · have h1 := blockStart_lt_blockLen_of_mod_three_ne_zero hk
    have h2 : blockStart dyadicQ (k + 1) = blockStart dyadicQ k + (dyadicQ (k + 1) - 1) :=
      blockStart_succ dyadicQ k
    have h3 : blockStart dyadicQ (k + 1) < blockStart dyadicQ (k + 2) :=
      dyadic_blockStart_lt_succ (k + 1)
    omega
  · have hk1 : (k + 1) % 3 ≠ 0 := by omega
    have h1 : blockStart dyadicQ (k + 1) < dyadicQ (k + 2) - 1 :=
      blockStart_lt_blockLen_of_mod_three_ne_zero hk1
    have h2 : blockStart dyadicQ (k + 2) =
        blockStart dyadicQ (k + 1) + (dyadicQ (k + 2) - 1) :=
      blockStart_succ dyadicQ (k + 1)
    have h3 : blockStart dyadicQ k < blockStart dyadicQ (k + 1) :=
      dyadic_blockStart_lt_succ k
    omega

/-- `dyadicSeq` is **not** weakly density-lifting invariant (Theorem 1(1) at `g = 2`, `λ = 1/2`). -/
theorem dyadicSeq_not_weaklyDLI : ¬ WeaklyDLI dyadicSeq := by
  rw [not_weaklyDLI_iff_exp_growth]
  refine ⟨2, by omega, (1 / 2 : ℝ), by norm_num, by norm_num, 0, fun k _ => ?_⟩
  rw [dyadicSeq_q]
  have hnat : 2 * blockStart dyadicQ k < blockStart dyadicQ (k + 2) :=
    two_mul_blockStart_lt_add_two k
  have hreal : (2 : ℝ) * (blockStart dyadicQ k : ℝ) < (blockStart dyadicQ (k + 2) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ## Mesoscopic Null-Lift Set `D = {3j : j ∈ ℕ}` and Uncountability -/

/-- The mesoscopic block index set `D = {3j : j ∈ ℕ}`. -/
def tripleSet : Set ℕ :=
  {k : ℕ | ∃ j : ℕ, k = 3 * j}

theorem tripleSet_infinite : tripleSet.Infinite := by
  have h : Set.range (fun j : ℕ => 3 * j) = tripleSet := by
    ext k; simp [tripleSet, eq_comm]
  rw [← h]
  exact Set.infinite_range_of_injective (fun j₁ j₂ h => by omega)

theorem dyadicSeq_q_divergent_on_tripleSet :
    ∀ M : ℕ, ∃ K : ℕ, ∀ k ∈ tripleSet, K ≤ k → M ≤ dyadicSeq.q (k + 1) := by
  intro M
  refine ⟨3 * M, fun k hkD hk => ?_⟩
  rcases hkD with ⟨j, rfl⟩
  have hj : M ≤ j := by omega
  rw [dyadicSeq_q, dyadicQ_succ, sigma_three_mul_add_one]
  have h1 : 2 * j + 1 < 2 ^ (2 * j + 1) := Nat.lt_two_pow_self
  omega

/-- For `j ≥ 1`, `N_{3j} ≥ 2^{4j}` (from block `0` and block `3j - 1`). -/
private lemma two_pow_four_mul_le_blockStart_three_mul {j : ℕ} (hj : 1 ≤ j) :
    2 ^ (4 * j) ≤ blockStart dyadicQ (3 * j) := by
  have hdisj : 0 ≠ 3 * j - 1 := by omega
  have hsub : ({0, 3 * j - 1} : Finset ℕ) ⊆ Finset.range (3 * j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
    omega
  have hsum :
      (dyadicQ 1 - 1) + (dyadicQ (3 * j) - 1) ≤ blockStart dyadicQ (3 * j) := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun i => dyadicQ (i + 1) - 1) hsub
    rw [Finset.sum_pair hdisj] at h1
    have hidx : 3 * j - 1 + 1 = 3 * j := by omega
    rw [hidx] at h1
    exact h1
  have hq1 : dyadicQ 1 = 2 := by
    have h := sigma_three_mul_add_one 0
    simp [dyadicQ, h]
  have hq3j : dyadicQ (3 * j) = 2 ^ (4 * j) := by
    have heq : 3 * j = 3 * (j - 1) + 3 := by omega
    have hq_eq : dyadicQ (3 * (j - 1) + 3) = 2 ^ sigma (3 * (j - 1) + 3) :=
      dyadicQ_succ (3 * (j - 1) + 2)
    have hexp : 4 * (j - 1) + 4 = 4 * j := by omega
    rw [heq, hq_eq, sigma_three_mul_add_three, hexp]
  have hpow_pos : 1 ≤ 2 ^ (4 * j) := Nat.one_le_two_pow
  omega

/-- By Theorem 1(2), the lift of `D = {3j : j ∈ ℕ}` has natural density zero. -/
theorem dyadicSeq_hasDensityZero_triples :
    HasDensityZero (liftedSet dyadicSeq tripleSet) := by
  rw [hasDensityZero_liftedSet_iff_of_not_weaklyDLI dyadicSeq dyadicSeq_not_weaklyDLI]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 / ε)
  refine ⟨3 * max J 1, fun k hkD hk => ?_⟩
  rcases hkD with ⟨j, rfl⟩
  rw [dyadicSeq_q]
  have hj_ge_1 : 1 ≤ j := by omega
  have hj_ge_J : J ≤ j := by omega
  -- The numerator is less than the power of two that starts the block.
  have hw_lt : dyadicQ (3 * j + 1) - 1 < 2 ^ (2 * j + 1) := by
    rw [dyadicQ_succ, sigma_three_mul_add_one]
    have : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_two_pow
    omega
  have hN_ge : 2 ^ (4 * j) ≤ blockStart dyadicQ (3 * j + 1) :=
    le_trans (two_pow_four_mul_le_blockStart_three_mul hj_ge_1)
      (dyadic_blockStart_strictMono.monotone (Nat.le_succ (3 * j)))
  have hpow_split : 2 ^ (4 * j) = 2 ^ (2 * j) * 2 ^ (2 * j) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_num : 2 ^ (2 * j + 1) = 2 * 2 ^ (2 * j) := by
    rw [pow_succ, mul_comm]
  have hj_lt_pow : j < 2 ^ (2 * j) := by
    have h1 : 2 * j < 2 ^ (2 * j) := Nat.lt_two_pow_self
    omega
  have hcross : (dyadicQ (3 * j + 1) - 1) * j < 2 * blockStart dyadicQ (3 * j + 1) := by
    have h1 : (dyadicQ (3 * j + 1) - 1) * j ≤ (2 ^ (2 * j + 1)) * j :=
      Nat.mul_le_mul_right j (le_of_lt hw_lt)
    have h2 : (2 ^ (2 * j + 1)) * j < (2 ^ (2 * j + 1)) * 2 ^ (2 * j) :=
      Nat.mul_lt_mul_of_pos_left hj_lt_pow (by positivity)
    have h3 : (2 ^ (2 * j + 1)) * 2 ^ (2 * j) = 2 * 2 ^ (4 * j) := by
      rw [hpow_num, hpow_split]; ring
    have h4 : 2 * 2 ^ (4 * j) ≤ 2 * blockStart dyadicQ (3 * j + 1) :=
      Nat.mul_le_mul_left 2 hN_ge
    omega
  have hN_pos : (0 : ℝ) < (blockStart dyadicQ (3 * j + 1) : ℝ) := by
    have : 0 < 2 ^ (4 * j) := by positivity
    exact_mod_cast lt_of_lt_of_le this hN_ge
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_ge_1
  have hcross_r :
      ((dyadicQ (3 * j + 1) - 1 : ℕ) : ℝ) * (j : ℝ) <
        2 * (blockStart dyadicQ (3 * j + 1) : ℝ) := by
    exact_mod_cast hcross
  have hdiv_lt :
      ((dyadicQ (3 * j + 1) - 1 : ℕ) : ℝ) / (blockStart dyadicQ (3 * j + 1) : ℝ) <
        2 / (j : ℝ) := by
    rw [div_lt_div_iff₀ hN_pos hj_pos]
    linarith
  have h2j_lt : 2 / (j : ℝ) < ε := by
    have hJ_le : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_J
    have hlt : 2 / ε < (j : ℝ) := lt_of_lt_of_le hJ hJ_le
    rw [div_lt_iff₀ hj_pos]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  exact lt_trans hdiv_lt h2j_lt

/-- **Theorem 2:** The dyadic permutation sequence `dyadicSeq` is not weakly dli yet
admits a continuum embedding into `t^s_{(d_n)}(𝕋) ∩ t_{(a_k)}(𝕋)` and has uncountable
statistically characterized subgroup `t^s_{(d_n)}(𝕋)`. -/
theorem dyadicSeq_counterexample :
    ¬ WeaklyDLI dyadicSeq ∧
      Function.Injective (cantorEmbed dyadicSeq tripleSet) ∧
      (∀ s : tripleSet → Bool,
        cantorEmbed dyadicSeq tripleSet s ∈
          StatisticallyCharacterized dyadicSeq ∩ Characterized dyadicSeq) ∧
      ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized dyadicSeq} := by
  have h3 := continuum_embedding_of_divergent_null_lift dyadicSeq
    tripleSet_infinite dyadicSeq_q_divergent_on_tripleSet dyadicSeq_hasDensityZero_triples
  exact ⟨dyadicSeq_not_weaklyDLI, h3.1, h3.2.1, h3.2.2⟩

end DasGhoshAziz2501Q326
