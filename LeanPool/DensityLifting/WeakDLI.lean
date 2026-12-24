/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.DensityLifting.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.Positivity

/-!
# WeakDLI: Growth Characterization of Weak DLI and Null-Lift Sets

This module formalizes the growth and null-lift characterizations in Theorem 1,
Parts 1 and 2 of [Le’s research note]. Das, Ghosh, and Aziz posed [Problem 3.26].

## Contents
- Basic block-start monotonicity, block-index decomposition, and zero-density
  closure properties (`blockStart_strictMono`, `blockIndex`, `hasDensityZero_union`, etc.).
- **Theorem 1, Part 1** (`not_weaklyDLI_iff_bounded_shift`, `not_weaklyDLI_iff_exp_growth`):
  Exact equivalence between failure of weak density-lifting invariance, uniform failure
  over finitely many shifts `0 ≤ m < g`, and uniform `g`-step exponential growth
  `N_k ≤ λ N_{k + g}` (`0 < λ < 1`) for all sufficiently large `k`.
- **Theorem 1, Part 2** (`hasDensityZero_liftedSet_iff_of_not_weaklyDLI`):
  Under failure of weak dli, a set `D ⊆ ℕ` has null lift `d(L(D)) = 0` if and only if
  `w_k / N_{k+1} → 0` along `k ∈ D`.

[Le’s research note]: https://github.com/linh-math-proofs/das-ghosh-aziz-2501-13626-q326/blob/0cb712a6b386d5cb1a8cdd29a1b706413676c2e7/RESEARCH_NOTE.pdf
[Problem 3.26]: https://arxiv.org/html/2501.13626v2#S3.SS3
-/

@[expose] public section

namespace DasGhoshAziz2501Q326

open scoped BigOperators

/-! ## Basic Block-Start and Arithmetic Sequence Lemmas -/

/-- The length `w_k = q_{k+1} - 1` of block `k` in `S`. -/
def blockLen (q : ℕ → ℕ) (k : ℕ) : ℕ :=
  q (k + 1) - 1

theorem blockStart_zero (q : ℕ → ℕ) : blockStart q 0 = 0 := by
  simp [blockStart]

theorem blockStart_succ (q : ℕ → ℕ) (k : ℕ) :
    blockStart q (k + 1) = blockStart q k + (q (k + 1) - 1) := by
  simp [blockStart, Finset.sum_range_succ]

theorem blockLen_pos (S : ArithmeticSequence) (k : ℕ) : 1 ≤ S.q (k + 1) - 1 := by
  have h := S.q_ge_two k
  omega

theorem blockStart_lt_succ (S : ArithmeticSequence) (k : ℕ) :
    blockStart S.q k < blockStart S.q (k + 1) := by
  rw [blockStart_succ]
  have h := blockLen_pos S k
  omega

theorem blockStart_strictMono (S : ArithmeticSequence) : StrictMono (blockStart S.q) :=
  strictMono_nat_of_lt_succ (blockStart_lt_succ S)

theorem blockStart_mono (S : ArithmeticSequence) : Monotone (blockStart S.q) :=
  (blockStart_strictMono S).monotone

theorem le_blockStart (S : ArithmeticSequence) (k : ℕ) : k ≤ blockStart S.q k := by
  induction k with
  | zero => simp [blockStart_zero]
  | succ k ih =>
    rw [blockStart_succ]
    have h := blockLen_pos S k
    omega

theorem blockStart_pos (S : ArithmeticSequence) {k : ℕ} (hk : 1 ≤ k) :
    0 < blockStart S.q k := by
  have h := le_blockStart S k
  omega

/-- Every natural number `n` lies in a unique block `[N_k, N_{k+1})`. -/
theorem exists_block_mem (S : ArithmeticSequence) (n : ℕ) :
    ∃ k : ℕ, blockStart S.q k ≤ n ∧ n < blockStart S.q (k + 1) := by
  rcases S.d_covers n with ⟨k, r, hr1, hr2, hn⟩
  refine ⟨k, ?_, ?_⟩
  · omega
  · rw [blockStart_succ]
    omega

/-- Uniqueness of the block index containing `n`. -/
theorem block_index_unique (S : ArithmeticSequence) {n k₁ k₂ : ℕ}
    (h1 : blockStart S.q k₁ ≤ n ∧ n < blockStart S.q (k₁ + 1))
    (h2 : blockStart S.q k₂ ≤ n ∧ n < blockStart S.q (k₂ + 1)) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : blockStart S.q (k₁ + 1) ≤ blockStart S.q k₂ :=
      blockStart_mono S (Nat.succ_le_of_lt hlt)
    omega
  · have hle : blockStart S.q (k₂ + 1) ≤ blockStart S.q k₁ :=
      blockStart_mono S (Nat.succ_le_of_lt hgt)
    omega

/-- The unique block index `k(n)` such that `N_{k(n)} ≤ n < N_{k(n) + 1}`. -/
noncomputable def blockIndex (S : ArithmeticSequence) (n : ℕ) : ℕ :=
  Classical.choose (exists_block_mem S n)

theorem blockStart_blockIndex_le (S : ArithmeticSequence) (n : ℕ) :
    blockStart S.q (blockIndex S n) ≤ n :=
  (Classical.choose_spec (exists_block_mem S n)).1

theorem lt_blockStart_blockIndex_succ (S : ArithmeticSequence) (n : ℕ) :
    n < blockStart S.q (blockIndex S n + 1) :=
  (Classical.choose_spec (exists_block_mem S n)).2

theorem blockIndex_eq_of_mem (S : ArithmeticSequence) {n k : ℕ}
    (hlo : blockStart S.q k ≤ n) (hhi : n < blockStart S.q (k + 1)) :
    blockIndex S n = k :=
  block_index_unique S ⟨blockStart_blockIndex_le S n, lt_blockStart_blockIndex_succ S n⟩ ⟨hlo, hhi⟩

theorem blockIndex_ge_of_blockStart_le (S : ArithmeticSequence) {K n : ℕ}
    (hn : blockStart S.q K ≤ n) : K ≤ blockIndex S n := by
  by_contra hlt
  push Not at hlt
  have h1 : blockStart S.q (blockIndex S n + 1) ≤ blockStart S.q K :=
    blockStart_mono S (Nat.succ_le_of_lt hlt)
  have h2 := lt_blockStart_blockIndex_succ S n
  omega

theorem mem_liftedSet_iff (S : ArithmeticSequence) (A : Set ℕ) (n : ℕ) :
    n ∈ liftedSet S A ↔ blockIndex S n ∈ A := by
  constructor
  · rintro ⟨k, hkA, hlo, hhi⟩
    rwa [blockIndex_eq_of_mem S hlo hhi]
  · intro h
    exact ⟨blockIndex S n, h, blockStart_blockIndex_le S n, lt_blockStart_blockIndex_succ S n⟩

theorem hasDensityZero_iff (s : Set ℕ) :
    HasDensityZero s ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (countUpTo s n : ℝ) / (n + 1 : ℝ) < ε :=
  Iff.rfl

theorem countUpTo_mono {s t : Set ℕ} (h : s ⊆ t) (n : ℕ) :
    countUpTo s n ≤ countUpTo t n := by
  classical
  unfold countUpTo
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

theorem countUpTo_union_le (s t : Set ℕ) (n : ℕ) :
    countUpTo (s ∪ t) n ≤ countUpTo s n + countUpTo t n := by
  classical
  unfold countUpTo
  have hsub :
      (Finset.range (n + 1)).filter (fun k => k ∈ s ∪ t) ⊆
        (Finset.range (n + 1)).filter (fun k => k ∈ s) ∪
          (Finset.range (n + 1)).filter (fun k => k ∈ t) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hx ⊢
    rcases hx.2 with hs | ht
    · exact Or.inl ⟨hx.1, hs⟩
    · exact Or.inr ⟨hx.1, ht⟩
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  convert hle using 1
  congr 1; ext; simp

theorem hasDensityZero_subset {s t : Set ℕ} (hst : s ⊆ t) (ht : HasDensityZero t) :
    HasDensityZero s := by
  rw [hasDensityZero_iff] at ht ⊢
  intro ε hε
  rcases ht ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hle : (countUpTo s n : ℝ) ≤ (countUpTo t n : ℝ) := by
    exact_mod_cast countUpTo_mono hst n
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle hpos.le) (hN n hn)

theorem hasDensityZero_union {s t : Set ℕ} (hs : HasDensityZero s) (ht : HasDensityZero t) :
    HasDensityZero (s ∪ t) := by
  rw [hasDensityZero_iff] at hs ht ⊢
  intro ε hε
  rcases hs (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases ht (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  have hcard : (countUpTo (s ∪ t) n : ℝ) ≤ (countUpTo s n : ℝ) + (countUpTo t n : ℝ) := by
    exact_mod_cast countUpTo_union_le s t n
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  calc
    (countUpTo (s ∪ t) n : ℝ) / (n + 1 : ℝ)
        ≤ ((countUpTo s n : ℝ) + (countUpTo t n : ℝ)) / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right hcard hpos.le
    _ = (countUpTo s n : ℝ) / (n + 1 : ℝ) + (countUpTo t n : ℝ) / (n + 1 : ℝ) :=
      add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

theorem hasDensityZero_biUnion_range {f : ℕ → Set ℕ} (g : ℕ)
    (hf : ∀ m < g, HasDensityZero (f m)) :
    HasDensityZero (⋃ m < g, f m) := by
  induction g with
  | zero =>
    rw [hasDensityZero_iff]
    intro ε hε
    refine ⟨0, fun n _ => ?_⟩
    have hzero : countUpTo (⋃ m < 0, f m) n = 0 := by
      classical
      unfold countUpTo
      simp
    rw [hzero]
    simpa using hε
  | succ g ih =>
    have hprev : HasDensityZero (⋃ m < g, f m) := ih (fun m hm => hf m (Nat.lt_succ_of_lt hm))
    have hlast : HasDensityZero (f g) := hf g (Nat.lt_succ_self g)
    have hsub : (⋃ m < g + 1, f m) ⊆ (⋃ m < g, f m) ∪ f g := by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_union] at hx ⊢
      rcases hx with ⟨m, hm, hxm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inl ⟨m, hlt, hxm⟩
      · exact Or.inr hxm
    exact hasDensityZero_subset hsub (hasDensityZero_union hprev hlast)

theorem hasDensityZero_Iio (M : ℕ) : HasDensityZero {n : ℕ | n < M} := by
  rw [hasDensityZero_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hcard_nat : countUpTo {n : ℕ | n < M} n ≤ M := by
    classical
    unfold countUpTo
    have hsub : (Finset.range (n + 1)).filter (fun k => k ∈ {k : ℕ | k < M}) ⊆ Finset.range M := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk ⊢
      exact hk.2
    have hle : ((Finset.range (n + 1)).filter (fun k => k ∈ {k : ℕ | k < M})).card ≤ M := by
      simpa using Finset.card_le_card hsub
    convert hle
  have hcard : (countUpTo {n : ℕ | n < M} n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard_nat
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlt : (M : ℝ) < ε * (n + 1 : ℝ) := by
    have h1 : (M : ℝ) / ε < (N : ℝ) := hN
    have h2 : (N : ℝ) < (n + 1 : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : (M : ℝ) / ε < (n + 1 : ℝ) := lt_trans h1 h2
    rwa [div_lt_iff₀ hε, mul_comm] at h3
  rw [div_lt_iff₀ hpos]
  linarith

/-- Lower bound on `countUpTo` when an entire interval `[a, b)` is contained in `s`. -/
theorem sub_le_countUpTo_of_Ico_subset {s : Set ℕ} {a b n : ℕ}
    (_hab : a ≤ b) (hbn : b ≤ n + 1) (hsub : ∀ x, a ≤ x → x < b → x ∈ s) :
    b - a ≤ countUpTo s n := by
  classical
  unfold countUpTo
  have hinc : Finset.Ico a b ⊆ (Finset.range (n + 1)).filter (fun k => k ∈ s) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le hx.2 hbn, hsub x hx.1 hx.2⟩
  simpa [Nat.card_Ico] using Finset.card_le_card hinc

/-! ## Theorem 1, Part 1: Exact Growth Characterization of Weak DLI -/

/-- `(iii) ⇒ (ii)` of Theorem 1(1): uniform `g`-step exponential growth `N_k ≤ λ N_{k+g}`
rules out any infinite `A` whose first `g` shifted lifts all have density zero. -/
theorem bounded_shift_of_exp_growth (S : ArithmeticSequence)
    {g : ℕ} (hg : 1 ≤ g) {lam : ℝ} (hlam_lt : lam < 1) {k₀ : ℕ}
    (hgrow : ∀ k, k₀ ≤ k → (blockStart S.q k : ℝ) ≤ lam * (blockStart S.q (k + g) : ℝ)) :
    ∀ A : Set ℕ, A.Infinite →
      ¬ ∀ m < g, HasDensityZero (liftedSet S (shiftedBack A m)) := by
  intro A hAinf hshifts
  set U : Set ℕ := ⋃ m < g, liftedSet S (shiftedBack A m)
  have hU : HasDensityZero U := hasDensityZero_biUnion_range g hshifts
  rw [hasDensityZero_iff] at hU
  have hpos_eps : 0 < 1 - lam := by linarith
  rcases hU (1 - lam) hpos_eps with ⟨N₀, hN₀⟩
  -- Pick `a ∈ A` large enough that `a ≥ k₀ + g - 1` and `N_{a + 1} - 1 ≥ N₀`.
  obtain ⟨a, haA, ha_big⟩ := hAinf.exists_gt (max (k₀ + g) (N₀ + 1))
  set k : ℕ := a + 1 - g
  have hk_ge : k₀ ≤ k := by omega
  have hkg : k + g = a + 1 := by omega
  have hNkg_pos : 1 ≤ blockStart S.q (k + g) := by
    have := le_blockStart S (k + g)
    omega
  set n_a : ℕ := blockStart S.q (k + g) - 1
  have hna_succ : n_a + 1 = blockStart S.q (k + g) := by omega
  have hna_ge : N₀ ≤ n_a := by
    have hle : k + g ≤ blockStart S.q (k + g) := le_blockStart S (k + g)
    omega
  -- Every `x ∈ [N_k, N_{k+g})` lies in `I_{a - m} ⊆ L(A - m) ⊆ U` for some `0 ≤ m < g`.
  have hIco_sub : ∀ x, blockStart S.q k ≤ x → x < blockStart S.q (k + g) → x ∈ U := by
    intro x hlo hhi
    set idx := blockIndex S x
    have hidx_lo : k ≤ idx := blockIndex_ge_of_blockStart_le S hlo
    have hidx_hi : idx < k + g := by
      by_contra hge
      push Not at hge
      have h1 : blockStart S.q (k + g) ≤ blockStart S.q idx := blockStart_mono S hge
      have h2 : blockStart S.q idx ≤ x := blockStart_blockIndex_le S x
      omega
    set m : ℕ := a - idx
    have hm_lt : m < g := by omega
    have hidx_add : idx + m = a := by omega
    have hidx_mem : idx ∈ shiftedBack A m := by
      change idx + m ∈ A
      rw [hidx_add]
      exact haA
    have hx_lift : x ∈ liftedSet S (shiftedBack A m) :=
      (mem_liftedSet_iff S (shiftedBack A m) x).2 hidx_mem
    exact Set.mem_iUnion₂.2 ⟨m, hm_lt, hx_lift⟩
  have hcount_nat :
      blockStart S.q (k + g) - blockStart S.q k ≤ countUpTo U n_a := by
    apply sub_le_countUpTo_of_Ico_subset
    · exact blockStart_mono S (by omega)
    · omega
    · exact hIco_sub
  have hle_N : blockStart S.q k ≤ blockStart S.q (k + g) := blockStart_mono S (by omega)
  have hcount_real :
      (blockStart S.q (k + g) : ℝ) - (blockStart S.q k : ℝ) ≤ (countUpTo U n_a : ℝ) := by
    have h1 : ((blockStart S.q (k + g) - blockStart S.q k : ℕ) : ℝ) ≤ (countUpTo U n_a : ℝ) := by
      exact_mod_cast hcount_nat
    rwa [Nat.cast_sub hle_N] at h1
  have hNkg_real_pos : (0 : ℝ) < (blockStart S.q (k + g) : ℝ) := by
    exact_mod_cast hNkg_pos
  have hgrow_k := hgrow k hk_ge
  have hge : 1 - lam ≤ (countUpTo U n_a : ℝ) / (n_a + 1 : ℝ) := by
    have hna_cast : (n_a + 1 : ℝ) = (blockStart S.q (k + g) : ℝ) := by
      exact_mod_cast hna_succ
    rw [hna_cast, le_div_iff₀ hNkg_real_pos]
    nlinarith
  have hlt := hN₀ n_a hna_ge
  linarith

/-- Recursive construction of the witness sequence `(k_r, u_r)` when uniform `g`-step
exponential growth fails (`¬(iii) ⇒ ¬(i)` of Theorem 1(1)). -/
private noncomputable def negExpGrowthStep (S : ArithmeticSequence)
    (hfail : ∀ g : ℕ, 1 ≤ g → ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ lam * (blockStart S.q (k + g) : ℝ) < (blockStart S.q k : ℝ))
    (r u_prev : ℕ) :
    { k : ℕ // max (u_prev + 1) ((r + 1) * blockStart S.q (u_prev + 1) + 1) ≤ k ∧
      (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) * (blockStart S.q (k + (r + 2)) : ℝ) <
        (blockStart S.q k : ℝ) } := by
  apply Classical.indefiniteDescription
  refine hfail (r + 2) (by omega) _ (by positivity) ?_ _
  rw [div_lt_one (by positivity)]
  push_cast
  linarith

/-- Pairs `(k_r, u_r)` indexed by `r : ℕ` (representing `r + 1 ≥ 1` in the paper):
`u_prev = 0` at `r = 0`, `k_r ≥ max (u_prev + 1) ((r + 1) * N_{u_prev + 1} + 1)`,
`u_r = k_r + (r + 1)`. -/
private noncomputable def negExpGrowthPair (S : ArithmeticSequence)
    (hfail : ∀ g : ℕ, 1 ≤ g → ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ lam * (blockStart S.q (k + g) : ℝ) < (blockStart S.q k : ℝ)) :
    ℕ → ℕ × ℕ
  | 0 =>
    let k := (negExpGrowthStep S hfail 0 0).val
    (k, k + 1)
  | r + 1 =>
    let u_prev := (negExpGrowthPair S hfail r).2
    let k := (negExpGrowthStep S hfail (r + 1) u_prev).val
    (k, k + (r + 2))

private lemma sub_ratio_lt_reciprocal {start finish index : ℕ}
    (hle : start ≤ finish) (hpos : 0 < start)
    (hratio : (((index + 1 : ℕ) : ℝ) / ((index + 2 : ℕ) : ℝ)) * finish < start) :
    ((finish - start : ℕ) : ℝ) / start < 1 / ((index + 1 : ℕ) : ℝ) := by
  have hstart : (0 : ℝ) < start := by exact_mod_cast hpos
  have hone : (0 : ℝ) < ((index + 1 : ℕ) : ℝ) := by positivity
  have htwo : (0 : ℝ) < ((index + 2 : ℕ) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ htwo] at hratio
  rw [Nat.cast_sub hle, div_lt_div_iff₀ hstart hone]
  have hsucc : ((index + 2 : ℕ) : ℝ) = ((index + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at hratio
  nlinarith

/-- `¬(iii) ⇒ ¬(i)` of Theorem 1(1): failure of uniform `g`-step exponential growth
produces an explicit infinite `A = {u_r : r ≥ 0}` witnessing `WeaklyDLI S`. -/
theorem weaklyDLI_of_not_exp_growth (S : ArithmeticSequence)
    (hnot : ¬ ∃ g : ℕ, 1 ≤ g ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → (blockStart S.q k : ℝ) ≤ lam * (blockStart S.q (k + g) : ℝ)) :
    WeaklyDLI S := by
  have hfail : ∀ g : ℕ, 1 ≤ g → ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ lam * (blockStart S.q (k + g) : ℝ) < (blockStart S.q k : ℝ) := by
    intro g hg lam hlam0 hlam1 K
    by_contra hall
    push Not at hall
    exact hnot ⟨g, hg, lam, hlam0, hlam1, K, hall⟩
  let kseq : ℕ → ℕ := fun r => (negExpGrowthPair S hfail r).1
  let useq : ℕ → ℕ := fun r => (negExpGrowthPair S hfail r).2
  let uprev : ℕ → ℕ := fun r => match r with | 0 => 0 | r + 1 => useq r
  have hu_eq : ∀ r, useq r = kseq r + (r + 1) := by
    intro r
    cases r <;> rfl
  have hstep : ∀ r,
      max (uprev r + 1) ((r + 1) * blockStart S.q (uprev r + 1) + 1) ≤ kseq r ∧
      (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) *
          (blockStart S.q (kseq r + (r + 2)) : ℝ) <
        (blockStart S.q (kseq r) : ℝ) := by
    intro r
    cases r with
    | zero => exact (negExpGrowthStep S hfail 0 0).property
    | succ r => exact (negExpGrowthStep S hfail (r + 1) (useq r)).property
  have hk_gt_uprev (r : ℕ) : uprev r < kseq r :=
    le_trans (le_max_left _ _) (hstep r).1
  have hk_strictMono : StrictMono kseq := by
    apply strictMono_nat_of_lt_succ
    intro r
    have h1 : useq r < kseq (r + 1) := hk_gt_uprev (r + 1)
    have h2 : useq r = kseq r + (r + 1) := hu_eq r
    omega
  have hu_strictMono : StrictMono useq := by
    apply strictMono_nat_of_lt_succ
    intro r
    have h1 : kseq r < kseq (r + 1) := hk_strictMono (Nat.lt_succ_self r)
    have h2 : useq r = kseq r + (r + 1) := hu_eq r
    have h3 : useq (r + 1) = kseq (r + 1) + (r + 2) := hu_eq (r + 1)
    omega
  have hk_ge_pos (r : ℕ) : 1 ≤ kseq r :=
    Nat.succ_le_of_lt (Nat.zero_le (uprev r) |>.trans_lt (hk_gt_uprev r))
  have hNk_pos : ∀ r, 0 < blockStart S.q (kseq r) := fun r =>
    blockStart_pos S (hk_ge_pos r)
  have hprev_bound : ∀ r,
      (blockStart S.q (uprev r + 1) : ℝ) / (blockStart S.q (kseq r) : ℝ) <
        1 / ((r + 1 : ℕ) : ℝ) := by
    intro r
    have h1 : (r + 1) * blockStart S.q (uprev r + 1) + 1 ≤ kseq r :=
      le_trans (le_max_right _ _) (hstep r).1
    have h2 : kseq r ≤ blockStart S.q (kseq r) := le_blockStart S (kseq r)
    have h3 : (r + 1) * blockStart S.q (uprev r + 1) < blockStart S.q (kseq r) := by omega
    have h3r : ((r + 1 : ℕ) : ℝ) * (blockStart S.q (uprev r + 1) : ℝ) <
        (blockStart S.q (kseq r) : ℝ) := by exact_mod_cast h3
    have hNk : (0 : ℝ) < (blockStart S.q (kseq r) : ℝ) := by exact_mod_cast hNk_pos r
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hNk hr1]
    linarith
  have hcur_bound : ∀ r,
      ((blockStart S.q (useq r + 1) - blockStart S.q (kseq r) : ℕ) : ℝ) /
          (blockStart S.q (kseq r) : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by
    intro r
    have hu1 : useq r + 1 = kseq r + (r + 2) := by rw [hu_eq r]; omega
    have hratio := (hstep r).2
    rw [← hu1] at hratio
    exact sub_ratio_lt_reciprocal
      (blockStart_mono S (by omega)) (hNk_pos r) hratio
  -- Set `A = Set.range useq`, which is infinite since `useq` is strictly increasing.
  refine ⟨Set.range useq, Set.infinite_range_of_injective hu_strictMono.injective, ?_⟩
  intro m
  rw [hasDensityZero_iff]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (2 / ε)
  set R : ℕ := max m R₀
  refine ⟨blockStart S.q (kseq R), fun n hn => ?_⟩
  -- Find `r ≥ R` such that `N_{k_r} ≤ n < N_{k_{r+1}}`.
  have hex_gt : ∃ t : ℕ, n < blockStart S.q (kseq t) := by
    refine ⟨n + 1, ?_⟩
    have h1 : n + 1 ≤ kseq (n + 1) := hk_strictMono.id_le (n + 1)
    have h2 : kseq (n + 1) ≤ blockStart S.q (kseq (n + 1)) := le_blockStart S (kseq (n + 1))
    omega
  classical
  set t₀ : ℕ := Nat.find hex_gt
  have ht₀_gt : n < blockStart S.q (kseq t₀) := Nat.find_spec hex_gt
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have hteq : t₀ = 0 := by omega
    rw [hteq] at ht₀_gt
    have hR0 : blockStart S.q (kseq 0) ≤ blockStart S.q (kseq R) :=
      blockStart_mono S (hk_strictMono.monotone (Nat.zero_le R))
    omega
  set r : ℕ := t₀ - 1
  have hr_succ : r + 1 = t₀ := by omega
  have hn_lo : blockStart S.q (kseq r) ≤ n := by
    have hlt : r < t₀ := by omega
    have hnot_lt := Nat.find_min hex_gt hlt
    omega
  have hn_hi : n < blockStart S.q (kseq (r + 1)) := by
    rw [hr_succ]
    exact ht₀_gt
  have hr_ge_R : R ≤ r := by
    by_contra hlt
    push Not at hlt
    have hle1 : r + 1 ≤ R := Nat.succ_le_of_lt hlt
    have hle2 : blockStart S.q (kseq (r + 1)) ≤ blockStart S.q (kseq R) :=
      blockStart_mono S (hk_strictMono.monotone hle1)
    omega
  have hm_le_r : m ≤ r := le_trans (le_max_left m R₀) hr_ge_R
  have hR₀_le_r : R₀ ≤ r := le_trans (le_max_right m R₀) hr_ge_R
  -- Every `x ∈ L(A - m) ∩ {0, ..., n}` belongs to `[0, N_{uprev r + 1}) ∪ [N_{k_r}, N_{u_r + 1})`.
  have hsub_fin :
      (Finset.range (n + 1)).filter (fun x => x ∈ liftedSet S (shiftedBack (Set.range useq) m)) ⊆
        Finset.range (blockStart S.q (uprev r + 1)) ∪
          Finset.Ico (blockStart S.q (kseq r)) (blockStart S.q (useq r + 1)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hx ⊢
    rcases hx with ⟨hxn, hxlift⟩
    rcases hxlift with ⟨j, hjshift, hlo, hhi⟩
    rcases hjshift with ⟨i, hi_eq⟩
    -- Earlier selected blocks fit in the prefix, and later ones start past n.
    rcases lt_trichotomy i r with hiltr | rfl | higtr
    · left
      -- `j ≤ useq i ≤ useq (r - 1) = uprev r`, so `N_{j + 1} ≤ N_{uprev r + 1}`.
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hi_le : i ≤ r' := by omega
      have hj_le : j ≤ useq r' := by
        have := hu_strictMono.monotone hi_le
        omega
      have huprev : uprev r = useq r' := by simp [uprev, hr']
      rw [huprev]
      have hN_le : blockStart S.q (j + 1) ≤ blockStart S.q (useq r' + 1) :=
        blockStart_mono S (Nat.succ_le_succ hj_le)
      exact lt_of_lt_of_le hhi hN_le
    · right
      -- `i = r`, `j + m = useq r = kseq r + (r + 1)` and `m ≤ r`, so `kseq r ≤ j ≤ useq r`.
      have hkr_le_j : kseq r ≤ j := by
        have := hu_eq r
        omega
      have hj_le_ur : j ≤ useq r := by omega
      exact ⟨le_trans (blockStart_mono S hkr_le_j) hlo,
        lt_of_lt_of_le hhi (blockStart_mono S (Nat.succ_le_succ hj_le_ur))⟩
    · exfalso
      -- `i ≥ r + 1`, so `j = useq i - m = kseq i + (i + 1) - m ≥ kseq i ≥ kseq (r + 1)`.
      have hi_ge : r + 1 ≤ i := Nat.succ_le_of_lt higtr
      have hj_ge : kseq (r + 1) ≤ j := by
        have h1 := hk_strictMono.monotone hi_ge
        have h2 := hu_eq i
        omega
      have hN_ge : blockStart S.q (kseq (r + 1)) ≤ blockStart S.q j :=
        blockStart_mono S hj_ge
      omega
  have hcard_le :
      countUpTo (liftedSet S (shiftedBack (Set.range useq) m)) n ≤
        blockStart S.q (uprev r + 1) +
          (blockStart S.q (useq r + 1) - blockStart S.q (kseq r)) := by
    unfold countUpTo
    calc
      ((Finset.range (n + 1)).filter
          (fun x => x ∈ liftedSet S (shiftedBack (Set.range useq) m))).card
          ≤ (Finset.range (blockStart S.q (uprev r + 1)) ∪
              Finset.Ico (blockStart S.q (kseq r)) (blockStart S.q (useq r + 1))).card :=
        Finset.card_le_card hsub_fin
      _ ≤ (Finset.range (blockStart S.q (uprev r + 1))).card +
            (Finset.Ico (blockStart S.q (kseq r)) (blockStart S.q (useq r + 1))).card :=
        Finset.card_union_le _ _
      _ = blockStart S.q (uprev r + 1) +
            (blockStart S.q (useq r + 1) - blockStart S.q (kseq r)) := by
        simp [Nat.card_Ico]
  have hNk_pos_r : (0 : ℝ) < (blockStart S.q (kseq r) : ℝ) := by exact_mod_cast hNk_pos r
  have hNk_le_n1 : (blockStart S.q (kseq r) : ℝ) ≤ (n + 1 : ℝ) := by
    have : blockStart S.q (kseq r) ≤ n + 1 := by omega
    exact_mod_cast this
  have hcard_r :
      (countUpTo (liftedSet S (shiftedBack (Set.range useq) m)) n : ℝ) ≤
        (blockStart S.q (uprev r + 1) : ℝ) +
          ((blockStart S.q (useq r + 1) - blockStart S.q (kseq r) : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hsum_nonneg :
      (0 : ℝ) ≤ (blockStart S.q (uprev r + 1) : ℝ) +
        ((blockStart S.q (useq r + 1) - blockStart S.q (kseq r) : ℕ) : ℝ) := by
    positivity
  have htwo_lt : 2 / ((r + 1 : ℕ) : ℝ) < ε := by
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hR₀_lt : (2 : ℝ) / ε < ((r + 1 : ℕ) : ℝ) := by
      have h1 : (R₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hR₀_le_r
      have h2 : (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact lt_trans hR₀ (lt_of_le_of_lt h1 h2)
    rw [div_lt_iff₀ hr1_pos]
    rw [div_lt_iff₀ hε] at hR₀_lt
    linarith
  calc
    (countUpTo (liftedSet S (shiftedBack (Set.range useq) m)) n : ℝ) / (n + 1 : ℝ)
        ≤ ((blockStart S.q (uprev r + 1) : ℝ) +
            ((blockStart S.q (useq r + 1) - blockStart S.q (kseq r) : ℕ) : ℝ)) /
            (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right hcard_r (by positivity)
    _ ≤ ((blockStart S.q (uprev r + 1) : ℝ) +
            ((blockStart S.q (useq r + 1) - blockStart S.q (kseq r) : ℕ) : ℝ)) /
            (blockStart S.q (kseq r) : ℝ) :=
      div_le_div_of_nonneg_left hsum_nonneg hNk_pos_r hNk_le_n1
    _ = (blockStart S.q (uprev r + 1) : ℝ) / (blockStart S.q (kseq r) : ℝ) +
          ((blockStart S.q (useq r + 1) - blockStart S.q (kseq r) : ℕ) : ℝ) /
            (blockStart S.q (kseq r) : ℝ) :=
      add_div _ _ _
    _ < 1 / ((r + 1 : ℕ) : ℝ) + 1 / ((r + 1 : ℕ) : ℝ) :=
      add_lt_add (hprev_bound r) (hcur_bound r)
    _ = 2 / ((r + 1 : ℕ) : ℝ) := by ring
    _ < ε := htwo_lt

/-- **Theorem 1, Part 1 (`(i) ↔ (iii)`):** `S` fails to be weakly density-lifting invariant
if and only if `N_k` enjoys uniform `g`-step exponential growth `N_k ≤ λ N_{k+g}` (`0 < λ < 1`)
for some `g ≥ 1` and all sufficiently large `k`. -/
theorem not_weaklyDLI_iff_exp_growth (S : ArithmeticSequence) :
    ¬ WeaklyDLI S ↔
      ∃ g : ℕ, 1 ≤ g ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
          (blockStart S.q k : ℝ) ≤ lam * (blockStart S.q (k + g) : ℝ) := by
  constructor
  · intro hnot
    by_contra hno_exp
    exact hnot (weaklyDLI_of_not_exp_growth S hno_exp)
  · rintro ⟨g, hg, lam, _, hlam1, k₀, hgrow⟩ ⟨A, hAinf, hshifts⟩
    exact bounded_shift_of_exp_growth S hg hlam1 hgrow A hAinf (fun m _ => hshifts m)

/-- **Theorem 1, Part 1 (`(i) ↔ (ii)`):** `S` fails to be weakly density-lifting invariant
if and only if there is a uniform finite shift bound `g ≥ 1` ruling out infinite sets `A`
with `d(L(A - m)) = 0` for all `0 ≤ m < g`. -/
theorem not_weaklyDLI_iff_bounded_shift (S : ArithmeticSequence) :
    ¬ WeaklyDLI S ↔
      ∃ g : ℕ, 1 ≤ g ∧ ∀ A : Set ℕ, A.Infinite →
        ¬ ∀ m < g, HasDensityZero (liftedSet S (shiftedBack A m)) := by
  constructor
  · intro hnot
    rcases (not_weaklyDLI_iff_exp_growth S).1 hnot with ⟨g, hg, lam, _, hlam1, k₀, hgrow⟩
    exact ⟨g, hg, bounded_shift_of_exp_growth S hg hlam1 hgrow⟩
  · rintro ⟨g, _, hbound⟩ ⟨A, hAinf, hshifts⟩
    exact hbound A hAinf (fun m _ => hshifts m)

/-! ## Theorem 1, Part 2: Null-Lift Sets under Failure of Weak DLI -/

/-- The prefix-sum bound `∑_{i = k₀}^{K - 1} N_{i+1} ≤ (g / (1 - λ)) N_K` under
uniform `g`-step exponential growth `N_k ≤ λ N_{k+g}` (`k ≥ k₀`). -/
private lemma sum_blockStart_le_const_mul (S : ArithmeticSequence)
    {g : ℕ} (hg : 1 ≤ g) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {k₀ : ℕ}
    (hgrow : ∀ k, k₀ ≤ k → (blockStart S.q k : ℝ) ≤ lam * (blockStart S.q (k + g) : ℝ)) :
    ∀ K : ℕ, k₀ ≤ K →
      (∑ i ∈ Finset.Ico k₀ K, (blockStart S.q (i + 1) : ℝ)) ≤
        ((g : ℝ) / (1 - lam)) * (blockStart S.q K : ℝ) := by
  set C : ℝ := (g : ℝ) / (1 - lam)
  have h1mlam : 0 < 1 - lam := by linarith
  have hC_ge_g : (g : ℝ) ≤ C := by
    have h1 : (g : ℝ) * (1 - lam) ≤ (g : ℝ) := by nlinarith
    rwa [le_div_iff₀ h1mlam]
  have hClam : C * lam + (g : ℝ) = C := by
    dsimp only [C]
    field_simp
    ring
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro hK
    by_cases hsmall : K < k₀ + g
    · have hterm : ∀ i ∈ Finset.Ico k₀ K,
          (blockStart S.q (i + 1) : ℝ) ≤ (blockStart S.q K : ℝ) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        exact_mod_cast blockStart_mono S (Nat.succ_le_of_lt hi.2)
      have hcard : ((Finset.Ico k₀ K).card : ℝ) ≤ (g : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (by omega : K - k₀ ≤ g)
      calc
        ∑ i ∈ Finset.Ico k₀ K, (blockStart S.q (i + 1) : ℝ)
            ≤ ∑ _i ∈ Finset.Ico k₀ K, (blockStart S.q K : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico k₀ K).card : ℝ) * (blockStart S.q K : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (g : ℝ) * (blockStart S.q K : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ C * (blockStart S.q K : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge_g (by positivity)
    · have hge : k₀ + g ≤ K := by omega
      have hsplit : Finset.Ico k₀ K = Finset.Ico k₀ (K - g) ∪ Finset.Ico (K - g) K := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Ico k₀ (K - g)) (Finset.Ico (K - g) K) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_Ico] at hi1 hi2
        omega
      have hih :
          (∑ i ∈ Finset.Ico k₀ (K - g), (blockStart S.q (i + 1) : ℝ)) ≤
            C * (blockStart S.q (K - g) : ℝ) :=
        ih (K - g) (by omega) (by omega)
      have htail :
          (∑ i ∈ Finset.Ico (K - g) K, (blockStart S.q (i + 1) : ℝ)) ≤
            (g : ℝ) * (blockStart S.q K : ℝ) := by
        have hterm : ∀ i ∈ Finset.Ico (K - g) K,
            (blockStart S.q (i + 1) : ℝ) ≤ (blockStart S.q K : ℝ) := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          exact_mod_cast blockStart_mono S (Nat.succ_le_of_lt hi.2)
        have hcard : ((Finset.Ico (K - g) K).card : ℝ) = (g : ℝ) := by
          rw [Nat.card_Ico]
          exact_mod_cast (by omega : K - (K - g) = g)
        calc
          ∑ i ∈ Finset.Ico (K - g) K, (blockStart S.q (i + 1) : ℝ)
              ≤ ∑ _i ∈ Finset.Ico (K - g) K, (blockStart S.q K : ℝ) := Finset.sum_le_sum hterm
          _ = ((Finset.Ico (K - g) K).card : ℝ) * (blockStart S.q K : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = (g : ℝ) * (blockStart S.q K : ℝ) := by rw [hcard]
      have hgrow_step : (blockStart S.q (K - g) : ℝ) ≤ lam * (blockStart S.q K : ℝ) := by
        have h := hgrow (K - g) (by omega)
        have heq : K - g + g = K := by omega
        rwa [heq] at h
      have hC_nonneg : 0 ≤ C := by positivity
      calc
        ∑ i ∈ Finset.Ico k₀ K, (blockStart S.q (i + 1) : ℝ)
            = (∑ i ∈ Finset.Ico k₀ (K - g), (blockStart S.q (i + 1) : ℝ)) +
              (∑ i ∈ Finset.Ico (K - g) K, (blockStart S.q (i + 1) : ℝ)) := by
          rw [hsplit, Finset.sum_union hdisj]
        _ ≤ C * (blockStart S.q (K - g) : ℝ) + (g : ℝ) * (blockStart S.q K : ℝ) :=
          add_le_add hih htail
        _ ≤ C * (lam * (blockStart S.q K : ℝ)) + (g : ℝ) * (blockStart S.q K : ℝ) := by
          nlinarith
        _ = (C * lam + (g : ℝ)) * (blockStart S.q K : ℝ) := by ring
        _ = C * (blockStart S.q K : ℝ) := by rw [hClam]

private lemma block_ratio_eventually_small (S : ArithmeticSequence) (D : Set ℕ) :
    HasDensityZero (liftedSet S D) →
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ∈ D, K ≤ k →
        ((S.q (k + 1) - 1 : ℕ) : ℝ) / (blockStart S.q (k + 1) : ℝ) < ε := by
  intro hzero ε hε
  rw [hasDensityZero_iff] at hzero
  rcases hzero ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun k hkD hk => ?_⟩
  have hNk1_pos : 1 ≤ blockStart S.q (k + 1) := by
    have := le_blockStart S (k + 1)
    omega
  set nk : ℕ := blockStart S.q (k + 1) - 1
  have hnk_ge : N₀ ≤ nk := by
    have := le_blockStart S (k + 1)
    omega
  have hnk_succ : nk + 1 = blockStart S.q (k + 1) := by omega
  have hsub : ∀ x, blockStart S.q k ≤ x → x < blockStart S.q (k + 1) →
      x ∈ liftedSet S D := fun x hlo hhi => ⟨k, hkD, hlo, hhi⟩
  have hcount : S.q (k + 1) - 1 ≤ countUpTo (liftedSet S D) nk := by
    have h1 := sub_le_countUpTo_of_Ico_subset (blockStart_mono S (Nat.le_succ k))
      (by omega : blockStart S.q (k + 1) ≤ nk + 1) hsub
    have h2 : blockStart S.q (k + 1) - blockStart S.q k = S.q (k + 1) - 1 := by
      rw [blockStart_succ]; omega
    rwa [h2] at h1
  have hcount_r : ((S.q (k + 1) - 1 : ℕ) : ℝ) ≤ (countUpTo (liftedSet S D) nk : ℝ) := by
    exact_mod_cast hcount
  have hnk_cast : (nk + 1 : ℝ) = (blockStart S.q (k + 1) : ℝ) := by
    exact_mod_cast hnk_succ
  have hlt := hN₀ nk hnk_ge
  rw [hnk_cast] at hlt
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hcount_r (by positivity)) hlt

/-- **Theorem 1, Part 2:** When `S` is not weakly dli, a set `D ⊆ ℕ` has lifted density
zero `d(L(D)) = 0` if and only if `w_k / N_{k+1} → 0` along `k ∈ D`. -/
theorem hasDensityZero_liftedSet_iff_of_not_weaklyDLI (S : ArithmeticSequence)
    (hnot : ¬ WeaklyDLI S) (D : Set ℕ) :
    HasDensityZero (liftedSet S D) ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ∈ D, K ≤ k →
        ((S.q (k + 1) - 1 : ℕ) : ℝ) / (blockStart S.q (k + 1) : ℝ) < ε := by
  constructor
  · exact block_ratio_eventually_small S D
  · -- Sufficient direction: use uniform `g`-step growth and the prefix-sum bound.
    intro hlim
    rcases (not_weaklyDLI_iff_exp_growth S).1 hnot with ⟨g, hg, lam, hlam0, hlam1, k₀, hgrow⟩
    set C : ℝ := (g : ℝ) / (1 - lam)
    have hC_pos : 0 < C := by
      have : 0 < 1 - lam := by linarith
      positivity
    rw [hasDensityZero_iff]
    intro ε hε
    set δ : ℝ := ε / (2 * (C + 1))
    have hδ_pos : 0 < δ := by positivity
    rcases hlim δ hδ_pos with ⟨K₀, hK₀⟩
    set K₁ : ℕ := max (max k₀ K₀) 1
    have hK₁_k₀ : k₀ ≤ K₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hK₁_K₀ : K₀ ≤ K₁ := le_trans (le_max_right _ _) (le_max_left _ _)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * (blockStart S.q K₁ : ℝ)) / ε)
    refine ⟨max (blockStart S.q K₁) N₁, fun n hn => ?_⟩
    have hn_ge_NK1 : blockStart S.q K₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge_N1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    set K : ℕ := blockIndex S n
    have hK_ge_K1 : K₁ ≤ K := blockIndex_ge_of_blockStart_le S hn_ge_NK1
    have hNK_le_n : blockStart S.q K ≤ n := blockStart_blockIndex_le S n
    have hn_lt_NK1 : n < blockStart S.q (K + 1) := lt_blockStart_blockIndex_succ S n
    -- Partition `L(D) ∩ {0, ..., n}` into blocks `< K₁`, blocks in `[K₁, K)`, and block `K`.
    classical
    let F := (Finset.range (n + 1)).filter (fun x => x ∈ liftedSet S D)
    let F_pre := Finset.range (blockStart S.q K₁)
    let F_mid := ((Finset.Ico K₁ K).filter (fun i => i ∈ D)).biUnion
      (fun i => Finset.Ico (blockStart S.q i) (blockStart S.q (i + 1)))
    let F_top := if K ∈ D then Finset.Ico (blockStart S.q K) (n + 1) else ∅
    have hF_sub : F ⊆ F_pre ∪ (F_mid ∪ F_top) := by
      intro x hx
      simp only [F, Finset.mem_filter, Finset.mem_range] at hx
      rcases hx with ⟨hxn, hxlift⟩
      rw [mem_liftedSet_iff] at hxlift
      set i := blockIndex S x
      have hi_le_K : i ≤ K := by
        by_contra hgt
        push Not at hgt
        have h1 : blockStart S.q (K + 1) ≤ blockStart S.q i :=
          blockStart_mono S (Nat.succ_le_of_lt hgt)
        have h2 : blockStart S.q i ≤ x := blockStart_blockIndex_le S x
        omega
      by_cases hi_lt_K1 : i < K₁
      · apply Finset.mem_union_left
        simp only [F_pre, Finset.mem_range]
        exact lt_of_lt_of_le (lt_blockStart_blockIndex_succ S x)
          (blockStart_mono S (Nat.succ_le_of_lt hi_lt_K1))
      · apply Finset.mem_union_right
        by_cases hi_lt_K : i < K
        · apply Finset.mem_union_left
          simp only [F_mid, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨i, ⟨⟨by omega, hi_lt_K⟩, hxlift⟩,
            blockStart_blockIndex_le S x, lt_blockStart_blockIndex_succ S x⟩
        · apply Finset.mem_union_right
          have hi_eq_K : i = K := by omega
          have hKD : K ∈ D := by rwa [← hi_eq_K]
          simp only [F_top, ite_eq_left hKD, Finset.mem_Ico]
          exact ⟨by rw [← hi_eq_K]; exact blockStart_blockIndex_le S x, by omega⟩
    have hF_card : F.card ≤ F_pre.card + (F_mid.card + F_top.card) :=
      (Finset.card_le_card hF_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    -- Bound each of the three pieces.
    have hpre_card : (F_pre.card : ℝ) = (blockStart S.q K₁ : ℝ) := by
      simp [F_pre]
    have hmid_bound : (F_mid.card : ℝ) ≤ δ * C * (n + 1 : ℝ) := by
      have h1 : F_mid.card ≤
          ∑ i ∈ (Finset.Ico K₁ K).filter (fun i => i ∈ D), (S.q (i + 1) - 1) := by
        calc
          F_mid.card ≤ ∑ i ∈ (Finset.Ico K₁ K).filter (fun i => i ∈ D),
              (Finset.Ico (blockStart S.q i) (blockStart S.q (i + 1))).card :=
            Finset.card_biUnion_le
          _ = ∑ i ∈ (Finset.Ico K₁ K).filter (fun i => i ∈ D), (S.q (i + 1) - 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Nat.card_Ico, blockStart_succ]
            omega
      have h1r : (F_mid.card : ℝ) ≤
          ∑ i ∈ (Finset.Ico K₁ K).filter (fun i => i ∈ D), ((S.q (i + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h2r :
          (∑ i ∈ (Finset.Ico K₁ K).filter (fun i => i ∈ D), ((S.q (i + 1) - 1 : ℕ) : ℝ)) ≤
            ∑ i ∈ (Finset.Ico K₁ K).filter (fun i => i ∈ D),
              δ * (blockStart S.q (i + 1) : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi
        have hlt := hK₀ i hi.2 (le_trans hK₁_K₀ hi.1.1)
        have hpos : (0 : ℝ) < (blockStart S.q (i + 1) : ℝ) := by
          exact_mod_cast blockStart_pos S (by omega : 1 ≤ i + 1)
        exact le_of_lt ((div_lt_iff₀ hpos).1 hlt)
      have hsub_ico : (Finset.Ico K₁ K).filter (fun i => i ∈ D) ⊆ Finset.Ico k₀ K := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        exact ⟨le_trans hK₁_k₀ hi.1.1, hi.1.2⟩
      have h3r :
          (∑ i ∈ (Finset.Ico K₁ K).filter (fun i => i ∈ D), δ * (blockStart S.q (i + 1) : ℝ)) ≤
            ∑ i ∈ Finset.Ico k₀ K, δ * (blockStart S.q (i + 1) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ => by positivity)
      have h4r := sum_blockStart_le_const_mul S hg hlam0 hlam1 hgrow K (le_trans hK₁_k₀ hK_ge_K1)
      have hNK_le_n1 : (blockStart S.q K : ℝ) ≤ (n + 1 : ℝ) := by
        exact_mod_cast (by omega : blockStart S.q K ≤ n + 1)
      calc
        (F_mid.card : ℝ)
            ≤ ∑ i ∈ Finset.Ico k₀ K, δ * (blockStart S.q (i + 1) : ℝ) :=
          le_trans h1r (le_trans h2r h3r)
        _ = δ * ∑ i ∈ Finset.Ico k₀ K, (blockStart S.q (i + 1) : ℝ) := by
          rw [← Finset.mul_sum]
        _ ≤ δ * (C * (blockStart S.q K : ℝ)) :=
          mul_le_mul_of_nonneg_left h4r hδ_pos.le
        _ ≤ δ * (C * (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNK_le_n1 hC_pos.le) hδ_pos.le
        _ = δ * C * (n + 1 : ℝ) := by ring
    have htop_bound : (F_top.card : ℝ) ≤ δ * (n + 1 : ℝ) := by
      by_cases hKD : K ∈ D
      · simp only [F_top, ite_eq_left_iff.mpr (fun h => (h hKD).elim), Nat.card_Ico]
        have hlt := hK₀ K hKD (le_trans hK₁_K₀ hK_ge_K1)
        have hNK1_pos : (0 : ℝ) < (blockStart S.q (K + 1) : ℝ) := by
          exact_mod_cast blockStart_pos S (by omega : 1 ≤ K + 1)
        have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hn1_le : (n + 1 : ℝ) ≤ (blockStart S.q (K + 1) : ℝ) := by
          exact_mod_cast (by omega : n + 1 ≤ blockStart S.q (K + 1))
        have hNK_le : (blockStart S.q K : ℝ) ≤ (n + 1 : ℝ) := by
          exact_mod_cast (by omega : blockStart S.q K ≤ n + 1)
        have hwK : ((S.q (K + 1) - 1 : ℕ) : ℝ) =
            (blockStart S.q (K + 1) : ℝ) - (blockStart S.q K : ℝ) := by
          have h := blockStart_succ S.q K
          have h1 : (blockStart S.q (K + 1) : ℝ) =
              (blockStart S.q K : ℝ) + ((S.q (K + 1) - 1 : ℕ) : ℝ) := by
            exact_mod_cast h
          linarith
        have hdiv : ((n + 1 - blockStart S.q K : ℕ) : ℝ) / (n + 1 : ℝ) ≤
            ((S.q (K + 1) - 1 : ℕ) : ℝ) / (blockStart S.q (K + 1) : ℝ) := by
          rw [Nat.cast_sub (by omega : blockStart S.q K ≤ n + 1), Nat.cast_add, Nat.cast_one, hwK,
            sub_div, sub_div, div_self hn1_pos.ne', div_self hNK1_pos.ne']
          have hle_div :
              (blockStart S.q K : ℝ) / (blockStart S.q (K + 1) : ℝ) ≤
                (blockStart S.q K : ℝ) / (n + 1 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hn1_pos hn1_le
          linarith
        have hlt' : ((n + 1 - blockStart S.q K : ℕ) : ℝ) / (n + 1 : ℝ) < δ :=
          lt_of_le_of_lt hdiv hlt
        exact le_of_lt ((div_lt_iff₀ hn1_pos).1 hlt')
      · simp only [F_top, ite_eq_right hKD, Finset.card_empty, Nat.cast_zero]
        positivity
    have hpre_lt : (blockStart S.q K₁ : ℝ) / (n + 1 : ℝ) < ε / 2 := by
      have h1 : (2 * (blockStart S.q K₁ : ℝ)) / ε < (n + 1 : ℝ) := by
        have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_N1
        linarith
      have h2 : 2 * (blockStart S.q K₁ : ℝ) < ε * (n + 1 : ℝ) := by
        rw [div_lt_iff₀ hε] at h1
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
      linarith
    have hcard_r : (countUpTo (liftedSet S D) n : ℝ) ≤
        (blockStart S.q K₁ : ℝ) + δ * C * (n + 1 : ℝ) + δ * (n + 1 : ℝ) := by
      have hF_r : (F.card : ℝ) ≤ (F_pre.card : ℝ) + ((F_mid.card : ℝ) + (F_top.card : ℝ)) := by
        exact_mod_cast hF_card
      change (F.card : ℝ) ≤ _
      linarith [hpre_card, hmid_bound, htop_bound]
    have hδ_eq : δ * (C + 1) = ε / 2 := by
      dsimp only [δ]
      have hne : C + 1 ≠ 0 := by positivity
      field_simp
    have hpos_n1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    calc
      (countUpTo (liftedSet S D) n : ℝ) / (n + 1 : ℝ)
          ≤ ((blockStart S.q K₁ : ℝ) + δ * C * (n + 1 : ℝ) + δ * (n + 1 : ℝ)) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right hcard_r hpos_n1.le
      _ = (blockStart S.q K₁ : ℝ) / (n + 1 : ℝ) + δ * (C + 1) := by
        field_simp
        ring
      _ = (blockStart S.q K₁ : ℝ) / (n + 1 : ℝ) + ε / 2 := by rw [hδ_eq]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε

end DasGhoshAziz2501Q326
