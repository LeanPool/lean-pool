/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.DensityLifting.Defs
public import LeanPool.DensityLifting.WeakDLI

/-!
# ContinuumEmbedding: Telescoping Cantor-Series Embedding on Divergent Null-Lift Sets

This module formalizes Theorem 1, Part 3 of the proof for Problem 3.26
(Das–Ghosh–Aziz, JLMS 2025).

## Contents
- Basic growth and divisibility properties of `S.a` (`a_pos`, `two_pow_le_a`, `a_dvd_of_le`).
- The telescoping identity `(1)`:
  `∑' i, (q_{M + 1 + i} - 1) / a_{M + 1 + i} = 1 / a_M`.
- The Cantor-series map `cantorEmbed S D : (D → Bool) → AddCircle (1 : ℝ)` sending a
  binary sequence `(s_k)_{k ∈ D}` to `π(∑_{k ∈ D} s_k / a_{k+1})`.
- **Theorem 1, Part 3** (`continuum_embedding_of_divergent_null_lift`,
  `not_countable_of_divergent_null_lift`): whenever `D ⊆ ℕ` is infinite with
  `q_{k+1} → ∞` along `D` and `d(L(D)) = 0`, `cantorEmbed S D` injects `{0, 1}^D`
  into `t^s_{(d_n)}(𝕋) ∩ t_{(a_k)}(𝕋)`, forcing `t^s_{(d_n)}(𝕋)` to be uncountable.
-/

@[expose] public section

namespace DasGhoshAziz2501Q326

open scoped BigOperators Topology
open Filter

/-! ## Characterized Subgroup `t_{(a_k)}(𝕋)` and Basic Properties of `a_k` -/

/-- The classically characterized subgroup `t_{(a_k)}(𝕋) = {x ∈ 𝕋 : ‖a_k x‖ → 0}`. -/
def Characterized (S : ArithmeticSequence) : Set (AddCircle (1 : ℝ)) :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → dist ((S.a k : ℤ) • x) 0 < ε}

theorem two_pow_le_a (S : ArithmeticSequence) (k : ℕ) : 2 ^ k ≤ S.a k := by
  induction k with
  | zero => simp [S.a_zero]
  | succ k ih =>
    rw [S.a_step k, pow_succ]
    exact Nat.mul_le_mul ih (S.q_ge_two k)

theorem a_pos (S : ArithmeticSequence) (k : ℕ) : 0 < S.a k := by
  have h1 : 0 < 2 ^ k := by positivity
  exact lt_of_lt_of_le h1 (two_pow_le_a S k)

theorem a_dvd_of_le (S : ArithmeticSequence) {i j : ℕ} (h : i ≤ j) : S.a i ∣ S.a j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact dvd_refl _
    · rw [S.a_step j]
      exact dvd_mul_of_dvd_left (ih (Nat.lt_succ_iff.mp hlt)) _

theorem a_le_of_le (S : ArithmeticSequence) {i j : ℕ} (h : i ≤ j) : S.a i ≤ S.a j :=
  Nat.le_of_dvd (a_pos S j) (a_dvd_of_le S h)

/-! ## Telescoping Identity `(1)` -/

/-- The `k`-th telescoping weight `(q_{k+1} - 1) / a_{k+1} = 1/a_k - 1/a_{k+1}`. -/
noncomputable def tailWeight (S : ArithmeticSequence) (k : ℕ) : ℝ :=
  ((S.q (k + 1) - 1 : ℕ) : ℝ) / (S.a (k + 1) : ℝ)

theorem tailWeight_nonneg (S : ArithmeticSequence) (k : ℕ) : 0 ≤ tailWeight S k := by
  unfold tailWeight
  positivity

theorem one_div_a_le_tailWeight (S : ArithmeticSequence) (k : ℕ) :
    (1 : ℝ) / (S.a (k + 1) : ℝ) ≤ tailWeight S k := by
  unfold tailWeight
  have hq : 1 ≤ S.q (k + 1) - 1 := blockLen_pos S k
  have hqr : (1 : ℝ) ≤ ((S.q (k + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hq
  exact div_le_div_of_nonneg_right hqr (by positivity)

theorem tailWeight_eq_sub (S : ArithmeticSequence) (k : ℕ) :
    tailWeight S k = (1 : ℝ) / (S.a k : ℝ) - (1 : ℝ) / (S.a (k + 1) : ℝ) := by
  unfold tailWeight
  have ha : (S.a k : ℝ) ≠ 0 := by exact_mod_cast (a_pos S k).ne'
  have hq_ge : 2 ≤ S.q (k + 1) := S.q_ge_two k
  have hq_ne : (S.q (k + 1) : ℝ) ≠ 0 := by
    have : 0 < S.q (k + 1) := by omega
    exact_mod_cast this.ne'
  have hstep : (S.a (k + 1) : ℝ) = (S.a k : ℝ) * (S.q (k + 1) : ℝ) := by
    exact_mod_cast S.a_step k
  have hsub : ((S.q (k + 1) - 1 : ℕ) : ℝ) = (S.q (k + 1) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.q (k + 1))]
    simp
  rw [hstep, hsub]
  field_simp

theorem sum_range_tailWeight (S : ArithmeticSequence) (M N : ℕ) :
    ∑ i ∈ Finset.range N, tailWeight S (M + i) =
      (1 : ℝ) / (S.a M : ℝ) - (1 : ℝ) / (S.a (M + N) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, tailWeight_eq_sub S (M + N)]
    have heq : M + (N + 1) = M + N + 1 := by omega
    rw [heq]
    ring

/-- **Telescoping identity `(1)`:** `∑' i, (q_{M+1+i} - 1) / a_{M+1+i} = 1 / a_M`. -/
theorem hasSum_tailWeight_shift (S : ArithmeticSequence) (M : ℕ) :
    HasSum (fun i => tailWeight S (M + i)) ((1 : ℝ) / (S.a M : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => tailWeight_nonneg S (M + i))]
  have hinv_zero : Tendsto (fun N : ℕ => (1 : ℝ) / (S.a (M + N) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    have hpow : 2 ^ N ≤ S.a (M + N) :=
      le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_add_left N M))
        (two_pow_le_a S (M + N))
    have hpow_r : (2 : ℝ) ^ N ≤ (S.a (M + N) : ℝ) := by exact_mod_cast hpow
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    calc
      (1 : ℝ) / (S.a (M + N) : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ N) :=
        one_div_le_one_div_of_le h2pos hpow_r
      _ = (1 / 2 : ℝ) ^ N := by rw [one_div_pow]
  have hlim :
      Tendsto (fun N : ℕ => (1 : ℝ) / (S.a M : ℝ) - (1 : ℝ) / (S.a (M + N) : ℝ))
        atTop (𝓝 ((1 : ℝ) / (S.a M : ℝ) - 0)) :=
    tendsto_const_nhds.sub hinv_zero
  simpa only [sum_range_tailWeight S M, sub_zero] using hlim

theorem summable_tailWeight_shift (S : ArithmeticSequence) (M : ℕ) :
    Summable (fun i => tailWeight S (M + i)) :=
  (hasSum_tailWeight_shift S M).summable

theorem tsum_tailWeight_shift (S : ArithmeticSequence) (M : ℕ) :
    (∑' i : ℕ, tailWeight S (M + i)) = (1 : ℝ) / (S.a M : ℝ) :=
  (hasSum_tailWeight_shift S M).tsum_eq

theorem summable_tailWeight (S : ArithmeticSequence) : Summable (tailWeight S) := by
  simpa using summable_tailWeight_shift S 0

theorem tsum_tailWeight (S : ArithmeticSequence) : (∑' k : ℕ, tailWeight S k) = 1 := by
  have h := tsum_tailWeight_shift S 0
  simpa [S.a_zero] using h

/-! ## Complement of a Null-Lift Set is Infinite -/

/-- If `d(L(D)) = 0`, then `Dᶜ` is infinite; otherwise `L(D)` would be cofinite. -/
theorem infinite_compl_of_hasDensityZero_liftedSet (S : ArithmeticSequence) {D : Set ℕ}
    (hD : HasDensityZero (liftedSet S D)) : Dᶜ.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- Find an upper bound `M` for all elements of `Dᶜ`.
  have hbdd : ∃ M : ℕ, ∀ k : ℕ, M ≤ k → k ∈ D := by
    by_cases hne : Dᶜ.Nonempty
    · obtain ⟨m, hm⟩ := hfin.exists_maximal hne
      refine ⟨m + 1, fun k hk => ?_⟩
      by_contra hkD
      have hle : m ≤ k := by omega
      have hge : k ≤ m := hm.2 hkD hle
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun k _ => ?_⟩
      by_contra hkD
      have : k ∈ (∅ : Set ℕ) := by rw [← hne]; exact hkD
      exact this
  rcases hbdd with ⟨M, hM⟩
  -- Every `n ≥ N_M` belongs to `L(D)`, forcing density ≥ 1/2 at large `n`.
  rw [hasDensityZero_iff] at hD
  rcases hD (1 / 2) (by norm_num) with ⟨N₀, hN₀⟩
  set n : ℕ := max N₀ (2 * blockStart S.q M + 1)
  have hsub : ∀ x, blockStart S.q M ≤ x → x < n + 1 → x ∈ liftedSet S D := by
    intro x hlo _
    rw [mem_liftedSet_iff]
    exact hM (blockIndex S x) (blockIndex_ge_of_blockStart_le S hlo)
  have hcount : n + 1 - blockStart S.q M ≤ countUpTo (liftedSet S D) n :=
    sub_le_countUpTo_of_Ico_subset (by omega) le_rfl hsub
  have hge_half : (1 / 2 : ℝ) ≤ (countUpTo (liftedSet S D) n : ℝ) / (n + 1 : ℝ) := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    have h1 : (n + 1 : ℕ) ≤ 2 * (n + 1 - blockStart S.q M) := by omega
    have h2 : (n + 1 : ℕ) ≤ 2 * countUpTo (liftedSet S D) n :=
      le_trans h1 (Nat.mul_le_mul_left 2 hcount)
    have h2r : (n + 1 : ℝ) ≤ 2 * (countUpTo (liftedSet S D) n : ℝ) := by exact_mod_cast h2
    linarith
  have hlt := hN₀ n (le_max_left _ _)
  linarith

/-! ## Cantor-Series Map `cantorEmbed S D : (D → Bool) → AddCircle (1 : ℝ)` -/

/-- Binary Cantor digit `c_{k+1}(s)` supported on `k ∈ D`. -/
noncomputable def cantorDigit (D : Set ℕ) (s : D → Bool) (k : ℕ) : ℕ := by
  classical
  exact if h : k ∈ D then if s ⟨k, h⟩ then 1 else 0 else 0

/-- The `k`-th term `c_{k+1}(s) / a_{k+1}` of the Cantor series `x(s)`. -/
noncomputable def cantorTerm (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool) (k : ℕ) : ℝ :=
  (cantorDigit D s k : ℝ) / (S.a (k + 1) : ℝ)

/-- Real value `x(s) = ∑_{k=0}^∞ c_{k+1}(s) / a_{k+1}`. -/
noncomputable def cantorReal (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool) : ℝ :=
  ∑' k : ℕ, cantorTerm S D s k

/-- Circle image `Φ(s) = π(x(s)) ∈ ℝ/ℤ`. -/
noncomputable def cantorEmbed (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool) :
    AddCircle (1 : ℝ) :=
  (cantorReal S D s : AddCircle (1 : ℝ))

private lemma cantorDigit_le_one (D : Set ℕ) (s : D → Bool) (k : ℕ) :
    cantorDigit D s k ≤ 1 := by
  classical
  unfold cantorDigit
  split_ifs <;> omega

private lemma cantorDigit_eq_zero_of_not_mem (D : Set ℕ) (s : D → Bool) {k : ℕ} (hk : k ∉ D) :
    cantorDigit D s k = 0 := by
  classical
  unfold cantorDigit
  simp [hk]

private lemma cantorTerm_nonneg (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool) (k : ℕ) :
    0 ≤ cantorTerm S D s k := by
  unfold cantorTerm
  positivity

private lemma cantorTerm_le_one_div (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool) (k : ℕ) :
    cantorTerm S D s k ≤ (1 : ℝ) / (S.a (k + 1) : ℝ) := by
  unfold cantorTerm
  have h : (cantorDigit D s k : ℝ) ≤ 1 := by exact_mod_cast cantorDigit_le_one D s k
  exact div_le_div_of_nonneg_right h (by positivity)

private lemma cantorTerm_le_tailWeight (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool) (k : ℕ) :
    cantorTerm S D s k ≤ tailWeight S k :=
  le_trans (cantorTerm_le_one_div S D s k) (one_div_a_le_tailWeight S k)

private lemma summable_cantorTerm (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool) :
    Summable (cantorTerm S D s) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg S D s) (cantorTerm_le_tailWeight S D s)
    (summable_tailWeight S)

private lemma summable_cantorTerm_shift (S : ArithmeticSequence) (D : Set ℕ) (s : D → Bool)
    (M : ℕ) : Summable (fun i => cantorTerm S D s (M + i)) :=
  Summable.of_nonneg_of_le (fun i => cantorTerm_nonneg S D s (M + i))
    (fun i => cantorTerm_le_tailWeight S D s (M + i)) (summable_tailWeight_shift S M)

/-- Helper: if `∀ i, 0 ≤ f i` and `Summable f`, then `f d ≤ ∑' i, f i`. -/
private lemma single_le_tsum_of_nonneg {f : ℕ → ℝ} (hsum : Summable f)
    (hnn : ∀ i, 0 ≤ f i) (d : ℕ) : f d ≤ ∑' i : ℕ, f i :=
  hsum.le_tsum d (fun i _ => hnn i)

/-- Range bound `0 ≤ x(s) < 1` whenever `Dᶜ` is nonempty. -/
theorem cantorReal_mem_Ico (S : ArithmeticSequence) {D : Set ℕ}
    (hcompl : Dᶜ.Nonempty) (s : D → Bool) :
    0 ≤ cantorReal S D s ∧ cantorReal S D s < 1 := by
  constructor
  · exact tsum_nonneg (cantorTerm_nonneg S D s)
  · rcases hcompl with ⟨k₀, hk₀⟩
    have hdiff_nn : ∀ k, 0 ≤ tailWeight S k - cantorTerm S D s k := fun k =>
      sub_nonneg.2 (cantorTerm_le_tailWeight S D s k)
    have hdiff_sum : Summable (fun k => tailWeight S k - cantorTerm S D s k) :=
      (summable_tailWeight S).sub (summable_cantorTerm S D s)
    have hterm_k₀ : (1 : ℝ) / (S.a (k₀ + 1) : ℝ) ≤
        tailWeight S k₀ - cantorTerm S D s k₀ := by
      have hc0 : cantorTerm S D s k₀ = 0 := by
        unfold cantorTerm
        rw [cantorDigit_eq_zero_of_not_mem D s hk₀]
        simp
      rw [hc0, sub_zero]
      exact one_div_a_le_tailWeight S k₀
    have htsum_ge : (1 : ℝ) / (S.a (k₀ + 1) : ℝ) ≤
        ∑' k : ℕ, (tailWeight S k - cantorTerm S D s k) :=
      le_trans hterm_k₀ (single_le_tsum_of_nonneg hdiff_sum hdiff_nn k₀)
    have htsum_sub :
        (∑' k : ℕ, (tailWeight S k - cantorTerm S D s k)) =
          1 - cantorReal S D s := by
      rw [(summable_tailWeight S).tsum_sub (summable_cantorTerm S D s),
        tsum_tailWeight S]
      rfl
    have hpos : (0 : ℝ) < (1 : ℝ) / (S.a (k₀ + 1) : ℝ) := by
      have := a_pos S (k₀ + 1)
      positivity
    linarith

/-- Helper: `dist ((y : ℝ) : AddCircle 1) 0 ≤ |y|`. -/
private lemma addCircle_dist_coe_zero_le_abs (y : ℝ) :
    dist ((y : ℝ) : AddCircle (1 : ℝ)) 0 ≤ |y| := by
  rw [dist_zero_right, AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  simpa using round_le y 0

/-- An integer translation leaves the image of a real in the circle unchanged. -/
private lemma addCircle_coe_int_add (P : ℤ) (R : ℝ) :
    (((P : ℝ) + R : ℝ) : AddCircle (1 : ℝ)) = (R : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.mk_add]
  have hP : ((P : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨P, by simp⟩
  rw [hP, zero_add]

/-- Injectivity of `cantorEmbed S D : (D → Bool) → AddCircle (1 : ℝ)` when `Dᶜ` is infinite. -/
theorem cantorEmbed_injective (S : ArithmeticSequence) {D : Set ℕ}
    (hcompl : Dᶜ.Infinite) : Function.Injective (cantorEmbed S D) := by
  -- At the first differing index, the digit 1 gives the larger Cantor series.
  have hgt_of_first_diff : ∀ (s s' : D → Bool) (m : ℕ) (hm : m ∈ D),
      (∀ k < m, cantorDigit D s k = cantorDigit D s' k) →
      s ⟨m, hm⟩ = true → s' ⟨m, hm⟩ = false →
      0 < cantorReal S D s - cantorReal S D s' := by
    intro s s' m hm hpre hsm hs'm
    obtain ⟨k₁, hk₁compl, hk₁gt⟩ := hcompl.exists_gt m
    have hk₁_not : k₁ ∉ D := hk₁compl
    set d : ℕ := k₁ - (m + 1)
    have hd_eq : m + 1 + d = k₁ := by omega
    have hsplit_s := (summable_cantorTerm S D s).sum_add_tsum_nat_add (m + 1)
    have hsplit_s' := (summable_cantorTerm S D s').sum_add_tsum_nat_add (m + 1)
    have hpre_sum :
        (∑ k ∈ Finset.range (m + 1), cantorTerm S D s k) -
          (∑ k ∈ Finset.range (m + 1), cantorTerm S D s' k) =
        (1 : ℝ) / (S.a (m + 1) : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hEq :
          ∑ k ∈ Finset.range m, cantorTerm S D s k =
            ∑ k ∈ Finset.range m, cantorTerm S D s' k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        unfold cantorTerm
        rw [hpre k (Finset.mem_range.1 hk)]
      rw [hEq]
      have hdm : cantorDigit D s m = 1 := by
        classical
        unfold cantorDigit
        simp [hm, hsm]
      have hd'm : cantorDigit D s' m = 0 := by
        classical
        unfold cantorDigit
        simp [hm, hs'm]
      unfold cantorTerm
      rw [hdm, hd'm]
      simp
    -- Bound the tail difference `∑' i, (cantorTerm s' (m+1+i) - cantorTerm s (m+1+i))`.
    let tailDiff : ℕ → ℝ := fun i =>
      tailWeight S (m + 1 + i) - (cantorTerm S D s' (m + 1 + i) - cantorTerm S D s (m + 1 + i))
    have htd_nn : ∀ i, 0 ≤ tailDiff i := by
      intro i
      dsimp only [tailDiff]
      have h1 := cantorTerm_le_tailWeight S D s' (m + 1 + i)
      have h2 := cantorTerm_nonneg S D s (m + 1 + i)
      linarith
    have htd_sum : Summable tailDiff :=
      (summable_tailWeight_shift S (m + 1)).sub
        ((summable_cantorTerm_shift S D s' (m + 1)).sub (summable_cantorTerm_shift S D s (m + 1)))
    have htd_d : (1 : ℝ) / (S.a (k₁ + 1) : ℝ) ≤ tailDiff d := by
      dsimp only [tailDiff]
      rw [hd_eq]
      have hs0 : cantorTerm S D s k₁ = 0 := by
        unfold cantorTerm; rw [cantorDigit_eq_zero_of_not_mem D s hk₁_not]; simp
      have hs'0 : cantorTerm S D s' k₁ = 0 := by
        unfold cantorTerm; rw [cantorDigit_eq_zero_of_not_mem D s' hk₁_not]; simp
      rw [hs0, hs'0]
      linarith [one_div_a_le_tailWeight S k₁]
    have htd_tsum_ge : (1 : ℝ) / (S.a (k₁ + 1) : ℝ) ≤ ∑' i : ℕ, tailDiff i :=
      le_trans htd_d (single_le_tsum_of_nonneg htd_sum htd_nn d)
    have htd_tsum_eq :
        (∑' i : ℕ, tailDiff i) =
          (1 : ℝ) / (S.a (m + 1) : ℝ) -
            ((∑' i : ℕ, cantorTerm S D s' (m + 1 + i)) -
             (∑' i : ℕ, cantorTerm S D s (m + 1 + i))) := by
      have hsub1 := (summable_tailWeight_shift S (m + 1)).tsum_sub
        ((summable_cantorTerm_shift S D s' (m + 1)).sub (summable_cantorTerm_shift S D s (m + 1)))
      have hsub2 := (summable_cantorTerm_shift S D s' (m + 1)).tsum_sub
        (summable_cantorTerm_shift S D s (m + 1))
      dsimp only [tailDiff]
      rw [hsub1, hsub2, tsum_tailWeight_shift S (m + 1)]
    have hreal_diff :
        cantorReal S D s - cantorReal S D s' =
          (1 : ℝ) / (S.a (m + 1) : ℝ) -
            ((∑' i : ℕ, cantorTerm S D s' (m + 1 + i)) -
             (∑' i : ℕ, cantorTerm S D s (m + 1 + i))) := by
      unfold cantorReal
      rw [← hsplit_s, ← hsplit_s']
      -- Note: `sum_add_tsum_nat_add` writes `i + (m + 1)` whereas we wrote `m + 1 + i`.
      have hcomm_s : (∑' i : ℕ, cantorTerm S D s (i + (m + 1))) =
          ∑' i : ℕ, cantorTerm S D s (m + 1 + i) := by
        congr 1; ext i; rw [add_comm]
      have hcomm_s' : (∑' i : ℕ, cantorTerm S D s' (i + (m + 1))) =
          ∑' i : ℕ, cantorTerm S D s' (m + 1 + i) := by
        congr 1; ext i; rw [add_comm]
      rw [hcomm_s, hcomm_s']
      linarith [hpre_sum]
    have hpos : (0 : ℝ) < (1 : ℝ) / (S.a (k₁ + 1) : ℝ) := by
      have := a_pos S (k₁ + 1)
      positivity
    linarith
  -- Now prove injectivity by contradiction on `s ≠ s'`.
  intro s s' heq
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k ∈ D, s ⟨k, hk⟩ ≠ s' ⟨k, hk⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    funext ⟨k, hk⟩
    exact hall k hk
  classical
  set m : ℕ := Nat.find hex
  have hm_spec : ∃ hm : m ∈ D, s ⟨m, hm⟩ ≠ s' ⟨m, hm⟩ := Nat.find_spec hex
  rcases hm_spec with ⟨hm, hm_ne⟩
  have hpre : ∀ k < m, cantorDigit D s k = cantorDigit D s' k := by
    intro k hk
    have hmin := Nat.find_min hex hk
    push Not at hmin
    unfold cantorDigit
    by_cases hkD : k ∈ D
    · simp [hkD, hmin hkD]
    · simp [hkD]
  have hrange_s := cantorReal_mem_Ico S hcompl.nonempty s
  have hrange_s' := cantorReal_mem_Ico S hcompl.nonempty s'
  have hnot_int : ∀ x : ℝ, 0 < x → x < 1 → ((x : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro x hx0 hx1 h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    rcases h0 with ⟨z, hz⟩
    simp only [zsmul_eq_mul, mul_one] at hz
    have hz0 : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < (z : ℝ))
    have hz1 : z < (1 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < (1 : ℝ))
    omega
  cases hsm : s ⟨m, hm⟩ <;> cases hs'm : s' ⟨m, hm⟩
  · exact hm_ne (by rw [hsm, hs'm])
  · have hpos := hgt_of_first_diff s' s m hm (fun k hk => (hpre k hk).symm) hs'm hsm
    have hlt1 : cantorReal S D s' - cantorReal S D s < 1 := by linarith
    have hsub0 : ((cantorReal S D s' - cantorReal S D s : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub]
      change cantorEmbed S D s' - cantorEmbed S D s = 0
      rw [heq, sub_self]
    exact hnot_int _ hpos hlt1 hsub0
  · have hpos := hgt_of_first_diff s s' m hm hpre hsm hs'm
    have hlt1 : cantorReal S D s - cantorReal S D s' < 1 := by linarith
    have hsub0 : ((cantorReal S D s - cantorReal S D s' : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub]
      change cantorEmbed S D s - cantorEmbed S D s' = 0
      rw [heq, sub_self]
    exact hnot_int _ hpos hlt1 hsub0
  · exact hm_ne (by rw [hsm, hs'm])

/-! ## Decomposition of `a_k x(s)` into Integer Part `P_k(s)` and Remainder `R_k(s)` -/

/-- For every `k : ℕ`, letting `j ≥ k` be the first element of `D` at or above `k`,
there exists `P : ℤ` and `R : ℝ` with `a_k x(s) = P + R` and
`0 ≤ R ≤ 2 a_k / a_{j + 1}`. -/
private lemma cantorReal_mul_a_decomp (S : ArithmeticSequence) {D : Set ℕ}
    (hDinf : D.Infinite) (s : D → Bool) (k : ℕ) :
    ∃ j : ℕ, k ≤ j ∧ j ∈ D ∧ (∀ i, k ≤ i → i < j → i ∉ D) ∧
      ∃ P : ℤ, ∃ R : ℝ,
        (S.a k : ℝ) * cantorReal S D s = (P : ℝ) + R ∧
        0 ≤ R ∧ R ≤ 2 * (S.a k : ℝ) / (S.a (j + 1) : ℝ) := by
  have hex : ∃ i : ℕ, k ≤ i ∧ i ∈ D := by
    obtain ⟨i, hiD, higt⟩ := hDinf.exists_gt k
    exact ⟨i, le_of_lt higt, hiD⟩
  classical
  set j : ℕ := Nat.find hex
  have hj_spec : k ≤ j ∧ j ∈ D := Nat.find_spec hex
  have hj_min : ∀ i, k ≤ i → i < j → i ∉ D := by
    intro i hki hij hiD
    exact Nat.find_min hex hij ⟨hki, hiD⟩
  -- Split `cantorReal S D s` at `j`.
  have hsplit := (summable_cantorTerm S D s).sum_add_tsum_nat_add j
  -- Terms `i ∈ [k, j)` are zero since `i ∉ D`.
  have hprefix_eq :
      ∑ i ∈ Finset.range j, cantorTerm S D s i =
        ∑ i ∈ Finset.range k, cantorTerm S D s i := by
    have hsplit_fin :
        ∑ i ∈ Finset.range j, cantorTerm S D s i =
          (∑ i ∈ Finset.range k, cantorTerm S D s i) +
            ∑ i ∈ Finset.Ico k j, cantorTerm S D s i := by
      have hU : Finset.range j = Finset.range k ∪ Finset.Ico k j := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hDisj : Disjoint (Finset.range k) (Finset.Ico k j) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
      rw [hU, Finset.sum_union hDisj]
    rw [hsplit_fin]
    have hzero : ∑ i ∈ Finset.Ico k j, cantorTerm S D s i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      unfold cantorTerm
      rw [cantorDigit_eq_zero_of_not_mem D s (hj_min i hi.1 hi.2)]
      simp
    rw [hzero, add_zero]
  -- Integer part `P_k(s) = ∑_{i < k} c_{i+1}(s) * (a_k / a_{i+1})`.
  set Pnat : ℕ := ∑ i ∈ Finset.range k, cantorDigit D s i * (S.a k / S.a (i + 1))
  have hP_eq :
      (S.a k : ℝ) * (∑ i ∈ Finset.range k, cantorTerm S D s i) = ((Pnat : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Finset.mul_sum]
    push_cast [Pnat]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < k := Finset.mem_range.1 hi
    have hdvd : S.a (i + 1) ∣ S.a k := a_dvd_of_le S (Nat.succ_le_of_lt hi_lt)
    have hdiv_cast : ((S.a k / S.a (i + 1) : ℕ) : ℝ) = (S.a k : ℝ) / (S.a (i + 1) : ℝ) := by
      have hmul : S.a (i + 1) * (S.a k / S.a (i + 1)) = S.a k := Nat.mul_div_cancel' hdvd
      have hmul_r : (S.a (i + 1) : ℝ) * ((S.a k / S.a (i + 1) : ℕ) : ℝ) = (S.a k : ℝ) := by
        exact_mod_cast hmul
      have hpos : (S.a (i + 1) : ℝ) ≠ 0 := by exact_mod_cast (a_pos S (i + 1)).ne'
      field_simp
      linarith
    unfold cantorTerm
    rw [hdiv_cast]
    ring
  -- Remainder `R_k(s) = a_k * ∑' t, cantorTerm S D s (j + t)`.
  set tail : ℝ := ∑' t : ℕ, cantorTerm S D s (j + t)
  set R : ℝ := (S.a k : ℝ) * tail
  have htail_eq : (∑' t : ℕ, cantorTerm S D s (t + j)) = tail := by
    dsimp only [tail]; congr 1; ext t; rw [add_comm]
  have hdecomp : (S.a k : ℝ) * cantorReal S D s = ((Pnat : ℤ) : ℝ) + R := by
    unfold cantorReal
    rw [← hsplit, hprefix_eq, htail_eq, mul_add, hP_eq]
  have hR_nonneg : 0 ≤ R := by
    have htail_nn : 0 ≤ tail := tsum_nonneg (fun t => cantorTerm_nonneg S D s (j + t))
    positivity
  -- Split `tail = cantorTerm j + ∑' t, cantorTerm (j + 1 + t) ≤ 2 / a_{j + 1}`.
  have htail_le : tail ≤ 2 / (S.a (j + 1) : ℝ) := by
    have h0 := (summable_cantorTerm_shift S D s j).tsum_eq_zero_add
    have htail_split :
        tail = cantorTerm S D s j + ∑' t : ℕ, cantorTerm S D s (j + 1 + t) := by
      dsimp only [tail]
      rw [h0]
      simp only [add_zero]
      congr 1
      refine tsum_congr fun t => ?_
      congr 1
      omega
    have h1 : cantorTerm S D s j ≤ (1 : ℝ) / (S.a (j + 1) : ℝ) :=
      cantorTerm_le_one_div S D s j
    have h2 :
        (∑' t : ℕ, cantorTerm S D s (j + 1 + t)) ≤ (1 : ℝ) / (S.a (j + 1) : ℝ) := by
      calc
        ∑' t : ℕ, cantorTerm S D s (j + 1 + t)
            ≤ ∑' t : ℕ, tailWeight S (j + 1 + t) :=
          (summable_cantorTerm_shift S D s (j + 1)).tsum_le_tsum
            (fun t => cantorTerm_le_tailWeight S D s (j + 1 + t))
            (summable_tailWeight_shift S (j + 1))
        _ = (1 : ℝ) / (S.a (j + 1) : ℝ) := tsum_tailWeight_shift S (j + 1)
    calc
      tail = cantorTerm S D s j + ∑' t : ℕ, cantorTerm S D s (j + 1 + t) := htail_split
      _ ≤ (1 : ℝ) / (S.a (j + 1) : ℝ) + (1 : ℝ) / (S.a (j + 1) : ℝ) := add_le_add h1 h2
      _ = 2 / (S.a (j + 1) : ℝ) := by ring
  have hR_le : R ≤ 2 * (S.a k : ℝ) / (S.a (j + 1) : ℝ) := by
    dsimp only [R]
    have hmul := mul_le_mul_of_nonneg_left htail_le (by positivity : (0 : ℝ) ≤ (S.a k : ℝ))
    linarith [show (S.a k : ℝ) * (2 / (S.a (j + 1) : ℝ)) =
      2 * (S.a k : ℝ) / (S.a (j + 1) : ℝ) by ring]
  exact ⟨j, hj_spec.1, hj_spec.2, hj_min, (Pnat : ℤ), R, hdecomp, hR_nonneg, hR_le⟩

/-- **Theorem 1, Part 3 (Membership):** When `D` is infinite with `q_{k+1} → ∞` along `D`
and `d(L(D)) = 0`, every `cantorEmbed S D s` lies in `t^s_{(d_n)}(𝕋) ∩ t_{(a_k)}(𝕋)`. -/
theorem cantorEmbed_mem_statisticallyCharacterized_and_characterized
    (S : ArithmeticSequence) {D : Set ℕ}
    (hDinf : D.Infinite)
    (hq_div : ∀ M : ℕ, ∃ K : ℕ, ∀ k ∈ D, K ≤ k → M ≤ S.q (k + 1))
    (hDzero : HasDensityZero (liftedSet S D))
    (s : D → Bool) :
    cantorEmbed S D s ∈ StatisticallyCharacterized S ∩ Characterized S := by
  -- Helper: for any `ε > 0`, pick `K_ε` so that `2 / q_{i+1} < ε` for all `i ∈ D` with `i ≥ K_ε`.
  have htwo_div_small : ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, ∀ i ∈ D, K ≤ i → (2 : ℝ) / (S.q (i + 1) : ℝ) < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    rcases hq_div (max M 1) with ⟨K, hK⟩
    refine ⟨K, fun i hiD hi => ?_⟩
    have hq_ge : max M 1 ≤ S.q (i + 1) := hK i hiD hi
    have hq_pos : (0 : ℝ) < (S.q (i + 1) : ℝ) := by
      have : 1 ≤ S.q (i + 1) := le_trans (le_max_right _ _) hq_ge
      exact_mod_cast this
    have hlt : 2 / ε < (S.q (i + 1) : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_left _ _) hq_ge)
    rw [div_lt_iff₀ hq_pos]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  constructor
  · -- Membership in `StatisticallyCharacterized S`.
    intro ε hε
    rcases htwo_div_small ε hε with ⟨Kε, hKε⟩
    have hsub :
        {n : ℕ | ε ≤ dist ((S.d n : ℤ) • cantorEmbed S D s) 0} ⊆
          {n : ℕ | n < blockStart S.q Kε} ∪ liftedSet S D := by
      intro n hn
      by_cases hlt : n < blockStart S.q Kε
      · exact Or.inl hlt
      · right
        by_contra hnot_lift
        have hn_ge : blockStart S.q Kε ≤ n := by omega
        set k : ℕ := blockIndex S n
        have hk_ge : Kε ≤ k := blockIndex_ge_of_blockStart_le S hn_ge
        have hk_notD : k ∉ D := by
          intro hkD
          exact hnot_lift ((mem_liftedSet_iff S D n).2 hkD)
        set r : ℕ := n - blockStart S.q k + 1
        have hr1 : 1 ≤ r := by omega
        have hr2 : r < S.q (k + 1) := by
          have h1 : blockStart S.q k ≤ n := blockStart_blockIndex_le S n
          have h2 : n < blockStart S.q (k + 1) := lt_blockStart_blockIndex_succ S n
          rw [blockStart_succ] at h2
          omega
        have hn_eq : blockStart S.q k + r - 1 = n := by
          have h1 : blockStart S.q k ≤ n := blockStart_blockIndex_le S n
          omega
        have hdn : S.d n = r * S.a k := by
          rw [← hn_eq]
          exact S.d_block k r hr1 hr2
        rcases cantorReal_mul_a_decomp S hDinf s k with
          ⟨j, hkj, hjD, _, P, R, hdecomp, hR0, hRle⟩
        -- Since `k ∉ D` and `j ∈ D` with `k ≤ j`, we have `k + 1 ≤ j`.
        have hk1_le_j : k + 1 ≤ j := by
          by_contra hlt_j
          have hjk : j = k := by omega
          rw [hjk] at hjD
          exact hk_notD hjD
        have ha_le : S.a (k + 1) ≤ S.a j := a_le_of_le S hk1_le_j
        -- Compute `dist ((S.d n : ℤ) • cantorEmbed S D s) 0 ≤ r * R`.
        have hsmul :
            ((S.d n : ℤ) • cantorEmbed S D s) =
              (((r : ℝ) * R : ℝ) : AddCircle (1 : ℝ)) := by
          unfold cantorEmbed
          rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
          have hmul_eq :
              ((S.d n : ℤ) : ℝ) * cantorReal S D s =
                (((r : ℤ) * P : ℤ) : ℝ) + (r : ℝ) * R := by
            have hdn_r : ((S.d n : ℤ) : ℝ) = (r : ℝ) * (S.a k : ℝ) := by
              rw [hdn]; push_cast; ring
            rw [hdn_r, mul_assoc, hdecomp]
            push_cast
            ring
          rw [hmul_eq, addCircle_coe_int_add]
        have hdist_le : dist ((S.d n : ℤ) • cantorEmbed S D s) 0 ≤ (r : ℝ) * R := by
          rw [hsmul]
          have h1 := addCircle_dist_coe_zero_le_abs ((r : ℝ) * R)
          rwa [abs_of_nonneg (by positivity)] at h1
        -- Bound `r * R ≤ 2 / q_{j + 1} < ε`.
        have hra_le : (r : ℝ) * (S.a k : ℝ) ≤ (S.a (k + 1) : ℝ) := by
          have hnat : r * S.a k ≤ S.a (k + 1) := by
            rw [S.a_step k, mul_comm (S.a k)]
            exact Nat.mul_le_mul_right (S.a k) (le_of_lt hr2)
          exact_mod_cast hnat
        have ha_le_r : (S.a (k + 1) : ℝ) ≤ (S.a j : ℝ) := by exact_mod_cast ha_le
        have hstep_j : (S.a (j + 1) : ℝ) = (S.a j : ℝ) * (S.q (j + 1) : ℝ) := by
          exact_mod_cast S.a_step j
        have haj_pos : (0 : ℝ) < (S.a j : ℝ) := by exact_mod_cast a_pos S j
        have hqj_pos : (0 : ℝ) < (S.q (j + 1) : ℝ) := by
          have := S.q_ge_two j
          exact_mod_cast (by omega : 0 < S.q (j + 1))
        have hrR_le : (r : ℝ) * R ≤ (2 : ℝ) / (S.q (j + 1) : ℝ) := by
          calc
            (r : ℝ) * R ≤ (r : ℝ) * (2 * (S.a k : ℝ) / (S.a (j + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hRle (by positivity)
            _ = 2 * ((r : ℝ) * (S.a k : ℝ)) / (S.a (j + 1) : ℝ) := by ring
            _ ≤ 2 * (S.a j : ℝ) / (S.a (j + 1) : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_trans hra_le ha_le_r) (by norm_num))
                (by positivity)
            _ = (2 : ℝ) / (S.q (j + 1) : ℝ) := by
              rw [hstep_j]
              field_simp
        have hlt_eps : (2 : ℝ) / (S.q (j + 1) : ℝ) < ε :=
          hKε j hjD (le_trans hk_ge hkj)
        have hge_eps : ε ≤ dist ((S.d n : ℤ) • cantorEmbed S D s) 0 := hn
        linarith
    exact hasDensityZero_subset hsub (hasDensityZero_union (hasDensityZero_Iio _) hDzero)
  · -- Membership in `Characterized S` (`t_{(a_k)}(𝕋)`).
    intro ε hε
    rcases htwo_div_small ε hε with ⟨Kε, hKε⟩
    refine ⟨Kε, fun k hk => ?_⟩
    rcases cantorReal_mul_a_decomp S hDinf s k with
      ⟨j, hkj, hjD, _, P, R, hdecomp, hR0, hRle⟩
    have hsmul : ((S.a k : ℤ) • cantorEmbed S D s) = (R : AddCircle (1 : ℝ)) := by
      unfold cantorEmbed
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      have hcast : ((S.a k : ℤ) : ℝ) * cantorReal S D s = (P : ℝ) + R := by
        simpa using hdecomp
      rw [hcast, addCircle_coe_int_add]
    have hdist_le : dist ((S.a k : ℤ) • cantorEmbed S D s) 0 ≤ R := by
      rw [hsmul]
      have h1 := addCircle_dist_coe_zero_le_abs R
      rwa [abs_of_nonneg hR0] at h1
    have ha_le_r : (S.a k : ℝ) ≤ (S.a j : ℝ) := by exact_mod_cast a_le_of_le S hkj
    have hstep_j : (S.a (j + 1) : ℝ) = (S.a j : ℝ) * (S.q (j + 1) : ℝ) := by
      exact_mod_cast S.a_step j
    have haj_pos : (0 : ℝ) < (S.a j : ℝ) := by exact_mod_cast a_pos S j
    have hqj_pos : (0 : ℝ) < (S.q (j + 1) : ℝ) := by
      have := S.q_ge_two j
      exact_mod_cast (by omega : 0 < S.q (j + 1))
    have hR_le_q : R ≤ (2 : ℝ) / (S.q (j + 1) : ℝ) := by
      calc
        R ≤ 2 * (S.a k : ℝ) / (S.a (j + 1) : ℝ) := hRle
        _ ≤ 2 * (S.a j : ℝ) / (S.a (j + 1) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_r (by norm_num))
            (by positivity)
        _ = (2 : ℝ) / (S.q (j + 1) : ℝ) := by
          rw [hstep_j]
          field_simp
    exact lt_of_le_of_lt (le_trans hdist_le hR_le_q) (hKε j hjD (le_trans hk hkj))

/-! ## Uncountability of `{0, 1}^D` and Theorem 1, Part 3 -/

/-- Cantor's diagonal argument: `ℕ → Bool` is uncountable. -/
private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro hcount
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n => !(e n n)
  rcases he diag with ⟨n, hn⟩
  have h := congrFun hn n
  dsimp only [diag] at h
  cases hval : e n n <;> simp [hval] at h

/-- If `D ⊆ ℕ` is infinite, then `D → Bool` is uncountable. -/
theorem not_countable_fun_bool_of_infinite {D : Set ℕ} (hDinf : D.Infinite) :
    ¬ Countable (D → Bool) := by
  intro hcount
  -- Build an injection `emb : ℕ → D` from `D.Infinite` and restrict `D → Bool` along it.
  let emb : ℕ → D := hDinf.natEmbedding
  have hemb_inj : Function.Injective emb := hDinf.natEmbedding.injective
  -- Any `f : ℕ → Bool` extends to `D → Bool` via left inverse of `emb`.
  classical
  let extend : (ℕ → Bool) → (D → Bool) := fun f d =>
    if h : ∃ n : ℕ, emb n = d then f (Nat.find h) else false
  have hext_inj : Function.Injective extend := by
    intro f g hfg
    funext n
    have hex : ∃ m : ℕ, emb m = emb n := ⟨n, rfl⟩
    have hfind : Nat.find hex = n := hemb_inj (Nat.find_spec hex)
    have h := congrFun hfg (emb n)
    simp only [extend, hex, ↓reduceDIte, hfind] at h
    exact h
  exact not_countable_nat_to_bool (Function.Injective.countable hext_inj)

/-- **Theorem 1, Part 3 (Combined):** Any infinite `q`-divergent null-lift set `D` yields
an explicit injection `cantorEmbed S D : (D → Bool) → AddCircle (1 : ℝ)` into
`StatisticallyCharacterized S ∩ Characterized S`, proving uncountability of
`StatisticallyCharacterized S`. -/
theorem continuum_embedding_of_divergent_null_lift (S : ArithmeticSequence) {D : Set ℕ}
    (hDinf : D.Infinite)
    (hq_div : ∀ M : ℕ, ∃ K : ℕ, ∀ k ∈ D, K ≤ k → M ≤ S.q (k + 1))
    (hDzero : HasDensityZero (liftedSet S D)) :
    Function.Injective (cantorEmbed S D) ∧
      (∀ s : D → Bool, cantorEmbed S D s ∈ StatisticallyCharacterized S ∩ Characterized S) ∧
      ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S} := by
  have hcompl : Dᶜ.Infinite := infinite_compl_of_hasDensityZero_liftedSet S hDzero
  have hinj : Function.Injective (cantorEmbed S D) := cantorEmbed_injective S hcompl
  have hmem : ∀ s : D → Bool,
      cantorEmbed S D s ∈ StatisticallyCharacterized S ∩ Characterized S :=
    cantorEmbed_mem_statisticallyCharacterized_and_characterized S hDinf hq_div hDzero
  refine ⟨hinj, hmem, ?_⟩
  intro hcount
  let embSub : (D → Bool) → {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S} :=
    fun s => ⟨cantorEmbed S D s, (hmem s).1⟩
  have hembSub_inj : Function.Injective embSub := by
    intro s₁ s₂ h
    exact hinj (congrArg Subtype.val h)
  exact not_countable_fun_bool_of_infinite hDinf (Function.Injective.countable hembSub_inj)

end DasGhoshAziz2501Q326
