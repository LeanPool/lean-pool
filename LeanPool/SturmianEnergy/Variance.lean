/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Classification
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Bitwise

/-!
# Sturmian energy — Theorem T4: Binary digit-sum variance limit

Formalizes the variance limit in Rolando’s Theorem 1.4(2) and §5.2, and the variance
maximizer classification in the concluding part of Theorem 1.4:
- `s2 n`: number of 1-bits in the binary expansion of `n`.
- `binarySupport t`: the finite set of bit positions of `t`, satisfying `t = ∑ i ∈
  binarySupport t, 2 ^ i`.
- `varN t N`: variance of `n ↦ s₂(n + t) - s₂(n)` under the uniform distribution on `Fin (2 ^ N)`.
- `exact_modular_second_moment`: for all `N` and `t < 2 ^ N`,
  `(∑ x < 2^N, (s2 ((x + t) % 2^N) - s2 x)^2) / 2^N + 2 * t / 2^N = 2 * |A| - 2 * H 2 A`.
- `theorem_T4`: `varN t N → 2 * (binarySupport t).card - 2 * H 2 (binarySupport t)` as `N → ∞`.
- Special cases `t = 0` (limit `0`) and single bit `t = 2 ^ k` (limit `2`).
- Arithmetic optimality corollary combining T4 with T1 and T2.
-/

@[expose] public section

namespace SturmianEnergy

/-! ### 1. Binary digit sum `s2` and binary support -/

/-- Number of 1-bits in the binary expansion of `n`. -/
def s2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + s2 (n / 2)
termination_by n
decreasing_by omega

lemma s2_zero : s2 0 = 0 := by simp [s2]

lemma s2_eq_mod_add_div (n : ℕ) : s2 n = n % 2 + s2 (n / 2) := by
  by_cases h : n = 0
  · subst h; simp [s2]
  · rw [s2]; simp [h]

lemma s2_add_mul_two_pow {N x b : ℕ} (hx : x < 2 ^ N) (hb : b < 2) :
    s2 (x + b * 2 ^ N) = s2 x + b := by
  induction N generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    simp only [pow_zero, mul_one, zero_add, s2_zero]
    rw [s2_eq_mod_add_div b]
    have hdiv : b / 2 = 0 := Nat.div_eq_of_lt hb
    have hmod : b % 2 = b := Nat.mod_eq_of_lt hb
    rw [hdiv, hmod, s2_zero]
    omega
  | succ N ih =>
    rw [s2_eq_mod_add_div (x + b * 2 ^ (N + 1)), s2_eq_mod_add_div x]
    have hpow : b * 2 ^ (N + 1) = (b * 2 ^ N) * 2 := by rw [pow_succ]; ring
    have hmod : (x + b * 2 ^ (N + 1)) % 2 = x % 2 := by
      rw [hpow, Nat.add_mul_mod_self_right]
    have hdiv : (x + b * 2 ^ (N + 1)) / 2 = x / 2 + b * 2 ^ N := by
      rw [hpow, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
    have hx' : x / 2 < 2 ^ N := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
      rw [pow_succ] at hx
      exact hx
    rw [hmod, hdiv, ih hx']
    omega

lemma s2_le_of_lt_two_pow {N n : ℕ} (hn : n < 2 ^ N) : s2 n ≤ N := by
  induction N generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst this; simp [s2_zero]
  | succ N ih =>
    rw [s2_eq_mod_add_div n]
    have h1 : n % 2 ≤ 1 := by omega
    have h2 : n / 2 < 2 ^ N := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
      rw [pow_succ] at hn; exact hn
    have := ih h2
    omega

/-- The binary support of `t`: all `i` such that bit `i` of `t` is 1. -/
def binarySupport (t : ℕ) : Finset ℕ :=
  (Finset.range (t.log2 + 1)).filter (fun i => Nat.testBit t i)

lemma mem_binarySupport_iff {t i : ℕ} :
    i ∈ binarySupport t ↔ Nat.testBit t i = true := by
  simp only [binarySupport, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hbit
  by_contra hge
  push Not at hge
  have hlt : t < 2 ^ i := lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) hge)
  have hfalse : Nat.testBit t i = false := Nat.testBit_lt_two_pow hlt
  rw [hfalse] at hbit
  exact Bool.false_ne_true hbit

lemma binarySupport_zero : binarySupport 0 = ∅ := by
  ext i
  simp [mem_binarySupport_iff]

lemma binarySupport_subset_range_of_lt {N t : ℕ} (ht : t < 2 ^ N) :
    binarySupport t ⊆ Finset.range N := by
  intro i hi
  rw [mem_binarySupport_iff] at hi
  rw [Finset.mem_range]
  by_contra hge
  push Not at hge
  have hlt : t < 2 ^ i := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) hge)
  have hfalse : Nat.testBit t i = false := Nat.testBit_lt_two_pow hlt
  rw [hfalse] at hi
  exact Bool.false_ne_true hi

lemma binarySupport_add_two_pow {N t : ℕ} (ht : t < 2 ^ N) :
    binarySupport (t + 2 ^ N) = insert N (binarySupport t) := by
  ext i
  simp only [mem_binarySupport_iff, Finset.mem_insert]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i = N
  · subst hi
    simp only [true_or, iff_true, decide_eq_true_eq]
    rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt ht]
  · simp only [hi, false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    by_cases hlt : i < N
    · have hdiv : 2 ^ N = 2 ^ (N - i) * 2 ^ i := by
        rw [← pow_add]; congr 1; omega
      have hge1 : 1 ≤ N - i := by omega
      have h2dvd : 2 ∣ 2 ^ (N - i) := by
        have : N - i = (N - i - 1) + 1 := by omega
        rw [this, pow_succ]
        exact dvd_mul_left 2 _
      rw [hdiv, Nat.add_mul_div_right _ _ (by positivity)]
      rcases h2dvd with ⟨q, hq⟩
      rw [hq, show t / 2 ^ i + 2 * q = t / 2 ^ i + q * 2 by ring, Nat.add_mul_mod_self_right]
    · have hgt : N < i := by omega
      have h1 : t < 2 ^ i := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : t + 2 ^ N < 2 ^ i := by
        have hpow : 2 ^ N + 2 ^ N = 2 ^ (N + 1) := by rw [pow_succ]; ring
        have hle : 2 ^ (N + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

lemma sum_two_pow_binarySupport (t : ℕ) :
    ∑ i ∈ binarySupport t, 2 ^ i = t := by
  have hgen : ∀ N t, t < 2 ^ N → ∑ i ∈ binarySupport t, 2 ^ i = t := by
    intro N
    induction N with
    | zero =>
      intro t ht
      have : t = 0 := by simp at ht; omega
      subst this
      simp [binarySupport_zero]
    | succ N ih =>
      intro t ht
      by_cases hlt : t < 2 ^ N
      · exact ih t hlt
      · push Not at hlt
        set t' := t - 2 ^ N
        have ht'_lt : t' < 2 ^ N := by rw [pow_succ] at ht; omega
        have ht_eq : t = t' + 2 ^ N := by omega
        rw [ht_eq, binarySupport_add_two_pow ht'_lt]
        have hN_not : N ∉ binarySupport t' := by
          intro hmem
          have := Finset.mem_range.mp (binarySupport_subset_range_of_lt ht'_lt hmem)
          omega
        rw [Finset.sum_insert hN_not, ih t' ht'_lt]
        omega
  exact hgen t t Nat.lt_two_pow_self

lemma s2_eq_card_binarySupport (t : ℕ) : s2 t = (binarySupport t).card := by
  have hgen : ∀ N t, t < 2 ^ N → s2 t = (binarySupport t).card := by
    intro N
    induction N with
    | zero =>
      intro t ht
      have : t = 0 := by simp at ht; omega
      subst this; simp [s2_zero, binarySupport_zero]
    | succ N ih =>
      intro t ht
      by_cases hlt : t < 2 ^ N
      · exact ih t hlt
      · push Not at hlt
        set t' := t - 2 ^ N
        have ht'_lt : t' < 2 ^ N := by rw [pow_succ] at ht; omega
        have ht_eq : t = t' + 2 ^ N := by omega
        rw [ht_eq, binarySupport_add_two_pow ht'_lt]
        have hN_not : N ∉ binarySupport t' := by
          intro hmem
          have := Finset.mem_range.mp (binarySupport_subset_range_of_lt ht'_lt hmem)
          omega
        rw [Finset.card_insert_of_notMem hN_not, ← ih t' ht'_lt]
        have := s2_add_mul_two_pow ht'_lt (show 1 < 2 by omega)
        simpa using this
  exact hgen t t Nat.lt_two_pow_self

lemma binarySupport_sum_two_pow (A : Finset ℕ) :
    binarySupport (∑ i ∈ A, 2 ^ i) = A := by
  induction A using Finset.induction_on_max with
  | empty => simp [binarySupport_zero]
  | insert m A hm ih =>
    have hm_not : m ∉ A := fun h => lt_irrefl m (hm m h)
    rw [Finset.sum_insert hm_not]
    have hlt : ∑ i ∈ A, 2 ^ i < 2 ^ m := by
      have hsub : A ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hm i hi)
      have hle : ∑ i ∈ A, 2 ^ i ≤ ∑ i ∈ Finset.range m, 2 ^ i :=
        Finset.sum_le_sum_of_subset hsub
      have hgeom : ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
        clear hle hsub hm ih hm_not A
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
      omega
    rw [add_comm, binarySupport_add_two_pow hlt, ih]

lemma binarySupport_two_pow (k : ℕ) : binarySupport (2 ^ k) = {k} := by
  have h := binarySupport_sum_two_pow ({k} : Finset ℕ)
  simpa using h

/-! ### 2. Exact modular second moment identity by induction on `N` -/

/-- Splitting `H p (insert m A)` when `m` is strictly larger than all elements of `A`. -/
lemma H_insert_max {p : ℝ} {A : Finset ℕ} {m : ℕ} (hm : ∀ i ∈ A, i < m) :
    H p (insert m A) = H p A + ∑ i ∈ A, (1 : ℝ) / p ^ (m - i) := by
  have hm_not : m ∉ A := fun h => lt_irrefl m (hm m h)
  unfold H
  rw [Finset.sum_insert hm_not]
  have hzero : (∑ j ∈ insert m A with m < j, (1 : ℝ) / p ^ (j - m)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_insert] at hj
    rcases hj with ⟨rfl | hjA, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (not_lt_of_gt (hm j hjA))
  rw [hzero, zero_add]
  have hinner : ∀ i ∈ A,
      (∑ j ∈ insert m A with i < j, (1 : ℝ) / p ^ (j - i)) =
      (∑ j ∈ A with i < j, (1 : ℝ) / p ^ (j - i)) + (1 : ℝ) / p ^ (m - i) := by
    intro i hi
    have hfilt : (insert m A).filter (i < ·) = insert m (A.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hjA, hlt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hjA, hlt⟩
      · rintro (rfl | ⟨hjA, hlt⟩)
        · exact ⟨Or.inl rfl, hm i hi⟩
        · exact ⟨Or.inr hjA, hlt⟩
    rw [hfilt, Finset.sum_insert (fun h => hm_not (Finset.mem_filter.mp h).1)]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]

/-- Exact finite-horizon modular second-moment identity:
for all `N : ℕ` and `t < 2 ^ N`,
`∑ x < 2^N, ((s2 ((x + t) % 2^N) - s2 x)^2 + 2 * ((x + t) / 2^N))
 = 2^N * (2 * |A| - 2 * H 2 A)` where `A = binarySupport t`. -/
theorem exact_modular_second_moment :
    ∀ (N t : ℕ), t < 2 ^ N →
      (∑ x ∈ Finset.range (2 ^ N),
        ((((s2 ((x + t) % 2 ^ N) : ℝ) - (s2 x : ℝ)) ^ 2) +
          2 * (((x + t) / 2 ^ N : ℕ) : ℝ))) =
      (2 : ℝ) ^ N * (2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t)) := by
  intro N
  induction N with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    simp [binarySupport_zero, H]
  | succ N ih =>
    intro t ht
    -- Split `t = t' + b * 2 ^ N` with `t' = t % 2 ^ N < 2 ^ N` and `b = t / 2 ^ N ∈ {0, 1}`
    set M := 2 ^ N with hM_def
    have hM_pos : 0 < M := by positivity
    set t' := t % M
    set b := t / M
    have ht'_lt : t' < M := Nat.mod_lt t hM_pos
    have hb_lt : b < 2 := by
      rw [Nat.div_lt_iff_lt_mul hM_pos]
      rw [pow_succ] at ht; linarith
    have ht_eq : t = t' + b * M := by
      have hdm : M * b + t' = t := Nat.div_add_mod t M
      linarith
    have hsplit :
        (∑ n ∈ Finset.range (2 ^ (N + 1)),
          ((((s2 ((n + t) % 2 ^ (N + 1)) : ℝ) - (s2 n : ℝ)) ^ 2) +
            2 * (((n + t) / 2 ^ (N + 1) : ℕ) : ℝ))) =
        ∑ x ∈ Finset.range M,
          (((((s2 ((x + t) % (2 * M)) : ℝ) - (s2 x : ℝ)) ^ 2) +
              2 * (((x + t) / (2 * M) : ℕ) : ℝ)) +
           ((((s2 (((x + M) + t) % (2 * M)) : ℝ) - (s2 (x + M) : ℝ)) ^ 2) +
              2 * ((((x + M) + t) / (2 * M) : ℕ) : ℝ))) := by
      have h2M : 2 ^ (N + 1) = 2 * M := by rw [pow_succ]; omega
      rw [h2M]
      have hrange : Finset.range (2 * M) = Finset.range (M + M) := by congr 1; omega
      rw [hrange, Finset.sum_range_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have : M + x = x + M := Nat.add_comm M x
      rw [this]
    rw [hsplit]
    have hpt : ∀ x ∈ Finset.range M,
        (((((s2 ((x + t) % (2 * M)) : ℝ) - (s2 x : ℝ)) ^ 2) +
            2 * (((x + t) / (2 * M) : ℕ) : ℝ)) +
         ((((s2 (((x + M) + t) % (2 * M)) : ℝ) - (s2 (x + M) : ℝ)) ^ 2) +
            2 * ((((x + M) + t) / (2 * M) : ℕ) : ℝ))) =
        2 * ((((s2 ((x + t') % M) : ℝ) - (s2 x : ℝ)) ^ 2) +
              2 * (((x + t') / M : ℕ) : ℝ)) +
        4 * (b : ℝ) * (1 - (((x + t') / M : ℕ) : ℝ)) := by
      intro x hx
      have hx_lt : x < M := Finset.mem_range.mp hx
      set r := (x + t') % M
      set c := (x + t') / M
      have hr_lt : r < M := Nat.mod_lt _ hM_pos
      have hc_lt : c < 2 := by
        rw [Nat.div_lt_iff_lt_mul hM_pos]; omega
      have hxt' : x + t' = r + c * M := by
        have hdm : M * c + r = x + t' := Nat.div_add_mod (x + t') M
        linarith
      have hs2_xM : s2 (x + M) = s2 x + 1 := by
        have := s2_add_mul_two_pow hx_lt (show 1 < 2 by omega)
        simpa [hM_def] using this
      have h0_eq : x + t = r + (b + c) * M := by
        calc x + t = x + (t' + b * M) := by rw [ht_eq]
          _ = (x + t') + b * M := by ring
          _ = (r + c * M) + b * M := by rw [hxt']
          _ = r + (b + c) * M := by ring
      have h1_eq : (x + M) + t = r + (1 + b + c) * M := by
        calc (x + M) + t = (x + t) + M := by ring
          _ = (r + (b + c) * M) + M := by rw [h0_eq]
          _ = r + (1 + b + c) * M := by ring
      have hmod2 : ∀ k : ℕ, (r + k * M) % (2 * M) = r + (k % 2) * M := by
        intro k
        have hk := Nat.div_add_mod k 2
        have heq : r + k * M = (r + (k % 2) * M) + (k / 2) * (2 * M) := by
          have : k = 2 * (k / 2) + k % 2 := hk.symm
          calc r + k * M = r + (2 * (k / 2) + k % 2) * M := by rw [← this]
            _ = (r + (k % 2) * M) + (k / 2) * (2 * M) := by ring
        have hlt2 : r + (k % 2) * M < 2 * M := by
          have : k % 2 ≤ 1 := by omega
          nlinarith
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
      have hdiv2 : ∀ k : ℕ, (r + k * M) / (2 * M) = k / 2 := by
        intro k
        have hk := Nat.div_add_mod k 2
        have heq : r + k * M = (r + (k % 2) * M) + (k / 2) * (2 * M) := by
          have : k = 2 * (k / 2) + k % 2 := hk.symm
          calc r + k * M = r + (2 * (k / 2) + k % 2) * M := by rw [← this]
            _ = (r + (k % 2) * M) + (k / 2) * (2 * M) := by ring
        have hlt2 : r + (k % 2) * M < 2 * M := by
          have : k % 2 ≤ 1 := by omega
          nlinarith
        rw [heq, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * M), Nat.div_eq_of_lt hlt2, zero_add]
      rw [h0_eq, h1_eq, hmod2 (b + c), hdiv2 (b + c), hmod2 (1 + b + c), hdiv2 (1 + b + c)]
      rw [s2_add_mul_two_pow hr_lt (Nat.mod_lt _ (by omega)),
        s2_add_mul_two_pow hr_lt (Nat.mod_lt _ (by omega)), hs2_xM]
      have hnat01 : ∀ n : ℕ, n < 2 → n = 0 ∨ n = 1 := fun n hn => by omega
      rcases hnat01 b hb_lt with hb0 | hb1 <;> rcases hnat01 c hc_lt with hc0 | hc1
      · simp [hb0, hc0]; ring
      · simp [hb0, hc1]; ring
      · simp [hb1, hc0]; ring
      · simp [hb1, hc1]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih t' ht'_lt]
    have hsum_carry : (∑ x ∈ Finset.range M, (((x + t') / M : ℕ) : ℝ)) = (t' : ℝ) := by
      have hnat : ∑ x ∈ Finset.range M, (x + t') / M = t' := by
        have hval : ∀ x ∈ Finset.range M, (x + t') / M = if M - t' ≤ x then 1 else 0 := by
          intro x hx
          have hx_lt : x < M := Finset.mem_range.mp hx
          by_cases hge : M - t' ≤ x
          · simp only [hge, ↓reduceIte]
            have h1 : 1 * M ≤ x + t' := by omega
            have h2 : x + t' < 2 * M := by omega
            have hlo : 1 ≤ (x + t') / M := (Nat.le_div_iff_mul_le hM_pos).mpr h1
            have hhi : (x + t') / M < 2 := (Nat.div_lt_iff_lt_mul hM_pos).mpr h2
            omega
          · simp only [hge, ↓reduceIte]
            exact Nat.div_eq_of_lt (by omega)
        rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : (Finset.range M).filter (fun x => M - t' ≤ x) = Finset.Ico (M - t') M := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          tauto
        rw [hfilt, Nat.card_Ico]
        omega
      exact_mod_cast hnat
    have hsum_extra :
        (∑ x ∈ Finset.range M, 4 * (b : ℝ) * (1 - (((x + t') / M : ℕ) : ℝ))) =
        4 * (b : ℝ) * ((M : ℝ) - (t' : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, hsum_carry]
    rw [hsum_extra]
    have hnat01 : ∀ n : ℕ, n < 2 → n = 0 ∨ n = 1 := fun n hn => by omega
    rcases hnat01 b hb_lt with hb0 | hb1
    · have ht_eq' : t = t' := by rw [ht_eq, hb0]; simp
      rw [hb0, ht_eq', pow_succ]
      simp; ring
    · have ht_eq' : t = t' + 2 ^ N := by rw [ht_eq, hb1]; simp [hM_def]
      rw [hb1, ht_eq', binarySupport_add_two_pow ht'_lt]
      have hlt_N : ∀ i ∈ binarySupport t', i < N :=
        fun i hi => Finset.mem_range.mp (binarySupport_subset_range_of_lt ht'_lt hi)
      have hN_not : N ∉ binarySupport t' := fun h => lt_irrefl N (hlt_N N h)
      rw [Finset.card_insert_of_notMem hN_not, H_insert_max hlt_N]
      have ht'_real : (t' : ℝ) = (2 : ℝ) ^ N * ∑ i ∈ binarySupport t', (1 : ℝ) / 2 ^ (N - i) := by
        rw [Finset.mul_sum]
        have hsum_eq : ∑ i ∈ binarySupport t', (2 : ℝ) ^ N * ((1 : ℝ) / 2 ^ (N - i)) =
            ∑ i ∈ binarySupport t', ((2 ^ i : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiN : i < N := hlt_N i hi
          have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ i * (2 : ℝ) ^ (N - i) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have hne : (2 : ℝ) ^ (N - i) ≠ 0 := by positivity
          push_cast
          field_simp
        rw [hsum_eq, ← Nat.cast_sum, sum_two_pow_binarySupport t']
      rw [ht'_real, hM_def]
      push_cast
      rw [pow_succ]
      ring

/-! ### 3. Finite uniform variance `varN` and Theorem T4 -/

/-- Variation `s₂(n + t) - s₂(n)` as a real number. -/
noncomputable def deltaS2 (t n : ℕ) : ℝ :=
  (s2 (n + t) : ℝ) - (s2 n : ℝ)

/-- Mean of `deltaS2 t` under the uniform distribution on `Fin (2 ^ N)`. -/
noncomputable def meanN (t N : ℕ) : ℝ :=
  (∑ n : Fin (2 ^ N), deltaS2 t n.1) / (2 : ℝ) ^ N

/-- Variance of `deltaS2 t` under the uniform distribution on `Fin (2 ^ N)`. -/
noncomputable def varN (t N : ℕ) : ℝ :=
  (∑ n : Fin (2 ^ N), (deltaS2 t n.1 - meanN t N) ^ 2) / (2 : ℝ) ^ N

/-- Exact mean for `t < 2 ^ N`: `meanN t N = t / 2 ^ N`. -/
lemma meanN_eq_of_lt {t N : ℕ} (ht : t < 2 ^ N) :
    meanN t N = (t : ℝ) / (2 : ℝ) ^ N := by
  unfold meanN
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun n => deltaS2 t n)]
  set M := 2 ^ N with hM_def
  have hM_pos : 0 < M := by positivity
  have hpt : ∀ n ∈ Finset.range M,
      deltaS2 t n = ((s2 ((n + t) % M) : ℝ) - (s2 n : ℝ)) + (((n + t) / M : ℕ) : ℝ) := by
    intro n hn
    have hn_lt : n < M := Finset.mem_range.mp hn
    have hdiv_lt : (n + t) / M < 2 := by
      rw [Nat.div_lt_iff_lt_mul hM_pos]; omega
    have hmod_lt : (n + t) % M < M := Nat.mod_lt _ hM_pos
    have hdm : n + t = (n + t) % M + ((n + t) / M) * M := by
      have := Nat.div_add_mod (n + t) M
      linarith [Nat.mul_comm M ((n + t) / M)]
    unfold deltaS2
    have hs2 : s2 (n + t) = s2 ((n + t) % M) + (n + t) / M := by
      conv_lhs => rw [hdm]
      exact s2_add_mul_two_pow hmod_lt hdiv_lt
    rw [hs2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hbij : ∑ n ∈ Finset.range M, (s2 ((n + t) % M) : ℝ) = ∑ n ∈ Finset.range M, (s2 n : ℝ) := by
    refine Finset.sum_bij (fun n _ => (n + t) % M) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    · intro n1 hn1 n2 hn2 heq
      have h1 : n1 < M := Finset.mem_range.mp hn1
      have h2 : n2 < M := Finset.mem_range.mp hn2
      have hinv : ∀ n < M, ((n + t) % M + (M - t)) % M = n := by
        intro n hn
        rw [Nat.mod_add_mod]
        have : n + t + (M - t) = n + 1 * M := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
      rw [← hinv n1 h1, ← hinv n2 h2, heq]
    · intro j hj
      have hj_lt : j < M := Finset.mem_range.mp hj
      refine ⟨(j + (M - t)) % M, Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), ?_⟩
      show ((j + (M - t)) % M + t) % M = j
      rw [Nat.mod_add_mod]
      have : j + (M - t) + t = j + 1 * M := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
    · intro _ _; rfl
  rw [hbij, sub_self, zero_add]
  have hnat : ∑ n ∈ Finset.range M, (n + t) / M = t := by
    have hval : ∀ n ∈ Finset.range M, (n + t) / M = if M - t ≤ n then 1 else 0 := by
      intro n hn
      have hn_lt : n < M := Finset.mem_range.mp hn
      by_cases hge : M - t ≤ n
      · simp only [hge, ↓reduceIte]
        have hlo : 1 ≤ (n + t) / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
        have hhi : (n + t) / M < 2 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
        omega
      · simp only [hge, ↓reduceIte]
        exact Nat.div_eq_of_lt (by omega)
    rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range M).filter (fun n => M - t ≤ n) = Finset.Ico (M - t) M := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
    rw [hfilt, Nat.card_Ico]
    omega
  exact_mod_cast hnat

/-- Quantitative error bound for `varN t N` when `t < 2 ^ N`:
`|varN t N - (2 * |A| - 2 * H 2 A)| ≤ (2 * N + 2) * t / 2 ^ N`. -/
lemma varN_sub_limit_bound {t N : ℕ} (ht : t < 2 ^ N) :
    |varN t N - (2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t))| ≤
      (2 * (N : ℝ) + 2) * (t : ℝ) / (2 : ℝ) ^ N := by
  set M := 2 ^ N with hM_def
  have hM_pos : 0 < M := by positivity
  have hM_rpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hM_rne : (2 : ℝ) ^ N ≠ 0 := ne_of_gt hM_rpos
  have hvar_exp : varN t N =
      (∑ n ∈ Finset.range M, (deltaS2 t n) ^ 2) / (2 : ℝ) ^ N - (meanN t N) ^ 2 := by
    unfold varN meanN
    rw [Fin.sum_univ_eq_sum_range (fun n => (deltaS2 t n - _) ^ 2)]
    rw [Fin.sum_univ_eq_sum_range (fun n => deltaS2 t n)]
    set S1 := ∑ n ∈ Finset.range M, deltaS2 t n
    have hexp : ∑ n ∈ Finset.range M, (deltaS2 t n - S1 / (2 : ℝ) ^ N) ^ 2 =
        (∑ n ∈ Finset.range M, (deltaS2 t n) ^ 2) -
        2 * (S1 / (2 : ℝ) ^ N) * S1 +
        (2 : ℝ) ^ N * (S1 / (2 : ℝ) ^ N) ^ 2 := by
      have hpt : ∀ n ∈ Finset.range M,
          (deltaS2 t n - S1 / (2 : ℝ) ^ N) ^ 2 =
          (deltaS2 t n) ^ 2 - 2 * (S1 / (2 : ℝ) ^ N) * deltaS2 t n + (S1 / (2 : ℝ) ^ N) ^ 2 := by
        intro n _; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hM_def]
      push_cast
      ring
    rw [hexp]
    field_simp
    ring
  rw [hvar_exp, meanN_eq_of_lt ht]
  set D : ℕ → ℝ := fun n => (s2 ((n + t) % M) : ℝ) - (s2 n : ℝ)
  set C : ℕ → ℝ := fun n => (((n + t) / M : ℕ) : ℝ)
  have hdelta_sq : ∀ n ∈ Finset.range M,
      (deltaS2 t n) ^ 2 = (D n ^ 2 + 2 * C n) + 2 * D n * C n - C n := by
    intro n hn
    have hn_lt : n < M := Finset.mem_range.mp hn
    have hdiv_lt : (n + t) / M < 2 := by rw [Nat.div_lt_iff_lt_mul hM_pos]; omega
    have hmod_lt : (n + t) % M < M := Nat.mod_lt _ hM_pos
    have hdm : n + t = (n + t) % M + ((n + t) / M) * M := by
      have := Nat.div_add_mod (n + t) M
      linarith [Nat.mul_comm M ((n + t) / M)]
    have hs2 : s2 (n + t) = s2 ((n + t) % M) + (n + t) / M := by
      conv_lhs => rw [hdm]
      exact s2_add_mul_two_pow hmod_lt hdiv_lt
    have hD_eq : deltaS2 t n = D n + C n := by
      unfold deltaS2
      simp only [D, C]
      rw [hs2]; push_cast; ring
    have hC_sq : C n ^ 2 = C n := by
      simp only [C]
      have hnat01 : ∀ k : ℕ, k < 2 → k = 0 ∨ k = 1 := fun k hk => by omega
      rcases hnat01 ((n + t) / M) hdiv_lt with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hD_eq]
    nlinarith
  rw [Finset.sum_congr rfl hdelta_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmod_sum := exact_modular_second_moment N t ht
  have hC_sum : ∑ n ∈ Finset.range M, C n = (t : ℝ) := by
    simp only [C]
    have hnat : ∑ n ∈ Finset.range M, (n + t) / M = t := by
      have hval : ∀ n ∈ Finset.range M, (n + t) / M = if M - t ≤ n then 1 else 0 := by
        intro n hn
        have hn_lt : n < M := Finset.mem_range.mp hn
        by_cases hge : M - t ≤ n
        · simp only [hge, ↓reduceIte]
          have hlo : 1 ≤ (n + t) / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
          have hhi : (n + t) / M < 2 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
          omega
        · simp only [hge, ↓reduceIte]
          exact Nat.div_eq_of_lt (by omega)
      rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.range M).filter (fun n => M - t ≤ n) = Finset.Ico (M - t) M := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
      rw [hfilt, Nat.card_Ico]; omega
    exact_mod_cast hnat
  have hdiff_eq :
      ((∑ n ∈ Finset.range M, (D n ^ 2 + 2 * C n)) +
        (∑ n ∈ Finset.range M, 2 * D n * C n) - ∑ n ∈ Finset.range M, C n) / (2 : ℝ) ^ N -
        ((t : ℝ) / (2 : ℝ) ^ N) ^ 2 -
        (2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t)) =
      (∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N -
        (t : ℝ) / (2 : ℝ) ^ N - ((t : ℝ) / (2 : ℝ) ^ N) ^ 2 := by
    rw [show (∑ n ∈ Finset.range M, (D n ^ 2 + 2 * C n)) =
        (2 : ℝ) ^ N * (2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t)) from hmod_sum,
      hC_sum]
    field_simp
    ring
  rw [hdiff_eq]
  have hDC_bound : |∑ n ∈ Finset.range M, 2 * D n * C n| ≤ 2 * (N : ℝ) * (t : ℝ) := by
    calc |∑ n ∈ Finset.range M, 2 * D n * C n|
        ≤ ∑ n ∈ Finset.range M, |2 * D n * C n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range M, (2 * (N : ℝ)) * C n := by
          apply Finset.sum_le_sum
          intro n hn
          have hn_lt : n < M := Finset.mem_range.mp hn
          have h1 : s2 n ≤ N := s2_le_of_lt_two_pow hn_lt
          have h2 : s2 ((n + t) % M) ≤ N := s2_le_of_lt_two_pow (Nat.mod_lt _ hM_pos)
          have hD_abs : |D n| ≤ (N : ℝ) := by
            simp only [D]
            rw [abs_le]
            have h1r : (s2 n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
            have h2r : (s2 ((n + t) % M) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
            have h1nn : (0 : ℝ) ≤ (s2 n : ℝ) := Nat.cast_nonneg _
            have h2nn : (0 : ℝ) ≤ (s2 ((n + t) % M) : ℝ) := Nat.cast_nonneg _
            constructor <;> linarith
          have hC_nn : 0 ≤ C n := Nat.cast_nonneg _
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hC_nn]
          nlinarith
      _ = 2 * (N : ℝ) * (t : ℝ) := by rw [← Finset.mul_sum, hC_sum]
  have ht_le_M : (t : ℝ) / (2 : ℝ) ^ N ≤ 1 := by
    rw [div_le_one hM_rpos]
    exact_mod_cast le_of_lt ht
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ N := by positivity
  have hsq_le : ((t : ℝ) / (2 : ℝ) ^ N) ^ 2 ≤ (t : ℝ) / (2 : ℝ) ^ N := by
    nlinarith
  have htri :
      |(∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N -
        (t : ℝ) / (2 : ℝ) ^ N - ((t : ℝ) / (2 : ℝ) ^ N) ^ 2| ≤
      |(∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N| +
        |(t : ℝ) / (2 : ℝ) ^ N| + |((t : ℝ) / (2 : ℝ) ^ N) ^ 2| := by
    calc |(∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N -
            (t : ℝ) / (2 : ℝ) ^ N - ((t : ℝ) / (2 : ℝ) ^ N) ^ 2|
        ≤ |(∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N - (t : ℝ) / (2 : ℝ) ^ N| +
            |((t : ℝ) / (2 : ℝ) ^ N) ^ 2| := abs_sub _ _
      _ ≤ |(∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N| + |(t : ℝ) / (2 : ℝ) ^ N| +
            |((t : ℝ) / (2 : ℝ) ^ N) ^ 2| := by
          linarith [abs_sub ((∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N)
            ((t : ℝ) / (2 : ℝ) ^ N)]
  have hdiv_abs : |(∑ n ∈ Finset.range M, 2 * D n * C n) / (2 : ℝ) ^ N| ≤
      2 * (N : ℝ) * (t : ℝ) / (2 : ℝ) ^ N := by
    rw [abs_div, abs_of_pos hM_rpos]
    exact div_le_div_of_nonneg_right hDC_bound (le_of_lt hM_rpos)
  rw [abs_of_nonneg ht_nn, abs_of_nonneg (sq_nonneg ((t : ℝ) / (2 : ℝ) ^ N))] at htri
  have hsum_rhs :
      2 * (N : ℝ) * (t : ℝ) / (2 : ℝ) ^ N + (t : ℝ) / (2 : ℝ) ^ N + (t : ℝ) / (2 : ℝ) ^ N =
      (2 * (N : ℝ) + 2) * (t : ℝ) / (2 : ℝ) ^ N := by ring
  linarith

/-- Elementary decay: `(N : ℝ) / (2 : ℝ) ^ N → 0` as `N → ∞`. -/
lemma tendsto_nat_div_two_pow :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) / (2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
  have hsq : ∀ N : ℕ, N * N ≤ 2 * 2 ^ N := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rcases N with _ | _ | _ | N
      · norm_num
      · norm_num
      · norm_num
      · have h1 : (N + 4) * (N + 4) ≤ 2 * ((N + 3) * (N + 3)) := by nlinarith
        have h2 : 2 * (2 * 2 ^ (N + 3)) = 2 * 2 ^ (N + 4) := by rw [pow_succ]; ring
        have ih' : (N + 3) * (N + 3) ≤ 2 * 2 ^ (N + 3) := ih
        change (N + 4) * (N + 4) ≤ 2 * 2 ^ (N + 4)
        omega
  refine squeeze_zero (fun N => by positivity) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [div_le_div_iff₀ h2pos hNpos]
    have hsq_r : ((N : ℝ) * (N : ℝ)) ≤ 2 * (2 : ℝ) ^ N := by exact_mod_cast hsq N
    linarith

/-- **Theorem T4 (Variance limit for binary digit sums).**
For every `t : ℕ`, the uniform variance `varN t N` of `s₂(n + t) - s₂(n)` on `Fin (2 ^ N)`
converges as `N → ∞` to `2 * |A| - 2 * H(2, A)`, where `A = binarySupport t`. -/
theorem theorem_T4 (t : ℕ) :
    Filter.Tendsto (fun N : ℕ => varN t N) Filter.atTop
      (nhds (2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t))) := by
  set L := 2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t)
  have htend_rhs :
      Filter.Tendsto (fun N : ℕ => (2 * ((N : ℝ) / (2 : ℝ) ^ N) + 2 * ((1 / 2 : ℝ) ^ N)) * (t : ℝ))
        Filter.atTop (nhds 0) := by
    have h1 := tendsto_nat_div_two_pow
    have h2 : Filter.Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := ((h1.const_mul 2).add (h2.const_mul 2)).mul_const (t : ℝ)
    simpa using h3
  rw [Metric.tendsto_atTop] at htend_rhs ⊢
  intro ε hε
  rcases htend_rhs ε hε with ⟨N0, hN0⟩
  refine ⟨max N0 (t + 1), fun N hN => ?_⟩
  have hN_ge0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN_gt_t : t < N := lt_of_lt_of_le (Nat.lt_succ_self t) (le_trans (le_max_right _ _) hN)
  have ht : t < 2 ^ N := lt_trans hN_gt_t Nat.lt_two_pow_self
  have hb := varN_sub_limit_bound ht
  have hrhs := hN0 N hN_ge0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrhs
  rw [Real.dist_eq]
  have heq : (2 * (N : ℝ) + 2) * (t : ℝ) / (2 : ℝ) ^ N =
      (2 * ((N : ℝ) / (2 : ℝ) ^ N) + 2 * ((1 / 2 : ℝ) ^ N)) * (t : ℝ) := by
    rw [one_div, inv_pow]; ring
  linarith

/-- Form of T4 parameterized directly by the binary support `A : Finset ℕ`. -/
theorem theorem_T4_of_support (A : Finset ℕ) :
    Filter.Tendsto (fun N : ℕ => varN (∑ i ∈ A, 2 ^ i) N) Filter.atTop
      (nhds (2 * (A.card : ℝ) - 2 * H 2 A)) := by
  have h := theorem_T4 (∑ i ∈ A, 2 ^ i)
  rwa [binarySupport_sum_two_pow] at h

/-- Control case: `t = 0` gives variance `0` at every horizon `N` and in the limit. -/
theorem varN_zero (N : ℕ) : varN 0 N = 0 := by
  unfold varN meanN deltaS2
  simp

/-- Control case: a single bit `t = 2 ^ k` gives limiting variance `2`. -/
theorem theorem_T4_single_bit (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => varN (2 ^ k) N) Filter.atTop (nhds 2) := by
  have h := theorem_T4 (2 ^ k)
  rw [binarySupport_two_pow] at h
  have hH : H 2 ({k} : Finset ℕ) = 0 := by
    unfold H
    rw [Finset.sum_singleton]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_singleton] at hx
    omega
  simpa [hH] using h

/-! ### 4. Arithmetic maximizers -/

/-- Limiting variance `V(t) = 2 * |binarySupport t| - 2 * H(2, binarySupport t)`. -/
noncomputable def V (t : ℕ) : ℝ :=
  2 * ((binarySupport t).card : ℝ) - 2 * H 2 (binarySupport t)

/-- The variance maximizer classification at the end of Rolando’s Theorem 1.4.
For `2 ≤ r ≤ s` and `t < 2 ^ s` with `s2 t = r`, `t` maximizes `V` among all
`t' < 2 ^ s` with `s2 t' = r` if and only if
`binarySupport t = AStar s r ∨ binarySupport t = R s (AStar s r)`. -/
theorem arithmetic_variance_maximizers {s r t : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (ht_lt : t < 2 ^ s) (ht_wt : s2 t = r) :
    (∀ t' < 2 ^ s, s2 t' = r → V t' ≤ V t) ↔
      (binarySupport t = AStar s r ∨ binarySupport t = R s (AStar s r)) := by
  have hA_adm : Admissible s r (binarySupport t) :=
    ⟨binarySupport_subset_range_of_lt ht_lt, by rw [← s2_eq_card_binarySupport, ht_wt]⟩
  rw [← theorem_T1 hr hrs (show (2 : ℝ) ≤ 2 by norm_num) hA_adm]
  constructor
  · intro hmax B hB
    set t' := ∑ i ∈ B, 2 ^ i
    have ht'_lt : t' < 2 ^ s := by
      have hle : ∑ i ∈ B, 2 ^ i ≤ ∑ i ∈ Finset.range s, 2 ^ i :=
        Finset.sum_le_sum_of_subset hB.1
      have hgeom : ∑ i ∈ Finset.range s, 2 ^ i + 1 = 2 ^ s := by
        clear hle hB hA_adm hmax hr hrs ht_lt ht_wt
        induction s with
        | zero => simp
        | succ s ihs => rw [Finset.sum_range_succ, pow_succ]; omega
      omega
    have ht'_wt : s2 t' = r := by
      rw [s2_eq_card_binarySupport, binarySupport_sum_two_pow, hB.2]
    have hV := hmax t' ht'_lt ht'_wt
    unfold V at hV
    rw [binarySupport_sum_two_pow, hB.2, hA_adm.2] at hV
    linarith
  · intro hmin t' ht'_lt ht'_wt
    have hB_adm : Admissible s r (binarySupport t') :=
      ⟨binarySupport_subset_range_of_lt ht'_lt, by rw [← s2_eq_card_binarySupport, ht'_wt]⟩
    have hH := hmin (binarySupport t') hB_adm
    unfold V
    rw [hB_adm.2, hA_adm.2]
    linarith

end SturmianEnergy
