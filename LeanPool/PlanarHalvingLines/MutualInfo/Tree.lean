/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.MutualInfo.Info

/-! # Dyadic trees for the mutual information argument -/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

theorem sum_range_mul_eq (f : ℕ → ℝ) (a : ℕ) :
    ∀ N, ∑ i ∈ range (N * a), f i = ∑ n ∈ range N, ∑ u ∈ range a, f (n * a + u)
  | 0 => by simp
  | N + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_eq f a N, Finset.sum_range_succ]

theorem sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2 * N), f i = ∑ n ∈ range N, (f (2 * n) + f (2 * n + 1)) := by
  rw [mul_comm, sum_range_mul_eq f 2 N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  ring_nf

/-- The dyadic tree data used by `MutualInfo`, carrying `m`, `nonneg`, `split`, `root`. -/
structure DyadicTree where
  /-- The `m` component of `DyadicTree`, of type `ℕ → ℕ → ℝ`. -/
  m : ℕ → ℕ → ℝ
  nonneg : ∀ k n, 0 ≤ m k n
  split : ∀ k n, m k n = m (k + 1) (2 * n) + m (k + 1) (2 * n + 1)
  root : m 0 0 = 1

namespace DyadicTree

variable (T : DyadicTree)

/-- The numerical step used in the dyadic tree estimate. -/
noncomputable def step (k n : ℕ) : ℝ :=
  T.m (k + 1) (2 * n) * logb 2 (T.m k n / T.m (k + 1) (2 * n)) +
    T.m (k + 1) (2 * n + 1) * logb 2 (T.m k n / T.m (k + 1) (2 * n + 1))

/--
The sum over `u ∈ range (2 ^ r)` of `T.m (k + r) (n * 2 ^ r + u) * logb 2 (T.m k n / T.m (k +
r) (n * 2 ^ r + u))`.
-/
noncomputable def went (r k n : ℕ) : ℝ :=
  ∑ u ∈ range (2 ^ r), T.m (k + r) (n * 2 ^ r + u) * logb 2 (T.m k n / T.m (k + r) (n * 2 ^ r + u))

/-- The heavy pair given by `θ ≤ T.m (k + 1) (2 * n) ∧ θ ≤ T.m (k + 1) (2 * n + 1)`. -/
def HeavyPair (θ : ℝ) (k n : ℕ) : Prop := θ ≤ T.m (k + 1) (2 * n) ∧ θ ≤ T.m (k + 1) (2 * n + 1)

/-- The pot given by `T.m k n * logb 2 (1 / max (T.m k n) θ)`. -/
noncomputable def pot (θ : ℝ) (k n : ℕ) : ℝ := T.m k n * logb 2 (1 / max (T.m k n) θ)

/-- The inc given by `T.pot θ (k + 1) (2 * n) + T.pot θ (k + 1) (2 * n + 1) - T.pot θ k n`. -/
noncomputable def inc (θ : ℝ) (k n : ℕ) : ℝ :=
  T.pot θ (k + 1) (2 * n) + T.pot θ (k + 1) (2 * n + 1) - T.pot θ k n

theorem level_sum : ∀ k, ∑ n ∈ range (2 ^ k), T.m k n = 1
  | 0 => by simp [T.root]
  | k + 1 => by
    rw [pow_succ, mul_comm, sum_range_two_mul (T.m (k + 1)), ← level_sum k]
    exact Finset.sum_congr rfl fun n _ => (T.split k n).symm

theorem child_le_left (k n : ℕ) : T.m (k + 1) (2 * n) ≤ T.m k n := by
  rw [T.split k n]; linarith [T.nonneg (k + 1) (2 * n + 1)]

theorem child_le_right (k n : ℕ) : T.m (k + 1) (2 * n + 1) ≤ T.m k n := by
  rw [T.split k n]; linarith [T.nonneg (k + 1) (2 * n)]

theorem m_eq_sum_desc (k n : ℕ) :
    ∀ t, T.m k n = ∑ u ∈ range (2 ^ t), T.m (k + t) (n * 2 ^ t + u)
  | 0 => by simp
  | t + 1 => by
    rw [m_eq_sum_desc k n t, pow_succ, sum_range_mul_eq _ 2 (2 ^ t)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one, T.split (k + t) (n * 2 ^ t + u)]
    have hk : k + (t + 1) = k + t + 1 := by omega
    have h0 : n * (2 ^ t * 2) + (u * 2 + 0) = 2 * (n * 2 ^ t + u) := by ring
    have h1 : n * (2 ^ t * 2) + (u * 2 + 1) = 2 * (n * 2 ^ t + u) + 1 := by ring
    rw [hk, h0, h1]

theorem desc_le (k n t u : ℕ) (hu : u < 2 ^ t) : T.m (k + t) (n * 2 ^ t + u) ≤ T.m k n := by
  rw [T.m_eq_sum_desc k n t]
  exact Finset.single_le_sum (f := fun u => T.m (k + t) (n * 2 ^ t + u))
    (fun u _ => T.nonneg _ _) (Finset.mem_range.2 hu)
theorem mul_logb_split {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    c * logb 2 (a / c) = c * logb 2 (a / b) + c * logb 2 (b / c) := by
  rcases hc.eq_or_lt with h | h
  · simp [← h]
  · have hb : 0 < b := lt_of_lt_of_le h hcb
    have ha : 0 < a := lt_of_lt_of_le hb hba
    rw [← mul_add, ← logb_mul (div_pos ha hb).ne' (div_pos hb h).ne']
    congr 2
    field_simp

theorem went_succ (r k n : ℕ) :
    T.went (r + 1) k n = T.went r k n + ∑ u ∈ range (2 ^ r), T.step (k + r) (n * 2 ^ r + u) := by
  unfold went
  rw [pow_succ, sum_range_mul_eq _ 2 (2 ^ r), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < 2 ^ r := Finset.mem_range.1 hu
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  set v := n * 2 ^ r + u with hv
  have hk : k + (r + 1) = k + r + 1 := by omega
  have h0 : n * (2 ^ r * 2) + (u * 2 + 0) = 2 * v := by rw [hv]; ring
  have h1 : n * (2 ^ r * 2) + (u * 2 + 1) = 2 * v + 1 := by rw [hv]; ring
  rw [hk, h0, h1]
  have hvle : T.m (k + r) v ≤ T.m k n := T.desc_le k n r u hu'
  rw [mul_logb_split (T.nonneg _ _) (T.child_le_left (k + r) v) hvle,
    mul_logb_split (T.nonneg _ _) (T.child_le_right (k + r) v) hvle]
  unfold step
  have hs := T.split (k + r) v
  have : T.m (k + r) v * logb 2 (T.m k n / T.m (k + r) v) =
      T.m (k + r + 1) (2 * v) * logb 2 (T.m k n / T.m (k + r) v) +
        T.m (k + r + 1) (2 * v + 1) * logb 2 (T.m k n / T.m (k + r) v) := by
    rw [← add_mul, ← hs]
  rw [this]; ring

theorem went_zero (k n : ℕ) : T.went 0 k n = 0 := by
  unfold went
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, mul_one, add_zero]
  rcases (T.nonneg k n).eq_or_lt with h | h
  · simp [← h]
  · simp [div_self h.ne']

theorem went_eq (r k n : ℕ) :
    T.went r k n = ∑ t ∈ range r, ∑ u ∈ range (2 ^ t), T.step (k + t) (n * 2 ^ t + u) := by
  induction r with
  | zero => simp [T.went_zero]
  | succ r ih => rw [T.went_succ, ih, Finset.sum_range_succ]

section Potential

variable {θ : ℝ}

theorem pot_le (hθ : 0 < θ) (k n : ℕ) : T.pot θ k n ≤ T.m k n * logb 2 (1 / θ) := by
  unfold pot
  refine mul_le_mul_of_nonneg_left ?_ (T.nonneg k n)
  have hmax : 0 < max (T.m k n) θ := lt_of_lt_of_le hθ (le_max_right _ _)
  exact logb_le_logb_of_le (by norm_num) (one_div_pos.2 hmax)
    (one_div_le_one_div_of_le hθ (le_max_right _ _))

theorem pot_root (hθ1 : θ ≤ 1) : T.pot θ 0 0 = 0 := by
  simp [pot, T.root, max_eq_left hθ1]

theorem inc_nonneg (hθ : 0 < θ) (k n : ℕ) : 0 ≤ T.inc θ k n := by
  unfold inc pot
  have key : ∀ c, 0 ≤ c → c ≤ T.m k n →
      c * logb 2 (1 / max (T.m k n) θ) ≤ c * logb 2 (1 / max c θ) := by
    intro c hc hcm
    refine mul_le_mul_of_nonneg_left ?_ hc
    have h1 : 0 < max c θ := lt_of_lt_of_le hθ (le_max_right _ _)
    exact logb_le_logb_of_le (by norm_num) (one_div_pos.2 (lt_of_lt_of_le hθ (le_max_right _ _)))
      (one_div_le_one_div_of_le h1 (max_le_max hcm le_rfl))
  have h0 := key _ (T.nonneg _ _) (T.child_le_left k n)
  have h1 := key _ (T.nonneg _ _) (T.child_le_right k n)
  have hs : T.m k n * logb 2 (1 / max (T.m k n) θ) =
      T.m (k + 1) (2 * n) * logb 2 (1 / max (T.m k n) θ) +
        T.m (k + 1) (2 * n + 1) * logb 2 (1 / max (T.m k n) θ) := by
    rw [← add_mul, ← T.split k n]
  linarith

theorem trunc_le (hθ : 0 < θ) {c : ℝ} (hc : 0 ≤ c) : c * logb 2 (max c θ / c) ≤ θ / log 2 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rcases hc.eq_or_lt with h | h
  · rw [← h]
    simpa only [zero_mul] using (div_pos hθ hl2).le
  rcases le_or_gt θ c with hcθ | hcθ
  · rw [max_eq_left hcθ, div_self h.ne', logb_one, mul_zero]
    exact (div_pos hθ hl2).le
  · rw [max_eq_right hcθ.le]
    unfold logb
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hl2]
    have := log_le_sub_one_of_pos (div_pos hθ h)
    calc c * log (θ / c) ≤ c * (θ / c - 1) := mul_le_mul_of_nonneg_left this h.le
      _ = θ - c := by field_simp
      _ ≤ θ := by linarith

theorem child_term_le (_hθ : 0 < θ) {c m : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m) :
    c * logb 2 (m / c) ≤
      c * logb 2 (1 / max c θ) - c * logb 2 (1 / max m θ) + c * logb 2 (max c θ / c) := by
  rcases hc.eq_or_lt with h | h
  · simp [← h]
  have hm : 0 < m := lt_of_lt_of_le h hcm
  have hmc : 0 < max c θ := lt_of_lt_of_le h (le_max_left _ _)
  have hmm : 0 < max m θ := lt_of_lt_of_le hm (le_max_left _ _)
  have hid : c * logb 2 (m / c) = c * logb 2 (1 / max c θ) - c * logb 2 (1 / max m θ) +
      c * logb 2 (max c θ / c) - c * logb 2 (max m θ / m) := by
    unfold logb
    rw [log_div hm.ne' h.ne', one_div, log_inv, one_div, log_inv, log_div hmc.ne' h.ne',
      log_div hmm.ne' hm.ne']
    ring
  have hnn : 0 ≤ c * logb 2 (max m θ / m) :=
    mul_nonneg h.le (logb_nonneg (by norm_num) ((one_le_div hm).2 (le_max_left _ _)))
  linarith

theorem step_le (hθ : 0 < θ) (k n : ℕ) : T.step k n ≤ T.inc θ k n + 2 * θ / log 2 := by
  have h0 := child_term_le hθ (T.nonneg (k + 1) (2 * n)) (T.child_le_left k n)
  have h1 := child_term_le hθ (T.nonneg (k + 1) (2 * n + 1)) (T.child_le_right k n)
  have t0 := trunc_le hθ (T.nonneg (k + 1) (2 * n))
  have t1 := trunc_le hθ (T.nonneg (k + 1) (2 * n + 1))
  have hs : T.m k n * logb 2 (1 / max (T.m k n) θ) =
      T.m (k + 1) (2 * n) * logb 2 (1 / max (T.m k n) θ) +
        T.m (k + 1) (2 * n + 1) * logb 2 (1 / max (T.m k n) θ) := by
    rw [← add_mul, ← T.split k n]
  unfold step inc pot
  have : 2 * θ / log 2 = θ / log 2 + θ / log 2 := by ring
  linarith

theorem sum_inc_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (J : ℕ) :
    ∑ k ∈ range J, ∑ n ∈ range (2 ^ k), T.inc θ k n ≤ logb 2 (1 / θ) := by
  have htel : ∀ J, ∑ k ∈ range J, ∑ n ∈ range (2 ^ k), T.inc θ k n =
      ∑ n ∈ range (2 ^ J), T.pot θ J n - T.pot θ 0 0 := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih]
      have : ∑ n ∈ range (2 ^ (J + 1)), T.pot θ (J + 1) n =
          ∑ n ∈ range (2 ^ J), (T.pot θ (J + 1) (2 * n) + T.pot θ (J + 1) (2 * n + 1)) := by
        rw [pow_succ, mul_comm, sum_range_two_mul]
      rw [this]
      unfold inc
      rw [Finset.sum_sub_distrib]
      ring
  rw [htel, T.pot_root hθ1, sub_zero]
  calc ∑ n ∈ range (2 ^ J), T.pot θ J n ≤ ∑ n ∈ range (2 ^ J), T.m J n * logb 2 (1 / θ) :=
        Finset.sum_le_sum fun n _ => T.pot_le hθ J n
    _ = logb 2 (1 / θ) := by rw [← Finset.sum_mul, T.level_sum, one_mul]

end Potential

section Count

variable {θ : ℝ}

open Classical in
theorem card_heavyPair_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (J : ℕ) :
    θ * (1 + ∑ k ∈ range J, ∑ n ∈ range (2 ^ k), if T.HeavyPair θ k n then (1:ℝ) else 0) ≤ 1 := by
  let H : ℕ → ℕ → Prop := fun k n => θ ≤ T.m k n
  let Dd : ℕ → ℕ → Prop := fun k n => H k n ∧ ¬ H (k + 1) (2 * n) ∧ ¬ H (k + 1) (2 * n + 1)
  let A : ℕ → ℝ := fun k => ∑ n ∈ range (2 ^ k), if H k n then (1:ℝ) else 0
  let M : ℕ → ℝ := fun k => ∑ n ∈ range (2 ^ k), if H k n then T.m k n else 0
  let G : ℕ → ℝ := fun J => ∑ k ∈ range J, ∑ n ∈ range (2 ^ k),
    if T.HeavyPair θ k n then (1:ℝ) else 0
  let E : ℕ → ℝ := fun J => ∑ k ∈ range J, ∑ n ∈ range (2 ^ k), if Dd k n then (1:ℝ) else 0
  let DM : ℕ → ℝ := fun J => ∑ k ∈ range J, ∑ n ∈ range (2 ^ k), if Dd k n then T.m k n else 0
  have hpar : ∀ k n, ¬ H k n → ¬ H (k + 1) (2 * n) ∧ ¬ H (k + 1) (2 * n + 1) := by
    intro k n h
    simp only [H, not_le] at h ⊢
    exact ⟨lt_of_le_of_lt (T.child_le_left k n) h, lt_of_le_of_lt (T.child_le_right k n) h⟩
  have hcount : ∀ J, 1 + G J ≤ A J + E J := by
    intro J
    induction J with
    | zero =>
      simp only [G, E, A, H, Finset.range_zero, Finset.sum_empty, pow_zero, Finset.range_one,
        Finset.sum_singleton, T.root, ite_eq_left hθ1]
      norm_num
    | succ J ih =>
      have hA : A (J + 1) = ∑ n ∈ range (2 ^ J),
          ((if H (J + 1) (2 * n) then (1:ℝ) else 0) + (if H (J + 1) (2 * n +
              1) then 1 else 0)) := by
        simp only [A]; rw [pow_succ, mul_comm, sum_range_two_mul]
      have hterm : ∀ n, (if H J n then (1:ℝ) else 0) + (if T.HeavyPair θ J n then 1 else 0) -
          (if Dd J n then 1 else 0) ≤
          (if H (J + 1) (2 * n) then (1:ℝ) else 0) + (if H (J + 1) (2 * n + 1) then 1 else 0) := by
        intro n
        by_cases hh : H J n
        · by_cases hp : T.HeavyPair θ J n
          · have h1 : H (J + 1) (2 * n) := hp.1
            have h2 : H (J + 1) (2 * n + 1) := hp.2
            have hd : ¬ Dd J n := fun hd => hd.2.1 h1
            norm_num [hh, hp, hd, h1, h2]
          · by_cases hd : Dd J n
            · simp only [hh, hp, hd, ite_true, ite_false]
              split_ifs <;> norm_num
            · have : H (J + 1) (2 * n) ∨ H (J + 1) (2 * n + 1) := by
                by_contra hc; push Not at hc; exact hd ⟨hh, hc.1, hc.2⟩
              simp only [hh, hp, hd, ite_true, ite_false]
              rcases this with h | h <;> simp [h] <;> split_ifs <;> norm_num
        · have hp : ¬ T.HeavyPair θ J n := fun hp => (hpar J n hh).1 hp.1
          have hd : ¬ Dd J n := fun hd => hh hd.1
          simp only [hh, hp, hd, ite_false]
          split_ifs <;> norm_num
      have hstep : A J + (∑ n ∈ range (2 ^ J), if T.HeavyPair θ J n then (1:ℝ) else 0) -
          (∑ n ∈ range (2 ^ J), if Dd J n then (1:ℝ) else 0) ≤ A (J + 1) := by
        rw [hA]
        simp only [A]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun n _ => hterm n
      simp only [G, E] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hmass : ∀ J, M J + DM J ≤ 1 := by
    intro J
    induction J with
    | zero =>
      simp only [M, DM, H, Finset.range_zero, Finset.sum_empty, pow_zero, Finset.range_one,
        Finset.sum_singleton, T.root, ite_eq_left hθ1]
      norm_num
    | succ J ih =>
      have hM : M (J + 1) = ∑ n ∈ range (2 ^ J),
          ((if H (J + 1) (2 * n) then T.m (J + 1) (2 * n) else 0) +
            (if H (J + 1) (2 * n + 1) then T.m (J + 1) (2 * n + 1) else 0)) := by
        simp only [M]; rw [pow_succ, mul_comm, sum_range_two_mul]
      have hterm : ∀ n, (if H (J + 1) (2 * n) then T.m (J + 1) (2 * n) else 0) +
          (if H (J + 1) (2 * n + 1) then T.m (J + 1) (2 * n + 1) else 0) +
          (if Dd J n then T.m J n else 0) ≤ (if H J n then T.m J n else 0) := by
        intro n
        have hs := T.split J n
        have n0 := T.nonneg (J + 1) (2 * n)
        have n1 := T.nonneg (J + 1) (2 * n + 1)
        by_cases hh : H J n
        · by_cases hd : Dd J n
          · simp only [hd.2.1, hd.2.2, hd, hh, ite_true, ite_false]; simp
          · simp only [hh, hd, ite_true, ite_false]
            split_ifs <;> linarith
        · have hd : ¬ Dd J n := fun hd => hh hd.1
          obtain ⟨c0, c1⟩ := hpar J n hh
          simp [hh, hd, c0, c1]
      simp only [DM] at ih ⊢
      rw [Finset.sum_range_succ, hM]
      have : ∑ n ∈ range (2 ^ J), ((if H (J + 1) (2 * n) then T.m (J + 1) (2 * n) else 0) +
            (if H (J + 1) (2 * n + 1) then T.m (J + 1) (2 * n + 1) else 0)) +
          ∑ n ∈ range (2 ^ J), (if Dd J n then T.m J n else 0) ≤ M J := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun n _ => hterm n
      simp only [M] at this ih ⊢
      linarith
  have hA : ∀ J, θ * A J ≤ M J := by
    intro J; simp only [A, M]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with h
    · rw [mul_one]; exact h
    · simp
  have hE : ∀ J, θ * E J ≤ DM J := by
    intro J; simp only [E, DM]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with h
    · rw [mul_one]; exact h.1
    · simp
  have := hcount J
  have h1 := hmass J
  have h2 := hA J
  have h3 := hE J
  calc θ * (1 + G J) ≤ θ * (A J + E J) := mul_le_mul_of_nonneg_left this hθ.le
    _ ≤ 1 := by linarith

end Count

open Classical in
theorem sum_went_heavyPair_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (r J : ℕ) :
    ∑ k ∈ range J, ∑ n ∈ range (2 ^ k), (if T.HeavyPair θ k n then T.went r k n else 0) ≤
      r * logb 2 (1 / θ) + 2 ^ (r + 1) / log 2 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  set G : ℝ := ∑ k ∈ range J, ∑ n ∈ range (2 ^ k), if T.HeavyPair θ k n then (1:ℝ) else 0
    with hGdef
  have hG : θ * G ≤ 1 := by
    have := T.card_heavyPair_le hθ hθ1 J
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ => by
      split_ifs <;> norm_num
    nlinarith
  have ht : ∀ t, ∑ k ∈ range J, ∑ n ∈ range (2 ^ k),
      (if T.HeavyPair θ k n then ∑ u ∈ range (2 ^ t), T.step (k + t) (n * 2 ^ t + u) else 0) ≤
      logb 2 (1 / θ) + 2 ^ t * (2 * θ / log 2) * G := by
    intro t
    have hsplit : ∀ k n, (if T.HeavyPair θ k n then
          ∑ u ∈ range (2 ^ t), T.step (k + t) (n * 2 ^ t + u) else 0) ≤
        ∑ u ∈ range (2 ^ t), T.inc θ (k + t) (n * 2 ^ t + u) +
          (if T.HeavyPair θ k n then (2 ^ t * (2 * θ / log 2)) else 0) := by
      intro k n
      have hinc : 0 ≤ ∑ u ∈ range (2 ^ t), T.inc θ (k + t) (n * 2 ^ t + u) :=
        Finset.sum_nonneg fun u _ => T.inc_nonneg hθ _ _
      split_ifs
      · calc ∑ u ∈ range (2 ^ t), T.step (k + t) (n * 2 ^ t + u)
            ≤ ∑ u ∈ range (2 ^ t), (T.inc θ (k + t) (n * 2 ^ t + u) + 2 * θ / log 2) :=
              Finset.sum_le_sum fun u _ => T.step_le hθ _ _
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast; ring
      · linarith
    calc _ ≤ ∑ k ∈ range J, ∑ n ∈ range (2 ^ k),
          (∑ u ∈ range (2 ^ t), T.inc θ (k + t) (n * 2 ^ t + u) +
            (if T.HeavyPair θ k n then (2 ^ t * (2 * θ / log 2)) else 0)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun n _ => hsplit k n
      _ = ∑ k ∈ range J, ∑ n ∈ range (2 ^ (k + t)), T.inc θ (k + t) n +
            2 ^ t * (2 * θ / log 2) * G := by
          rw [hGdef, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add, sum_range_mul_eq (T.inc θ (k + t)) (2 ^ t) (2 ^ k), Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          congr 1
          split_ifs <;> simp
      _ ≤ logb 2 (1 / θ) + 2 ^ t * (2 * θ / log 2) * G := by
          have hshift : ∑ k ∈ range J, ∑ n ∈ range (2 ^ (k + t)), T.inc θ (k + t) n ≤
              ∑ k ∈ range (t + J), ∑ n ∈ range (2 ^ k), T.inc θ k n := by
            rw [Finset.sum_range_add]
            have h0 : 0 ≤ ∑ k ∈ range t, ∑ n ∈ range (2 ^ k), T.inc θ k n :=
              Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ => T.inc_nonneg hθ _ _
            have : ∑ k ∈ range J, ∑ n ∈ range (2 ^ (k + t)), T.inc θ (k + t) n =
                ∑ k ∈ range J, ∑ n ∈ range (2 ^ (t + k)), T.inc θ (t + k) n := by
              refine Finset.sum_congr rfl fun k _ => ?_; rw [add_comm k t]
            linarith
          linarith [T.sum_inc_le hθ hθ1 (t + J)]
  have hwent : ∀ k n, (if T.HeavyPair θ k n then T.went r k n else 0) =
      ∑ t ∈ range r, (if T.HeavyPair θ k n then
        ∑ u ∈ range (2 ^ t), T.step (k + t) (n * 2 ^ t + u) else 0) := by
    intro k n
    split_ifs
    · exact T.went_eq r k n
    · simp
  calc _ = ∑ t ∈ range r, ∑ k ∈ range J, ∑ n ∈ range (2 ^ k),
        (if T.HeavyPair θ k n then ∑ u ∈ range (2 ^ t), T.step (k + t) (n * 2 ^ t + u) else 0) := by
        simp only [hwent]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ t ∈ range r, (logb 2 (1 / θ) + 2 ^ t * (2 * θ / log 2) * G) :=
        Finset.sum_le_sum fun t _ => ht t
    _ ≤ r * logb 2 (1 / θ) + 2 ^ (r + 1) / log 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hgeom : ∑ t ∈ range r, (2:ℝ) ^ t * (2 * θ / log 2) * G =
            (∑ t ∈ range r, (2:ℝ) ^ t) * (2 * (θ * G) / log 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_; ring
        have hsum : ∑ t ∈ range r, (2:ℝ) ^ t ≤ 2 ^ r := by
          have := geom_sum_eq (x := (2:ℝ)) (by norm_num) r
          rw [this]; norm_num
        have hθG : 0 ≤ θ * G := by
          have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ => by
            split_ifs <;> norm_num
          exact mul_nonneg hθ.le hG0
        have h2 : 2 * (θ * G) / log 2 ≤ 2 / log 2 := by
          apply div_le_div_of_nonneg_right _ hl2.le; linarith
        have h3 : (∑ t ∈ range r, (2:ℝ) ^ t) * (2 * (θ * G) / log 2) ≤ 2 ^ r * (2 / log 2) :=
          mul_le_mul hsum h2 (div_nonneg (by linarith) hl2.le) (by positivity)
        rw [hgeom]
        have : (2:ℝ) ^ r * (2 / log 2) = 2 ^ (r + 1) / log 2 := by rw [pow_succ]; ring
        linarith

end DyadicTree

section Cells

variable {Ω : Type*}

/-- The dyadic cells data used by `MutualInfo`, carrying `zero`, `parent`. -/
structure DyadicCells (X : ℕ → Ω → ℕ) : Prop where
  zero : ∀ ω, X 0 ω = 0
  parent : ∀ k ω, X (k + 1) ω / 2 = X k ω

theorem DyadicCells.anc {X : ℕ → Ω → ℕ} (hX : DyadicCells X) (k : ℕ) (ω : Ω) :
    ∀ r, X (k + r) ω / 2 ^ r = X k ω
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show k + (r + 1) = (k + r) + 1 by omega,
      hX.parent, hX.anc k ω r]

theorem DyadicCells.lt {X : ℕ → Ω → ℕ} (hX : DyadicCells X) (k : ℕ) (ω : Ω) :
    X k ω < 2 ^ k := by
  have h := hX.anc 0 ω k
  rw [zero_add, hX.zero] at h
  exact (Nat.div_eq_zero_iff_lt (by positivity)).1 h

variable [Fintype Ω] {μ : Ω → ℝ}

/-- The numerical of cells used in the mutual info estimate. -/
noncomputable def ofCells (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (X : ℕ → Ω → ℕ)
    (hX : DyadicCells X) : DyadicTree where
  m k n := mass μ (X k) n
  nonneg k n := mass_nonneg hμ _ _
  split k n := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hp := hX.parent k ω
    by_cases h : X k ω = n
    · have : X (k + 1) ω = 2 * n ∨ X (k + 1) ω = 2 * n + 1 := by omega
      rcases this with h' | h'
      · simp [h, h']
      · simp [h, h']
    · have h0 : X (k + 1) ω ≠ 2 * n := by omega
      have h1 : X (k + 1) ω ≠ 2 * n + 1 := by omega
      simp [h, h0, h1]
  root := by
    unfold mass; simp [hX.zero, hμ1]

open Classical in
theorem sum_restrict_condInfo_eq (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (X : ℕ → Ω → ℕ)
    (hX : DyadicCells X) (E : ℕ → Prop) (k r : ℕ) :
    ∑ ω, (if E (X k ω) then μ ω else 0) * logb 2 (cell μ (X k) ω / cell μ (X (k + r)) ω) =
      ∑ n ∈ range (2 ^ k), if E n then (ofCells hμ hμ1 X hX).went r k n else 0 := by
  set T := ofCells hμ hμ1 X hX
  set F : ℕ → ℝ := fun n' => if E (n' / 2 ^ r) then
    logb 2 (mass μ (X k) (n' / 2 ^ r) / mass μ (X (k + r)) n') else 0 with hF
  have h1 : ∑ ω, (if E (X k ω) then μ ω else 0) *
      logb 2 (cell μ (X k) ω / cell μ (X (k + r)) ω) = ∑ ω, μ ω * F (X (k + r) ω) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hF, cell, hX.anc k ω r]
    split_ifs <;> simp
  rw [h1, sum_mul_comp (X (k + r)) (range (2 ^ k * 2 ^ r))
    (fun ω => Finset.mem_range.2 (by rw [← pow_add]; exact hX.lt _ ω)) F,
    sum_range_mul_eq _ (2 ^ r) (2 ^ k)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdiv : ∀ u ∈ range (2 ^ r), (n * 2 ^ r + u) / 2 ^ r = n := by
    intro u hu
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (Finset.mem_range.1 hu), zero_add]
  by_cases hE : E n
  · simp only [hE, ite_true]
    unfold DyadicTree.went
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [hF, hdiv u hu, hE, ite_true]
    rfl
  · simp only [hE, ite_false]
    refine Finset.sum_eq_zero fun u hu => ?_
    simp [hF, hdiv u hu, hE]

end Cells

end Halving.MutualInfo
