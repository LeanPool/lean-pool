/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Power and probability estimates for flag sampling -/

@[expose] public section

namespace Halving.Flags

open Finset

private lemma add_rpow_le_aux (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have h := (convexOn_rpow hq).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have h2 : a + b = 2 * (1 / 2 * a + 1 / 2 * b) := by ring
  have h3 : (2:ℝ) ^ q = 2 ^ (q - 1) * 2 := by
    rw [Real.rpow_sub_one (by norm_num)]; field_simp
  have h4 : (0:ℝ) ≤ 2 ^ (q - 1) * 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left h h4
  rw [h2, Real.mul_rpow (by norm_num) (by positivity), h3]
  linarith

theorem sum_add_rpow_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) (q : ℝ) (hq : 1 ≤ q) (C X Y : ℝ) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsx : ∑ i ∈ s, x i ^ q ≤ C * X ^ q) (hsy : ∑ i ∈ s, y i ≤ Y) :
    ∑ i ∈ s, (x i + y i) ^ q ≤ 2 ^ (q - 1) * (C + 1) * (X + Y) ^ q := by
  have hq0 : 0 ≤ q - 1 := by linarith
  have hqn : (0:ℝ) ≤ q := by linarith
  have h1 : ∑ i ∈ s, (x i + y i) ^ q ≤ 2 ^ (q - 1) * (∑ i ∈ s, x i ^ q + ∑ i ∈ s, y i ^ q) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => add_rpow_le_aux _ _ q (hx i hi) (hy i hi) hq
  have h2 : ∑ i ∈ s, y i ^ q ≤ Y ^ q := by
    have h2a : ∀ i ∈ s, y i ^ q ≤ Y ^ (q - 1) * y i := by
      intro i hi
      have hyi : y i ≤ Y := le_trans (Finset.single_le_sum hy hi) hsy
      have e : y i ^ q = y i ^ (q - 1) * y i := by
        have := Real.rpow_add' (hy i hi) (show q - 1 + 1 ≠ 0 by linarith)
        simpa only [sub_add_cancel, Real.rpow_one] using this
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hy i hi) hyi hq0) (hy i hi)
    calc ∑ i ∈ s, y i ^ q ≤ ∑ i ∈ s, Y ^ (q - 1) * y i := Finset.sum_le_sum h2a
      _ = Y ^ (q - 1) * ∑ i ∈ s, y i := by rw [Finset.mul_sum]
      _ ≤ Y ^ (q - 1) * Y := mul_le_mul_of_nonneg_left hsy (by positivity)
      _ = Y ^ q := by
        have := Real.rpow_add' hY (show q - 1 + 1 ≠ 0 by linarith)
        simpa only [sub_add_cancel, Real.rpow_one] using this.symm
  have hXq : X ^ q ≤ (X + Y) ^ q := Real.rpow_le_rpow hX (by linarith) hqn
  have hYq : Y ^ q ≤ (X + Y) ^ q := Real.rpow_le_rpow hY (by linarith) hqn
  have hpos : (0:ℝ) ≤ 2 ^ (q - 1) := by positivity
  have h3 : ∑ i ∈ s, x i ^ q + ∑ i ∈ s, y i ^ q ≤ (C + 1) * (X + Y) ^ q := by
    nlinarith [mul_le_mul_of_nonneg_left hXq hC]
  calc ∑ i ∈ s, (x i + y i) ^ q ≤ 2 ^ (q - 1) * (∑ i ∈ s, x i ^ q + ∑ i ∈ s, y i ^ q) := h1
    _ ≤ 2 ^ (q - 1) * ((C + 1) * (X + Y) ^ q) := mul_le_mul_of_nonneg_left h3 hpos
    _ = 2 ^ (q - 1) * (C + 1) * (X + Y) ^ q := by ring

theorem neglog_r_le (p q K m b r z ε : ℝ) (hp : 1 < p) (hpq : p < q) (hK : 0 < K) (hm : 1 ≤ m)
    (hb : 0 < b) (hbm : m ^ (-(1 / p + ε)) ≤ b) (hr : 0 < r) (hz : 0 < z) (hz1 : z ≤ 1)
    (hzr : z ≤ 2 * r / (m * b) + K * (r / b) ^ q / m) :
    -Real.logb 2 r ≤ (1 / p) * (-Real.logb 2 z) + (1 - 1 / p) *
        max (-Real.logb 2 z - Real.logb 2 m) 0
      + (ε + (1 / p - 1 / q)) * Real.logb 2 m + 2 + |Real.logb 2 (2 * K)| / q := by
  have hm0 : 0 < m := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hlm : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm
  have hlz : Real.logb 2 z ≤ 0 := Real.logb_nonpos (by norm_num) hz.le hz1
  have hlb : -(1 / p + ε) * Real.logb 2 m ≤ Real.logb 2 b := by
    have h1 : Real.logb 2 (m ^ (-(1 / p + ε))) ≤ Real.logb 2 b :=
      Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hm0 _) hbm
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hm0] at h1
  have h4 : Real.logb 2 4 = 2 := by
    have : (4:ℝ) = 2 ^ (2:ℝ) := by rw [Real.rpow_two]; norm_num
    rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
  have hM0 : 0 ≤ max (-Real.logb 2 z - Real.logb 2 m) 0 := le_max_right _ _
  have hM1 : -Real.logb 2 z - Real.logb 2 m ≤ max (-Real.logb 2 z - Real.logb 2 m) 0 :=
      le_max_left _ _
  have hu : 0 < 1 / p := by positivity
  have hv : 0 < 1 / q := by positivity
  have hvu : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
  have hu1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hvq : 1 / q * q = 1 := by field_simp
  have habs : |Real.logb 2 (2 * K)| / q = |Real.logb 2 (2 * K)| * (1 / q) := by ring
  rw [habs]
  have hcases : z / 2 ≤ 2 * r / (m * b) ∨ z / 2 ≤ K * (r / b) ^ q / m := by
    by_contra h
    push Not at h
    linarith [h.1, h.2]
  have hmb : 0 < m * b := mul_pos hm0 hb
  rcases hcases with h | h
  · have h1 : z * (m * b) ≤ 4 * r := by
      rw [le_div_iff₀ hmb] at h
      linarith
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos hz hmb) h1
    rw [Real.logb_mul hz.ne' hmb.ne', Real.logb_mul hm0.ne' hb.ne',
      Real.logb_mul (by norm_num) hr.ne', h4] at h2
    nlinarith [mul_nonneg (sub_nonneg.2 hu1.le) (sub_nonneg.2 hM1),
      mul_nonneg (sub_nonneg.2 hvu.le) hlm, mul_nonneg (abs_nonneg (Real.logb 2 (2 * K))) hv.le]
  · have h1 : z * m ≤ 2 * K * (r / b) ^ q := by
      rw [le_div_iff₀ hm0] at h
      linarith
    have hrb : 0 < r / b := div_pos hr hb
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos hz hm0) h1
    rw [Real.logb_mul hz.ne' hm0.ne', Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hrb, Real.logb_div hr.ne' hb.ne'] at h2
    have h3 : 1 / q * (Real.logb 2 z + Real.logb 2 m - Real.logb 2 (2 * K)) ≤
        Real.logb 2 r - Real.logb 2 b := by
      have := mul_le_mul_of_nonneg_left (show Real.logb 2 z + Real.logb 2 m - Real.logb 2 (2 * K) ≤
        q * (Real.logb 2 r - Real.logb 2 b) by linarith) hv.le
      calc _ ≤ _ := this
        _ = (1 / q * q) * (Real.logb 2 r - Real.logb 2 b) := by ring
        _ = _ := by rw [hvq, one_mul]
    nlinarith [mul_nonneg (sub_nonneg.2 hvu.le) (neg_nonneg.2 hlz),
      mul_nonneg (sub_nonneg.2 hu1.le) hM0,
      mul_nonneg hv.le (sub_nonneg.2 (le_abs_self (Real.logb 2 (2 * K))))]

private lemma exists_seq_aux (N0 K : ℕ) (hN0 : 0 < N0) (d : Fin K → Fin N0 → ℝ)
    (h0 : ∀ i, ∑ a, d i a = 0) (h2 : ∀ i, ∑ a, d i a ^ 2 ≤ (N0 : ℝ) / 4) (n : ℕ) :
    ∃ g : ℕ → Fin N0, ∑ i, (∑ k ∈ range n, d i (g k)) ^ 2 ≤ n * K / 4 := by
  induction n with
  | zero => exact ⟨fun _ => ⟨0, hN0⟩, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    have hne : (univ : Finset (Fin N0)).Nonempty := ⟨⟨0, hN0⟩, mem_univ _⟩
    have hex : ∃ a ∈ (univ : Finset (Fin N0)), ∑ i, (∑ k ∈ range n, d i (g k) + d i a) ^ 2 ≤
        ∑ i, (∑ k ∈ range n, d i (g k)) ^ 2 + K / 4 := by
      apply Finset.exists_le_of_sum_le hne
      have e1 : ∑ a : Fin N0, ∑ i, (∑ k ∈ range n, d i (g k) + d i a) ^ 2 =
          ∑ i, ((N0 : ℝ) * (∑ k ∈ range n, d i (g k)) ^ 2 +
            2 * (∑ k ∈ range n, d i (g k)) * ∑ a, d i a + ∑ a, d i a ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have e2 : ∑ i, ((N0 : ℝ) * (∑ k ∈ range n, d i (g k)) ^ 2 +
            2 * (∑ k ∈ range n, d i (g k)) * ∑ a, d i a + ∑ a, d i a ^ 2) ≤
          ∑ i, ((N0 : ℝ) * (∑ k ∈ range n, d i (g k)) ^ 2 + (N0 : ℝ) / 4) :=
        Finset.sum_le_sum fun i _ => by rw [h0 i]; linarith [h2 i]
      have e3 : ∑ i : Fin K, ((N0 : ℝ) * (∑ k ∈ range n, d i (g k)) ^ 2 + (N0 : ℝ) / 4) =
          ∑ a : Fin N0, (∑ i, (∑ k ∈ range n, d i (g k)) ^ 2 + (K : ℝ) / 4) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [e1]
      exact e2.trans e3.le
    obtain ⟨a, -, ha⟩ := hex
    refine ⟨fun k => if k = n then a else g k, ?_⟩
    have hsum : ∀ i, ∑ k ∈ range (n + 1), d i (if k = n then a else g k) =
        ∑ k ∈ range n, d i (g k) + d i a := by
      intro i
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≠ n := (Finset.mem_range.1 hk).ne
      simp [this]
    simp only [hsum]
    refine ha.trans ?_
    push_cast
    linarith

theorem exists_good_sample (N0 N K : ℕ) (hN0 : 0 < N0) (hN : 0 < N) (S : Fin K → Finset (Fin N0))
    (ε : ℝ) (hε : 0 < ε) (hK : (K : ℝ) < 4 * ε ^ 2 * N) :
    ∃ f : Fin N → Fin N0, ∀ i, |((univ.filter fun n => f n ∈ S i).card : ℝ) -
      (N : ℝ) * (S i).card / N0| < ε * N := by
  set ρ : Fin K → ℝ := fun i => ((S i).card : ℝ) / N0 with hρ
  set d : Fin K → Fin N0 → ℝ := fun i a => (if a ∈ S i then (1 : ℝ) else 0) - ρ i with hd
  have hN0' : (0 : ℝ) < N0 := by exact_mod_cast hN0
  have hcard : ∀ i, ((S i).card : ℝ) = N0 * ρ i := by
    intro i
    simp only [hρ]
    field_simp
  have hsumite : ∀ i, ∑ a : Fin N0, (if a ∈ S i then (1 : ℝ) else 0) = (S i).card := by
    intro i
    simp
  have h0 : ∀ i, ∑ a, d i a = 0 := by
    intro i
    simp only [hd, Finset.sum_sub_distrib, hsumite, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcard i]
    ring
  have h2 : ∀ i, ∑ a, d i a ^ 2 ≤ (N0 : ℝ) / 4 := by
    intro i
    have key : ∀ a : Fin N0, d i a ^ 2 =
        (if a ∈ S i then (1 - 2 * ρ i) else 0) + ρ i ^ 2 := by
      intro a
      simp only [hd]
      split_ifs <;> ring
    have e : ∑ a, d i a ^ 2 = (S i).card * (1 - 2 * ρ i) + N0 * ρ i ^ 2 := by
      simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [e, hcard i]
    nlinarith [mul_nonneg hN0'.le (sq_nonneg (ρ i - 1 / 2))]
  obtain ⟨g, hg⟩ := exists_seq_aux N0 K hN0 d h0 h2 N
  refine ⟨fun n => g n, fun i => ?_⟩
  have hD : ((univ.filter fun n : Fin N => g n ∈ S i).card : ℝ) - (N : ℝ) * (S i).card / N0 =
      ∑ k ∈ range N, d i (g k) := by
    rw [Finset.sum_range (fun k => d i (g k))]
    simp only [hd, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [hρ]
    ring
  rw [hD]
  have hle : (∑ k ∈ range N, d i (g k)) ^ 2 ≤ ∑ j, (∑ k ∈ range N, d j (g k)) ^ 2 :=
    Finset.single_le_sum (f := fun j => (∑ k ∈ range N, d j (g k)) ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : (N : ℝ) * K / 4 < (ε * N) ^ 2 := by
    have := mul_lt_mul_of_pos_left hK hNpos
    nlinarith
  exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt hle (lt_of_le_of_lt hg hlt)) (by positivity)

end Halving.Flags
