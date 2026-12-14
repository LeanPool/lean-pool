/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An asymptotic lower bound from the clause-count recurrence -/

@[expose] public section

namespace KPS2603

private lemma sqrt_ge_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 ≤ b) :
    a ≤ Real.sqrt b := by
  simpa only [Real.sqrt_sq ha] using Real.sqrt_le_sqrt hab

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  exact (le_abs_self a).trans ((sq_le_sq₀ (abs_nonneg a) hb).mp (by simpa only [sq_abs] using h))

private lemma step_pot_one_or_two {δ : ℝ} (hδ0 : 0 ≤ δ) {k j : ℕ} (hk : 18 ≤ k) (hj : j ≤ 2) :
    (4 - δ) * (Real.sqrt (k : ℝ) - Real.sqrt ((k - j : ℕ) : ℝ)) ≤ 1 := by
  have hjk : j ≤ k := by omega
  set x : ℝ := Real.sqrt (k : ℝ)
  set y : ℝ := Real.sqrt ((k - j : ℕ) : ℝ)
  have hkr : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hjr : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
  have hx2 : x ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hy2 : y ^ 2 = (k : ℝ) - (j : ℝ) := by
    rw [← hsub]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hx_lb : (21 / 5 : ℝ) ≤ x := by
    apply sqrt_ge_of_sq_le (by norm_num)
    linarith
  have hy_lb : (4 : ℝ) ≤ y := by
    apply sqrt_ge_of_sq_le (by norm_num)
    rw [hsub]
    linarith
  have hxy : y ≤ x := Real.sqrt_le_sqrt (by rw [hsub]; linarith)
  have hprod : (x - y) * (x + y) = (j : ℝ) := by
    calc (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      _ = (j : ℝ) := by linarith only [hx2, hy2]
  have hdiff : 0 ≤ x - y := sub_nonneg.mpr hxy
  have hsum : 8 ≤ x + y := by linarith only [hx_lb, hy_lb]
  have hquarter : x - y ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hsum hdiff
    linarith only [hmul, hprod, hjr]
  calc
    (4 - δ) * (x - y) ≤ 4 * (x - y) :=
      mul_le_mul_of_nonneg_right (sub_le_self 4 hδ0) hdiff
    _ ≤ 1 := by linarith only [hquarter]

private lemma step_pot_w {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {k w : ℕ}
    (hk18 : 18 ≤ k) (hkδ : 4 ≤ δ ^ 2 * (k : ℝ)) (hw1 : 1 ≤ w) (hww : w * w ≤ k) :
    (4 - δ) * (Real.sqrt (k : ℝ) - Real.sqrt ((k - w : ℕ) : ℝ)) ≤ 2 := by
  have hwk : w ≤ k := by nlinarith
  set x : ℝ := Real.sqrt (k : ℝ)
  set y : ℝ := Real.sqrt ((k - w : ℕ) : ℝ)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hsub : ((k - w : ℕ) : ℝ) = (k : ℝ) - (w : ℝ) := Nat.cast_sub hwk
  have hx2 : x ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy2 : y ^ 2 = (k : ℝ) - (w : ℝ) := by
    rw [← hsub]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
  have hww_r : (w : ℝ) ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    have hcast : ((w * w : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hww
    simpa [sq] using hcast
  have hwx : (w : ℝ) ≤ x := le_of_sq_le_sq_nonneg hx0 hww_r
  have hδx_sq : (2 : ℝ) ^ 2 ≤ (δ * x) ^ 2 := by
    calc (2 : ℝ) ^ 2 = 4 := by norm_num
      _ ≤ δ ^ 2 * (k : ℝ) := hkδ
      _ = (δ * x) ^ 2 := by rw [mul_pow, hx2]
  have hδx : 2 ≤ δ * x := le_of_sq_le_sq_nonneg (mul_nonneg hδ0.le hx0) hδx_sq
  have hsq_ineq : ((2 - δ) * x) ^ 2 ≤ (2 * y) ^ 2 := by
    have h1 : 4 ≤ (4 - δ) * (δ * x) := by
      calc
        (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ (4 - δ) * (δ * x) :=
          mul_le_mul (by linarith only [hδ1]) hδx (by norm_num) (by linarith only [hδ1])
    have h2 : x * 4 ≤ x * ((4 - δ) * (δ * x)) := mul_le_mul_of_nonneg_left h1 hx0
    have h3 : ((2 - δ) * x) ^ 2 = 4 * x ^ 2 - x * ((4 - δ) * (δ * x)) := by ring
    have h4 : (2 * y) ^ 2 = 4 * x ^ 2 - 4 * (w : ℝ) := by
      calc (2 * y) ^ 2 = 4 * y ^ 2 := by ring
        _ = 4 * ((k : ℝ) - (w : ℝ)) := by rw [hy2]
        _ = 4 * x ^ 2 - 4 * (w : ℝ) := by rw [hx2]; ring
    linarith only [h2, h3, h4, hwx]
  have hlin : (2 - δ) * x ≤ 2 * y :=
    le_of_sq_le_sq_nonneg (by positivity) hsq_ineq
  have hprod : (x - y) * (x + y) = (w : ℝ) := by
    calc (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      _ = (w : ℝ) := by linarith
  have hkpos : 0 < k := by omega
  have hx_pos : 0 < x := Real.sqrt_pos.2 (by exact_mod_cast hkpos)
  have hsum_pos : 0 < x + y := add_pos_of_pos_of_nonneg hx_pos hy0
  have hmul : ((4 - δ) * (x - y) - 2) * (x + y) ≤ 0 := by
    calc ((4 - δ) * (x - y) - 2) * (x + y)
        = (4 - δ) * ((x - y) * (x + y)) - 2 * (x + y) := by ring
      _ = (4 - δ) * (w : ℝ) - 2 * (x + y) := by rw [hprod]
      _ ≤ (4 - δ) * x - 2 * (x + y) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hwx (by linarith only [hδ1])) _
      _ ≤ 0 := by linarith only [hlin]
  exact le_of_not_gt fun h ↦ (not_lt_of_ge hmul) (mul_pos (sub_pos.mpr h) hsum_pos)

private lemma global_bound_with_offset {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {K : ℕ} (hK18 : 18 ≤ K) (hKδ : 4 ≤ δ ^ 2 * (K : ℝ))
    {R : ℕ → ℕ → Prop}
    (hstep : ∀ k s : ℕ, 4 ≤ k → R k s →
      (∃ s', s' < s ∧ R k s') ∨
      (∃ s', s' + 3 ≤ s ∧ R (k - 1) s') ∨
      (∃ s', s' + 5 ≤ s ∧ R (k - 2) s') ∨
      (∃ w s', 1 ≤ w ∧ w * w ≤ k ∧ s' + 2 * w + 2 ≤ s ∧ R (k - w) s')) :
    ∀ k s : ℕ, R k s →
      2 * (k : ℝ) + (4 - δ) * Real.sqrt (k : ℝ) -
        (2 * (K : ℝ) + 4 * Real.sqrt (K : ℝ)) ≤ (s : ℝ) := by
  set C : ℝ := 2 * (K : ℝ) + 4 * Real.sqrt (K : ℝ)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    by_cases hkK : k < K
    · intro s _
      have hkr : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK.le
      have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hkr
      have hsq0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hKk : K ≤ k := Nat.le_of_not_lt hkK
      have hk18 : 18 ≤ k := le_trans hK18 hKk
      have hk4 : 4 ≤ k := by omega
      have hkr_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKk
      have hkδ : 4 ≤ δ ^ 2 * (k : ℝ) :=
        hKδ.trans (mul_le_mul_of_nonneg_left hkr_ge (sq_nonneg δ))
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ihs =>
        intro hR
        rcases hstep k s hk4 hR with
          ⟨s', hs', hRs'⟩ | ⟨s', hs', hRs'⟩ | ⟨s', hs', hRs'⟩ | ⟨w, s', hw1, hww, hs', hRs'⟩
        · have h1 := ihs s' hs' hRs'
          have h2 : (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'.le
          linarith
        · have hlt : k - 1 < k := by omega
          have h1 := ihk (k - 1) hlt s' hRs'
          have h2 := step_pot_one_or_two hδ0.le hk18 (j := 1) (by omega)
          have h3 : (s' : ℝ) + 3 ≤ (s : ℝ) := by exact_mod_cast hs'
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - ((1 : ℕ) : ℝ) :=
            Nat.cast_sub (show 1 ≤ k by omega)
          push_cast at hsub
          linarith
        · have hlt : k - 2 < k := by omega
          have h1 := ihk (k - 2) hlt s' hRs'
          have h2 := step_pot_one_or_two hδ0.le hk18 (j := 2) (by omega)
          have h3 : (s' : ℝ) + 5 ≤ (s : ℝ) := by exact_mod_cast hs'
          have hsub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - ((2 : ℕ) : ℝ) :=
            Nat.cast_sub (show 2 ≤ k by omega)
          push_cast at hsub
          linarith
        · have hwk : w ≤ k := by nlinarith
          have hlt : k - w < k := by omega
          have h1 := ihk (k - w) hlt s' hRs'
          have h2 := step_pot_w hδ0 hδ1 hk18 hkδ hw1 hww
          have h3 : (s' : ℝ) + 2 * (w : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast hs'
          have hsub : ((k - w : ℕ) : ℝ) = (k : ℝ) - (w : ℝ) := Nat.cast_sub hwk
          linarith

/-- Analytic induction step (Lemma 8, Theorem 9, Corollary 10 of Le's accompanying note). -/
theorem numeric_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R : ℕ → ℕ → Prop,
      (∀ k s : ℕ, 4 ≤ k → R k s →
        (∃ s', s' < s ∧ R k s') ∨
        (∃ s', s' + 3 ≤ s ∧ R (k - 1) s') ∨
        (∃ s', s' + 5 ≤ s ∧ R (k - 2) s') ∨
        (∃ w s', 1 ≤ w ∧ w * w ≤ k ∧ s' + 2 * w + 2 ≤ s ∧ R (k - w) s')) →
      ∀ k s : ℕ, N ≤ k → R k s → 2 * (k : ℝ) + (4 - ε) * Real.sqrt (k : ℝ) ≤ (s : ℝ) := by
  set δ : ℝ := min (ε / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hgap : 0 < ε - δ := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 / δ ^ 2)
  set K : ℕ := max 18 K₀
  have hK18 : 18 ≤ K := le_max_left _ _
  have hK₀_le : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 18 K₀
  have hKδ : 4 ≤ δ ^ 2 * (K : ℝ) := by
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
    have hlt : 4 / δ ^ 2 < (K : ℝ) := lt_of_lt_of_le hK₀ hK₀_le
    have := (div_lt_iff₀ hδ2).mp hlt
    linarith
  set C : ℝ := 2 * (K : ℝ) + 4 * Real.sqrt (K : ℝ)
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / (ε - δ)) ^ 2)
  refine ⟨N, fun R hstep k s hkN hR ↦ ?_⟩
  have hglob := global_bound_with_offset hδ0 hδ1 hK18 hKδ hstep k s hR
  have hk_gt : (C / (ε - δ)) ^ 2 ≤ (k : ℝ) := by
    have hkN_r : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
    exact le_trans hN.le hkN_r
  have hdiv_le : C / (ε - δ) ≤ Real.sqrt (k : ℝ) :=
    sqrt_ge_of_sq_le (div_nonneg hC0 hgap.le) hk_gt
  have habsorb : C ≤ (ε - δ) * Real.sqrt (k : ℝ) := by
    have := (div_le_iff₀ hgap).mp hdiv_le
    linarith
  linarith

end KPS2603

end
