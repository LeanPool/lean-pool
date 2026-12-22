/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_8.Contradiction
public import LeanPool.PlanarHalvingLines.SlopeTree.Geom

/-! # Numerical parameter choices for Proposition 3.8 -/

@[expose] public section

noncomputable section

open Filter

namespace Halving
namespace Prop38

open Finset Process SlopeTree TreeInput Packing

open Classical in
theorem kappa_log_le_sqrt {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) :
    κ * (1 + Real.logb 2 (1 / κ)) ≤ 5 * Real.sqrt κ := by
  have h1 : Real.log (1 / κ) ≤ 2 * Real.sqrt (1 / κ) := by
    have hs : 0 < Real.sqrt (1 / κ) := Real.sqrt_pos.2 (by positivity)
    have hl : Real.log (Real.sqrt (1 / κ)) ≤ Real.sqrt (1 / κ) - 1 :=
      Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by positivity)] at hl
    linarith
  have hlogb : Real.logb 2 (1 / κ) ≤ 4 * Real.sqrt (1 / κ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have hl2 : 1 / 2 ≤ Real.log 2 := by have h0 := Real.log_two_gt_d9; linarith
    have hs0 : 0 ≤ Real.sqrt (1 / κ) := Real.sqrt_nonneg _
    nlinarith
  have hsq : κ * Real.sqrt (1 / κ) = Real.sqrt κ := by
    rw [one_div, Real.sqrt_inv, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.2 hκ0).ne']
    exact (Real.mul_self_sqrt hκ0.le).symm
  have hκs : κ ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left (show 1 + Real.logb 2 (1 / κ) ≤ 1 + 4 * Real.sqrt (1 / κ) by
    linarith) hκ0.le
  nlinarith

open Classical in
theorem exists_kappa_small {θ : ℝ} (hθ : 0 < θ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 / 2 ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → 576 * κ * (1 + Real.logb 2 (1 / κ)) ≤ θ := by
  refine ⟨min (1 / 4) ((θ / 2880) ^ 2), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun κ hκ0 hκ => ?_⟩
  have hκ1 : κ ≤ 1 / 2 := hκ.trans ((min_le_left _ _).trans (by norm_num))
  have h1 := kappa_log_le_sqrt hκ0 hκ1
  have h2 : Real.sqrt κ ≤ θ / 2880 := by
    calc Real.sqrt κ ≤ Real.sqrt ((θ / 2880) ^ 2) :=
          Real.sqrt_le_sqrt (hκ.trans (min_le_right _ _))
      _ = θ / 2880 := Real.sqrt_sq (by positivity)
  nlinarith

open Classical in
theorem exists_A_large {θ : ℝ} (hθ : 0 < θ) :
    ∃ A₀ : ℝ, 4 ≤ A₀ ∧
      ∀ A : ℝ, A₀ ≤ A → 576 * (2 / A) * (1 + Real.logb 2 (1 / (2 / A))) ≤ θ := by
  obtain ⟨κ₀, hκ₀0, _, hκ₀⟩ := exists_kappa_small hθ
  refine ⟨max 4 (2 / κ₀), le_max_left _ _, fun A hA => ?_⟩
  have hA4 : 4 ≤ A := (le_max_left _ _).trans hA
  have hAκ : 2 / κ₀ ≤ A := (le_max_right _ _).trans hA
  have hA0 : 0 < A := by linarith
  have h2A : 2 / A ≤ κ₀ := by
    rw [div_le_iff₀ hA0]
    rw [div_le_iff₀ hκ₀0] at hAκ
    linarith
  exact hκ₀ (2 / A) (by positivity) h2A

open Classical in
theorem exists_two_pow_small {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : ∃ J : ℕ, c / (2 : ℝ) ^ J ≤ θ := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (c / θ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨J, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hθ] at hJ
  linarith

open Classical in
theorem eventually_le_mul_cast (c t : ℝ) (ht : 0 < t) :
    ∀ᶠ K : ℕ in atTop, c ≤ t * K := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (c / t)] with K hK
  rw [mul_comm]
  exact (div_le_iff₀ ht).mp hK

open Classical in
theorem rpow_neg_small {θ : ℝ} (hθ : 0 < θ) : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℝ)) ≤ θ := by
  obtain ⟨k, hk⟩ := exists_two_pow_small hθ 1
  refine ⟨k, ?_⟩
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
  exact hk

open Classical in
theorem kgrid_real {κ C θ : ℝ} {Jx : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hC : 0 ≤ C)
    (hu : 576 * κ * (1 + Real.logb 2 (1 / κ)) ≤ θ) (hv : 32 / (2 : ℝ) ^ Jx ≤ θ) (Jt : ℕ) :
    Choices.Kgrid κ C Jt (Jt + Jx) ≤ 2 * θ * (1 + C) := by
  have h := Choices.Kgrid_le hκ0 hκ1 hC Jt (Jt + Jx)
  have e2 : (32 : ℝ) * 2 ^ Jt / 2 ^ (Jt + Jx) = 32 / 2 ^ Jx := by
    rw [pow_add]; field_simp
  rw [e2] at h
  calc _ ≤ _ := h
    _ ≤ (θ + θ) * (1 + C) := mul_le_mul_of_nonneg_right (add_le_add hu hv) (by linarith)
    _ = 2 * θ * (1 + C) := by ring

open Classical in
theorem four_mul_le_two_pow_jA {A : ℝ} (hA : 1 ≤ A) :
    4 * A ≤ (2 : ℝ) ^ (⌈Real.logb 2 A⌉₊ + 2) := by
  have hA0 : 0 < A := by linarith
  have h1 : A ≤ (2 : ℝ) ^ ⌈Real.logb 2 A⌉₊ := by
    calc A = (2 : ℝ) ^ Real.logb 2 A := (Real.rpow_logb two_pos (by norm_num) hA0).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 A⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ ⌈Real.logb 2 A⌉₊ := Real.rpow_natCast 2 _
  calc 4 * A ≤ 4 * (2 : ℝ) ^ ⌈Real.logb 2 A⌉₊ := by linarith
    _ = (2 : ℝ) ^ (⌈Real.logb 2 A⌉₊ + 2) := by rw [pow_add]; ring

open Classical in
theorem one_le_jA (A : ℝ) : 1 ≤ ⌈Real.logb 2 A⌉₊ + 2 := by omega

open Classical in
theorem Dbar_eq {δ K : ℝ} (hδK : 0 < δ * K) {R : ℕ} (hR : 1 ≤ R) :
    Rectangles.Dbar (δ * K) R = R * δ / (2 ^ R - 1) * K := by
  unfold Rectangles.Dbar
  rw [Rectangles.Zsc_eq hδK]
  have h2 : (1 : ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) (by omega)
  have : (2 : ℝ) ^ R - 1 ≠ 0 := by linarith
  field_simp

open Classical in
theorem exists_n (M : TreeModel) (σ : SegPar) (hlam0 : 0 < σ.lam0) (hlam01 : σ.lam0 < 1)
    (hK : 1 ≤ σ.K) (hL1 : 1 ≤ M.L2) (hLK : (σ.K : ℝ) ≤ M.L2) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ g, (pth M σ g).nM < bM σ.o σ.K n) ∧
      (n : ℝ) ≤ (1 / (-Real.logb 2 (1 - σ.lam0)) + 3) * (M.L2 / σ.K) := by
  set ct := -Real.logb 2 (1 - σ.lam0) with hct
  have hct0 : 0 < ct := neg_pos.2 (Real.logb_neg one_lt_two (by linarith) (by linarith))
  have hKr : (0 : ℝ) < σ.K := by exact_mod_cast hK
  set X := (M.Θ / ct + 1) / σ.K with hX
  have hΘ : M.Θ ≤ M.L2 := by
    change (1 + dExp) / 2 * M.L2 ≤ M.L2
    have := dExp_le_one
    nlinarith [M.L2_nonneg]
  have hΘ0 : 0 ≤ M.Θ := M.Θ_nonneg
  have hX0 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊ + 1, by omega, fun g => ?_, ?_⟩
  · have h1 := M.nM_le (α := σ.α) (γ := σ.γ) (r := σ.r0) hlam0 hlam01 g
    have h2 : ((pth M σ g).nM : ℝ) ≤ X * σ.K := by
      rw [hX, div_mul_cancel₀ _ hKr.ne']
      exact h1
    have h3 : X * σ.K ≤ (⌈X⌉₊ : ℝ) * σ.K := mul_le_mul_of_nonneg_right (Nat.le_ceil X) hKr.le
    have h4 : (pth M σ g).nM ≤ ⌈X⌉₊ * σ.K := by exact_mod_cast h2.trans h3
    rw [bM_succ]
    omega
  · have h1 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ X + 2 := by
      push_cast
      linarith [Nat.ceil_lt_add_one hX0]
    refine h1.trans ?_
    rw [hX]
    have e : (1 / ct + 3) * (M.L2 / σ.K) = (M.L2 / ct + M.L2 + 2 * M.L2) / σ.K := by
      field_simp; ring
    rw [e]
    have h2 : M.Θ / ct ≤ M.L2 / ct := div_le_div_of_nonneg_right hΘ hct0.le
    have h4 : (M.Θ / ct + 1) / σ.K + 2 = (M.Θ / ct + 1 + 2 * σ.K) / σ.K := by field_simp
    rw [h4]
    apply div_le_div_of_nonneg_right _ hKr.le
    linarith

open Classical in
theorem hpt0_of (M : TreeModel) (hm2 : 2 ≤ M.F.m) (hN : M.F.m ^ 10 ≤ M.N)
    (hb : (M.F.m : ℝ) ^ (-(dExp + 1)) ≤ M.F.b) {δK : ℝ} (hδK : δK ≤ 7 * M.L2) :
    (1 / (M.F.c : ℝ)) * (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤ (2 : ℝ) ^ (-δK) := by
  have hm0 : (0 : ℝ) < M.F.m := M.m_pos
  have hm1 : (1 : ℝ) ≤ M.F.m := by exact_mod_cast (show 1 ≤ M.F.m by omega)
  have hN0 : (0 : ℝ) < M.N := by
    have : (0 : ℝ) < (M.F.m : ℝ) ^ 10 := by positivity
    have h' : ((M.F.m ^ 10 : ℕ) : ℝ) ≤ M.N := by exact_mod_cast hN
    push_cast at h'
    linarith
  have hc0 : (0 : ℝ) < M.F.c := by exact_mod_cast M.F.c_pos
  have hd1 := dExp_le_one
  have hd12 := half_le_dExp
  have hbN : (M.F.b : ℝ) * M.N = M.F.c := by
    unfold Flags.FlagSetup.b; field_simp
  have hN' : ((M.F.m : ℝ) ^ (10 : ℝ)) ≤ M.N := by
    have h := (show ((M.F.m ^ 10 : ℕ) : ℝ) ≤ M.N by exact_mod_cast hN)
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast at h
    exact h
  have hc8 : (M.F.m : ℝ) ^ (8 : ℝ) ≤ M.F.c := by
    have h1 : (M.F.m : ℝ) ^ (-(dExp + 1)) * (M.F.m : ℝ) ^ (10 : ℝ) ≤ M.F.b * M.N :=
      mul_le_mul hb hN' (by positivity) (M.b_pos.le)
    rw [← Real.rpow_add hm0, hbN] at h1
    refine le_trans ?_ h1
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hm2L : (M.F.m : ℝ) = (2 : ℝ) ^ M.L2 := by
    unfold TreeModel.L2; rw [Real.rpow_logb two_pos (by norm_num) hm0]
  have h1 : 1 / (M.F.c : ℝ) ≤ (2 : ℝ) ^ (-(8 * M.L2)) := by
    rw [div_le_iff₀ hc0]
    have : (2 : ℝ) ^ (-(8 * M.L2)) * (M.F.m : ℝ) ^ (8 : ℝ) = 1 := by
      rw [hm2L, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      ring_nf; exact Real.rpow_zero 2
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-(8 * M.L2))]
  have hL0 := M.L2_nonneg
  have h2 : (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2) ≤ (2 : ℝ) ^ M.L2 :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  calc (1 / (M.F.c : ℝ)) * (2 : ℝ) ^ ((1 - (1 - (1 + dExp) / 2) / 2) * M.L2)
      ≤ (2 : ℝ) ^ (-(8 * M.L2)) * (2 : ℝ) ^ M.L2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (-(7 * M.L2)) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    _ ≤ (2 : ℝ) ^ (-δK) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

open Classical in
theorem lin_nL {c n Cs L2 K t : ℝ} (hc : 0 ≤ c) (hn : n ≤ Cs * (L2 / K)) (hK : 0 < K)
    (hL : 0 ≤ L2) (h : c * Cs ≤ t * K) : c * n ≤ t * L2 := by
  have h1 := mul_le_mul_of_nonneg_left hn hc
  have h3 := mul_le_mul_of_nonneg_right h (show 0 ≤ L2 / K by positivity)
  have e1 : c * (Cs * (L2 / K)) = c * Cs * (L2 / K) := by ring
  have e2 : t * K * (L2 / K) = t * L2 := by field_simp
  linarith

open Classical in
theorem Dsc_ge {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C)
    {D0 : ℝ} (hδ : 0 < π.δK) (hD : D0 * 2 ^ π.nR ≤ π.δK) (l : ℕ) (g : Φ) : D0 ≤ π.Dsc l g := by
  change D0 ≤ Rectangles.Dh π.δK ((π.θ l (π.hist l g)).2.2 : ℕ)
  have hh := ((π.θ l (π.hist l g)).2.2).isLt
  unfold Rectangles.Dh
  rcases le_or_gt D0 0 with h0 | h0
  · exact h0.trans (by positivity)
  · rw [le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ ((π.θ l (π.hist l g)).2.2 : ℕ) ≤ 2 ^ π.nR :=
      pow_le_pow_right₀ (by norm_num) hh.le
    nlinarith

end Prop38
end Halving
