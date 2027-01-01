/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Core.DFun
public import LeanPool.PlanarHalvingLines.Fekete

/-! # The exponent of the maximal sweep activity -/

@[expose] public section

namespace Halving

open Finset

theorem A_pos {l : ℕ} (hl : 1 ≤ l) : 0 < A l :=
  lt_of_lt_of_le (by positivity) (one_div_le_A hl)

theorem one_div_le_A_of_pow {l : ℕ} (hl : 1 ≤ l) : 1 / (l : ℝ) ≤ A l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  by_contra hlt
  rw [not_le] at hlt
  have hAl : A l * l < 1 := by
    have h := mul_lt_mul_of_pos_right hlt hl0
    rwa [one_div, inv_mul_cancel₀ hl0.ne'] at h
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hAl
  have h1 : A (l ^ j) ≤ (A l) ^ j := A_pow_le hl j
  have h2 : 1 / (((l ^ j : ℕ) : ℝ) + 1) ≤ A (l ^ j) := one_div_le_A (Nat.one_le_pow _ _ hl)
  have hL : (1 : ℝ) ≤ (l : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hl)
  have hP0 : 0 ≤ (A l) ^ j := pow_nonneg (A_nonneg l) j
  have h3 : 1 / ((l : ℝ) ^ j + 1) ≤ (A l) ^ j := by
    have := h2.trans h1
    push_cast at this
    exact this
  have hLp : (0 : ℝ) < (l : ℝ) ^ j + 1 := by linarith
  rw [div_le_iff₀ hLp] at h3
  rw [mul_pow] at hj
  nlinarith [mul_nonneg hP0 (sub_nonneg.2 hL)]

theorem dval_le_one {l : ℕ} (hl : 2 ≤ l) : -Real.log (A l) / Real.log l ≤ 1 := by
  have hl1 : 1 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hlog : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl)
  rw [div_le_one hlog]
  have h := one_div_le_A_of_pow hl1
  have h' := Real.log_le_log (by positivity) h
  rw [one_div, Real.log_inv] at h'
  linarith

theorem dSet_bddAbove :
    BddAbove ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  exact dval_le_one hl

theorem dSet_nonempty :
    ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l}).Nonempty :=
  ⟨_, 2, le_refl 2, rfl⟩

theorem exists_A_le_rpow {σ : ℝ} (hσ : σ < dExp) :
    ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-σ) := by
  obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup dSet_nonempty hσ
  have hl' : 2 ≤ l := hl
  have hlt' : σ < -Real.log (A l) / Real.log l := hlt
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlog : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl')
  have hApos := A_pos (show 1 ≤ l by omega)
  refine ⟨l, hl', ?_⟩
  rw [lt_div_iff₀ hlog] at hlt'
  rw [Real.rpow_def_of_pos hl0]
  calc A l = Real.exp (Real.log (A l)) := (Real.exp_log hApos).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem A_bound_rpow {l : ℕ} (hl2 : 2 ≤ l) {σ : ℝ} (hσ : 0 ≤ σ)
    (hl : A l ≤ (l : ℝ) ^ (-σ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → A m ≤ C * (m : ℝ) ^ (-σ) := by
  have hl1 : 1 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  refine ⟨(l : ℝ) ^ σ, Real.rpow_pos_of_pos hl0 _, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hj1 : l ^ Nat.log l m ≤ m := Nat.pow_log_le_self l (by omega)
  have hj2 : m < l ^ (Nat.log l m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  set j := Nat.log l m with hj
  have h1 : A m ≤ A (l ^ j) := A_anti (Nat.one_le_pow _ _ hl1) hj1
  have h2 : A (l ^ j) ≤ (A l) ^ j := A_pow_le hl1 j
  have h3 : (A l) ^ j ≤ ((l : ℝ) ^ (-σ)) ^ j :=
    pow_le_pow_left₀ (A_nonneg l) hl j
  have h4 : ((l : ℝ) ^ (-σ)) ^ j = (l : ℝ) ^ (-σ * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
  have hpos : 0 < (l : ℝ) ^ (j + 1) := pow_pos hl0 _
  have h5 : ((l : ℝ) ^ (j + 1)) ^ (-σ) ≤ (m : ℝ) ^ (-σ) := by
    apply Real.rpow_le_rpow_of_nonpos hm0
    · exact_mod_cast hj2.le
    · linarith
  have h6 : ((l : ℝ) ^ (j + 1)) ^ (-σ) = (l : ℝ) ^ (-σ * (j + 1 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, mul_comm]
  have h7 : (l : ℝ) ^ (-σ * j) = (l : ℝ) ^ σ * (l : ℝ) ^ (-σ * (j + 1 : ℕ)) := by
    rw [← Real.rpow_add hl0]
    congr 1
    push_cast
    ring
  calc A m ≤ (l : ℝ) ^ (-σ * j) := h1.trans (h2.trans (h3.trans h4.le))
    _ = (l : ℝ) ^ σ * (l : ℝ) ^ (-σ * (j + 1 : ℕ)) := h7
    _ ≤ (l : ℝ) ^ σ * (m : ℝ) ^ (-σ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hl0 _).le
      rw [← h6]; exact h5

theorem half_sub_le_dExp {ε : ℝ} (hε : 0 < ε) : 1 / 2 - ε ≤ dExp := by
  set c : ℝ := (Real.log 8 + Real.log 2) / ε with hc
  set m : ℕ := ⌈Real.exp c⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.ceil_pos.2 (Real.exp_pos c)
  have hmc : Real.exp c ≤ m := Nat.le_ceil _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlogm : c ≤ Real.log m := by
    have h := Real.log_le_log (Real.exp_pos c) hmc
    rwa [Real.log_exp] at h
  have h2m : 2 ≤ 2 * m := by omega
  have hA : A (2 * m) ≤ 8 * Dfun m := by
    have h := A_le_eight_Dfun (m := 2 * m) (by omega)
    have e : (2 * m + 1) / 2 = m := by omega
    rwa [e] at h
  have hD : Dfun m ≤ 1 / Real.sqrt m := Dfun_le_inv_sqrt hm1
  have hApos : 0 < A (2 * m) := A_pos (by omega)
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hlogA : Real.log (A (2 * m)) ≤ Real.log 8 - Real.log m / 2 := by
    have h8 : A (2 * m) ≤ 8 * (1 / Real.sqrt m) :=
      hA.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
    have h := Real.log_le_log hApos h8
    rw [Real.log_mul (by norm_num) (one_div_pos.2 hsqrt).ne', one_div, Real.log_inv,
      Real.log_sqrt hm0.le] at h
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2m : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log m := by
    push_cast
    rw [Real.log_mul (by norm_num) hm0.ne']
  have hpos : 0 < Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * m))
  have hεc : Real.log 8 + Real.log 2 ≤ ε * Real.log m := by
    have h := mul_le_mul_of_nonneg_left hlogm hε.le
    have e : ε * c = Real.log 8 + Real.log 2 := by
      rw [hc]; field_simp
    linarith
  have hval : 1 / 2 - ε ≤ -Real.log (A (2 * m)) / Real.log ((2 * m : ℕ) : ℝ) := by
    rw [le_div_iff₀ hpos, hlog2m]
    nlinarith [mul_pos hε hlog2]
  exact hval.trans (le_csSup dSet_bddAbove ⟨2 * m, h2m, rfl⟩)

theorem half_le_dExp : 1 / 2 ≤ dExp := by
  by_contra h
  rw [not_le] at h
  have := half_sub_le_dExp (ε := (1 / 2 - dExp) / 2) (by linarith)
  linarith

theorem dExp_le_one : dExp ≤ 1 :=
  csSup_le dSet_nonempty (by
    rintro _ ⟨l, hl, rfl⟩
    exact dval_le_one hl)

theorem rpow_neg_dExp_le_A {l : ℕ} (hl : 2 ≤ l) : (l : ℝ) ^ (-dExp) ≤ A l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlog : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl)
  have h : -Real.log (A l) / Real.log l ≤ dExp := le_csSup dSet_bddAbove ⟨l, hl, rfl⟩
  rw [div_le_iff₀ hlog] at h
  have hApos := A_pos (show 1 ≤ l by omega)
  calc (l : ℝ) ^ (-dExp) = Real.exp (Real.log l * -dExp) := Real.rpow_def_of_pos hl0 _
    _ ≤ Real.exp (Real.log (A l)) := Real.exp_le_exp.2 (by linarith)
    _ = A l := Real.exp_log hApos

theorem A_le_rpow_of_lt_dExp {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → A m ≤ C * (m : ℝ) ^ (-(dExp - δ)) := by
  by_cases h : dExp - δ ≤ 0
  · refine ⟨1, one_pos, fun m hm => ?_⟩
    have h1 := A_le_one hm
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ (-(dExp - δ)) :=
      Real.one_le_rpow (by exact_mod_cast hm) (by linarith)
    linarith
  · rw [not_le] at h
    obtain ⟨l, hl2, hl⟩ := exists_A_le_rpow (σ := dExp - δ) (by linarith)
    exact A_bound_rpow hl2 h.le hl

theorem Dfun_lower {m : ℕ} (hm : 1 ≤ m) : ((2 * m : ℕ) : ℝ) ^ (-dExp) / 8 ≤ Dfun m := by
  have h1 := rpow_neg_dExp_le_A (l := 2 * m) (by omega)
  have h2 := A_le_eight_Dfun (m := 2 * m) (by omega)
  have e : (2 * m + 1) / 2 = m := by omega
  rw [e] at h2
  linarith

theorem core_of_dExp_eq_one (hd : dExp = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε)) := by
  intro ε hε
  exact exists_A_le_rpow (by rw [hd]; linarith)

end Halving
