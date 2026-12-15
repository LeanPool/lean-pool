/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.TypeSum.LargeWord

/-!
# The saving factor for large support (Section 5, degree three)

For a word with support `k > N / log N`, all counts at most `cap ≤ N^{0.99}`, light threshold
`ℓ₀ ≤ log² N` (with `4N ≤ ℓ₀ k` and `12 N ≤ k log² N`) and alphabet `M ≤ A N`, the factor
`F₀` of `word_bound_three_large` satisfies `F₀^{1/3} ≤ ((2√A)^{1/6} (log N)^{1/2} N^{-1/1200})^k`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

/-! ### Pure real inequalities -/

theorem sqrt_ratio_le {M μ μ' β β' X : ℝ} (hM : 0 ≤ M) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ')
    (hX : 0 ≤ X) (hZ : M * (μ * μ') / (β * β') ≤ X ^ 2) :
    Real.sqrt M * Real.sqrt (μ * μ') / Real.sqrt (β * β') ≤ X := by
  rw [← Real.sqrt_mul hM, ← Real.sqrt_div (mul_nonneg hM (mul_nonneg hμ hμ'))]
  calc Real.sqrt (M * (μ * μ') / (β * β')) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt hZ
    _ = X := Real.sqrt_sq hX

/-- The light–light ratio. -/
theorem ratio_LL_le {A N k ℓ M μ β E : ℝ} (hA : 0 < A) (hN : 0 < N) (hℓ : 1 ≤ ℓ)
    (hkl : N < k * ℓ) (hM : M ≤ A * N) (hμ0 : 0 ≤ μ) (hμ : μ ≤ ℓ ^ 2 / N)
    (hβ : k / (2 * N) ≤ β) (hNE : 1 ≤ N * E ^ 2) :
    M * (μ * μ) / (β * β) ≤ (2 * Real.sqrt A * ℓ ^ 3 * E) ^ 2 := by
  have hk : 0 < k := by
    by_contra h
    push Not at h
    nlinarith
  have hk2 : 0 < k / (2 * N) := by positivity
  have hβ0 : 0 ≤ β := hk2.le.trans hβ
  have h1 : M * (μ * μ) / (β * β) ≤ (A * N) * (ℓ ^ 2 / N * (ℓ ^ 2 / N)) /
      (k / (2 * N) * (k / (2 * N))) := by
    gcongr
  have h2 : (A * N) * (ℓ ^ 2 / N * (ℓ ^ 2 / N)) / (k / (2 * N) * (k / (2 * N))) =
      4 * A * ℓ ^ 4 * N / k ^ 2 := by
    field_simp
    ring
  have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have h3 : (2 * Real.sqrt A * ℓ ^ 3 * E) ^ 2 = 4 * A * ℓ ^ 6 * E ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hsA]; ring
  rw [h3]
  refine h1.trans (le_of_eq_of_le h2 ?_)
  rw [div_le_iff₀ (by positivity)]
  have hℓ4 : 0 ≤ 4 * A * ℓ ^ 4 := by positivity
  have hNN : N * N ≤ (k * ℓ) * (k * ℓ) := mul_self_le_mul_self hN.le hkl.le
  calc 4 * A * ℓ ^ 4 * N = 4 * A * ℓ ^ 4 * N * 1 := (mul_one _).symm
    _ ≤ 4 * A * ℓ ^ 4 * N * (N * E ^ 2) :=
        mul_le_mul_of_nonneg_left hNE (mul_nonneg hℓ4 hN.le)
    _ = 4 * A * ℓ ^ 4 * E ^ 2 * (N * N) := by ring
    _ ≤ 4 * A * ℓ ^ 4 * E ^ 2 * ((k * ℓ) * (k * ℓ)) :=
        mul_le_mul_of_nonneg_left hNN (by positivity)
    _ = 4 * A * ℓ ^ 6 * E ^ 2 * k ^ 2 := by ring

/-- The light–heavy ratio. -/
theorem ratio_LT_le {A N k ℓ M μ μ' β β' E : ℝ} (hA : 0 < A) (hN : 0 < N) (hℓ : 1 ≤ ℓ)
    (hkl : N < k * ℓ) (hM : M ≤ A * N) (hμ0 : 0 ≤ μ) (hμ : μ ≤ ℓ ^ 2 / N)
    (hμ'0 : 0 ≤ μ') (hμ' : μ' ≤ E ^ 2) (hβ : k / (2 * N) ≤ β) (hβ' : 1 / ℓ ^ 2 ≤ β') :
    M * (μ * μ') / (β * β') ≤ (2 * Real.sqrt A * ℓ ^ 3 * E) ^ 2 := by
  have hk : 0 < k := by
    by_contra h
    push Not at h
    nlinarith
  have hk2 : 0 < k / (2 * N) := by positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hβ0 : 0 ≤ β := hk2.le.trans hβ
  have hβ'0 : 0 ≤ β' := le_trans (by positivity) hβ'
  have h1 : M * (μ * μ') / (β * β') ≤ (A * N) * (ℓ ^ 2 / N * E ^ 2) /
      (k / (2 * N) * (1 / ℓ ^ 2)) := by
    gcongr
  have h2 : (A * N) * (ℓ ^ 2 / N * E ^ 2) / (k / (2 * N) * (1 / ℓ ^ 2)) =
      2 * A * N * ℓ ^ 4 * E ^ 2 / k := by
    field_simp
  have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have h3 : (2 * Real.sqrt A * ℓ ^ 3 * E) ^ 2 = 4 * A * ℓ ^ 6 * E ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hsA]; ring
  rw [h3]
  refine h1.trans (le_of_eq_of_le h2 ?_)
  rw [div_le_iff₀ hk]
  have hNk : N ≤ 2 * ℓ ^ 2 * k := by nlinarith
  calc 2 * A * N * ℓ ^ 4 * E ^ 2 = (2 * A * ℓ ^ 4 * E ^ 2) * N := by ring
    _ ≤ (2 * A * ℓ ^ 4 * E ^ 2) * (2 * ℓ ^ 2 * k) :=
        mul_le_mul_of_nonneg_left hNk (by positivity)
    _ = 4 * A * ℓ ^ 6 * E ^ 2 * k := by ring

/-! ### Counting -/

section count

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}

theorem sum_light_add_heavy (t : Fin N → Λ) (ℓ0 : ℕ) :
    ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = true), cnt t a +
      ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = false), cnt t a = N := by
  refine Eq.trans ?_ (sum_cnt t)
  rw [← sum_filter_add_sum_filter_not univ (fun a => lightBlk t ℓ0 a = true)]
  simp

theorem heavy_card_mul_le (t : Fin N → Λ) (ℓ0 : ℕ) :
    (ℓ0 + 1) * (univ.filter (fun a => lightBlk t ℓ0 a = false)).card ≤ N := by
  calc (ℓ0 + 1) * (univ.filter (fun a => lightBlk t ℓ0 a = false)).card
      = ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = false), (ℓ0 + 1) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = false), cnt t a := by
        refine sum_le_sum fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and, lightBlk, decide_eq_false_iff_not] at ha
        omega
    _ ≤ N := by
        have := sum_light_add_heavy t ℓ0
        omega

theorem supp_le_light_add_heavy (t : Fin N → Λ) (ℓ0 : ℕ) :
    (univ.filter fun a => cnt t a ≠ 0).card ≤
      ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = true), cnt t a +
        (univ.filter (fun a => lightBlk t ℓ0 a = false)).card := by
  have hsplit := card_filter_add_card_filter_not (s := univ.filter fun a => cnt t a ≠ 0)
    (fun a => lightBlk t ℓ0 a = true)
  rw [← hsplit]
  refine Nat.add_le_add ?_ ?_
  · calc ((univ.filter fun a => cnt t a ≠ 0).filter fun a => lightBlk t ℓ0 a = true).card
        = ∑ a ∈ (univ.filter fun a => cnt t a ≠ 0).filter (fun a => lightBlk t ℓ0 a = true),
            1 := by rw [card_eq_sum_ones]
      _ ≤ ∑ a ∈ (univ.filter fun a => cnt t a ≠ 0).filter (fun a => lightBlk t ℓ0 a = true),
            cnt t a := by
          refine sum_le_sum fun a ha => ?_
          simp only [mem_filter, mem_univ, true_and] at ha
          omega
      _ ≤ ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = true), cnt t a := by
          refine sum_le_sum_of_subset fun a ha => ?_
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          exact ha.2
  · refine card_le_card fun a ha => ?_
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    simpa using ha.2

end count

/-! ### The bound -/

theorem blkF_le_of {M X : ℝ} {β μ : Bool → ℝ} {I J : Bool} (hM : 0 ≤ M) (hμI : 0 ≤ μ I)
    (hμJ : 0 ≤ μ J) (hX : 0 ≤ X) (hZ : M * (μ I * μ J) / (β I * β J) ≤ X ^ 2) :
    blkF M β μ I J ≤ min 1 X :=
  min_le_min le_rfl (sqrt_ratio_le hM hμI hμJ hX hZ)

theorem rpow_E_facts {N : ℝ} (hN : 1 ≤ N) :
    0 < N ^ (-(1 / 200 : ℝ)) ∧ N * (N ^ (-(1 / 200 : ℝ))) ^ 2 = N ^ (99 / 100 : ℝ) ∧
      1 ≤ N * (N ^ (-(1 / 200 : ℝ))) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have h2 : N * (N ^ (-(1 / 200 : ℝ))) ^ 2 = N ^ (99 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    conv_lhs => arg 1; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]
    norm_num
  refine ⟨Real.rpow_pos_of_pos hN0 _, h2, ?_⟩
  rw [h2]
  exact Real.one_le_rpow hN (by norm_num)

theorem rpow_X_sixth {A ℓ N : ℝ} (hA : 0 < A) (hℓ : 0 ≤ ℓ) (hN : 0 ≤ N) :
    (2 * Real.sqrt A * ℓ ^ 3 * N ^ (-(1 / 200 : ℝ))) ^ (1 / 6 : ℝ) =
      (2 * Real.sqrt A) ^ (1 / 6 : ℝ) * ℓ ^ (1 / 2 : ℝ) * N ^ (-(1 / 1200 : ℝ)) := by
  have h2A : 0 ≤ 2 * Real.sqrt A := by positivity
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN _), Real.mul_rpow h2A (by positivity),
    ← Real.rpow_natCast ℓ 3, ← Real.rpow_mul hℓ, ← Real.rpow_mul hN]
  norm_num

theorem large_F0_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ} (t : Fin N → Λ)
    (ℓ0 cap : ℕ) {A : ℝ} (hA : 0 < A)
    (hM : (Fintype.card Λ : ℝ) ≤ A * N) (_hcap : ∀ a, cnt t a ≤ cap)
    (hcapN : (cap : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ)) (hℓ0 : (ℓ0 : ℝ) ≤ Real.log N ^ 2)
    (hlog : 1 ≤ Real.log N)
    (hk : (N : ℝ) / Real.log N < (univ.filter fun a => cnt t a ≠ 0).card)
    (hℓk : 4 * N ≤ ℓ0 * (univ.filter fun a => cnt t a ≠ 0).card)
    (hθk : 12 * (N : ℝ) ≤ (univ.filter fun a => cnt t a ≠ 0).card * Real.log N ^ 2) :
    (min ((max (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true true)
            (max (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true false)
              (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) false true))) ^
              (blkCount t ℓ0 true / 2))
          ((blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true true) ^
            ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2))) ^ (1 / 3 : ℝ) ≤
      ((2 * Real.sqrt A) ^ (1 / 6 : ℝ) * Real.log N ^ (1 / 2 : ℝ) *
        (N : ℝ) ^ (-(1 / 1200 : ℝ))) ^ (univ.filter fun a => cnt t a ≠ 0).card := by
  set k := (univ.filter fun a => cnt t a ≠ 0).card with hkdef
  set ℓ := Real.log N with hℓdef
  have hℓpos : 0 < ℓ := by linarith
  -- positivity of `N`, `k`, `ℓ₀`
  have hk0 : (0 : ℝ) < k :=
    lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hℓpos.le) hk
  have hk0' : 0 < k := by exact_mod_cast hk0
  have hkN : k ≤ N := card_supp_cnt_le t
  have hNpos : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hℓ0pos : 0 < ℓ0 := by
    rcases Nat.eq_zero_or_pos ℓ0 with h | h
    · rw [h, zero_mul] at hℓk; omega
    · exact h
  -- counting
  obtain ⟨SL, hSL⟩ : ∃ SL, ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = true), cnt t a = SL :=
    ⟨_, rfl⟩
  obtain ⟨SH, hSH⟩ : ∃ SH, ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = false), cnt t a = SH :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, (univ.filter (fun a => lightBlk t ℓ0 a = false)).card = h := ⟨_, rfl⟩
  have hH := heavy_card_mul_le t ℓ0
  have hS := supp_le_light_add_heavy t ℓ0
  rw [hh] at hH
  rw [hSL, hh, ← hkdef] at hS
  have h4h : 4 * h ≤ k := by
    have : ℓ0 * (4 * h) ≤ ℓ0 * k := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hℓ0pos
  have h4SL : 3 * k ≤ 4 * SL := by omega
  have hcL : blkCount t ℓ0 true = 3 * SL := by unfold blkCount; rw [hSL]
  have hcT : blkCount t ℓ0 false = 3 * SH := by unfold blkCount; rw [hSH]
  have hβL : blkMass t ℓ0 true = (SL : ℝ) / N := by
    unfold blkMass; rw [← sum_div, ← hSL, Nat.cast_sum]
  have hβT : blkMass t ℓ0 false = (SH : ℝ) / N := by
    unfold blkMass; rw [← sum_div, ← hSH, Nat.cast_sum]
  have hβLge : (k : ℝ) / (2 * N) ≤ blkMass t ℓ0 true := by
    rw [hβL, div_le_div_iff₀ (by positivity) hN']
    have : (k : ℝ) ≤ 2 * SL := by
      have : k ≤ 2 * SL := by omega
      exact_mod_cast this
    nlinarith
  -- atoms
  obtain ⟨hE0, hNE99, hNE⟩ := rpow_E_facts hN1
  set E := (N : ℝ) ^ (-(1 / 200 : ℝ)) with hEdef
  have hμLle : blkMu N ℓ0 cap true ≤ ℓ ^ 2 / N := by
    simp only [blkMu, ↓reduceIte]
    exact div_le_div_of_nonneg_right hℓ0 hN'.le
  have hμTle : blkMu N ℓ0 cap false ≤ E ^ 2 := by
    simp only [blkMu, Bool.false_eq_true, ↓reduceIte]
    rw [div_le_iff₀ hN']
    linarith
  have hkl : (N : ℝ) < k * ℓ := by
    rw [div_lt_iff₀ hℓpos] at hk; exact hk
  set X := 2 * Real.sqrt A * ℓ ^ 3 * E with hXdef
  have hX0 : 0 ≤ X := by positivity
  set Y := min 1 X with hYdef
  have hY0 : 0 ≤ Y := le_min zero_le_one hX0
  have hY1 : Y ≤ 1 := min_le_left _ _
  have hM0 : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  set f := blkF (Fintype.card Λ : ℝ) (blkMass t ℓ0) (blkMu N ℓ0 cap) with hf
  have hfLL : f true true ≤ Y :=
    blkF_le_of hM0 (blkMu_nonneg _ _ _ _) (blkMu_nonneg _ _ _ _) hX0
      (ratio_LL_le hA hN' hlog hkl hM (blkMu_nonneg _ _ _ _) hμLle hβLge hNE)
  have hfnn : ∀ I J, 0 ≤ f I J := blkF_nonneg _ _ _
  have hF : min ((max (f true true) (max (f true false) (f false true))) ^
        (blkCount t ℓ0 true / 2))
      ((f true true) ^ ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2)) ≤ Y ^ k := by
    by_cases hT : 1 / ℓ ^ 2 ≤ blkMass t ℓ0 false
    · have hfLT : f true false ≤ Y :=
        blkF_le_of hM0 (blkMu_nonneg _ _ _ _) (blkMu_nonneg _ _ _ _) hX0
          (ratio_LT_le hA hN' hlog hkl hM (blkMu_nonneg _ _ _ _) hμLle (blkMu_nonneg _ _ _ _)
            hμTle hβLge hT)
      have hfTL : f false true ≤ Y := by
        refine blkF_le_of hM0 (blkMu_nonneg _ _ _ _) (blkMu_nonneg _ _ _ _) hX0 ?_
        rw [mul_comm (blkMu N ℓ0 cap false), mul_comm (blkMass t ℓ0 false)]
        exact ratio_LT_le hA hN' hlog hkl hM (blkMu_nonneg _ _ _ _) hμLle
          (blkMu_nonneg _ _ _ _) hμTle hβLge hT
      have hmax : max (f true true) (max (f true false) (f false true)) ≤ Y :=
        max_le hfLL (max_le hfLT hfTL)
      have hkc : k ≤ blkCount t ℓ0 true / 2 := by rw [hcL]; omega
      refine (min_le_left _ _).trans ?_
      calc (max (f true true) (max (f true false) (f false true))) ^
            (blkCount t ℓ0 true / 2) ≤ Y ^ (blkCount t ℓ0 true / 2) :=
            pow_le_pow_left₀ (le_max_of_le_left (hfnn _ _)) hmax _
        _ ≤ Y ^ k := pow_le_pow_of_le_one hY0 hY1 hkc
    · push Not at hT
      have h1 : (SH : ℝ) * ℓ ^ 2 < N := by
        rw [hβT, div_lt_div_iff₀ hN' (by positivity)] at hT; linarith
      have h12 : 12 * SH < k := by
        have : ((12 * SH : ℕ) : ℝ) * ℓ ^ 2 < k * ℓ ^ 2 := by push_cast; linarith
        exact_mod_cast lt_of_mul_lt_mul_right this (by positivity)
      have hkc : k ≤ (blkCount t ℓ0 true - blkCount t ℓ0 false) / 2 := by
        rw [hcL, hcT]; omega
      refine (min_le_right _ _).trans ?_
      calc (f true true) ^ ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2)
          ≤ Y ^ ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2) :=
            pow_le_pow_left₀ (hfnn _ _) hfLL _
        _ ≤ Y ^ k := pow_le_pow_of_le_one hY0 hY1 hkc
  have hF0 : 0 ≤ min ((max (f true true) (max (f true false) (f false true))) ^
        (blkCount t ℓ0 true / 2))
      ((f true true) ^ ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2)) :=
    le_min (pow_nonneg (le_max_of_le_left (hfnn _ _)) _) (pow_nonneg (hfnn _ _) _)
  have hYX : Y ^ (1 / 3 : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
    rcases hY0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]; exact Real.rpow_nonneg hX0 _
    · exact (Real.rpow_le_rpow_of_exponent_ge h0 hY1 (by norm_num)).trans
        (Real.rpow_le_rpow hY0 (min_le_right _ _) (by norm_num))
  calc _ ≤ (Y ^ k) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hF0 hF (by norm_num)
    _ = (Y ^ (1 / 3 : ℝ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0, mul_comm, Real.rpow_mul hY0,
          Real.rpow_natCast]
    _ ≤ (X ^ (1 / 6 : ℝ)) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hY0 _) hYX k
    _ = _ := by rw [hXdef, hEdef, rpow_X_sixth hA hℓpos.le hN'.le]

end SharpSingularity
