/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MertensProduct
public import LeanPool.TernaryGoldbach.MinorArcs.PartIICited
public import LeanPool.TernaryGoldbach.MinorArcs.EtaUCoefficients
public import LeanPool.TernaryGoldbach.MinorArcs.LinftyLevels
public import LeanPool.TernaryGoldbach.Helfgott.SupNorms

/-!
# The base gap: `|S_{η_*}(α, x)| ≤ 0.0121 y` on `𝔐_{8,r₀}(y) ∖ 𝔐_{8,r₀}(x)`
-/

@[expose] public section

open Real Set MeasureTheory Filter FourierTransform
open scoped ArithmeticFunction.vonMangoldt
open TernaryGoldbach (e expTsum)

namespace TernaryGoldbach.MinorArcs

/-! ## Numerical constants -/

theorem Fr_300000_le : Fr 300000 ≤ 5.53 := by
  have h1 : Real.log 300000 ≤ 12.6116 := by
    refine (log_le_num 12 0.6116 (by norm_num) (by norm_num) ?_).trans (by norm_num)
    unfold taylor6; norm_num
  have h2 : 12.6114 ≤ Real.log 300000 := by
    have := le_log_num (z := 300000) 12 0.6114 (by norm_num) (by norm_num)
      (by norm_num [taylor6])
    norm_num at this ⊢; linarith
  have h3 : Real.log (Real.log 300000) ≤ 2.5347 :=
    (Real.log_le_log (by linarith) h1).trans
      ((log_le_num 2 0.5347 (by norm_num) (by norm_num) (by norm_num [taylor6])).trans (by
        norm_num))
  have h4 : 2.5345 ≤ Real.log (Real.log 300000) := by
    have := le_log_num (z := 12.6114) 2 0.5345 (by norm_num) (by norm_num)
      (by norm_num [taylor6])
    have h5 := Real.log_le_log (by norm_num) h2
    norm_num at this ⊢; linarith
  unfold Fr
  have hg := exp_gamma_le_sharp
  have hl0 : 0 < Real.log (Real.log 300000) := by linarith
  have : 2.50637 / Real.log (Real.log 300000) ≤ 2.50637 / 2.5345 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
  have : rexp eulerMascheroniConstant * Real.log (Real.log 300000) ≤ 1.7882 * 2.5347 :=
    mul_le_mul hg h3 hl0.le (by norm_num)
  norm_num at *; linarith

theorem fourier_const_le : c₀ * (√(π / (1 / 2)) / 2) / (2 * π) ^ 2 ≤ 1.016 := by
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hs : √(π / (1 / 2)) ≤ 2.50664 := by
    rw [Real.sqrt_le_left (by norm_num), div_div_eq_mul_div]; nlinarith
  unfold c₀
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## The gap -/

open TernaryGoldbach.Helfgott (majorArcs S etaStar κ r₀)

/-- A point of `𝔐_{8,r₀}(y) \ 𝔐_{8,r₀}(x)` (`x = κy`) is `a/q + δ/y` with `1 ≤ q ≤ 2r₀`,
`(a, q) = 1` and `4r₀/(κq) ≤ |δ| < 8r₀/q`. -/
theorem gap_point {x α : ℝ} (hx : 0 < x) (h1 : α ∈ majorArcs 8 r₀ (x / κ))
    (h2 : α ∉ majorArcs 8 r₀ x) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 2 * r₀ ∧ IsCoprime a (q : ℤ) ∧
      4 * r₀ / (κ * q) ≤ |(α - a / q) * (x / κ)| ∧ |(α - a / q) * (x / κ)| < 8 * r₀ / q := by
  have hκ : (κ : ℝ) = 49 := rfl
  have hy : 0 < x / κ := by rw [hκ]; positivity
  have hr₀ : (r₀ : ℝ) = 150000 := rfl
  simp only [majorArcs, mem_union, mem_iUnion] at h1 h2
  push Not at h2
  rcases h1 with ⟨q, ⟨hq1, hqr, hqo⟩, a, ha, hI⟩ | ⟨q, ⟨hq1, hqr, hqe⟩, a, ha, hI⟩
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hout := h2.1 q ⟨hq1, hqr, hqo⟩ a ha
    refine ⟨q, a, hq1, by linarith, ha, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hy]
      have : 8 * r₀ / (2 * q * x) ≤ |α - a / q| := by
        by_contra h; push Not at h
        exact hout ⟨by linarith [neg_abs_le (α - a / q)], by linarith [le_abs_self (α - a / q)]⟩
      calc 4 * r₀ / (κ * q) = 8 * r₀ / (2 * q * x) * (x / κ) := by field_simp; ring
        _ ≤ |α - a / q| * (x / κ) := mul_le_mul_of_nonneg_right this hy.le
    · rw [abs_mul, abs_of_pos hy]
      have : |α - a / q| < 8 * r₀ / (2 * q * (x / κ)) := by
        rw [abs_lt]; constructor <;> linarith [hI.1, hI.2]
      calc |α - a / q| * (x / κ) < 8 * r₀ / (2 * q * (x / κ)) * (x / κ) :=
            mul_lt_mul_of_pos_right this hy
        _ = 4 * r₀ / q := by field_simp; ring
        _ ≤ 8 * r₀ / q := by gcongr; norm_num
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hout := h2.2 q ⟨hq1, hqr, hqe⟩ a ha
    refine ⟨q, a, hq1, hqr, ha, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hy]
      have : 8 * r₀ / (q * x) ≤ |α - a / q| := by
        by_contra h; push Not at h
        exact hout ⟨by linarith [neg_abs_le (α - a / q)], by linarith [le_abs_self (α - a / q)]⟩
      calc 4 * r₀ / (κ * q) ≤ 8 * r₀ / (q * x) * (x / κ) := by
            rw [show 8 * r₀ / (q * x) * (x / κ) = 8 * r₀ / (κ * q) by field_simp]
            gcongr; norm_num
        _ ≤ |α - a / q| * (x / κ) := mul_le_mul_of_nonneg_right this hy.le
    · rw [abs_mul, abs_of_pos hy]
      have : |α - a / q| < 8 * r₀ / (q * (x / κ)) := by
        rw [abs_lt]; constructor <;> linarith [hI.1, hI.2]
      calc |α - a / q| * (x / κ) < 8 * r₀ / (q * (x / κ)) * (x / κ) :=
            mul_lt_mul_of_pos_right this hy
        _ = 8 * r₀ / q := by field_simp

/-- **The base gap**: on `𝔐_{8,r₀}(y) \ 𝔐_{8,r₀}(x)`, `|S_{η_*}(α, x)| ≤ 0.0121 y`
(from [H, Cor 7.1.3]). -/
theorem norm_S_etaStar_le_gap (hPlatt : PlattGRH)
    {x α : ℝ} (hx : 4.9e26 ≤ x) (h1 : α ∈ majorArcs 8 r₀ (x / κ))
    (h2 : α ∉ majorArcs 8 r₀ x) : ‖S etaStar x α‖ ≤ 0.0121 * (x / κ) := by
  classical
  have hκ : (κ : ℝ) = 49 := rfl
  have hr₀ : (r₀ : ℝ) = 150000 := rfl
  have hx0 : 0 < x := by linarith
  set y := x / κ with hy_def
  have hy : 1e25 ≤ y := by rw [hy_def, hκ, le_div_iff₀ (by norm_num)]; linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨q, a, hq1, hq2, ha, hδ1, hδ2⟩ := gap_point hx0 h1 h2
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq3 : (q : ℝ) ≤ 300000 := by rw [hr₀] at hq2; linarith
  have hq3n : q ≤ 300000 := by exact_mod_cast hq3
  set δ := (α - a / q) * y with hδ_def
  set c : ℕ → ℂ := fun n => ((Λ n * etaU (n / y) : ℝ) : ℂ) with hc_def
  have hcs : Summable fun n => ‖c n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (Helfgott.summable_etaStar hx0)
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [c]
    · rw [etaStar_eq_etaU (by positivity)]
      simp only [c, Complex.norm_real]
      apply le_of_eq; congr 3; rw [hy_def]; field_simp
  -- move to `b.val / q + δ/y`
  set b : ZMod q := (a : ZMod q)
  have hb : IsUnit b := (ZMod.isUnit_intCast_iff_isCoprime a q).mpr ha.symm
  have hval : ((b.val : ℤ) : ℝ) = (a % q : ℤ) := by rw [ZMod.val_intCast]
  have hα : α = (b.val : ℝ) / q + δ / y + (a / q : ℤ) := by
    have e1 : (a : ℝ) = (a % q : ℤ) + q * (a / q : ℤ) := by
      have := Int.mul_ediv_add_emod a q
      have h' : ((q * (a / q) + a % q : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢; linarith
    have e2 : ((b.val : ℕ) : ℝ) = ((a % q : ℤ) : ℝ) := by exact_mod_cast hval
    rw [hδ_def, e2]; field_simp; rw [e1]; ring
  have hper := (expTsum_periodic c).int_mul (a / q) ((b.val : ℝ) / q + δ / y)
  rw [mul_one] at hper
  rw [S_etaStar_eq_expTsum hx0, ← hy_def, ← hc_def, hα, hper]
  -- the character bound
  set E₁ : ℝ := 1e-17 + 4.7e6 / √y
  set K : ℕ := ⌈2 * Real.log y / Real.log 2⌉₊ + 1
  have hl2 : 0.693 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hK : y ^ 2 ≤ 2 ^ K := by
    have h1 : 2 * Real.log y / Real.log 2 ≤ K := by
      have := Nat.le_ceil (2 * Real.log y / Real.log 2); push_cast [K]; linarith
    have : Real.log (y ^ 2) ≤ Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow, Real.log_pow]
      rw [div_le_iff₀ (by linarith)] at h1; push_cast; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 this
  have hD := sum_noncoprime_le hy hq1 hK
  have hchar : ∀ ψ : DirichletCharacter ℂ q,
      ‖Schar ψ⁻¹.primitiveCharacter c (δ / y) -
        (if ψ = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * y else 0)‖ ≤ E₁ * y := by
    intro ψ
    set d := ψ⁻¹.conductor
    have : NeZero d := ⟨DirichletCharacter.conductor_ne_zero _⟩
    have hdq : d ∣ q := DirichletCharacter.conductor_dvd_level _
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hdq' : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hdq
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hδd : |δ| ≤ 4 * 300000 / d := by
      have : 8 * r₀ / q ≤ 4 * 300000 / (d : ℝ) := by
        rw [hr₀, div_le_div_iff₀ hq0 hd0]; nlinarith
      linarith
    have key := cor_7_1_3 hPlatt (y := y) (by linarith) (by exact_mod_cast hdq'.trans hq3) _
      (DirichletCharacter.primitiveCharacter_isPrimitive ψ⁻¹) hδd
    have hiff : (ψ = 1) ↔ (d = 1) := by
      rw [← inv_eq_one, DirichletCharacter.eq_one_iff_conductor_eq_one]
    have hif : (if ψ = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * y else 0) =
        (if d = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * y else 0) := by
      by_cases h : ψ = 1
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]
    rw [hif]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ hy0.le)
    have hsd : 1 ≤ √(d : ℝ) := by rw [Real.le_sqrt (by norm_num) hd0.le]; exact_mod_cast hd1
    have : 4.7e6 / √(d : ℝ) ≤ 4.7e6 := div_le_self (by norm_num) hsd
    have hsy : 0 < √y := Real.sqrt_pos.2 hy0
    simp only [E₁]
    have : 4.7e6 / √(d : ℝ) / √y ≤ 4.7e6 / √y := div_le_div_of_nonneg_right this hsy.le
    linarith
  refine (norm_expTsum_le_of_chars hcs (δ / y) hb hD hchar).trans ?_
  -- numerics
  have hδ0 : 600000 / (49 * q) ≤ |δ| := by
    have : 4 * r₀ / (κ * q) = 600000 / (49 * q) := by rw [hr₀, hκ]; ring
    linarith
  have hδpos : 0 < |δ| := lt_of_lt_of_le (by positivity) hδ0
  have hδne : -δ ≠ 0 := by
    intro h; rw [neg_eq_zero] at h; rw [h, abs_zero] at hδpos; exact lt_irrefl 0 hδpos
  have hM : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ ≤ 1.016 / δ ^ 2 * y := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    refine mul_le_mul_of_nonneg_right ?_ hy0.le
    refine (norm_fourier_etaU_le hδne).trans ?_
    have hc := fourier_const_le
    have e : c₀ * (√(π / (1 / 2)) / 2) / (2 * π * -δ) ^ 2 =
        c₀ * (√(π / (1 / 2)) / 2) / (2 * π) ^ 2 / δ ^ 2 := by
      have : (0 : ℝ) < π := Real.pi_pos
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hφ : (q : ℝ) / q.totient < 5.53 := by
    have := (Prelim.div_totient_lt hPlatt) hq1 (r := 300000) (by norm_num) hq3
    have h := Fr_300000_le
    unfold Fr at h
    linarith
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hMφ : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤ 0.01125 * y := by
    have hδsq : (600000 / (49 * q)) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (by positivity) hδ0 2
    have h1 : 1.016 / δ ^ 2 ≤ 1.016 / (600000 / (49 * q)) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hδsq
    have h2 : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤
        1.016 / (600000 / (49 * q)) ^ 2 * y / q.totient :=
      div_le_div_of_nonneg_right (hM.trans (mul_le_mul_of_nonneg_right h1 hy0.le)) htot.le
    refine h2.trans ?_
    have e : 1.016 / (600000 / (49 * q)) ^ 2 * y / q.totient =
        1.016 * 2401 / 3.6e11 * y * q * (q / q.totient) := by field_simp; ring
    rw [e]
    have : (q : ℝ) * (q / q.totient) ≤ 300000 * 5.53 :=
      mul_le_mul hq3 hφ.le (by positivity) (by norm_num)
    nlinarith
  have hsq : √(q : ℝ) ≤ 548 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hsy : 3.16e12 ≤ √y := by rw [Real.le_sqrt (by norm_num) hy0.le]; linarith
  have hE₁ : E₁ ≤ 1.4874e-6 := by
    simp only [E₁]
    have : 4.7e6 / √y ≤ 4.7e6 / 3.16e12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsy
    norm_num at this ⊢; linarith
  -- `D = 6.2 K log q + 1` is negligible
  have hlogy : Real.log y ≤ 2 * √y := by
    have := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have hsyy : √y ≤ y / 3.16e12 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Real.mul_self_sqrt hy0.le
    nlinarith
  have hKb : (K : ℝ) ≤ 2.9 * Real.log y + 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log y / Real.log 2 by
      have := Real.log_nonneg (show (1 : ℝ) ≤ y by linarith); positivity)
    have : 2 * Real.log y / Real.log 2 ≤ 2.9 * Real.log y := by
      rw [div_le_iff₀ (by linarith)]
      have hl0 := Real.log_nonneg (show (1 : ℝ) ≤ y by linarith)
      have h2 : (2 : ℝ) ≤ 2.9 * Real.log 2 := by linarith
      calc 2 * Real.log y ≤ (2.9 * Real.log 2) * Real.log y := mul_le_mul_of_nonneg_right h2 hl0
        _ = 2.9 * Real.log y * Real.log 2 := by ring
    push_cast [K]; linarith
  have hlq : Real.log q ≤ 12.62 := by
    refine (Real.log_le_log hq0 hq3).trans ?_
    refine (log_le_num 12 0.62 (by norm_num) (by norm_num) ?_).trans (by norm_num)
    unfold taylor6; norm_num
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
  have hDb : 6.2 * K * Real.log q + 1 ≤ 2e-9 * y := by
    have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have : 6.2 * K * Real.log q ≤ 6.2 * (2.9 * Real.log y + 2) * 12.62 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hKb (by norm_num)) hlq hlq0 (by positivity)
    linarith [hlogy, hsyy, hy]
  have hE0 : 0 ≤ E₁ := by simp only [E₁]; positivity
  have hD0 : 0 ≤ 6.2 * K * Real.log q + 1 := by positivity
  have h3 : √(q : ℝ) * (E₁ * y + (6.2 * K * Real.log q + 1)) ≤ 548 * (1.4874e-6 * y + 2e-9 * y) :=
    mul_le_mul hsq (by linarith [mul_le_mul_of_nonneg_right hE₁ hy0.le]) (by positivity) (by
      norm_num)
  linarith

end TernaryGoldbach.MinorArcs
