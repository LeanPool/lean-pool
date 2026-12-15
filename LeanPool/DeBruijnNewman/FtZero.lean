/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Ft
import TauCeti.Analysis.Complex.GrowthOrder.Exponential

/-!
# `F_κ` has a zero (milestone B7, main part)

If `F_κ` had no zeros, then, being entire of order at most `2`, it would satisfy `F_κ = e^P` with
`deg P ≤ 2`, by the Hadamard factorization (PNT+). On the real axis, `1 ≤ F_κ(σ) ≤ F_κ(0)` for
`σ ≥ 0`; hence `Re P(σ) = log F_κ(σ)` is a real polynomial of degree at most `2` that is bounded
on `[0, ∞)`, and therefore constant. But `F_κ(1) < F_κ(0)`.
-/

@[expose] public section

open Complex Set Filter Topology Polynomial TauCeti Asymptotics Bornology

noncomputable section

namespace DBN

/-! ### Growth: `F_κ` has order at most `2` -/

/-- `‖F_κ(s)‖ ≤ e^{(2 − Re s)²/κ} Σ (n+1)^{−2}`. -/
lemma norm_Ft_le {κ : ℝ} (hκ : 0 < κ) (s : ℂ) :
    ‖Ft κ s‖ ≤ Real.exp ((-s.re + 2) ^ 2 / κ) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) := by
  rw [Ft_eq_tsum]
  refine tsum_of_norm_bounded (summable_rpow_neg_two.hasSum.mul_left _) (fun n ↦ ?_)
  rw [norm_fT]
  exact cF_mul_rpow_le hκ (-s.re) n

private theorem orderLE_Ft {κ : ℝ} (hκ : 0 < κ) : OrderLE (Ft κ) 2 := by
  rw [orderLE_def]
  intro exponent hexponent
  let S := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ)
  have hbound : Ft κ =O[cobounded ℂ] (fun z ↦ Real.exp ((9 / κ) * ‖z‖ ^ (2 : ℝ))) := by
    refine IsBigO.of_bound S ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have habs : |(-z.re + 2)| ≤ 3 * ‖z‖ :=
      abs_le.mpr ⟨by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).2],
        by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]⟩
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) habs (2 : ℕ)
    rw [sq_abs, mul_pow] at hsquare
    calc
      _ ≤ Real.exp ((-z.re + 2) ^ 2 / κ) * S := norm_Ft_le hκ z
      _ ≤ Real.exp ((9 / κ) * ‖z‖ ^ (2 : ℝ)) * S := by
        gcongr
        rw [Real.rpow_two, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by norm_num at hsquare ⊢; exact hsquare) hκ.le
      _ = _ := mul_comm _ _
  exact hbound.trans (isBigO_exp_mul_norm_rpow _ hexponent)

/-! ### The real axis -/

/-- `F_κ` on the real axis: `Σ c_n (n+1)^{−σ}`. -/
def FR (κ σ : ℝ) : ℝ := ∑' n : ℕ, cF κ n * ((n : ℝ) + 1) ^ (-σ)

lemma Ft_ofReal (κ σ : ℝ) : Ft κ σ = (FR κ σ : ℂ) := by
  rw [Ft_eq_tsum, FR, Complex.ofReal_tsum]
  congr! 1
  funext n
  rw [fT, Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [one_le_succ n]) (-σ)]
  push_cast
  ring_nf

lemma cF_zero (κ : ℝ) : cF κ 0 = 1 := by simp [cF]

lemma one_le_FR {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) : 1 ≤ FR κ σ := by
  rw [FR]
  have h := (summable_cF_mul_rpow hκ (-σ)).le_tsum 0
    (fun n _ ↦ mul_nonneg (cF_pos κ n).le (Real.rpow_nonneg (by linarith [one_le_succ n]) _))
  simpa [cF_zero] using h

lemma FR_le {κ : ℝ} (hκ : 0 < κ) {σ : ℝ} (hσ : 0 ≤ σ) : FR κ σ ≤ FR κ 0 := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_cF_mul_rpow hκ (-σ))
    (summable_cF_mul_rpow hκ (-0))
  apply mul_le_mul_of_nonneg_left _ (cF_pos κ n).le
  exact Real.rpow_le_rpow_of_exponent_le (one_le_succ n) (by linarith)

lemma FR_one_lt {κ : ℝ} (hκ : 0 < κ) : FR κ 1 < FR κ 0 := by
  refine Summable.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ (summable_cF_mul_rpow hκ (-1))
    (summable_cF_mul_rpow hκ (-0))
  · apply mul_le_mul_of_nonneg_left _ (cF_pos κ n).le
    exact Real.rpow_le_rpow_of_exponent_le (one_le_succ n) (by norm_num)
  · apply mul_lt_mul_of_pos_left _ (cF_pos κ 1)
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-! ### Bounded real polynomials -/

lemma eq_zero_of_abs_mul_le {k M : ℝ} (h : ∀ N : ℝ, 1 ≤ N → |k| * N ≤ M) : k = 0 := by
  by_contra hk
  have hkpos : 0 < |k| := abs_pos.mpr hk
  have hk0 : |k| ≠ 0 := hkpos.ne'
  have hM : 0 ≤ M := le_trans (by positivity) (h 1 le_rfl)
  have hMk : 0 ≤ M / |k| := by positivity
  have h1 := h (M / |k| + 1) (by linarith)
  have e : |k| * (M / |k| + 1) = M + |k| := by field_simp
  linarith

/-- A real polynomial of degree at most `2` that is bounded on `[0, ∞)` is constant. -/
lemma quad_const {a b c B : ℝ} (h : ∀ x : ℝ, 0 ≤ x → |a + b * x + c * x ^ 2| ≤ B) :
    b = 0 ∧ c = 0 := by
  have hq : ∀ x : ℝ, 0 ≤ x → -B ≤ a + b * x + c * x ^ 2 ∧ a + b * x + c * x ^ 2 ≤ B :=
    fun x hx ↦ abs_le.mp (h x hx)
  -- `2 c N² = q(2N) − 2 q(N) + q(0)`.
  have hc : c = 0 := by
    refine eq_zero_of_abs_mul_le (M := 2 * B) (fun N hN ↦ ?_)
    obtain ⟨h0l, h0u⟩ := hq 0 le_rfl
    obtain ⟨h1l, h1u⟩ := hq N (by linarith)
    obtain ⟨h2l, h2u⟩ := hq (2 * N) (by linarith)
    have hu : c * N ^ 2 ≤ 2 * B := by linarith
    have hl : -(2 * B) ≤ c * N ^ 2 := by linarith
    have habs : |c| * N ^ 2 ≤ 2 * B := by
      have := abs_le.mpr ⟨hl, hu⟩
      rwa [abs_mul, abs_of_nonneg (sq_nonneg N)] at this
    have : |c| * N ≤ |c| * N ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c)
    linarith
  subst hc
  -- `b N = q(N) − q(0)`.
  refine ⟨eq_zero_of_abs_mul_le (M := 2 * B) (fun N hN ↦ ?_), rfl⟩
  obtain ⟨h0l, h0u⟩ := hq 0 le_rfl
  obtain ⟨h1l, h1u⟩ := hq N (by linarith)
  have hu : b * N ≤ 2 * B := by linarith
  have hl : -(2 * B) ≤ b * N := by linarith
  have := abs_le.mpr ⟨hl, hu⟩
  rwa [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)] at this

/-! ### The zero -/

/-- **B7**: `F_κ` has a zero. -/
theorem exists_Ft_eq_zero' {κ : ℝ} (hκ : 0 < κ) : ∃ s : ℂ, Ft κ s = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hdegree, hexp⟩ := (orderLE_Ft hκ).exists_eq_cexp_polynomial_eval_of_forall_ne_zero
    (differentiable_Ft' hκ) hcon
  have hdeg : P.natDegree ≤ 2 := hdegree.trans (by norm_num)
  have hnat : P.natDegree < 3 := Nat.lt_succ_of_le hdeg
  have hP : ∀ z, P.eval z = P.coeff 0 + P.coeff 1 * z + P.coeff 2 * z ^ 2 := by
    intro z
    rw [eval_eq_sum_range' hnat]
    simp [Finset.sum_range_succ]
  -- `Re P(σ) = log F_κ(σ)` on the real axis.
  have hre : ∀ σ : ℝ,
      Real.exp ((P.coeff 0).re + (P.coeff 1).re * σ + (P.coeff 2).re * σ ^ 2) = FR κ σ := by
    intro σ
    have h1 := congrArg norm (hexp σ)
    rw [Ft_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le (one_le_FR hκ σ)), Complex.norm_exp, hP] at h1
    rw [h1]
    congr! 1
    simp [Complex.add_re, Complex.mul_re, pow_two]
  have hbd : ∀ x : ℝ, 0 ≤ x →
      |(P.coeff 0).re + (P.coeff 1).re * x + (P.coeff 2).re * x ^ 2| ≤ Real.log (FR κ 0) := by
    intro x hx
    have hq := hre x
    have h1 : 1 ≤ FR κ x := one_le_FR hκ x
    have h2 : FR κ x ≤ FR κ 0 := FR_le hκ hx
    have hlog0 : 0 ≤ Real.log (FR κ 0) := Real.log_nonneg (one_le_FR hκ 0)
    rw [abs_le]
    constructor
    · have : Real.exp 0 ≤ Real.exp
          ((P.coeff 0).re + (P.coeff 1).re * x + (P.coeff 2).re * x ^ 2) := by
        rw [Real.exp_zero, hq]
        exact h1
      linarith [Real.exp_le_exp.mp this]
    · rw [← Real.exp_le_exp, hq, Real.exp_log (zero_lt_one.trans_le (one_le_FR hκ 0))]
      exact h2
  obtain ⟨hb, hc⟩ := quad_const hbd
  have e1 := hre 1
  have e0 := hre 0
  rw [hb, hc] at e1 e0
  simp only [zero_mul, add_zero, mul_one] at e1 e0
  linarith [FR_one_lt hκ]

end DBN
