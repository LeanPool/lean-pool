/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Nonvanishing
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Engine
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Sandwich
public import Mathlib.NumberTheory.Chebyshev

/-!
# Pipeline test: `q = 1`

`ψ(x) = x + O(√x (log x)^4)` from `ζ(s) ≠ 0` on `re s > 1/2`. This exercises the whole analytic
engine; only orthogonality and the `φ(q)` bookkeeping are left for the general case.
Choice: `h = √x`, `δ = 1/log x` (so `δ ≤ 1/2` for `x ≥ 16`, `(x+h)^δ ≤ e² < 8`,
`δ⁻² = log² x`), sandwich at `x` and `x - h`; `x < 16` by the trivial bound.
-/

@[expose] public noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt

open GRH (entireL)

namespace ErdosGRH

/-- `(1 : DirichletCharacter ℂ 1) n = 1` for every `n` (everything is a unit in `ZMod 1`). -/
theorem bridgeInput_zeta (hζ : ZetaNonvanishingRightOfHalf) :
    BridgeInput (fun n : ℕ ↦ (Λ n : ℂ)) (entireL (1 : DirichletCharacter ℂ 1)) 1 4 := by
  have h := bridgeInput_entireL (1 : DirichletCharacter ℂ 1)
    (fun s hs ↦ entireL_one_ne_zero_of_zeta hζ hs)
  have h1 : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n * (Λ n : ℂ)) = fun n ↦ (Λ n : ℂ) := by
    ext n
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  rw [h1, ite_eq_left rfl] at h
  simpa using h

theorem psiR_vonMangoldt_eq (x : ℝ) : psiR (fun n ↦ Λ n) x = Chebyshev.psi x := by
  unfold psiR Chebyshev.psi
  congr 1

/-- The engine for `ψ`, in real form. -/
theorem psi1R_vonMangoldt_bound (hζ : ZetaNonvanishingRightOfHalf) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
      |(psi1R (fun n ↦ Λ n) (x + h) - psi1R (fun n ↦ Λ n) x) / h - (x - 1 + h / 2)| ≤
        C₀ / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := by
  obtain ⟨C₀, hC₀, hE⟩ := engine
  refine ⟨C₀, hC₀, fun x h δ hx hh hδ hδ2 ↦ ?_⟩
  have hb := hE (bridgeInput_zeta hζ) hx hh hδ hδ2
  have hofReal : ∀ y : ℝ, psi1 (fun n : ℕ ↦ (Λ n : ℂ)) y = (psi1R (fun n ↦ Λ n) y : ℂ) :=
    fun y ↦ psi1_ofReal (fun n ↦ Λ n) y
  rw [hofReal, hofReal, one_mul] at hb
  have hcast : ((psi1R (fun n ↦ Λ n) (x + h) : ℂ) - (psi1R (fun n ↦ Λ n) x : ℂ)) / (h : ℂ) -
      ((x - 1 + h / 2 : ℝ) : ℂ) =
      (((psi1R (fun n ↦ Λ n) (x + h) - psi1R (fun n ↦ Λ n) x) / h - (x - 1 + h / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-- `X^{1/2 + 1/log x} ≤ 16 √x` for `16 ≤ x`, `0 < X ≤ 2x`. -/
theorem rpow_half_add_inv_log_le {x X : ℝ} (hx : 16 ≤ x) (hX0 : 0 < X) (hX : X ≤ 2 * x) :
    X ^ (1 / 2 + 1 / Real.log x) ≤ 16 * Real.sqrt x := by
  set L := Real.log x with hL
  have hx0 : 0 < x := by linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ L := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  rw [Real.rpow_add hX0]
  have h1 : X ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt x := by
    calc X ^ (1 / 2 : ℝ) ≤ (2 * x) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hX0.le hX (by norm_num)
      _ = Real.sqrt 2 * Real.sqrt x := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
      _ ≤ 2 * Real.sqrt x := by
          have : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          have := Real.sqrt_nonneg x
          nlinarith
  have h2 : X ^ (1 / L) ≤ 8 := by
    calc X ^ (1 / L) ≤ (2 * x) ^ (1 / L) :=
          Real.rpow_le_rpow hX0.le hX (by positivity)
      _ = Real.exp (Real.log (2 * x) * (1 / L)) := Real.rpow_def_of_pos (by positivity) _
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.2
          have : Real.log (2 * x) ≤ 2 * L := by
            have e : 2 * L = Real.log (x ^ 2) := by rw [Real.log_pow, hL]; norm_num
            rw [e]
            exact Real.log_le_log (by positivity) (by nlinarith)
          rw [mul_one_div, div_le_iff₀ hLpos]
          linarith
      _ ≤ 8 := by
          have : 2 ≤ Real.log 8 := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
            norm_num
            linarith
          calc Real.exp 2 ≤ Real.exp (Real.log 8) := Real.exp_le_exp.2 this
            _ = 8 := Real.exp_log (by norm_num)
  have h3 : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
  have h4 : 0 ≤ X ^ (1 / L) := by positivity
  calc X ^ (1 / 2 : ℝ) * X ^ (1 / L) ≤ (2 * Real.sqrt x) * 8 :=
        mul_le_mul h1 h2 h4 (by positivity)
    _ = 16 * Real.sqrt x := by ring

/-- The error term with `h = √x`, `δ = 1/log x`, for `16 ≤ x`, `X ≤ 2x`, `X/h ≤ √x + 1`. -/
theorem err_le {C₀ x X h : ℝ} (hC₀ : 0 < C₀) (hx : 16 ≤ x) (hh : h = Real.sqrt x)
    (hX0 : 0 < X) (hX : X ≤ 2 * x) (hXh : X / h ≤ Real.sqrt x + 1) :
    C₀ / (1 / Real.log x) ^ 2 * X ^ (1 / 2 + 1 / Real.log x) * Real.log (4 * (X / h + 5)) *
      Real.log (X / h + 5) ≤ 32 * C₀ * Real.sqrt x * Real.log x ^ 4 := by
  set L := Real.log x with hL
  have hx0 : 0 < x := by linarith
  have hsx : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ L := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  have hpow : X ^ (1 / 2 + 1 / L) ≤ 16 * Real.sqrt x := rpow_half_add_inv_log_le hx hX0 hX
  -- the two logarithms
  have hXh5 : X / h + 5 ≤ x := by
    have : Real.sqrt x ≤ x / 4 := by
      have hsq := Real.sq_sqrt hx0.le
      nlinarith
    linarith
  have hXhnn : 0 ≤ X / h := by
    rw [hh]
    positivity
  have hXh0 : 0 < X / h + 5 := by linarith
  have hlogA : Real.log (4 * (X / h + 5)) ≤ 2 * L := by
    have e : 2 * L = Real.log (x ^ 2) := by rw [Real.log_pow, hL]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlogB : Real.log (X / h + 5) ≤ L := Real.log_le_log hXh0 hXh5
  have hlogA0 : 0 ≤ Real.log (4 * (X / h + 5)) := Real.log_nonneg (by linarith)
  have hlogB0 : 0 ≤ Real.log (X / h + 5) := Real.log_nonneg (by linarith)
  have hinv : C₀ / (1 / L) ^ 2 = C₀ * L ^ 2 := by field_simp
  rw [hinv]
  have hpow0 : 0 ≤ X ^ (1 / 2 + 1 / L) := by positivity
  calc C₀ * L ^ 2 * X ^ (1 / 2 + 1 / L) * Real.log (4 * (X / h + 5)) * Real.log (X / h + 5)
      ≤ C₀ * L ^ 2 * (16 * Real.sqrt x) * (2 * L) * L := by
        gcongr
    _ = 32 * C₀ * Real.sqrt x * L ^ 4 := by ring

/-- **q = 1 bridge.** -/
theorem chebyshev_psi_of_zeta (hζ : ZetaNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 4 := by
  obtain ⟨C₀, hC₀, hB⟩ := psi1R_vonMangoldt_bound hζ
  refine ⟨32 * C₀ + 400, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL0 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hL4 : 0 < Real.log x ^ 4 := pow_pos (by linarith) 4
  have hb : (0 : ℝ) ≤ Λ 0 := le_rfl
  have hΛ : ∀ n, 0 ≤ (fun n ↦ Λ n) n := fun n ↦ ArithmeticFunction.vonMangoldt_nonneg
  rcases lt_or_ge x 16 with hsmall | hlarge
  · -- trivial range
    have hpsi := Chebyshev.psi_le_const_mul_self hx0.le
    have hpsi0 := Chebyshev.psi_nonneg x
    have hlog4 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        norm_num at this
        linarith
      linarith
    have habs : |Chebyshev.psi x - x| ≤ 112 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hsx : 1.4 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0.le]
      norm_num
      linarith
    have hL4' : 0.22 ≤ Real.log x ^ 4 := by
      have h1 : 0.69 ≤ Real.log x := by linarith
      have h2 : (0.69 : ℝ) ^ 4 ≤ Real.log x ^ 4 := by
        apply pow_le_pow_left₀ (by norm_num) h1
      norm_num at h2 ⊢
      linarith
    have hprod : 0.308 ≤ Real.sqrt x * Real.log x ^ 4 := by nlinarith
    have hC0 : 0 ≤ 32 * C₀ * (Real.sqrt x * Real.log x ^ 4) := by positivity
    calc |Chebyshev.psi x - x| ≤ 112 := habs
      _ ≤ 400 * (Real.sqrt x * Real.log x ^ 4) := by nlinarith
      _ ≤ (32 * C₀ + 400) * Real.sqrt x * Real.log x ^ 4 := by nlinarith
  · -- main range
    set h := Real.sqrt x with hh_def
    set δ := 1 / Real.log x with hδ_def
    have hsx : 4 ≤ h := by
      rw [hh_def, show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hlarge
    have hsq : h ^ 2 = x := Real.sq_sqrt hx0.le
    have hhx : h ≤ x / 4 := by nlinarith
    have hL2 : 2 ≤ Real.log x := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        norm_num
      have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hlarge
      linarith
    have hδ0 : 0 < δ := by rw [hδ_def]; positivity
    have hδ2 : δ ≤ 1 / 2 := by
      rw [hδ_def, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hh0 : 0 < h := by linarith
    have hxh_div : x / h = h := by rw [div_eq_iff hh0.ne', ← hsq]; ring
    -- upper bound: sandwich at x
    have hup := hB (x := x) (h := h) (by linarith) hh0 hδ0 hδ2
    have herr1 := err_le hC₀ hlarge hh_def (X := x + h) (by linarith) (by linarith)
      (by rw [← hh_def, add_div, div_self hh0.ne', hxh_div])
    have hsand1 := psiR_le_psi1R_diff hΛ hx0.le hh0
    rw [psiR_vonMangoldt_eq] at hsand1
    -- lower bound: sandwich at x - h
    have hxh1 : 1 ≤ x - h := by linarith
    have hlow := hB (x := x - h) (h := h) hxh1 hh0 hδ0 hδ2
    rw [sub_add_cancel] at hlow
    have herr2 := err_le hC₀ hlarge hh_def (X := x) hx0 (by linarith)
      (by rw [← hh_def, hxh_div]; linarith)
    rw [← hh_def] at herr1 herr2
    have hsand2 := psi1R_diff_le_psiR hΛ (by linarith : 0 ≤ x - h) hh0
    rw [sub_add_cancel, psiR_vonMangoldt_eq] at hsand2
    have hE1 := abs_le.1 (hup.trans herr1)
    have hE2 := abs_le.1 (hlow.trans herr2)
    have hmain : |Chebyshev.psi x - x| ≤ 1 + h / 2 + 32 * C₀ * h * Real.log x ^ 4 := by
      rw [abs_le]
      constructor <;> linarith [hE1.1, hE1.2, hE2.1, hE2.2]
    have hL4' : 1 ≤ Real.log x ^ 4 := one_le_pow₀ (by linarith)
    have hhL : h ≤ h * Real.log x ^ 4 := le_mul_of_one_le_right (by linarith) hL4'
    calc |Chebyshev.psi x - x| ≤ 1 + h / 2 + 32 * C₀ * h * Real.log x ^ 4 := hmain
      _ ≤ (32 * C₀ + 400) * h * Real.log x ^ 4 := by nlinarith

end ErdosGRH
