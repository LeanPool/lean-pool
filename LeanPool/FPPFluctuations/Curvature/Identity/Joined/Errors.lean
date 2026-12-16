/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The scale factors and absorption in the joined error bound (pl:3624–3636). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Bounding each local error before summing the remaining positive power of its length. -/
theorem joined_test_error_bound (μ : PtNorm 1) (t h : ℝ)
    {p d lam Z U X B H Q z hI b : ℝ} {x y : Vertex 1}
    (hp : 0 < p) (hd : 0 < d) (hlam : lam ≤ d) (hZ : 0 ≤ Z)
    (hU : 1 ≤ U) (hX : 0 ≤ X) (hB : 0 < B) (hUB : U ≤ X / B)
    (hH : 2 ≤ H) (hlogpos : 0 < 2 + hI / b) (hlog : 2 + hI / b ≤ 3 * U)
    (hprofile : profileH μ t h b x y ≤ H * U) (hz : z ≤ Z * U ^ lam)
    (hscale : scaleR μ b t ≤ Q * B ^ (1 / 10 : ℝ)) (hQ : 0 ≤ Q)
    (hbase : 0 ≤ z + Real.log (2 + hI / b) + Real.log (profileH μ t h b x y)) :
    testError μ t h p z hI b x y ≤
      p * (1 + (Real.log 3 + 2 / d) / Real.log 2) ^ p * (Z + Real.log H) ^ p *
        X ^ (d * p) * B ^ (1 / 10 - d * p) * Q := by
  let A := Z + Real.log H
  let D := 1 + (Real.log 3 + 2 / d) / Real.log 2
  have hU0 : 0 < U := by linarith
  have hH0 : 0 < H := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA2 : Real.log 2 ≤ A :=
    (Real.log_le_log (by norm_num) hH).trans (le_add_of_nonneg_left hZ)
  have hA : 0 < A := hlog2.trans_le hA2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hU1 : 1 ≤ U ^ d := Real.one_le_rpow hU hd.le
  have hlogU : Real.log U ≤ U ^ d / d := Real.log_le_rpow_div hU0.le hd
  have hz' : z ≤ Z * U ^ d := hz.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hU hlam) hZ)
  have hlog' : Real.log (2 + hI / b) ≤ Real.log 3 + Real.log U := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hU0.ne']
    exact Real.log_le_log hlogpos hlog
  have hprofile0 : 0 < profileH μ t h b x y := by
    unfold profileH scaleW
    positivity
  have hp' : Real.log (profileH μ t h b x y) ≤ Real.log H + Real.log U := by
    rw [← Real.log_mul hH0.ne' hU0.ne']
    exact Real.log_le_log hprofile0 hprofile
  have hD' : A + (Real.log 3 + 2 / d) ≤ D * A := by
    dsimp [D]
    have h := mul_le_mul_of_nonneg_left hA2
      (show 0 ≤ (Real.log 3 + 2 / d) / Real.log 2 by positivity)
    rw [div_mul_cancel₀ _ hlog2.ne'] at h
    linarith only [h]
  have hbase' : z + Real.log (2 + hI / b) + Real.log (profileH μ t h b x y) ≤
      D * A * U ^ d := by
    have hh := mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg hU0.le d)
    have h3 := mul_le_mul_of_nonneg_left hU1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
    have hH' := mul_le_mul_of_nonneg_left hU1 (Real.log_nonneg (by linarith : 1 ≤ H))
    have hlogU' : 2 * Real.log U ≤ (2 / d) * U ^ d := by
      convert mul_le_mul_of_nonneg_left hlogU (by norm_num : (0 : ℝ) ≤ 2) using 1; ring
    dsimp only [A] at hh ⊢
    nlinarith only [hz', hlog', hp', hlogU', hh, h3, hH']
  have hbpow := Real.rpow_le_rpow hbase hbase' hp.le
  rw [Real.mul_rpow (mul_nonneg hD hA.le) (Real.rpow_nonneg hU0.le _),
    Real.mul_rpow hD hA.le, ← Real.rpow_mul hU0.le] at hbpow
  have hcoef : 0 ≤ p * D ^ p * A ^ p :=
    mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hD _)) (Real.rpow_nonneg hA.le _)
  have hpow := Real.rpow_le_rpow hU0.le hUB (mul_nonneg hd.le hp.le)
  rw [Real.div_rpow hX hB.le] at hpow
  have hprod : U ^ (d * p) * B ^ (1 / 10 : ℝ) ≤
      X ^ (d * p) * B ^ (1 / 10 - d * p) := by
    calc
      _ ≤ (X ^ (d * p) / B ^ (d * p)) * B ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hB.le _)
      _ = _ := by
        rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hB]
  unfold testError
  calc
    _ ≤ p * (D ^ p * A ^ p * U ^ (d * p)) * (Q * B ^ (1 / 10 : ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hbpow hp.le) hscale (Real.sSup_nonneg fun _ ha =>
        ha.1.le) (by positivity)
    _ = p * D ^ p * A ^ p * (U ^ (d * p) * B ^ (1 / 10 : ℝ)) * Q := by ring
    _ ≤ p * D ^ p * A ^ p * (X ^ (d * p) * B ^ (1 / 10 - d * p)) * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hcoef) hQ
    _ = _ := by dsimp [A, D]; ring

/-- Logarithmic dependence on the transverse variation can be bounded by a square root. -/
theorem joined_log_height_pow_le {p : ℝ} (hp : 0 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ {H Z T : ℝ}, 2 ≤ H → 1 ≤ Z + Real.log H → 0 ≤ T →
      (Z + Real.log (H + 4 * T)) ^ p ≤
        D * (Z + Real.log H) ^ p * Real.sqrt (1 + 2 * T) := by
  let d := 1 / (2 * p)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(1 + 1 / d) ^ p, by positivity, ?_⟩
  intro H Z T hH hA hT
  let A := Z + Real.log H
  let V := 1 + 2 * T
  have hH0 : 0 < H := by linarith
  have hV : 1 ≤ V := by dsimp [V]; linarith
  have hV0 : 0 < V := by linarith
  have hlogV := Real.log_nonneg hV
  have hh : H + 4 * T ≤ H * V := by
    have hH2 : 0 ≤ H - 2 := by linarith
    dsimp [V]
    nlinarith only [mul_nonneg hH2 hT]
  have hlog := Real.log_le_log (show 0 < H + 4 * T by linarith) hh
  rw [Real.log_mul hH0.ne' hV0.ne'] at hlog
  have hbase : 0 ≤ Z + Real.log (H + 4 * T) :=
    (show (0 : ℝ) ≤ A by linarith).trans (add_le_add_right
      (Real.log_le_log hH0 (by linarith)) Z)
  have hmul := mul_le_mul_of_nonneg_right hA hlogV
  change 1 ≤ A at hA
  have hA0 : 0 ≤ A := by linarith
  have h₁ : Z + Real.log (H + 4 * T) ≤ A * (1 + Real.log V) := by dsimp [A] at *; linarith only
    [hlog, hmul]
  have h₂ : 1 + Real.log V ≤ (1 + 1 / d) * V ^ d := by
    have hpw := Real.one_le_rpow hV hd.le
    have hlogBound := Real.log_le_rpow_div hV0.le hd
    rw [add_mul, one_mul, one_div_mul_eq_div]
    linarith only [hpw, hlogBound]
  have hz := Real.rpow_le_rpow hbase (h₁.trans (mul_le_mul_of_nonneg_left h₂ hA0)) hp.le
  rw [Real.mul_rpow hA0 (by positivity), Real.mul_rpow (by positivity) (Real.rpow_nonneg hV0.le _),
    ← Real.rpow_mul hV0.le, show d * p = 1 / 2 by dsimp [d]; field_simp, ← Real.sqrt_eq_rpow] at hz
  calc
    _ ≤ A ^ p * ((1 + 1 / d) ^ p * Real.sqrt V) := hz
    _ = _ := by ring

/-- A square-root error is absorbed by the available positive linear term. -/
theorem joined_sqrt_absorb {T θ A : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) :
    A * Real.sqrt (1 + 2 * T) ≤ θ * T + (θ / 2 + A ^ 2 / (2 * θ)) := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + 2 * T by linarith)
  have h := sq_nonneg (θ * Real.sqrt (1 + 2 * T) - A)
  have h' : (2 * θ) * (θ / 2 + A ^ 2 / (2 * θ)) = θ ^ 2 + A ^ 2 := by field_simp
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * θ by positivity)).mp
  rw [mul_add, h']
  nlinarith only [h, hsq, congrArg (fun x => θ ^ 2 * x) hsq]

end FPPCurvature
