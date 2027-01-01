/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Periodic
public import LeanPool.C19QuantumSpeedLimit.PeriodicUpdate

/-! # The path generator and the unchanged native update -/

@[expose] public section

open LeanDirac C19Core.CoarseGraining Complex Matrix

namespace C19FeynmanKac

noncomputable section

/-- Removing the rest component from the actual native transverse force
leaves 2χ₀ times the free path generator, with all bond weights inherited. -/
theorem native_force_eq_free_generator (L : ℕ) [NeZero L]
    (f : Site L → ℝ) (x : Site L) :
    (C19SpeedLimit.transverseForce (periodicC19Geometry L) (fun y => (f y : ℂ)) x).re =
      -361 * f x + 38 * (generator L (fun _ => 0) *ᵥ f) x := by
  rw [generator_apply]
  simp only [C19SpeedLimit.transverseForce, spectralRulerForce, add_re, Complex.re_sum,
    Complex.real_smul, mul_re, ofReal_re, ofReal_im, sub_re, sub_im, sub_self,
    mul_zero, sub_zero, neg_re, re_ofNat, periodicC19Geometry, jumpRate, chi0, zero_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The same two-component preparation uses the generator in the actual
first variation of the native centered two-field update. Both fields are
varied by the native law, and the regulator response starts at higher order. -/
theorem native_step_generator_bridge (L : ℕ) [NeZero L] (h : ℝ)
    (old now : Fin 2 → Site L → ℝ) (x : Site L) :
    let lift := fun (f : Fin 2 → Site L → ℝ) j y => (f j y : ℂ)
    let g := periodicC19Geometry L
    let next := fun eps : ℝ => LeanGauge.advance h (c19Bond g)
      (stateOfLayer (C19SpeedLimit.packetLine (lift old) eps))
      (stateOfLayer (C19SpeedLimit.packetLine (lift now) eps))
    (∀ j : Fin 2, HasDerivAt (fun eps => ((next eps).psi x j.succ).re)
      (2 * now j x - old j x +
        h ^ 2 * (-361 * now j x + 38 * (generator L (fun _ => 0) *ᵥ now j) x)) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun eps => (next eps).chi x j) 0 0) := by
  dsimp only
  have hstep := C19SpeedLimit.transverse_native_step (periodicC19Geometry L) h
    (fun j y => (old j y : ℂ)) (fun j y => (now j y : ℂ)) x
  refine ⟨fun j => ?_, hstep.2⟩
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hstep.1 j)
  have he := native_force_eq_free_generator L (now j) x
  simpa only [Complex.reCLM_apply, scalarCenteredStep, ← Complex.ofReal_pow, add_re, sub_re,
    mul_re, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, re_ofNat, he,
    Function.comp_def] using hd

/-- Removing the exact rest frequency from a continuous-time native mode
of transport rate ℓ gives ℓ/38 plus a controlled quadratic remainder. -/
theorem rest_removed_frequency_error {ell : ℝ} (he : 0 ≤ ell) :
    |Real.sqrt (361 + ell) - 19 - ell / 38| ≤ ell ^ 2 / (8 * 19 ^ 3) := by
  let r := Real.sqrt (361 + ell)
  have hr : r ^ 2 = 361 + ell := Real.sq_sqrt (by linarith)
  have hr19 : 19 ≤ r := by
    have hn : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith
  have hp : 0 < r + 19 := by linarith
  have hfactor : (r - 19) * (r + 19) = ell := by nlinarith
  have hrest : r - 19 = ell / (r + 19) := (eq_div_iff hp.ne').2 hfactor
  have hid : r - 19 - ell / 38 = -ell ^ 2 / (38 * (r + 19)^2) := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * (r - 19)) hfactor, hfactor]
  rw [hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg ell), abs_of_pos (by positivity)]
  apply div_le_div_of_nonneg_left (sq_nonneg ell) (by norm_num)
  have hs : 38 ^ 2 ≤ (r + 19)^2 := by nlinarith
  linarith

end
end C19FeynmanKac
