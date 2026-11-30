/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.Ring

/-!
# Removing the exponential weight from Perron paths

Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267;
G09A2F2_CutoffGraphsFromStablePaths, step 2 of the invariant-manifold expansion.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Topology
namespace Hilbert16

/-- Conjugating the two weighted Green integrals gives the ordinary Perron
identities, with a continuous bounded unweighted path and its exponential bound.

Source: §2.4, lines 265–267, expanded in G09A2F2, step 2.
Proof: use the continuous clamp to extend the path. The weight is at most one
for nonnegative time. Multiply each integral identity by exp(-beta*t), move
this scalar through the integral, and add the exponents. This argument does not
require extra integrability assumptions: multiplication by a nonzero constant
commutes with the total Bochner integral, including its nonintegrable convention.
The supplied absolute integrability in the parent remains available separately.
-/
theorem weightedPerronUnweight
    (mu lam beta b : ℝ) (hbeta : 0 ≤ beta)
    (R : (ℝ × ℝ) → ℝ × ℝ)
    (y : BoundedContinuousFunction (Ici (0 : ℝ)) (ℝ × ℝ))
    (hy : ∀ t : Ici (0 : ℝ),
      let c : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
      let S : ℝ → ℝ × ℝ := fun s ↦
        Real.exp (beta * s) • R (Real.exp (-beta * s) • y (c s))
      y t = (Real.exp (-(mu - beta) * (t : ℝ)) * b +
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-(mu - beta) * ((t : ℝ) - s)) * (S s).1,
        -(∫ s in Ioi (t : ℝ),
          Real.exp (-(lam + beta) * (s - (t : ℝ))) * (S s).2))) :
    let c : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
    let w : ℝ → ℝ × ℝ := fun t ↦ Real.exp (-beta * t) • y (c t)
    Continuous w ∧
    (∀ t ∈ Ici (0 : ℝ), ‖w t‖ ≤ ‖y‖) ∧
    (∀ t, ‖w t‖ ≤ ‖y‖ * Real.exp (-beta * t)) ∧
    w 0 = y ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ ∧
    (∀ t ∈ Ici (0 : ℝ), w t =
      (Real.exp (-mu * t) * b +
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1,
       -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2))) := by
  dsimp only
  let c : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
  let w : ℝ → ℝ × ℝ := fun t ↦ Real.exp (-beta * t) • y (c t)
  change Continuous w ∧ _
  have hc : Continuous c := (continuous_const.max continuous_id).subtype_mk _
  have hw : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (y.continuous.comp hc)
  have hn : ∀ t, ‖w t‖ ≤ ‖y‖ * Real.exp (-beta * t) := by
    intro t
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (y.norm_coe_le_norm _) (Real.exp_pos _).le
  refine ⟨hw, ?_, hn, ?_, ?_⟩
  · intro t ht
    exact (hn t).trans (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (by nlinarith [show 0 ≤ t from ht])))
  · simp
  · intro t ht
    have hc_t : c t = ⟨t, ht⟩ := by ext; exact max_eq_right ht
    have h := hy ⟨t, ht⟩
    change y ⟨t, ht⟩ = _ at h
    dsimp only at h
    change w t = _
    dsimp only [w]
    rw [hc_t, h]
    apply Prod.ext
    · simp only [Prod.smul_mk, smul_eq_mul, mul_add]
      rw [← intervalIntegral.integral_const_mul]
      have he : Real.exp (-beta * t) * Real.exp (-(mu - beta) * t) =
          Real.exp (-mu * t) := by rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, he]
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      change Real.exp (-beta * t) * (Real.exp (-(mu - beta) * (t - s)) *
        (Real.exp (beta * s) * (R (w s)).1)) =
        Real.exp (-mu * (t - s)) * (R (w s)).1
      have he' : Real.exp (-beta * t) * Real.exp (-(mu - beta) * (t - s)) *
          Real.exp (beta * s) = Real.exp (-mu * (t - s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      simpa only [mul_assoc] using congrArg (fun a ↦ a * (R (w s)).1) he'
    · simp only [Prod.smul_mk, smul_eq_mul, mul_neg]
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with s
      change Real.exp (-beta * t) * (Real.exp (-(lam + beta) * (s - t)) *
        (Real.exp (beta * s) * (R (w s)).2)) =
        Real.exp (-lam * (s - t)) * (R (w s)).2
      have he' : Real.exp (-beta * t) * Real.exp (-(lam + beta) * (s - t)) *
          Real.exp (beta * s) = Real.exp (-lam * (s - t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      simpa only [mul_assoc] using congrArg (fun a ↦ a * (R (w s)).2) he'

end Hilbert16
