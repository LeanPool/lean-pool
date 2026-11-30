/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ScalarExponentialComparison
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Exponential bounds for a saddle trajectory in a closed rectangle

Source: corrected §2.4 Lemma 2.3, lines 253–267. These estimates require an existing
trajectory and do not assert continuation or the existence of a crossing.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- Exponential coordinate bounds on every initial subinterval of a confined saddle trajectory.

Source: corrected §2.4 Lemma 2.3; DAG G11B_PositiveRectangleBounds.
Proof: restrict the ODE to `[0,t]`. Apply scalar exponential comparison to `-x`, `x`,
and `-y`, with rates `-M`, `-c`, and `c`, respectively. The closed rectangle supplies
nonnegative coordinates, so the coefficient inequalities have the needed signs.
Negate the first and third conclusions. No positivity assumption on the rates is needed.
-/
theorem positiveRectangleBounds (A B : (ℝ × ℝ) → ℝ) (u v a c M time : ℝ)
    (γ : ℝ → ℝ × ℝ)
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ (-z.1 * A z, z.2 * B z)) (Icc 0 time))
    (hinit : γ 0 = (u, a))
    (hrect : ∀ t ∈ Icc 0 time, γ t ∈ Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v)
    (hspeed : ∀ z ∈ Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v, c ≤ A z ∧ c ≤ B z)
    (hupper : ∀ z ∈ Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v, A z ≤ M) :
    ∀ t ∈ Icc 0 time,
      u * Real.exp (-M * t) ≤ (γ t).1 ∧
      (γ t).1 ≤ u * Real.exp (-c * t) ∧
      a * Real.exp (c * t) ≤ (γ t).2 := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 time := Icc_subset_Icc_right ht.2
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt
      (fun r ↦ (γ r).1) (-(γ s).1 * A (γ s)) (Icc 0 t) s := by
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((hγ s (hsub hs)).mono hsub)
  have hy (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt
      (fun r ↦ (γ r).2) ((γ s).2 * B (γ s)) (Icc 0 t) s := by
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((hγ s (hsub hs)).mono hsub)
  have hlower := scalarExponentialComparison (K := -M) ht.1
    (fun s hs ↦ (hx s hs).neg) (fun s hs ↦ show
      -(-(γ s).1 * A (γ s)) ≤ -M * -(γ s).1 by
        have := mul_le_mul_of_nonneg_left (hupper _ (hrect s (hsub hs)))
          (hrect s (hsub hs)).1.1
        nlinarith)
  have hdec := scalarExponentialComparison (K := -c) ht.1 hx (fun s hs ↦ show
      -(γ s).1 * A (γ s) ≤ -c * (γ s).1 by
        have := mul_le_mul_of_nonneg_left (hspeed _ (hrect s (hsub hs))).1
          (hrect s (hsub hs)).1.1
        nlinarith)
  have hinc := scalarExponentialComparison (K := c) ht.1
    (fun s hs ↦ (hy s hs).neg) (fun s hs ↦ show
      -((γ s).2 * B (γ s)) ≤ c * -(γ s).2 by
        have := mul_le_mul_of_nonneg_left (hspeed _ (hrect s (hsub hs))).2
          (hrect s (hsub hs)).2.1
        nlinarith)
  simp only [Pi.neg_apply, hinit, neg_mul] at hlower hdec hinc
  simp only [neg_mul]
  exact ⟨by linarith, hdec, by linarith⟩

end Hilbert16
