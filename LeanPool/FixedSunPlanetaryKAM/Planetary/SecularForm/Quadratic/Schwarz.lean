/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Taylor
public import LeanPool.FixedSunPlanetaryKAM.Strip.Schwarz
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quadratic part: Schwarz lemma of order four and real versus complex derivatives

Blueprint P, Part 8, `stepP:p8:qf-assembly`, uniform half.
`schwarz_order_four` is the
higher-order Schwarz lemma for a holomorphic function bounded by `M` on a disc of radius `R` and
vanishing to order four at the centre (the order-five version of `uniform_remainder`, with the
exponent lowered); `iteratedDeriv_ofReal` computes the derivatives of the restriction of a
holomorphic function to the real axis.
-/

@[expose] public noncomputable section
open Set Metric Filter
open scoped Topology
namespace KAM.Planetary
namespace SecularForm

/-- Order-four factorisation: a function holomorphic near `0` and with vanishing jet of order
`≤ 3` has a holomorphic quotient by `z ^ 4`, bounded on circles. -/
theorem schwarz_quotient_bound_four {R M : ℝ} {g : ℂ → ℂ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hbound : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ M)
    (hjet : ∀ k : ℕ, k ≤ 3 → iteratedDeriv k g 0 = 0) {R' : ℝ} (hR'0 : 0 < R') (hR' : R' < R) :
    ∀ z ∈ closedBall (0:ℂ) R', ‖g z‖ ≤ M / R' ^ 4 * ‖z‖ ^ 4 :=
  schwarz_quotient_bound_order hR hg hbound (fun j hj => hjet j (by omega)) hR'0 hR'

/-- Higher-order Schwarz, used after restricting to a complex line. -/
theorem schwarz_order_four {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hbound : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ M)
    (hjet : ∀ k : ℕ, k ≤ 3 → iteratedDeriv k g 0 = 0) :
    ∀ z ∈ ball (0:ℂ) R, ‖g z‖ ≤ M/R^4*‖z‖^4 := by
  intro z hz
  simpa only [div_pow, ← mul_div_assoc, div_mul_eq_mul_div] using
    (p11_schwarz_one hR hg hbound (k := 4) (fun j hj => hjet j (by omega))
      (mem_ball_zero_iff.mp hz))

/-- The derivatives of the restriction of a holomorphic function to the real axis. -/
theorem iteratedDeriv_ofReal {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (k : ℕ) {y : ℝ} (hy : (y : ℂ) ∈ U) :
    iteratedDeriv k (fun t : ℝ => g t) y = iteratedDeriv k g (y : ℂ) := by
  have hA : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  have hAk : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k g) U := by
    intro k
    induction k with
    | zero => simpa using hA
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hopen : IsOpen ((fun t : ℝ => (t : ℂ)) ⁻¹' U) := hU.preimage Complex.continuous_ofReal
    have hev : iteratedDeriv k (fun t : ℝ => g t) =ᶠ[𝓝 y]
        fun t : ℝ => iteratedDeriv k g (t : ℂ) := by
      filter_upwards [hopen.mem_nhds hy] with t ht
      exact ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    have hd : DifferentiableAt ℂ (iteratedDeriv k g) (y : ℂ) :=
      ((hAk k) _ hy).differentiableAt
    exact (hd.hasDerivAt.comp_ofReal).deriv

/-- The derivatives of a real analytic function viewed as complex valued. -/
theorem iteratedDeriv_ofReal_comp {ψ : ℝ → ℝ} (hψ : AnalyticAt ℝ ψ 0) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => (ψ s : ℂ)) 0 = ((iteratedDeriv k ψ 0 : ℝ) : ℂ) := by
  have hAk : ∀ k : ℕ, ∀ᶠ y in 𝓝 (0 : ℝ), AnalyticAt ℝ (iteratedDeriv k ψ) y := by
    intro k
    induction k with
    | zero => simpa using hψ.eventually_analyticAt
    | succ k ih =>
      filter_upwards [ih.eventually_nhds] with y hy
      have : AnalyticAt ℝ (deriv (iteratedDeriv k ψ)) y :=
        (hy.self_of_nhds).deriv
      simpa [iteratedDeriv_succ] using this
  have key : ∀ k : ℕ, ∀ᶠ y in 𝓝 (0 : ℝ),
      iteratedDeriv k (fun s : ℝ => (ψ s : ℂ)) y = ((iteratedDeriv k ψ y : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero => exact Filter.Eventually.of_forall fun y => by simp
    | succ k ih =>
      filter_upwards [ih.eventually_nhds, (hAk k).eventually_nhds] with y hy hA
      have hd : DifferentiableAt ℝ (iteratedDeriv k ψ) y := (hA.self_of_nhds).differentiableAt
      have hev : iteratedDeriv k (fun s : ℝ => (ψ s : ℂ)) =ᶠ[𝓝 y]
          fun s => ((iteratedDeriv k ψ s : ℝ) : ℂ) := hy
      rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
      exact (hd.hasDerivAt.ofReal_comp).deriv
  exact (key k).self_of_nhds

/-- The uniform Schwarz bound along a ray: a holomorphic function on a disc, bounded by `M`, which
restricts on the real axis to an analytic function with vanishing jet of order `≤ 3`. -/
theorem uniform_ray_bound {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hb : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ M) {ψ : ℝ → ℝ}
    (hψa : AnalyticAt ℝ ψ 0) (hψ : (fun s : ℝ => g s) =ᶠ[𝓝 0] fun s => (ψ s : ℂ))
    (hjet : ∀ k : ℕ, k ≤ 3 → iteratedDeriv k ψ 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ M / r ^ 4 * ‖z‖ ^ 4 := by
  refine schwarz_order_four hr hM hg hb fun k hk => ?_
  have h0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by simpa using hr
  rw [← Complex.ofReal_zero, ← iteratedDeriv_ofReal isOpen_ball hg k h0,
    hψ.iteratedDeriv_eq k, iteratedDeriv_ofReal_comp hψa k, hjet k hk]

end SecularForm
end KAM.Planetary
end
