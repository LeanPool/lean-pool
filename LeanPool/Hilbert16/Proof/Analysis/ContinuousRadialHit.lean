/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Continuous times for a fixed radial level

Source: §2.3, lines 232–249, and §2.4, lines 265–267, of
`Hilbert16_PowerLowerBound_Proof.tex`; the finite-time implicit intersection step.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A smooth scalar observable with nonzero time derivative has a smooth local
time selector preserving its reference value. Source: the implicit intersection
step in §2.3–§2.4. The partial time derivative is multiplication by a nonzero
scalar, hence invertible; apply Mathlib's product-domain implicit function theorem.
The selector is total, but the level identity is only asserted near the base point. -/
theorem continuousRadialHit
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (f : Q × ℝ → ℝ) (q₀ : Q) (R : ℝ)
    (hf : ContDiffAt ℝ ∞ f (q₀, R))
    (hder : deriv (fun t ↦ f (q₀, t)) R ≠ 0) :
    ∃ τ : Q → ℝ, τ q₀ = R ∧ ContDiffAt ℝ ∞ τ q₀ ∧
      ∀ᶠ q in 𝓝 q₀, f (q, τ q) = f (q₀, R) := by
  let c := deriv (fun t ↦ f (q₀, t)) R
  have hc : fderiv ℝ f (q₀, R) (0, 1) = c := by
    have hd := ((hf.differentiableAt (by simp)).hasFDerivAt.comp R
      (hasFDerivAt_prodMk_right q₀ R)).hasDerivAt
    exact hd.deriv.symm
  have hinv : (fderiv ℝ f (q₀, R) ∘L ContinuousLinearMap.inr ℝ Q ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hder), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change x * c = fderiv ℝ f (q₀, R) (0, x)
    have hx : ((0 : Q), x) = x • ((0 : Q), (1 : ℝ)) := by simp
    rw [hx, map_smul, hc]
    rfl
  exact ⟨hf.implicitFunction (by simp) hinv,
    hf.implicitFunction_apply_self (by simp) hinv,
    hf.contDiffAt_implicitFunction (by simp) hinv,
    hf.eventually_apply_implicitFunction (by simp) hinv⟩

end Hilbert16
