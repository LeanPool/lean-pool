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
# Uniqueness of continuous transverse radial times

Source: the finite-time implicit intersection step of §2.3, lines 232–249, and
§2.4, lines 265–267, of `Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Two continuous local time selectors for the same scalar level agree near the
reference parameter when the time derivative there is nonzero.

Source: §2.3–§2.4, the local uniqueness step of the transverse intersection argument.
The partial time derivative is an invertible scalar map. The implicit function theorem
gives a neighborhood where every point on the reference level is its implicit graph.
Continuity puts both supplied selectors in that neighborhood, so both equal the same
implicit function. Only continuity at the base parameter is required. -/
theorem continuousRadialHit_unique
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (f : Q × ℝ → ℝ) (q₀ : Q) (R : ℝ)
    (hf : ContDiffAt ℝ ∞ f (q₀, R))
    (hder : deriv (fun t ↦ f (q₀, t)) R ≠ 0)
    (τ σ : Q → ℝ) (hτ₀ : τ q₀ = R) (hσ₀ : σ q₀ = R)
    (hτ : ContinuousAt τ q₀) (hσ : ContinuousAt σ q₀)
    (hτlevel : ∀ᶠ q in 𝓝 q₀, f (q, τ q) = f (q₀, R))
    (hσlevel : ∀ᶠ q in 𝓝 q₀, f (q, σ q) = f (q₀, R)) :
    τ =ᶠ[𝓝 q₀] σ := by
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
  have hlocal := hf.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  have hτgraph : Tendsto (fun q ↦ (q, τ q)) (𝓝 q₀) (𝓝 (q₀, R)) := by
    simpa only [id_eq, hτ₀] using (continuousAt_id.prodMk hτ).tendsto
  have hσgraph : Tendsto (fun q ↦ (q, σ q)) (𝓝 q₀) (𝓝 (q₀, R)) := by
    simpa only [id_eq, hσ₀] using (continuousAt_id.prodMk hσ).tendsto
  filter_upwards [hτgraph hlocal, hσgraph hlocal, hτlevel, hσlevel]
    with q hτq hσq ht hs
  exact (hτq.mp ht).symm.trans (hσq.mp hs)

end Hilbert16
