/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PositiveReg

/-!
# Proposition `positive` and the last assertion of Theorem C for positive weak solutions

`PosSolRep` records Step 1 of the proof of Proposition `positive` (literature): under a Li–Yau
inequality (hence volume doubling and the Poincaré inequality, Theorem A), every positive weak
solution `u` of the heat equation on `(0,T) × X` is represented as
`u(t,x) = ∫ p_t(x,z) dμ₀(z)` a.e. for a nonzero positive Radon measure `μ₀`
[ESC14, Corollary 4.2 and Theorem 6.2], [Sturm96, Theorem 3.5].

`EntropyKernel.positive_LY_weak` then gives, for every such `u`: a continuous version `v`, with
continuous time derivative `w`, satisfying `Γ(log v(t)) ≤ δ w(t)/v(t) + Λ + A/t` a.e. for every
`0 < t < T` (paper, Proposition `positive`; the "moreover" clause of Theorem C is the case
`Λ = A/R₀²`). For `T = ∞` apply it to every finite `T`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

/-- Positive weak solutions of the heat equation on `(0,T) × X` and their representation
(Proposition `positive`, Step 1, [ESC14, Cor. 4.2, Thm 6.2]; literature). -/
structure PosSolRep {X : Type*} [MetricSpace X] [MeasurableSpace X] (H : HeatKernelSpace X) where
  /-- `PosSol T u`: `u` is a positive weak solution of the heat equation on `(0,T) × X`. -/
  PosSol : ℝ → (ℝ → X → ℝ) → Prop
  /-- Under `LY(A,Λ,δ)`, `u = ∫ p_t(·,z) dμ₀(z)` a.e. on `(0,T) × X` for some `μ₀ ≠ 0`, finite
  on `(0,T) × X` [ESC14, Corollary 4.2 and Theorem 6.2]. -/
  rep : ∀ {A Λ δ T : ℝ} {u : ℝ → X → ℝ}, H.LY A Λ δ → 0 < T → PosSol T u →
    ∃ μ₀ : Measure X, μ₀ ≠ 0 ∧ (∀ t ∈ Ioo 0 T, ∀ x, Integrable (H.p t x) μ₀) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod H.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = ∫ z, H.p q.1 q.2 z ∂μ₀

namespace EntropyKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : EntropyKernel X)

/-- **Proposition `positive`** for every positive weak solution `u` on `(0,T) × X`: `u` has a
continuous version `v` whose time derivative `w` is continuous, and for every `0 < t < T`,
`log v(t) ∈ 𝓕_loc(X)` and `Γ(log v(t)) ≤ δ w(t)/v(t) + Λ + A/t` a.e. Under (i) of Theorem C
(`Λ = A/R₀²`) this is the last assertion of Theorem C. -/
theorem positive_LY_weak (R : PosSolRep G.toHeatKernelSpace) {A Λ δ θ : ℝ} (hA : 0 < A)
    (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) {T : ℝ} (hT : 0 < T)
    {u : ℝ → X → ℝ} (hu : R.PosSol T u) :
    ∃ v w : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
      ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (v t x)) ∧
        ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  obtain ⟨μ₀, hμ₀, hint, hrep⟩ := R.rep hLY hT hu
  obtain ⟨h1, h2, h3⟩ := G.positive_regular hA hΛ hδ hθ hθ4 hθA hLY μ₀ hint
  exact ⟨fun t x => ∫ z, G.p t x z ∂μ₀, fun t x => ∫ z, G.p' t x z ∂μ₀, hrep, h1, h2, h3,
    G.positive_LY_of_rep hA hΛ hδ hθ hθ4 hθA hLY μ₀ hμ₀ hint⟩

end EntropyKernel

end LiYau
