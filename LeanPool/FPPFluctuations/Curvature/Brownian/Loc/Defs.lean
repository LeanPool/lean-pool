/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs

/-! The normalized joining cost, boundary processes, and truncated minima (pl:3146–3159). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `𝒦(Y)` at the grid index `i = W Y` (j:cost, pl:3146–3149):
`(D_n(0, [nt] + i) − n h(p) − p ([nt] + i)) / Q`, `p = g'(t)`. -/
noncomputable def costField (μ : PtNorm 1) (n : ℕ) (t : ℝ) (ω : Config 1) (i : ℤ) : ℝ :=
  ((stripTime 0 n ω (vtx 0 0) (vtx n (round ((n : ℝ) * t) + i))).toReal -
      n * dualSlopeCost μ (deriv (slopeCost μ) t) -
      deriv (slopeCost μ) t * ((round ((n : ℝ) * t) + i : ℤ) : ℝ)) / scaleR μ n t

/-- `J_R(x, B)` (j:value, pl:3150–3152) for a process `B` on an independent probability space,
grid `W⁻¹ℤ` indexed by `i = W Y`, window `|Y| ≤ R`. -/
noncomputable def jValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure (Config 1))
    (ρ : Measure Ω) (K : Config 1 → ℤ → ℝ) (B : Ω → ℤ → ℝ) (W R x : ℝ) : ℝ :=
  -∫ z, ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, (K z.1 i - x * ((i : ℝ) / W) + B z.2 i) ∂(P.prod ρ)

/-- `J_R(x, σ Bw)` at length `n`, slope `t`: `σ Bw(i/W)` is the grid walk of step variance `σ²/W`
on the window `[-⌈RW⌉, ⌈RW⌉]` (the law is F1's `gaussIncrLaw` unfolded, so that `SFinite` is
  found). -/
noncomputable def jGauss (μ : PtNorm 1) (P : Measure (Config 1)) (n : ℕ) (t σ R x : ℝ) : ℝ :=
  jValue P (Measure.pi fun _ : GridEdge ⌈R * scaleW μ n t⌉₊ =>
      gaussianReal 0 (Real.toNNReal (σ ^ 2 / scaleW μ n t)))
    (costField μ n t) (fun ξ i => gridWalk ξ i) (scaleW μ n t) R x

/-- `B_q(Y) = Q⁻¹ (F_{N,q}(WY) − F_{N,q}(0))` (j:profile, pl:3156–3159), `N = m L`, grid index `i`.
-/
noncomputable def profileProcess (μ : PtNorm 1) (k m : ℕ) (t x : ℝ) (ω : Config 1) (i : ℤ) : ℝ :=
  ((corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) i ω).toReal -
    (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) 0 ω).toReal) /
      scaleR μ ((k : ℝ) ^ 20) t

/-- `J(x, B_q)` with the length averaged uniformly over `M ≤ m < 2M` (pl:3203–3204), truncated at
`|Y| ≤ R`. -/
noncomputable def jProfileAvg (μ : PtNorm 1) (P : Measure (Config 1)) (ζ : ℝ) (k : ℕ) (t
R x : ℝ) : ℝ :=
  ((respLayers ζ k : ℝ))⁻¹ * ∑ m ∈ Finset.Ico (respLayers ζ k) (2 * respLayers ζ k),
    jValue P P (costField μ (k ^ 20) t) (profileProcess μ k m t x)
      (scaleW μ ((k : ℝ) ^ 20) t) R x

/-- `𝓗_n(x) = (n/Q)(h(p) − h(p + x/Q) − t x/Q)` (j:dual, pl:3153). -/
noncomputable def dualProfileH (μ : PtNorm 1) (n : ℕ) (t x : ℝ) : ℝ :=
  (n / scaleR μ n t) * (dualSlopeCost μ (deriv (slopeCost μ) t) -
    dualSlopeCost μ (deriv (slopeCost μ) t + x / scaleR μ n t) - t * x / scaleR μ n t)

end FPPCurvature
