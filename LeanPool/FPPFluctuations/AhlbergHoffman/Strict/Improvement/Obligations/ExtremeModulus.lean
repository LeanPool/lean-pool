/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PlaneNorm
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtremeModulusAuxFinite

/-!
# The uniform modulus at an extreme point (Lemma 8.1, `links:extreme`)

Source: Part V, Lemma 8.1 and Section 8.2. Generic convex geometry in the plane `ℝ²` (Euclidean norm
`‖·‖`, written `|·|` in the
paper) with a norm `μ`. Let `a` be an extreme point of the norm ball `{μ ≤ 1}`, `S_μ = {μ = 1}` and
`U` a relatively
open neighborhood of `a` in `S_μ`. For `t ≥ 0`
`ω_U(t) = sup {ν(S_μ ∖ U) : ν a probability measure on S_μ, ‖∫ z dν(z) - a‖ ≤ t}`
(written with Borel measures on the plane that give mass `0` to the complement of `S_μ`; `ω_U` takes
values in `[0,1]`).
The Borel sigma-algebra of the plane is put in by `letI` inside the statement (the plane carries no
global measurable
space instance in this development).
Then `ω_U(t) → 0` as `t ↓ 0`, and if `N > 0`, `0 ≤ d₀ < 1/2` and finitely many increments `z_i`
satisfy
`‖∑ z_i - N a‖ ≤ d₀ N`, `|∑ μ(z_i) - N| ≤ d₀ N` then, with `C_a = 2 (1 + ‖a‖)`,
`∑_{i : z_i ≠ 0, z_i/μ(z_i) ∉ U} μ(z_i) ≤ (1 + d₀) N ω_U(C_a d₀)` (zero increments are omitted).
Proof (Part V, Section 8.2 and (8.7)): compactness of `conv (S_μ ∖ U)` (Carathéodory) and `a ∉ conv`
by extremality; the compact set
`e C + (1-e) K` omits `a`; barycenters; the second part applies the first to the measure `∑
(μ(z_i)/S) δ_{z_i/μ(z_i)}`.
No dependencies.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A uniform modulus at an extreme point and the mass of fine increments outside a neighborhood of
`a`
(Part V, Lemma 8.1 and Section 8.2). -/
theorem extreme_modulus (μ : PlaneNorm) (a : Plane)
    (ha : a ∈ Set.extremePoints ℝ {z : Plane | μ.val z ≤ 1})
    (U : Set Plane) (hU : ∃ V : Set Plane, IsOpen V ∧ U = V ∩ {z : Plane | μ.val z =
        1}) (haU : a ∈ U)
    : open scoped Classical in
    letI : MeasurableSpace Plane := borel Plane
    let ω : ℝ → ℝ≥0∞ := fun t =>
      ⨆ (ν : Measure Plane) (_ : IsProbabilityMeasure ν ∧ ν {z : Plane | μ.val z = 1}ᶜ = 0 ∧
        ‖(∫ z, z ∂ν) - a‖ ≤ t), ν ({z : Plane | μ.val z = 1} \ U)
    Tendsto ω (𝓝[≥] 0) (𝓝 0) ∧
    ∀ (N d₀ : ℝ), 0 < N → 0 ≤ d₀ → d₀ < 1 / 2 → ∀ (m : ℕ) (z : Fin m → Plane),
      ‖(∑ i, z i) - N • a‖ ≤ d₀ * N → |(∑ i, μ.val (z i)) - N| ≤ d₀ * N →
        ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => z i ≠ 0 ∧
            (μ.val (z i))⁻¹ • z i ∉ U), μ.val
        (z i)) ≤
          ENNReal.ofReal ((1 + d₀) * N) * ω (2 * (1 + ‖a‖) * d₀) := by
  dsimp only
  let _ : MeasurableSpace Plane := borel Plane
  have _ : BorelSpace Plane := ⟨rfl⟩
  refine ⟨ExtremeModulusAux.tendsto_modulus (planeMeasurable := borel Plane) μ a ha U hU haU, ?_⟩
  intro N d₀ hN hd0 hd1 m z h1 h2
  convert ExtremeModulusAux.sum_bound (planeMeasurable := borel Plane) μ a U hU N d₀ hN hd0 hd1
    m z h1 h2 using 1
  · apply congrArg ENNReal.ofReal
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter]
  · simp only [ExtremeModulusAux.modulus]

end AhlbergHoffman.Strict.Improvement
