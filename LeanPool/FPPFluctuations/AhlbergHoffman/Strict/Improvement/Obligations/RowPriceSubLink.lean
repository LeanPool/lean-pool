/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodSlopeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyCondMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowPriceSubLinkAux

/-!
# The mean difference between row prices and links

Source: Part V, Section 9.1. The normalized corrected cost of the physical path "wall `W_j` from
`c_j` to the
minimizing crossing, the crossing, wall `W_{j+1}` to `c_{j+1}`" at either row (`rowPrice π L φ j
upper`, the unnormalized
`L_∓`) differs from the normalized signed link `X_{j,k}` (`link π φ j (primaryRow j upper)` read in
the primary completion)
by an error with mean at most `C₁ s`: `E_φ |L_±/β - X_{j,k}/β| ≤ C₁ s`.
Proof (Part V, Section 9.1): by the definition of `rowPrice` (telescoped form) `L_± - X_{j,k} =
C_j(c_j, center_j) +
C_{j+1}(center_{j+1}, c_{j+1})`, two corrected signed intervals whose nominal length is at most `2
s` (the nominal
parameters of `c_j`, `c_{j+1}` differ from those of the row centers by at most `2s`, `6r` included);
by Part V, (4.8)
(`gauge_interpolation`) such an interval costs (nominal length) times the sum of `|C_i|` over at
most two covering
periods, and `E|C_i| ≤ Cβ` (`periodSlope_mean`); then divide by `β`. The columns are translated to
`j = 0` and the
phase to a standard one by translation covariance of the gauge (`markedGauge_translate`); the worlds
are related by `completionWorld_law`.

Null events. `rowPrice` is `⊤` only if a node `c_j`, `c_{j+1}` is missing (null by
`primaryNode_spec`); `link`
is finite almost surely (`link_lt_top`, `link_negPart_mean`, in the primary completion by
`completionWorld_law`), and then
`rowPrice = a + link + c` with real `a, c` (the two corrected intervals), so `toReal` is additive.
The statement uses
`EReal.toReal` on both sides and a lower integral, so the integrand on the null event is irrelevant.
Constants: `C₁` is uniform in the geometries of the initial direction neighborhood `δ₀` and in `s`
(before `q_s`),
`C₁ s` carries the smallness; the size threshold `N` and the divisibility `q` depend on the geometry
(Part V, Section 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The corrected row price differs from the link by `O(s)` in mean (Part V, (9.1), Part V, (9.1)
and Section 9.1). Uniform over the initial direction neighborhoods (Part V, (9.1) and Section 9.5).
-/
theorem rowPrice_sub_link
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ g : RoadGeometry f,
      (g.s : ℝ) = 8000 / (q_s : ℝ) → (g.s : ℝ) < 1 / 10 →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
        ∀ (j : ℤ) (upper : Bool),
          letI := worldMeasurableSpace π.U BlockLabel
          ∫⁻ x, ENNReal.ofReal
              |(rowPrice π L ((a : ℝ) * rowSpacing g) j upper x).toReal / π.value -
                (link π ((a : ℝ) * rowSpacing g) j (primaryRow j upper)
                  (completionWorld π L .primary x)).toReal / π.value|
            ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal (C₁ * (g.s : ℝ)) := by
  obtain ⟨δ₀, hδ₀, C, hC, hslope⟩ := periodSlope_mean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, 6 * C, by positivity, ?_⟩
  intro q_s hq g hg hs hnear
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨N₁, hN₁⟩ := hslope g hnear
  obtain ⟨N₂, q₂, hN₂⟩ := primaryNode_spec P F hPF p hp hMoment hAtom μ hμ f g q_s hq hg
  obtain ⟨q₃, hq₃⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hg
  refine ⟨max N₁ N₂, q₂ * q₃, ?_⟩
  intro n hn hqn π L a ha j upper
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hqn' : (q₂ : ℕ) * (q₃ : ℕ) ∣ (n : ℕ) := by simpa using hqn
  have hq₂n : (q₂ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_right _ _) hqn'
  have hq₃n : (q₃ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_left _ _) hqn'
  have hs0 : 0 < (g.s : ℝ) := by exact_mod_cast g.s_pos
  have hβ : 0 < π.value := by
    have := GridJourneyCondMeanAux.one_le_value hPF p hp hMoment hAtom hμ π
    linarith only [this]
  let := worldMeasurableSpace π.U BlockLabel
  have hnodes : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ gj wj gj' wj' : ℤ,
      primaryNode π L ((a : ℝ) * rowSpacing g) j x = some (gj, wj) ∧
        primaryNode π L ((a : ℝ) * rowSpacing g) (j + 1) x = some (gj', wj') := by
    filter_upwards [hN₂ n hn₂ hq₂n π L a ha] with x hx
    obtain ⟨gj, wj, gj', wj', h1, h2, -⟩ := hx.1 j
    exact ⟨gj, wj, gj', wj', h1, h2⟩
  exact RowPriceSubLinkAux.rowPrice_sub_link_core π L ((a : ℝ) * rowSpacing g) j upper hs0 hs hβ
    (completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary) hnodes
    (fun j' i => hq₃ n hq₃n j' a i) (fun c i => hN₁ n hn₁ π c i)

end AhlbergHoffman.Strict.Improvement
