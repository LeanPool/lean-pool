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

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceIntegrableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecomposition
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMean

/-!
# The block price is measurable and integrable

Source: Part V, Section 9.4 ("Integrability of `V_m` also follows directly from the raw bound in the
next paragraph") and Part V, Section 9.5
("Thus selected raw costs and raw prefixes are integrable ... It follows that `V_m` is integrable").
At a fixed scale `n` (large,
divisible), for every pair `π`, every phase `φ = a σ` and block `m`, `V_m = blockPrice π L φ m` is
measurable and integrable.
Needed by `blockRoad`, whose bound involves `∫ V_0`, independently of the cap parameters of
`blockPrice_mean`.
Proof (Part V, Section 9.5): `V_m ≤ ∑_{i ∈ [t_m, t_{m+1})} Z_i` with the (random) range inside the
fixed interval `[m b - R, (m + 2) b + a₁ + R]`, and
`E |Z_i| ≤ C₀` (`crossingCost_abs_mean`); `V_m ≥ -(|∑ Z_i| + |U|)` with `U` integrable by the
decomposition of
`offerDecomposition` (each link of the fixed finite list has an integrable negative part,
`link_negPart_mean`, and a positive part bounded by the
cost of a fixed admissible crossing, `link_lt_top`); the measurable selection (`selectedEnd`,
`selectedPair`) takes finitely many values.
Uses `crossingCost_abs_mean`, `offerDecomposition`, `offerTail`, `offerIndependence` (unconditional
measurability of `offerCost`), `link_lt_top` and `link_negPart_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The block price is measurable and integrable at every fixed phase (Part V, Sections 9.4 and
9.5). Uniform over the initial direction neighborhoods (Part V, Sections 9.4 and 9.5).
-/
theorem blockPrice_integrable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ g : RoadGeometry f,
      (g.s : ℝ) = 8000 / (q_s : ℝ) → (g.s : ℝ) < 1 / 10 →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
        ∀ m : ℤ,
          letI := worldMeasurableSpace π.U BlockLabel
          Measurable (blockPrice π L ((a : ℝ) * rowSpacing g) m) ∧
          Integrable (blockPrice π L ((a : ℝ) * rowSpacing g) m) (worldLaw P π.U BlockLabel) := by
  obtain ⟨δZ, hδZ, hZ⟩ := crossingCost_abs_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δD, hδD, LD, hLD, hD⟩ := offerDecomposition P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δN, hδN, hN⟩ := link_negPart_mean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δZ (min δD δN), lt_min hδZ (lt_min hδD hδN), LD, hLD, ?_⟩
  intro L hL q_s hq g hgs hs hnear
  have hqs : 8000 / (q_s : ℝ) < 1 / 10 := by rw [← hgs]; exact hs
  obtain ⟨CZ, _, hZg⟩ := hZ q_s hq hqs
  obtain ⟨CD, _, hDg⟩ := hD L hL q_s hq hqs
  obtain ⟨CN, _, hNg⟩ := hN q_s hq
  obtain ⟨NZ, qZ, hZscale⟩ := hZg g hgs (hnear.mono (min_le_left _ _))
  obtain ⟨ND, qD, hDscale⟩ := hDg g hgs
    (hnear.mono ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨NN, qN, hNscale⟩ := hNg g hgs
    (hnear.mono ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max NZ (max ND NN), qZ * qD * qN, ?_⟩
  intro n hn hqn π a ha m
  have hnZ : NZ ≤ n := (le_max_left _ _).trans hn
  have hnD : ND ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN : NN ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hqn' : (qZ : ℕ) * (qD : ℕ) * (qN : ℕ) ∣ (n : ℕ) := hqn
  have hqZ : (qZ : ℕ) ∣ (n : ℕ) :=
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hqn'
  have hqD : (qD : ℕ) ∣ (n : ℕ) :=
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hqn'
  have hqN : (qN : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn'
  let _ := worldMeasurableSpace π.U BlockLabel
  have hZm : ∀ j, Measurable (crossingCost π L ((a : ℝ) * rowSpacing g) j) :=
    fun j => (hZscale n hnZ hqZ π L a ha j).1
  have hZi : ∀ j, Integrable (crossingCost π L ((a : ℝ) * rowSpacing g) j)
      (worldLaw P π.U BlockLabel) := fun j =>
    BlockPriceIntegrableAux.integrable_of_abs_mean (hZm j) (hZscale n hnZ hqZ π L a ha j).2
  refine BlockPriceIntegrableAux.block_integrable hPF π L _ m hZm ?_
  intro c
  exact BlockPriceIntegrableAux.candidate_integrable hPF π L _ m c
    (LinkNegPartMeanAux.value_pos P F hPF p hp hMoment hAtom μ hμ f π)
    (CN * π.value) CD hZm hZi (hNscale n hnN hqN π a ha) (hDscale n hnD hqD π a ha m c)

end AhlbergHoffman.Strict.Improvement
