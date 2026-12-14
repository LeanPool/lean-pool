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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndTailAux

/-!
# Independence and tail of the end sums (Part V, Section 9.2 and (9.4))

Source: Part V, Section 9.2. For `L ≥ L₀` (`L₀`: "`L` large enough for the longitudinal input
bounds", Part V, Section 9.2, uniform on
the direction neighborhood `δ₀`, before `s`), `R = 4L`, `a₁ = 12L`, `b = 24L`: at each deterministic
phase and block `m`
(1) the two sums `K_{mb}`, `K_{mb + a₁}` (`endSum`) are measurable and independent ("by the choice
of `a₁`, including their
private inputs": the sums involve `Z_i` with `|i - mb| ≤ 4L` resp. `|i - mb - 12L| ≤ 4L`, and `Z_i`
reads only inputs with
`|ξ₁ - i| ≤ L`; the two windows are disjoint);
(2) with `C_R = (2R + 1) C₀`: `P_φ(K_{t_m} > x) ≤ min(1, C_R²/x²)` and `E_φ[K_{t_m} 1{K_{t_m} > M}]
≤ 2 C_R²/M` for `x, M > 0`,
where `K_{t_m} = endSum … (selectedEnd …)` is the smaller of the two sums.
`C₀` is the constant of `crossingCost_abs_mean` (here an existential constant of the same kind,
chosen after `L`
and `q_s`, as in the statement: `E K_{h₀} ≤ (2R + 1) C₀` for each `h₀`); `K_{t_m} = min(K_{mb},
K_{mb+a₁})` then has
`P(K_{t_m} > x) = P(K_{mb} > x) P(K_{mb+a₁} > x) ≤ C_R²/x²` (Markov, independence) and
`E[K 1{K > M}] = M P(K > M) + ∫_M^∞ P(K > x) dx ≤ 2 C_R²/M` ("the tail integral including the term
at `M`").
Constants: `L₀` before `q_s`; `C₀` after `q_s`.
Locality and independence are NOT reproved here: each `Z_i` depends only on the inputs located in
`W_i = {|ξ₁ - i| ≤ L}` (`crossingCost_local`), so `K_{mb}` depends only on the strip `{|ξ₁ - m b| ≤
R + L = 5 L}` and `K_{mb + a₁}`
only on `{|ξ₁ - m b - 12 L| ≤ 5 L}`; the two strips `[m b - 5 L, m b + 5 L]` and `[m b + 7 L, m b +
17 L]` are disjoint, so `worldLaw_indep_disjoint` (functions of the inputs located in pairwise
disjoint regions are independent; the
a.e. merge invariance of `K_{h₀}` follows from `crossingCost_local` for the summands) gives the
independence.
Uses `blockTranslation` (law of `Z_i` independent of `i`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Independence of the two candidate sums and the tail of the selected sum `K_{t_m}` (Part V,
Section 9.2). Uniform over the initial direction neighborhoods (Part V, Section 9.2).
-/
theorem endTail
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
        ∀ m : ℤ,
        letI := worldMeasurableSpace π.U BlockLabel
        (Measurable (endSum π L ((a : ℝ) * rowSpacing g) (m * blockLength L)) ∧
          Measurable (endSum π L ((a : ℝ) * rowSpacing g) (m * blockLength L + blockShift L)) ∧
          IndepFun (endSum π L ((a : ℝ) * rowSpacing g) (m * blockLength L))
            (endSum π L ((a : ℝ) * rowSpacing g) (m * blockLength L + blockShift L))
            (worldLaw P π.U BlockLabel)) ∧
        (∀ x : ℝ, 0 < x →
          worldLaw P π.U BlockLabel
            {y | x < endSum π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing g)
              m y) y} ≤
            ENNReal.ofReal (min 1 (((2 * (blockR L : ℝ) + 1) * C₀) ^ 2 / x ^ 2))) ∧
        (∀ M : ℝ, 0 < M →
          ∫⁻ y, ENNReal.ofReal
              (if M < endSum π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing g)
                m y) y then
                endSum π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing g) m y) y
              else 0) ∂(worldLaw P π.U BlockLabel) ≤
            ENNReal.ofReal (2 * ((2 * (blockR L : ℝ) + 1) * C₀) ^ 2 / M)) := by
  obtain ⟨δ₁, hδ₁, hAbs⟩ := crossingCost_abs_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₀, hL₀, hLoc⟩ := crossingCost_local P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, L₀, hL₀, ?_⟩
  intro L hL q_s hq1 hq8
  obtain ⟨C₀, hC₀, hC⟩ := hAbs q_s hq1 hq8
  refine ⟨C₀, hC₀, ?_⟩
  intro g hg hnear
  obtain ⟨N₁, q₁, h₁⟩ := hC g hg (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, q₂, h₂⟩ := hLoc L hL q_s hq1 hq8 g hg (hnear.mono (min_le_right _ _))
  refine ⟨max N₁ N₂, q₁ * q₂, ?_⟩
  intro n hn hqn π a ha m
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hqn' : (q₁ : ℕ) * (q₂ : ℕ) ∣ (n : ℕ) := by simpa [PNat.mul_coe] using hqn
  have hqn1 : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hqn'
  have hqn2 : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn'
  have hL10 : 10 ≤ L := hL₀.trans hL
  exact EndTailAux.endTail_main F hPF π (by omega) ((a : ℝ) * rowSpacing g) m hC₀
    (fun i => (h₁ n hn1 hqn1 π L a ha i).1) (fun i => (h₁ n hn1 hqn1 π L a ha i).2)
    (fun i => h₂ n hn2 hqn2 π a ha i (EndTailAux.endStrip g n (i : ℝ) (L : ℝ)) rfl)

end AhlbergHoffman.Strict.Improvement
