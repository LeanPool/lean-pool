/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadGaugeAgreeAux

/-!
# The own gauge of `G` near the ends (Part V, Section 9.3)

Source: Part V, Section 9.3 ("For the gauges this follows by using the same product integral in
(found:eq-gauge-formula) and then (found:eq-interpolation)"). Part (gauge) of
`longRoad_offer_agree`.
Common description: `e ∈ {t, u'}` is one of the two ends of the cut pair `pairEnds L m c`; `u`
ranges over the occurrence coordinates of the primary walk of `G` whose nominal level is within two
units
of `e`; the alternative walk is read at `u + δ_e` with `δ_e = longShift π L (.offer m c) e x`.
Conclusion: the interpolated gauge `gaugeAt` of `G` at `u + δ_e` in the alternative completion
equals its value at `u` in the primary completion.
Proof: `gaugeAt` at the occurrence with nominal level `t ∈ [i, i+1)` is `ψ_i + Q(X_i, u) - (t - i)
C_i` (found:eq-interpolation) with `ψ_i = m_d - 𝓒_(U_x) Q(0, 100)` the marked gauge at the cut of
level `i`
(`markedGauge`: the centered product integral over the window `U_x`, radius `40` in `(A,B)`
coordinates, of the forward excess of `100` periods) and `C_i` the slope; for the levels `i ∈ [e -
3, e + 2]` the window `U_x` and the
`100` periods read only inputs in `|ξ₁ - e| ≤ 40 + 100 + 21`, hence (for `L ≥ L₀`) in the retained
end window of the alternative and in the primary band, where the weights agree; the forward excess
`Q(0,100)` and the cuts
agree by `longRoad_walk_agree` applied at the merged worlds of the product integral (the same
product integral `condMean` in both completions: the inputs outside the window are integrated out
independently, so the integral is the same function of the window inputs), and `Q(X_i, u)` by
`longRoad_excess_agree`; the anchor offsets `m_d` are deterministic and the same.
Uniform over the initial direction neighborhoods (Part V, Section 9.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The own gauge of `G` near the ends agrees in the two completions up to the index shift (Part V,
Section 9.3).
-/
theorem longRoad_gauge_agree
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ g : RoadGeometry f,
      NearFaceEndpoints δ₀ g →
      ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ (m : ℤ) (c : Fin 4),
        letI := worldMeasurableSpace π.U BlockLabel
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
          ∀ e ∈ ({(pairEnds L m c).1, (pairEnds L m c).2} : Set ℤ),
            ∀ u : ℝ,
              (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u →
              (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ≤ (e : ℝ) + 2 →
              gaugeAt π (longRoad g n) (completionWorld π L (.offer m c) x) (u + longShift π L
                (.offer m c) e x) = gaugeAt π (longRoad g n) (completionWorld π L .primary x) u :=
                by
  refine ⟨1, one_pos, 43, fun L hL g _ => ?_⟩
  have hs0 : 0 < (g.s : ℝ) := Rat.cast_pos.mpr g.s_pos
  have hK0 : 0 ≤ latticeConstant g := le_trans (norm_nonneg _) (le_max_left _ _)
  refine ⟨⟨⌈latticeConstant g + 4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1, Nat.succ_pos _⟩,
    fun n hn π m c => ?_⟩
  have hn' : latticeConstant g + 4 * latticeConstant g / (g.s : ℝ) ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g + 4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g + 4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      by
      exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g + 4 * latticeConstant g / (g.s : ℝ))
    push_cast at h1
    linarith
  have hdiv : 0 ≤ 4 * latticeConstant g / (g.s : ℝ) := by positivity
  have hK : latticeConstant g ≤ (n : ℝ) := by linarith
  have hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n := by
    have h3 : 4 * latticeConstant g / (g.s : ℝ) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hs0] at h3
    linarith
  have hM1 := LongRoadGaugeAgreeAux.markedGauge_agree_ae F hPF p hp hMoment hAtom hμ π L hL hKs m c
    (e := (pairEnds L m c).1) (Or.inl rfl)
  have hM2 := LongRoadGaugeAgreeAux.markedGauge_agree_ae F hPF p hp hMoment hAtom hμ π L hL hKs m c
    (e := (pairEnds L m c).2) (Or.inr rfl)
  filter_upwards [LongRoadExcessAgreeAux.copyWalk_tracking_ae F hPF p hp hMoment hAtom hμ g n π L
    .primary
    (longRoad g n), hM1, hM2] with x hT h1 h2 e he u hu1 hu2
  have he' : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2 := by simpa using he
  have hM : ∀ i : ℤ, e - 3 ≤ i → i ≤ e + 3 →
      markedGauge π (longRoad g n) (completionWorld π L (.offer m c) x) i =
        markedGauge π (longRoad g n) (completionWorld π L .primary x) i := by
    rcases he' with h | h
    · subst h; exact h1
    · subst h; exact h2
  exact LongRoadGaugeAgreeAux.gaugeAt_agree π L hL hK hKs m c x he' hT hM u hu1 hu2

end AhlbergHoffman.Strict.Improvement
