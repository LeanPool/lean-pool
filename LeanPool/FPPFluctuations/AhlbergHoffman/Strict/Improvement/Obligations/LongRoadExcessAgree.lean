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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadExcessAgreeAux

/-!
# The forward excess of `G` near the ends (Part V, Section 9.3)

Source: Part V, Section 9.3 ("The short portions of `G` use physical weights in both completions").
Part (forward excess) of `longRoad_offer_agree`.
Common description: `e ∈ {t, u'}` is one of the two ends of the cut pair `pairEnds L m c`; `u`
ranges over the occurrence coordinates of the primary walk of `G` whose nominal level is within two
units
of `e`; the alternative walk is read at `u + δ_e` with `δ_e = longShift π L (.offer m c) e x`.
Conclusion: for occurrence coordinates `u ≤ u'` of the primary walk with `u'` also at nominal level
at most `e + 2`, the forward excess of `G` between `u + δ_e` and `u' + δ_e` in the alternative
completion (weights
`(completionWorld … (.offer m c) x).1`) equals the forward excess between `u` and `u'` in the
primary completion.
Proof: `forwardExcess` is the fractional occurrence cost minus the tilted displacement; the
displacement agrees by `longRoad_walk_agree` (`walkPoint`); the occurrences between `u` and `u'` are
the same edges (the same
local walk up to re-indexation, `longRoad_walk_agree`) and every traversed edge lies in the strip of
`G` (`prepare_tracking`) inside the retained end window, where the weights of both completions are
the physical ones
(the primary retains `|ξ₂| ≤ 3s/5`, the alternative the end windows).
Uniform over the initial direction neighborhoods (Part V, Section 9.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The forward excess of `G` near the ends agrees in the two completions up to the index shift
(Part V, Section 9.3).
-/
theorem longRoad_excess_agree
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
              ∀ u' : ℝ, u ≤ u' →
                (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u' ≤ (e : ℝ) +
                    2 →
                forwardExcess f.h n (completionWorld π L (.offer m c) x).1 (copyWalk π (longRoad g
                  n) (completionWorld π L (.offer m c) x)) (u + longShift π L (.offer m c) e x) (u'
                  + longShift π L (.offer m c) e x) =
                  forwardExcess f.h n (completionWorld π L .primary x).1 (copyWalk π (longRoad g n)
                    (completionWorld π L .primary x)) u u' := by
  refine ⟨1, one_pos, 17, fun L hL g _ => ?_⟩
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
  refine (LongRoadExcessAgreeAux.copyWalk_tracking_ae F hPF p hp hMoment hAtom hμ g n π L .primary
    (longRoad g n)).mono fun x hx e he u hu1 _ u' huu' hu'2 => ?_
  have he' : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2 := by simpa using he
  exact LongRoadExcessAgreeAux.excess_agree π L (by exact_mod_cast hL) hK m c x he' hx hKs u hu1 u'
    huu' hu'2

end AhlbergHoffman.Strict.Improvement
