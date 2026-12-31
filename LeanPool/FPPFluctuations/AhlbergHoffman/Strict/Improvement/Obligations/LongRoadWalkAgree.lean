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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadWalkAgreeAux

/-!
# The walk of `G` near the ends: clock and position (Part V, Section 9.3)

Source: Part V, Section 9.3 ("Within two nominal units of `t` or `u'`, all physical inputs to `G`
and its gauges are in the retained end window and its own strip. They agree there with the primary
completion, which
retains that strip. The other inputs to `G` are its same private coordinates. Thus its paths,
occurrence parameters and own gauges agree in these end neighborhoods"). Part (walk) of
`longRoad_offer_agree`.
Common description: `e ∈ {t, u'}` is one of the two ends of the cut pair `pairEnds L m c`; `u`
ranges over the occurrence coordinates of the primary walk of `G` whose nominal level is within two
units
of `e`; the alternative walk is read at `u + δ_e` with `δ_e = longShift π L (.offer m c) e x`.
Conclusion: the nominal clock and the position `walkPoint` of the walk of `G` in the alternative
completion at `u + δ_e` equal those of the primary walk at `u`.
Proof: the record of a road on a nominal window depends only on the inputs within radius `10` of the
window (`AdmissibleRoad.locality`: the record is measurable in the tube inputs, hence a function of
them);
for `L ≥ L₀` the tube of the window `[e - 3, e + 3]` (radius `10`, in `‖·‖_*`, converted to `(A,B)`
coordinates by the factor `2`) lies in the retained end window `|ξ₁ - e| ≤ L`; there the physical
weights are
retained in both completions (the primary retains `|ξ₂| ≤ 3s/5`, which contains the strip of `G`),
the private copy and array of `G` are the same coordinates (`completionLabel_offer_long`); the
records agree, so the walks agree up to
re-indexation, and the index shift is the difference of the cut coordinates at level `e - 1`
(`longShift`, the first hit of a level inside the window), an integer. Pauses are matched by the
record.
Uniform over the initial direction neighborhoods (Part V, Section 9.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The clock and the position of the walk of `G` near the ends agree in the two completions up to
the index shift (Part V, Section 9.3).
-/
theorem longRoad_walk_agree
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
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
              (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (u +
                  longShift π
                L (.offer m c) e x) = (copyWalk π (longRoad g n) (completionWorld π L .primary
                x)).val.2 u ∧
              walkPoint (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)) (u +
                longShift π L (.offer m c) e x) = walkPoint (copyWalk π (longRoad g n)
                (completionWorld π L .primary x)) u := by
  have _ := hPF
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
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
  refine Filter.Eventually.of_forall fun x e he u hu1 hu2 => ?_
  have he' : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2 := by simpa using he
  exact LongRoadWalkAgreeAux.walk_agree π L (by exact_mod_cast hL) hK hKs m c x he' u hu1 hu2

end AhlbergHoffman.Strict.Improvement
