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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAux

/-!
# Existence and order of primary nodes

Source: Part V, Section 9.1 ("At each `j` let `c_j` be the local intersection vertex of `G` and
`W_j` from
Lemma 4.1 ... Consecutive `c_j`'s are ordered on `G`") and Part V, Section 9.3 (`b_l`, `b_k`, the
local intersections of `G` with the
walls of the alternative). For `n` large, at a phase `φ = a σ ∈ Φ` (`σ = rowSpacing g = 1/q_s`, `g.s
= 8000/q_s`) and
for `n` divisible enough (Part V, Section 5: so that the rounded wall origins `latticeFloor (n (jA +
φB))` are exact), almost surely
in the master world, for every column `j` the primary node `c_j` exists, the primary `G`-indices of
consecutive nodes
are strictly increasing, and every alternative node `b_j = offerNode m c j` exists (all completions
`offer m c`).
Proof: `crossingVertex_spec` ( the nominal lines of `G` and `W_j` meet at `j A`, so a canonical
common vertex exists
almost surely with both occurrence parameters within `6r` of the crossing parameters; `G` has
nominal parameter exactly
`j` at `j A`, `r = s/1000`, `s < 1/4`) applied in the grid world, transferred to the master world by
`completionWorld_law` for the countably many completions and columns; the order: the clock of `G` at
the
occurrence of `c_j` is within `6r` of `j` and at `c_{j+1}` within `6r` of `j + 1`, `12 r < 1`, the
clock is monotone.
Uses: `crossingVertex_spec`, `completionWorld_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The nodes `c_j` and `b_j` exist almost surely and the `G`-indices of consecutive `c_j` increase
(Part V, Sections 9.1 and 9.3). -/
theorem primaryNode_spec
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (q_s : ℕ) (hq : q_s % 8000 = 1)
    (hg : (g.s : ℝ) = 8000 / (q_s : ℝ)) :
    ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
      letI := worldMeasurableSpace π.U BlockLabel
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
        (∀ j : ℤ, ∃ gj wj gj' wj' : ℤ,
          primaryNode π L ((a : ℝ) * rowSpacing g) j x = some (gj, wj) ∧
          primaryNode π L ((a : ℝ) * rowSpacing g) (j + 1) x = some (gj', wj') ∧ gj < gj') ∧
        (∀ (m : ℤ) (c : Fin 4) (j : ℤ),
          ∃ k : ℤ × ℤ, offerNode π L ((a : ℝ) * rowSpacing g) m c j x = some k) := by
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨N, hN⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q, hqs⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hg
  refine ⟨N, q, ?_⟩
  intro n hn hqn π L a ha
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hgood : ∀ (κ : Completion) (j : ℤ), ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      PrimaryNodeSpecAux.Good π ((a : ℝ) * rowSpacing g) j (completionWorld π L κ x) := by
    intro κ j
    have hmp : MeasurePreserving (completionWorld π L κ) (worldLaw P π.U BlockLabel)
        (worldLaw P π.U (Bool × ℤ)) :=
      completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L κ
    refine hmp.quasiMeasurePreserving.ae ?_
    have hex := hqs n hqn j a
    filter_upwards [hN n hn π (longRoad g n) (wall g n ((a : ℝ) * rowSpacing g) j)
      ((j : ℝ) • directionA g) PrimaryNodeSpecAux.longRoad_isB (PrimaryNodeSpecAux.wall_isB _ _)
      ⟨(j : ℝ), PrimaryNodeSpecAux.longRoad_nominal _⟩
      ⟨-((a : ℝ) * rowSpacing g), PrimaryNodeSpecAux.wall_nominal _ _ hex⟩] with y hy
    exact PrimaryNodeSpecAux.good_of_spec π _ j y hy
  have hprim : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ j : ℤ,
      PrimaryNodeSpecAux.Good π ((a : ℝ) * rowSpacing g) j (completionWorld π L .primary x) :=
    ae_all_iff.2 fun j => hgood .primary j
  have hoffer : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (c : Fin 4) (j : ℤ),
      PrimaryNodeSpecAux.Good π ((a : ℝ) * rowSpacing g) j (completionWorld π L (.offer m c) x) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun c => ae_all_iff.2 fun j => hgood (.offer m c) j
  filter_upwards [hprim, hoffer] with x hx1 hx2
  refine ⟨fun j => ?_, fun m c j => ?_⟩
  · exact PrimaryNodeSpecAux.order_of_good π _ j _ (hx1 j) (hx1 (j + 1))
  · obtain ⟨kA, kB, hv, -⟩ := hx2 m c j
    exact ⟨(kA, kB), hv⟩

end AhlbergHoffman.Strict.Improvement
