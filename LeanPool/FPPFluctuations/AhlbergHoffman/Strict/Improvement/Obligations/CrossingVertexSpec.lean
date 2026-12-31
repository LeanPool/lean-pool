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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExists
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonVertexOfPoint

/-!
# Existence of the common vertex of two crossing copies (Part V, Lemma 4.1; assembly)

Source: Part V, Lemma 4.1 and Section 4.1 (first two sentences of the statement and the first half
of the proof). For `n` large
(`n ≥ K_lat / r` in the paper; here `n ≥ N` with `N` depending on the geometry only), an `A`-copy
and a `B`-copy of the
two roads whose nominal lines meet at `o` have, almost surely, a canonical common vertex
(`crossingVertex ≠ none`),
and the two occurrence parameters of that vertex are within `6r` of the nominal crossing parameters.
The labels of the
two copies are arbitrary (the argument is a tracking and planar-separation argument for each road
separately).
This theorem is the assembly (about 300 lines). Take `N` with `K_lat / r ≤ N`. For almost every
world
the two copy walks track their nominal lines (`copyWalk_tracking`); `copyParameterAt` equals the
parameter `t`
with `copyNominal t = o` (coordinates of `t • A` and `t • B` in the basis `(A, B)`);
`commonPoint_exists` gives a common
point of the two polygonal curves within `2r` of `o`, and `commonVertex_of_commonPoint` a common
vertex occurrence
pair `(kA, kB)` with parameters within `6r`. The sets `{k | okA k}` and `{k | okB kA k}` of
`crossingVertex` are then nonempty and bounded
below (the clock is proper), so their infima are least elements which satisfy the same two
conditions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Almost surely the canonical common vertex of transverse copies exists, with occurrence
parameters within
`6r` of the crossing parameters (Part V, Lemma 4.1 and Section 4.1). -/
theorem crossingVertex_spec
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (cA cB : RoadCopy Λ) (o : Plane),
      cA.isB = false → cB.isB = true →
      (∃ t : ℝ, copyNominal g n cA t = o) → (∃ t : ℝ, copyNominal g n cB t = o) →
      letI := worldMeasurableSpace π.U Λ
      ∀ᵐ x ∂(worldLaw P π.U Λ), ∃ kA kB : ℤ,
        crossingVertex π cA cB o x = some (kA, kB) ∧
        (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
        |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
        |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (latticeConstant g / ((g.s : ℝ) / 1000))
  refine ⟨⟨M + 1, Nat.succ_pos M⟩, ?_⟩
  intro n hn π Λ cA cB o hcA hcB hoA hoB
  let := worldMeasurableSpace π.U Λ
  have hn' : latticeConstant g / ((g.s : ℝ) / 1000) ≤ (n : ℝ) := by
    have hMn : M + 1 ≤ (n : ℕ) := hn
    exact hM.trans (by exact_mod_cast (Nat.le_succ M).trans hMn)
  obtain ⟨tA, htA⟩ := hoA
  obtain ⟨tB, htB⟩ := hoB
  have hparamA : copyParameterAt g n cA o = tA := by
    rw [← htA]
    exact CrossingVertexSpecAux.parameter_nominal cA tA
  have hparamB : copyParameterAt g n cB o = tB := by
    rw [← htB]
    exact CrossingVertexSpecAux.parameter_nominal cB tB
  have hlineA : o = (1 / (n : ℝ)) • toPlane cA.shift + tA • directionA g := by
    simpa only [copyNominal, copyDirection, hcA, Bool.cond_false] using htA.symm
  have hlineB : o = (1 / (n : ℝ)) • toPlane cB.shift + tB • directionB g := by
    simpa only [copyNominal, copyDirection, hcB, Bool.cond_true] using htB.symm
  filter_upwards [copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π cA,
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π cB] with x hxA hxB
  simp only [copyDirection, hcA, Bool.cond_false] at hxA
  simp only [copyDirection, hcB, Bool.cond_true] at hxB
  obtain ⟨u, u', hu, hclose⟩ := commonPoint_exists f g n
    (copyWalk π cA x) (copyWalk π cB x) cA.shift cB.shift tA tB o hlineA hlineB hxA hxB
  obtain ⟨kA, kB, heq, hkA, hkB⟩ := commonVertex_of_commonPoint f g n hn'
    (copyWalk π cA x) (copyWalk π cB x) cA.shift cB.shift tA tB o hlineA hlineB
    hxA hxB u u' hu hclose
  apply CrossingVertexSpecAux.canonical_spec π cA cB o x
  exact ⟨kA, kB, heq, hparamA ▸ hkA, hparamB ▸ hkB⟩

end AhlbergHoffman.Strict.Improvement
