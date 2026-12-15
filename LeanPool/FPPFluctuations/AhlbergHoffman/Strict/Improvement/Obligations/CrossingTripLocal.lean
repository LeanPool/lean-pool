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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingTripLocalAux

/-!
# Locality of the signed trip through the canonical crossing

Source: Part V, Lemma 4.1 and Section 4.1 (the signed trip of that lemma), with Part V, Section 4.2
("The signed near trip of
Lemma 4.1 is `I`-measurable since on each road its interval lies within five nominal units of the
cut") and
Part V, (4.5). For an `A`-copy and a `B`-copy whose nominal lines meet at `o`, the signed trip (the
integrand of `networkComparison`:
the signed excess of `cA` from its cut `i` to the crossing vertex plus that of `cB` from the
crossing vertex to its
cut `i'`, `0` when there is no crossing vertex) depends only on the inputs located in the
radius-`11` tubes of the two nominal
segments over the levels between the cut, the crossing parameter `± 1`, and one more unit on each
side. Almost surely in
`(x, y)`, resampling the inputs outside any region `R` that contains these tubes leaves the trip
unchanged. Proof plan (about
300 lines): the canonical vertex and the two excesses are functions of the records of the two walks
on those windows
(`copyWindow_local`, applied to both copies; the vertex search of `crossingVertex` only reads
occurrences with
clocks within `6r < 1` of the crossing parameters). `n ≥ N(g)` as in `copyWindow_local`. Used by
`transverseIncrement_centered`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The signed crossing trip depends only on the inputs in the tubes of its two windows (Part V,
Lemma 4.1 and Sections 4.1 and 4.2).
-/
theorem crossingTrip_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (cA cB : RoadCopy Λ) (o : Plane)
      (i i' : ℤ) (R : Set Plane),
      cA.isB = false → cB.isB = true →
      (∃ t : ℝ, copyNominal g n cA t = o) → (∃ t : ℝ, copyNominal g n cB t = o) →
      {y : Plane | ∃ t ∈ Icc (min (i : ℝ) (copyParameterAt g n cA o - 1) - 1) (max (i : ℝ)
        (copyParameterAt g n cA o + 1) + 1), ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cA t)‖ ≤
        11} ∪
        {y : Plane | ∃ t ∈ Icc (min (i' : ℝ) (copyParameterAt g n cB o - 1) - 1) (max (i' : ℝ)
          (copyParameterAt g n cB o + 1) + 1), ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cB t)‖
          ≤ 11} ⊆ R →
      letI := worldMeasurableSpace π.U Λ
      let trip : World π.U Λ → ℝ := fun w =>
        Option.elim (crossingVertex π cA cB o w) 0 fun k =>
          signedExcess f.h n w.1 (copyWalk π cA w) (copyCut π cA w i) (k.1 : ℝ) +
            signedExcess f.h n w.1 (copyWalk π cB w) (k.2 : ℝ) (copyCut π cB w i')
      ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ), trip (mergeWorld R x y) = trip x := by
  refine ⟨⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩,
    fun n hn π Λ cA cB o i i' R _ _ _ _ hR => ?_⟩
  have hK : latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  filter_upwards [copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π cA,
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π cB] with x hxA hxB
  exact Filter.Eventually.of_forall fun y =>
    CrossingTripLocal.tripValue_mergeWorld_eq hK π cA cB o i i' R hR x y hxA hxB

end AhlbergHoffman.Strict.Improvement
