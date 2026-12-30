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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux

/-!
# Locality of the walk of a prepared copy on a window of nominal levels

Source: Part V, Section 4.2 ("For a variable supported in `N`, conditioning on `I` integrates
exactly the coordinates outside
`I ∩ N`"; the near trip and the forward costs are `I`-measurable), Part V, (4.5) ("on each road its
interval lies
within five nominal units of the cut, with at most 21 more units of input padding"), Part V, Section
4.3 ("It is local because the road
windows and their gauges are local") and the locality clause of Part V, Definition 3.2 (radius-ten
tube). Almost surely
in `(x, y)`, replacing the inputs of `x` located outside the radius-`11` tube (in the oblique norm,
scaled coordinates) of the
nominal segment of a copy over the levels `[lo - 1, hi + 1]` by those of an independent world `y`
changes neither (1) the
forward excess `copyForward π c · i j` for integers `i` and naturals `j` with `lo ≤ i ≤ i + j ≤ hi`,
nor (2) the set of
triples `(walkPoint, nominal level, forwardExcess from the first cut of the integer part of the
level)` over the occurrences of
the copy whose level lies in `[lo, hi]` (index-free: the absolute occurrence indices need not
agree). `n ≥ N(g)` makes the
midpoints of the edges meeting the radius-ten tube lie in the radius-eleven tube (`K_lat/n ≤ 1`).
Proof plan (about 350
lines): measurability of `roadRecord` in the tube inputs (`AdmissibleRoad.locality`), tracking of
the merged world and of
`x` (`copyWalk_tracking`, with `mergeWorld_measurePreserving`) so that every edge of the record pays
its
physical weight located in the tube, and translation of the locations by `c.shift`. The statement is
an almost-sure one
because tracking holds only almost surely. Used by `centeredCond_congr` for
`markedGauge_increment_transverse`,
by `sameRoad_increment_far` and by `windowQuantities_local`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The forward costs and the occurrences of a prepared copy over a window of levels depend only on
the inputs in its
tube (Part V, Sections 4.2 and 4.3). -/
theorem copyWindow_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (c : RoadCopy Λ) (lo hi : ℝ),
      letI := worldMeasurableSpace π.U Λ
      let triples : World π.U Λ → Set (Plane × ℝ × ℝ) := fun w =>
        {q | ∃ u : ℝ, lo ≤ (copyWalk π c w).val.2 u ∧ (copyWalk π c w).val.2 u ≤ hi ∧
          q = (walkPoint (copyWalk π c w) u, (copyWalk π c w).val.2 u,
            forwardExcess f.h n w.1 (copyWalk π c w) (copyCut π c w ⌊(copyWalk π c w).val.2 u⌋) u)}
      ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ᵐ y ∂(worldLaw P π.U Λ),
        (∀ (i : ℤ) (j : ℕ), lo ≤ (i : ℝ) → (i : ℝ) + j ≤ hi →
          copyForward π c
            (mergeWorld {y : Plane | ∃ t ∈ Icc (lo - 1) (hi + 1), ‖g.frame ((1 / (n : ℝ)) • y -
            copyNominal g n c t)‖ ≤ 11} x y) i j = copyForward π c x i j) ∧
        triples (mergeWorld {y : Plane | ∃ t ∈ Icc (lo - 1) (hi + 1), ‖g.frame ((1 / (n : ℝ)) • y -
        copyNominal g n c t)‖ ≤ 11} x y) = triples x := by
  refine ⟨⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, fun n hn π Λ c lo hi => ?_⟩
  have hK : latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  filter_upwards [copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c] with x hx
  exact Filter.Eventually.of_forall fun y =>
    CopyWindowLocal.copyWindow_local_of_tracking hK π c lo hi x y hx

end AhlbergHoffman.Strict.Improvement
