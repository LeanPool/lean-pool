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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CostBoundsAux

/-!
# The cost bounds (Part V, Lemma 4.3; assembly)

Source: Part V, Lemma 4.3 and Section 4.3. Fix at most `m` copies `S` and, for each, a window `[lo
c, hi c]` of nominal levels of
length at most `L` whose nominal points lie within `ρ` (in `(A,B)` coordinates) of a deterministic
cell centre `o`
(scaled space). There is a nonnegative local random variable `U` with `E U ≤ C_{m,L,ρ} β` bounding,
almost surely,
(1) the absolute corrected signed cost `|C(u,u')|` between any two occurrences of one copy of `S` in
its window, and
(2) the gauge difference `|ψ_c(u) - ψ_{c'}(u')|` of any two copies of `S` at occurrences in their
windows with a common
physical point (switches at a common physical vertex: the potentials cancel). Locality: `U` depends
only on the inputs
located in the deterministic region `I = {y | ‖abCoord ((1/n) y - o)‖ ≤ R}` (here `R = ρ + 60`,
geometry and `s` free): in the
statement `U (mergeWorld I x y) = U x` for all worlds.
This theorem is the assembly (about 200 lines). Drop the copies with an empty window. Let `A` be the
auxiliary sum of
`windowQuantities_le_aux`, measurable by `copyQuantities_measurable` and with `∫⁻ A ≤ C β` by
`windowAux_mean`. Take the
family `z` of the quantities `|correctedCost|` and `|gaugeAt c - gaugeAt c'|` (indicator of equal
walk points) indexed by `(c, c', v, v')`, the offsets from the first cut of each window
(absolute occurrence indices are converted to offsets `u = copyCut π c x ⌊lo c⌋ + v`); it is almost
surely `≤ A` (`windowQuantities_le_aux`) and, since `I` contains the tubes over `[lo - 1, hi + 2]`
and the gauge windows of the marked levels `[⌊lo⌋, ⌊hi⌋ + 1]` (coordinates: `ρ + 3 + 15 < R`, `ρ + 2
+ 40 < R`), almost surely unchanged under resampling outside `I`
(`windowQuantities_local`: `correctedCost = signedExcess - gaugeAt + gaugeAt`). Then `U := ∫⁻ A
(mergeWorld I x y) dy` of `localMajorant_of_le` is measurable, exactly `I`-local,
has `∫⁻ U = ∫⁻ A`, and majorizes the family almost surely. Sums with a bounded number of switches
are bounded by a fixed multiple of `U` (triangle inequality).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A local variable with mean `O(β)` bounds corrected costs in windows and gauge differences at
common vertices
(Part V, Lemma 4.3 and Section 4.3). Uniform over the initial direction neighborhoods (Part V,
  Sections 3.2, 4 and 7): the locality radius `R` is also uniform in `s` (Part V, Sections 7 and
  9.2);
the constant `C` may depend on `s`; neither depends on the geometry, the local variable `U` does. -/
theorem costBounds
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m : ℕ) (L ρ : ℝ), ∃ R : ℝ, 0 < R ∧ ∀ s : ℚ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (S : Finset (RoadCopy Λ)) (o : Plane) (lo hi : RoadCopy Λ → ℝ),
      S.card ≤ m →
      (∀ c ∈ S, hi c - lo c ≤ L ∧
        ∀ t ∈ Icc (lo c) (hi c), ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ) →
      letI := worldMeasurableSpace π.U Λ
      ∃ U : World π.U Λ → ℝ≥0∞, Measurable U ∧
        (∀ x y, U (mergeWorld {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R} x y) = U x) ∧
        ∫⁻ x, U x ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C * π.value) ∧
        ∀ᵐ x ∂(worldLaw P π.U Λ),
          (∀ c ∈ S, ∀ u u' : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
            ENNReal.ofReal |correctedCost π c x u u'| ≤ U x) ∧
          (∀ c ∈ S, ∀ c' ∈ S, ∀ u u' : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            lo c' ≤ (copyWalk π c' x).val.2 u' → (copyWalk π c' x).val.2 u' ≤ hi c' →
            walkPoint (copyWalk π c x) u = walkPoint (copyWalk π c' x) u' →
            ENNReal.ofReal |gaugeAt π c x u - gaugeAt π c' x u'| ≤ U x) := by
  exact CostBoundsAux.costBounds_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
