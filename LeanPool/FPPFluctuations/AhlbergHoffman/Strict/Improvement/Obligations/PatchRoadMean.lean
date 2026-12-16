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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.EmptyPrivateField
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PatchGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PatchRoadMeanAux

/-!
# Mean cost of a patched road

Source: Part V, Section 3.3. Fix a road geometry `g` and `K₀ ≥ 1`. For `δ = 1/m`, `m` large enough
that
`(K₀ + 1) K_lat δ max_{d=A,B} |d|₁ < r/2` (`r = s/1000`), and `n` divisible by a fixed `q` (so that
`n δ A`, `n δ B` are
lattice vectors `z_A`, `z_B`), join each `k δ d` to `(k+1) δ d` (scaled space) by the translate of
the first raw minimizer
`boundedMinimizer ω 0 z_d (K₀ |z_d|₁)` of Proposition 2.3, giving each edge occurrence an equal
share of the patch's
nominal interval. The resulting rule is a measurable, covariant, local admissible `d`-road (integer
cuts are the patch
junctions), ignoring its private field, so the two roads form a pair `π` (for instance on an empty
private field).
One period is `m` patches, each of mean cost `E C_{z_d} = E boundedMinimum ω 0 z_d (K₀|z_d|₁)`
(translation invariance of
`P`) and displacement `z_d`, whence `E Q_n(γ_d[0,1]) = m (E C_{z_d} - λ_n h(z_d))` exactly (`m z_d =
n d`,
`h` linear). `E C_{z_d}` is finite (`C_z` is at most the cost of a coordinate path). The existential
`∃ π` hides the field.
`K₀` is taken from `proxy_path` when the result is applied in `initialization`.
Split (the unsplit estimate was 600–900 lines): the proof is the assembly, for `d = A, B` and the
empty private field, of
`patch_geometry` ( choice of `m`, `q`, `z_A`, `z_B` and the tracking distances),
`boundedMinimizer_local` (
the first minimizer is a measurable selection depending only on the weights in the ball, with
`walkCost` equal to
`boundedMinimum`), `boundedMinimum_lt_top` ( finite mean, giving `hint` and the finiteness
conclusions) and
`concatRoad`, `boundedMinimizer_local`, `patch_geometry`, `boundedMinimum_lt_top` (`concatRoad`: any
such selection concatenates to an `AdmissibleRoad` with period mean
`m (E walkCost(γ) - tilt n · h(z))`, itself assembled from
`concatRule_exists`–`concatRule_periodCost_integrable`). What remains here is the bookkeeping: the
inequalities `|z|₁ ≤ K₀ |z|₁` and `r = s/1000 ≤ 10`, `m z_d = n d` from `z_d = (n/m) d`, the
`RoadPair` structure, and the
identification `∫ walkCost(γ) = (∫⁻ boundedMinimum).toReal`; about 250 lines.
Uses: `concatRoad`, `boundedMinimum_lt_top`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Patch roads with exactly prescribed mean period excess (proof of Proposition 3.4, Part V,
Section 3.3).
-/
theorem patchRoad_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ q : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) →
      ∃ π : RoadPair P g n, ∃ zA zB : ℤ × ℤ,
        toPlane zA = ((n : ℝ) / m) • directionA g ∧ toPlane zB = ((n : ℝ) / m) • directionB g ∧
        ∫⁻ ω, boundedMinimum ω 0 zA (K₀ * (zA.1.natAbs + zA.2.natAbs)) ∂P < ∞ ∧
        ∫⁻ ω, boundedMinimum ω 0 zB (K₀ * (zB.1.natAbs + zB.2.natAbs)) ∂P < ∞ ∧
        periodMean f.h π.roadA =
          m * ((∫⁻ ω, boundedMinimum ω 0 zA (K₀ * (zA.1.natAbs + zA.2.natAbs)) ∂P).toReal -
            tilt n * f.h (toPlane zA)) ∧
        periodMean f.h π.roadB =
          m * ((∫⁻ ω, boundedMinimum ω 0 zB (K₀ * (zB.1.natAbs + zB.2.natAbs)) ∂P).toReal -
            tilt n * f.h (toPlane zB)) := by
  obtain ⟨m, hm, q, hq⟩ := patch_geometry f g K₀
  refine ⟨m, hm, q, fun n hn => ?_⟩
  obtain ⟨zA, zB, hzA, hzB, hA, hB, hballA, hballB⟩ := hq n hn
  have hr : (g.s : ℝ) / 1000 ≤ 10 := by
    have h1 : ((g.s : ℚ) : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.2 g.s_lt
    have h2 : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
    linarith
  obtain ⟨hfinA, RA, hRA⟩ := PatchRoadMeanAux.road_of_patch P F hPF p hp hMoment hAtom μ hμ n
    g.frame
    (directionA g) ((g.s : ℝ) / 1000) hr Roads.emptyPrivateField m hm K₀ hK₀ zA hzA hA hballA
  obtain ⟨hfinB, RB, hRB⟩ := PatchRoadMeanAux.road_of_patch P F hPF p hp hMoment hAtom μ hμ n
    g.frame
    (directionB g) ((g.s : ℝ) / 1000) hr Roads.emptyPrivateField m hm K₀ hK₀ zB hzB hB hballB
  exact ⟨⟨Roads.emptyPrivateField, RA, RB⟩, zA, zB, hA, hB, hfinA, hfinB, hRA f.h, hRB f.h⟩

end AhlbergHoffman.Strict.Improvement
