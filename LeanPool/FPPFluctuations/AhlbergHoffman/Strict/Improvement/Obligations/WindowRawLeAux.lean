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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowRawLeAuxAux

/-!
# Pathwise bound of gauges and raw excesses by the auxiliary sum with the deficit

Source: Part V, Section 4.3 ("For a complete period `q = Q(i, i+1)` we therefore have `E|q| ≤ E q +
2 E K_n`. If `q = q₁ + q₂ + q₃` is split at every two
occurrences, then `q₂ ≥ -K_n` and `q₂ ≤ q + 2K_n`. Thus the supremum of absolute raw subinterval
costs is bounded by `|q| + 2K_n` … The same conclusion
holds for a bounded signed trip by addition. For a marked cut, the centered conditional expectation
… Interpolation by Part V, (4.7) gives the same
bound on the windows"). Deterministic and pathwise. Fix copies `S` with windows `[lo c, hi c]`, a
box `{|z_i - a_i| ≤ C₁ n}` and `K(x.1)` the lower deficit of the box (in
`[0, ∞]`). Let `A' x = ∑_{c, i ∈ [⌊lo c⌋, ⌊hi c⌋]} (2|ψ_{c,i}| + |ψ_{c,i+1}| + 2|q_{c,i}| + 2K)`,
`q_{c,i} = copyForward π c x i 1`. If all occurrences of each copy with
level in `[lo c - 1, hi c + 1]` have their walk points in the box, then for all occurrences `u, u'`
of `c ∈ S` with levels in `[lo c, hi c]`:
`|gaugeAt π c x u| ≤ A' x` and `|signedExcess π c x u u'| ≤ A' x`. Proof: split the portion at the
marked cuts into at most one piece per
period; each sub-interval `[a, b]` of the period `i` has `Q(a, b) ≥ -K` (`portionExcess_ge`) and
`Q(a, b) = q_i - Q(cut i, a) - Q(b, cut (i + 1))`, so `|Q(a, b)| ≤ |q_i| + 2K`;
`gaugeAt u = ψ_i + Q(cut i, u) - (t - i) C_i` with `C_i = q_i - ψ_{i+1} + ψ_i`, so `|gaugeAt u| ≤
2|ψ_i| + |ψ_{i+1}| + 2|q_i| + 2K`. Used by `gaugeTail`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Gauges and raw signed excesses on windows are bounded by the auxiliary sum with the lower
deficit (Part V, Section 4.3).
-/
theorem windowRaw_le_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type} (S : Finset
      (RoadCopy Λ))
    (lo hi : RoadCopy Λ → ℝ) (a : Plane) (C₁ : ℝ) :
    let K : Config → ℝ≥0∞ := fun ω =>
      ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
              (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤
                C₁ * (n : ℝ))},
            ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
                (metricGraphPassageTime ω xy.val.1 xy.val.2
              : ℝ))
    let A' : World π.U Λ → ℝ≥0∞ := fun x =>
        ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
          (2 * ENNReal.ofReal |markedGauge π c x i| + ENNReal.ofReal |markedGauge π c x (i + 1)| +
            2 * ENNReal.ofReal |copyForward π c x i 1| + 2 * K x.1)
    ∀ x : World π.U Λ,
      (∀ c ∈ S, ∀ u : ℝ, lo c - 1 ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c + 1 →
        ∀ i : Fin 2, |walkPoint (copyWalk π c x) u i - a i| ≤ C₁ * (n : ℝ)) →
      (∀ c ∈ S, ∀ u : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
        ENNReal.ofReal |gaugeAt π c x u| ≤ A' x) ∧
      (∀ c ∈ S, ∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
        lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
        ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ A' x) := by
  exact WindowRawLeAuxAux.windowRaw_le_aux_main π S lo hi a C₁

end AhlbergHoffman.Strict.Improvement
