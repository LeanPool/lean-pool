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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAux

/-!
# The law of the link at phase `aσ` is the law at phase zero (part (a) of `phasesLocality`)

Source: Part V, Lemma 5.1 and Section 5 (Lemma `phases:locality`: "For `φ = 0` its mean is
`m_{k-8000j mod q_s}` … With phase `φ` the index is `k - 8000j - q_sφ mod q_s`";
proof: "Translate by `-jA - φB` and then by an integer multiple of `B`"), Part V, Section 5 and
(5.1) (`q_s ≡ 1 (mod 8000)`, `σ = 1/q_s`, `s = 8000/q_s`). For `s = 8000/q_s`, `n` divisible enough,
phase `φ = aσ` with `0 ≤ a < q_s`: the law of `X_{j,k}` at phase `aσ` equals the law of `X_{0,(k -
8000 j - a) mod q_s}` at phase zero. Proof: translate the world by `z`
with `toPlane z = -n (jA + aσ B)` (a lattice vector for `n` divisible by `q_s` and the denominators
of `v`, `w`: `AdmissibleRoad.period_lattice`) and relabel the walls
(`worldTranslate_measurePreserving` and `worldLaw_map_restrict` for the relabelling `ℓ ↦ ℓ - j` as
an injection `Bool × ℤ → Bool × ℤ`); the marked gauge
commutes with the translation (`markedGauge_translate`), the potential at translated cuts has the
translated law (`anchorMeans`), the row height changes by `-(js + aσ)`, i.e.
by `(8000 j + a)σ`, and an integer number of `B`-periods is absorbed by the unit-period covariance
of the walls (`AdmissibleRoad.covariance`). The measurability needed for `Measure.map` is
`link_measurable`.
Divisibility of `n` and `n ≥ N` are "n divisible enough" (Part V, Section 5). Used by
`phasesLocality`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The law of the link at phase `aσ`, column `j`, row `k` is the law at phase zero, column zero,
row `(k - 8000 j - a) mod q_s` (Part V, Lemma 5.1 and Section 5).
-/
theorem link_law_translate
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∀ (g : RoadGeometry f) (q_s : ℕ), q_s % 8000 = 1 → (g.s : ℝ) = 8000 / (q_s : ℝ) →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
        letI := worldMeasurableSpace π.U (Bool × ℤ)
        ∀ a j k : ℤ, 0 ≤ a → a < (q_s : ℤ) →
          (worldLaw P π.U (Bool × ℤ)).map (link π ((a : ℝ) * rowSpacing g) j k) =
            (worldLaw P π.U (Bool × ℤ)).map (link π 0 0 ((k - 8000 * j - a) % (q_s : ℤ))) := by
  exact LinkLawTranslateAux.link_law_translate_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
