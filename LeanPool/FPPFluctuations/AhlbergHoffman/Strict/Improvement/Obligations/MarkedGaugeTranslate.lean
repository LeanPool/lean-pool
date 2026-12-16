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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAuxBasic

/-!
# The marked gauge of a translated world (`found:eq-gauge-formula`)

Source: Part V, Section 4.2: "A translation preserves the deterministic offset and commutes with the
product
integration of the other inputs. The translated marked gauge value is consequently the shifted old
value, including at
a change of the prescribed phase." Translate every input of the world by the lattice vector `z` (the
physical
weights and each label's private weights by `Bridge.edgeShift z`, each private array by `U.shift z`;
this is the
inline map `T` below). The marked gauge of a copy `c` in the translated world is the marked gauge,
in the original
world, of the copy whose lattice shift is `c.shift + z` (same type, label and level). The identity
holds for every
world, not only almost surely: the copy walk is the translate of the shifted copy's walk, the
conditioning window moves
with it, and the product law is invariant under `T` (iid weights, `law_shift`). Uses
`Bridge.measurePreserving_edgeShift`
and the invariance of `Measure.infinitePi` under the permutation `U.shift z` of the index set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The marked gauge commutes with lattice translations of the inputs and of the copy (Part V,
Section 4.2).
-/
theorem markedGauge_translate
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (z : ℤ × ℤ) (i : ℤ) (x : World π.U Λ) :
    markedGauge π c
        ((x.1 ∘ ⇑(Bridge.edgeShift z),
          fun ℓ => ((x.2 ℓ).1 ∘ ⇑(π.U.shift z), (x.2 ℓ).2 ∘ ⇑(Bridge.edgeShift z))) : World π.U Λ)
            i =
      markedGauge π ⟨c.isB, c.shift + z, c.label⟩ x i := by
  have hF : (fun y => copyForward π c (worldShift π.U z y) i 100) =
      fun y => copyForward π (c.translate z) y i 100 :=
    funext fun y => copyForward_worldShift π c z y i 100
  have hW : {p : Plane | p - toPlane z ∈ gaugeWindow g n c i} = gaugeWindow g n (c.translate z) i :=
    Set.ext fun p => (mem_gaugeWindow_translate_iff g n c z i p).symm
  have hC := centeredCond_worldShift P F hPF π.U z (gaugeWindow g n c i)
    (fun y => copyForward π c y i 100) x
  rw [hF, hW] at hC
  change anchorOffset π c.isB -
      centeredCond P (gaugeWindow g n c i) (fun y => copyForward π c y i 100) (worldShift π.U z x) =
    anchorOffset π (c.translate z).isB -
      centeredCond P (gaugeWindow g n (c.translate z) i) (fun y => copyForward π (c.translate z) y
        i 100) x
  rw [hC]
  rfl

end AhlbergHoffman.Strict.Improvement
