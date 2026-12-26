/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Potential

/-!
# The single-window local gauge

Source: Part V, Sections 4.2 and 4.3.

* Anchor means (Part V, Section 4.2): `m_d = E P(X_d^0) - E P(X_A^0)`, where `X_d^0` is the marked
cut at nominal point zero of the
  prepared `d`-rule, in the physical product law. They are computed on the one-label world `Λ =
  Unit`.
* Window (Part V, Section 4.2): for the marked cut at nominal level `i` with nominal point `x`, `U_x
= x + [-40,40]²` in `(A,B)`
  coordinates of scaled space.
* Marked gauge (`found:eq-gauge-formula`, Part V, (4.2)): `ψ_X = m_{d_X} - 𝓒_{U_x} Q_X(0, j)` with
`j = 100` (the paper
  allows any `j ≥ 100` and shows the value does not depend on `j`; the independence is proved
  separately).
* Slope (Part V, Section 4.3): `C_i = Q(i, i+1) - ψ_{i+1} + ψ_i`.
* Interpolation (`found:eq-interpolation`, Part V, (4.7)): at an occurrence `u` with nominal level
`t ∈ [i, i+1)`,
  `ψ(u) = ψ_i + Q(X_i, u) - (t - i) C_i`; a pause at an integer level belongs to the following
  period (Part V, Section 4.3).
* Corrected signed cost on one road (Part V, Sections 4 and 8.1): `C(u, u') = Q(u, u') - ψ(u') +
ψ(u)`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The forward excess `Q_X(0, j)` of a copy from its marked cut at level `i` to the marked cut `j`
periods ahead,
paid in physical weights (Part V, Section 4.2). -/
noncomputable def copyForward (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) (j :
ℕ) : ℝ :=
  forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + j))

/-- `E P(X_d^0)` for the prepared `d`-rule (`d = B` iff `isB`), at its marked cut with nominal point
zero (Part V, Section 4.2).
-/
noncomputable def anchorMean (π : RoadPair P g n) (isB : Bool) : ℝ :=
  letI := worldMeasurableSpace π.U Unit
  ∫ x, (occurrencePotential f.h n x.1 (copyWalk π ⟨isB, 0, ()⟩ x)
    (copyCut π ⟨isB, 0, ()⟩ x 0)).toReal ∂(worldLaw P π.U Unit)

/-- The deterministic constant `m_d = E P(X_d^0) - E P(X_A^0)` (Part V, Section 4.2); `m_A = 0`. -/
noncomputable def anchorOffset (π : RoadPair P g n) (isB : Bool) : ℝ :=
  anchorMean π isB - anchorMean π false

/-- The window `U_x = x + [-40,40]²` in `(A,B)` coordinates about the nominal point `x` of the
marked cut at level
`i` of a copy (Part V, Section 4.2), as a set of microscopic locations. -/
noncomputable def gaugeWindow (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (i : ℤ) : Set Plane :=
  {y | ‖abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c i)‖ ≤ 40}

/-- The marked gauge `ψ_X = m_{d_X} - 𝓒_{U_x} Q_X(0, 100)` at the marked cut of level `i` (Part V,
(4.2)).
-/
noncomputable def markedGauge (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) : ℝ :=
  anchorOffset π c.isB -
    centeredCond P (gaugeWindow g n c i) (fun y => copyForward π c y i 100) x

/-- The corrected period cost `C_i = Q(i, i+1) - ψ_{i+1} + ψ_i` (Part V, Section 4.3). -/
noncomputable def periodSlope (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) : ℝ :=
  copyForward π c x i 1 - markedGauge π c x (i + 1) + markedGauge π c x i

/-- The interpolated gauge `ψ(u) = ψ_i + Q(X_i, u) - (t - i) C_i` at the occurrence coordinate `u`,
with nominal
level `t` and `i = ⌊t⌋` (Part V, (4.7)). -/
noncomputable def gaugeAt (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (u : ℝ) : ℝ :=
  let t := (copyWalk π c x).val.2 u
  markedGauge π c x ⌊t⌋ +
    forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x ⌊t⌋) u -
    (t - ⌊t⌋) * periodSlope π c x ⌊t⌋

/-- The corrected signed cost `C(u, u') = Q(u, u') - ψ(u') + ψ(u)` between two occurrences of one
copy (Part V, Section 4).
-/
noncomputable def correctedCost (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (u u' : ℝ) :
ℝ :=
  signedExcess f.h n x.1 (copyWalk π c x) u u' - gaugeAt π c x u' + gaugeAt π c x u

end AhlbergHoffman.Strict.Improvement
