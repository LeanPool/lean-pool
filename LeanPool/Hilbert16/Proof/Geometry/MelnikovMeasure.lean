/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The positive Melnikov edge measure

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–249,
the displayed formula for `dμ_e`; DAG node `D_G06_MelnikovMeasure`.

Use the original `X0`-time orbit and its normalized integrating factor from
`ConnectionData`. The source Euclidean gradient square is the sum of the squared
coordinate derivatives, since the default norm on the existing `Plane` is the sup norm.
The measure is defined directly by Mathlib's density and pushforward constructions.
Its finiteness and its smooth positive interior density are the separate conclusions
of `G06B_EndpointWeights` under that node's hypotheses on `Q`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open Hilbert16Target (Plane)

namespace Hilbert16.Melnikov.ConnectionData

variable {I : Type*} [Fintype I]

/-- The source Melnikov measure on one edge (§2.3, lines 246–249): push forward
`E(t) Q(γ(t))² |∇F(γ(t))|² dt` along the actual reference orbit `γ`.

The vector `Pi.single i 1` is the coordinate unit vector, so the finite sum below is
exactly the Euclidean gradient square. The formula is meaningful for every total `Q`;
the source uses a smooth `Q = ∏_{j ≠ i} F_j`. Smoothness, endpoint zeros and interior
nonvanishing of `Q` are hypotheses of subsequent analytic results, not of this
measure construction. The density is nonnegative, and it may vanish (for example,
when `Q = 0`). No concentration parameter `T`, perturbation parameter `q`, or sampler
polynomial occurs in this definition. -/
def melnikovMeasure (D : Hilbert16.Melnikov.ConnectionData I) (Q : Plane → ℝ) :
    Measure Plane :=
  Measure.map D.gamma ((volume : Measure ℝ).withDensity (fun t ↦
    ENNReal.ofReal (D.integratingFactor t * Q (D.gamma t) ^ 2 *
      ∑ i : Fin 2, (fderiv ℝ D.F (D.gamma t) (Pi.single i 1)) ^ 2)))

end Hilbert16.Melnikov.ConnectionData
