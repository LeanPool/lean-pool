/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.TraceDecomposition
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.ComplexAdjoint.CubicData

/-! Boundary predicates on absolute (not centered) traces. -/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole

/-- Admissible exterior-test trace. Hard modes only positive.
The soft cubic sign controls the Dirac flux. -/
structure Supported (t : TorusAngles) (u : TangentialTrace) : Prop where
  n_zero : TangentialTrace.negativeProjection t (u - referenceTrace t) = 0
  l_zero : TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0
  x_zero : TangentialTrace.axialProjection t (u - referenceTrace t) = 0
  cubic : 0 ≤ lowModeCubic (TangentialTrace.transverseProjection t (u - referenceTrace t))
    (TangentialTrace.spinorProjection t (u - referenceTrace t))

/-- Sewing exterior (`u`) to cap (`v`), with contraction across a break.
Intended for nonresonant centers (i.e. no soft spinor) and `h ∈ [0,1]`.
Opposite powers 1 and 2 on z and x ensure exact cancellation of
the soft gauge cubic in the jump of Chern-Simons. -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
structure Transmission (t : TorusAngles) (h : ℝ) (u v : TangentialTrace) : Prop where
  l_zero : TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0
  cap_l_zero : TangentialTrace.longitudinalProjection t (v - referenceTrace t) = 0
  p : TangentialTrace.positiveProjection t (v - referenceTrace t)
    = h • TangentialTrace.positiveProjection t (u - referenceTrace t)
  n : TangentialTrace.negativeProjection t (u - referenceTrace t)
    = h • TangentialTrace.negativeProjection t (v - referenceTrace t)
  z : TangentialTrace.transverseProjection t (v - referenceTrace t)
    = h • TangentialTrace.transverseProjection t (u - referenceTrace t)
  x : TangentialTrace.axialProjection t (u - referenceTrace t) = h^2 •
    TangentialTrace.axialProjection t (v - referenceTrace t)

end Yamabe.TorusCap

end

end ExoticFourSphere
