/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Cigar.TransmissionReference
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.BoundaryGaugeProblem
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCollar
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinEquation

/-!
# Cigar: Transmission Interior
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

open scoped Topology ContDiff
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

/-- The interior problem on the framed disk-bundle cap. -/
abbrev capInteriorProblem (p : Slope) (t : TorusAngles) : InteriorProblem traceAction :=
  collarProblem (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.equation p)

end Yamabe.TorusCap.Cigar

end

end

end ExoticFourSphere
