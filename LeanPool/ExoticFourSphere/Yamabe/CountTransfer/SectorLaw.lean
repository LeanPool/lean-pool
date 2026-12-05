/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Matching
public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Holonomy
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DegreeTransport
public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.ClosedEquations

/-!
# Count Transfer: Sector Law
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section


namespace Yamabe.CountTransfer
open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

open Yamabe.TorusCap.Marking

/-- Closed marked count: select solutions passing the lifted-holonomy
marking; restrict gauge to cap-small. -/
def markedCount (s : CountTransfer) (p : Slope) (t : TorusAngles)
    (B : Bundle (s.filling p) SpinGaugeGroup)
    (v : DiskBundle → SpinGaugeGroup) : Option ℕ :=
  Fredholm.count? (s.equation p) B (gaugeSubgroup (s.glue p).right v)
    (marked p t (s.glue p).right B v (fun _ => True))

/-- Summary of the surgery comparison: at the needed root labels and in
each fixed exterior sector, the closed marked counts are given by one
function satisfying the active/inactive transport laws. -/
def SectorLaw (s : CountTransfer) : Prop :=
  ∀ e, s.Sector e → ∃ d, DegreeTransport d ∧
    ∀ (p : Slope), ∀ t ∈ p.labels, ∀ B v,
      s.Mark p B v → s.AdmitsMatching p t e B v → s.markedCount p t B v = d t

/-- There is a target bundle on the final manifold on which the total
count is defined and equals two. -/
def HasDegreeTwo (s : CountTransfer) : Prop :=
  ∃ B : Bundle (s.filling .new) SpinGaugeGroup,
    B.Regular ⊤ ∧ B.rotationBundle = (s.rotationBundle .new).bundle ∧
      charge (s.orientation .new) B.adjointGaugeBundle = target ∧
    Fredholm.count? (s.equation .new) B Set.univ (fun _ => True) = some 2

end Yamabe.CountTransfer

end

end

end ExoticFourSphere
