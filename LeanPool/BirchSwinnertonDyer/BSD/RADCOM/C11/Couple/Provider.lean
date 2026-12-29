/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Step
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Unary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Binary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.SecService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.Lift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.API
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.XY.Reading
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathFacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.AmpleFacts
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Initial
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Finish
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Upgrade
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.SelMoment
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.FreeBox
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Assign.Main
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.Lift.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.APIPf
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Axis.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.BinaryProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.SecProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Score.ColumnShiftProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.XY.ReadProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.AmpleProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.AmpleFacts.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathFacts.Consequences

/-!
# OpStep provider

Combining unary interpolation with the transverse upgrade and
extension to all words.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC GrAssign

public instance opStepTheorem

:
    OpStepTheorem := by
  constructor
  intro _ u C D
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _
    F _ _ _ _ _ _ β S _ s P w L hu hs hw hp hl
  obtain ⟨A,ha,d⟩ := AssignTheorem.exists_assign hu hs hw hp hl
  have pv n := (hp.valid n).plane
  have law n := (hw.seq.plane.stage n).law
  obtain ⟨Q,minim,norm,c,m⟩ :=
    UnaryService.interp ha.setup_letter hl.coupled.sel_det d
  have comm E : Q.Comm (L.event E) :=
    c _ (fun _ => L.event_commute ..) (ha.keeps_letter E)
  have read : Q.ReadLetter w.cen := by
    refine ⟨hw.cen,hw.scalars_cen,minim,norm,fun p a v hv hz => ?_⟩
    exact (hw.cen.transverse p).reading ha.setup_letter
      (fun _ => comm _) (fun _ => hl.coupled.letter_integral p _)
      (m v hv) (fun _ _ _ ht h =>
        ha.letter_transverse hw hl
          (fun n => (pv n).fine (law n)) (fun n => (pv n).integral_point (law n))
          comm (m v hv) a ht h hz) d minim.reflects hv
  obtain ⟨R,xr,rich⟩ := read.extend
  choose p xp valid int using fun n => (pv n).extend (law n)
  exact ⟨A,p,R,ha.opStep hl xp xr m hw valid int rich⟩

end OAI.NumberTheory.BSD.RADCOM.C11
