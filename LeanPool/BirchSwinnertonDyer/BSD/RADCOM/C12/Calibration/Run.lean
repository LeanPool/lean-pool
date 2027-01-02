/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Bake
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Pad
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.ZFacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.BakeProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.ConditionProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Eval.Complete
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.PadProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Recover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.RefineProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Accounts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Calibration.Rigid

/-! Wiring the calibration theorem. -/

namespace OAI.NumberTheory.BSD.RADCOM.C12
open CalBase Filter Topology

private theorem row_lim {G : QGroup} {ι κ : Type 1} (U : Ultrafilter ι) (H : Ultrafilter κ)
    (z : ZSeq G (κ × ι)) :
    Tendsto (fun k => (row k z).lim U) H
      (𝓝 (z.lim (fubiniOn H (fun _ => U) Prod.mk))) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨t,ht,c,h⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [fubiniOn.eventually.mp ((z.tendsto _).eventually_mem ht)] with k hk
  exact h (c.mem_of_tendsto ((row k z).tendsto U) hk)

public instance calibration :
    Calibration := by
  constructor
  intro T _ _ _
    ι κ U H _ _
    _ _ _ _ _ _ _ _ _
    _
    _ _ _ _
    _ _ _
    G _ _
    _ _ _
    M _ _
    _ _ _
    _ _ _
    c _ ν hc
  obtain ⟨P,hP,hpre⟩ := hc.witnesses
  obtain ⟨l,hl,hw⟩ := RefineThm.refine_label hc.good hP
  obtain ⟨d,hd⟩ := ConditionThm.exists_condition hc.good hc.linear hl
  obtain ⟨g,R,x,hg⟩ := CalibrateThm.calibrate (fun _ => Z.s_ne_zero _) (by simp)
    hc.good hl hd hpre hw.wit
  have pad := PadThm.pad hc.good hP hl hw hd hg.accounts
  obtain ⟨p,hp,hv⟩ := SpecializeThm.specialize hd hg pad
    (s' := fun z : ZSeq G (κ × ι) => (z.lim (fubiniOn H (fun _ => U) Prod.mk)).s)
    (r := row (G := G)) (H := H)
    (fun z => Z.continuous_s.continuousAt.tendsto.comp (row_lim U H z))
    (fun _ => Z.s_ne_zero _)
  obtain ⟨e,he,hb⟩ := EvalThm.eval T M hp
  obtain ⟨_,h⟩ := BakeThm.bake ν hv he hb
  exact ⟨_,_,h⟩

end OAI.NumberTheory.BSD.RADCOM.C12
