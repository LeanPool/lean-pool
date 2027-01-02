/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.LimitSig
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.CallsSig
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.Core
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.Net
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Boundary
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.EIOpt
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Charges
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.Calls

/-! # Comparison for limits of degrees -/

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy Filter Topology

public instance compareLimit_service : CompareLimit := by
  constructor
  intro B v ι u _ L _ M _ C d D e E x X h H s S β c c₀
    hd tight hx px hh eh visStage visRec visLat visReg hb hc q agree
  have hv := hd.test_flow hx px
  have visEnds := visStage.mono fun _ g => g.2
  have hor : ELimit C h H := ⟨hv.net.compare eh hb hc visEnds q, hh⟩
  have cmp : (D.test X).Compare H S β c₀ := by
    refine compare_limit C.BRep C.bRep_zero (fun a b => a.dist b)
      ?_ ?_ ?_ hc hv.fin hv.net.fin q
    · -- Recover vertical, with charged energy
      intro A hA
      obtain ⟨As, hAs⟩ := hd.flagRec hA
      have ht := hAs.test hx hd.net.base hd.base
      refine ⟨As, ht.rep, ht.ev, ht.lim, ?_⟩
      simp_rw [charge_eq_charges]
      have r := hd.tendsto_s_side (f := fun i (_ : Unit) => As i) (g := fun _ => A)
        (fun _ => hAs) (hx.prodMk_nhds (tendsto_const_nhds (x := fun _ => (1 : ℝ))))
        (px.mono fun _ hi => ⟨hi, fun _ => zero_le_one⟩)
        (tight.test hd.toEINet hx px)
      exact r
    · -- Recover visible
      intro T hT
      exact RankCone.bRep_simpleOn hT visRec (visEnds.mono fun _ g => g.1)
        (visEnds.mono fun _ g => g.2)
        (visStage.mono fun _ g _ _ a b => g.1.supClosed a b)
    · -- Recover horizontal
      intro G hG
      obtain ⟨Gs, g⟩ := hor.flagRec hG
      exact ⟨Gs, g.rep, g.ev, g.lim⟩
  have usc := (hd.good tight).usc_test (ge_of_tendsto hx px)
  refine ⟨hor, cmp, CompareCalls.callsAgree cmp hb hv.fin hor.base usc visLat ?_ ?_⟩
  · -- Horizontal relax dominates vertical
    intro a ha
    obtain ⟨aa, r⟩ := hd.relax.upper ha
    have ev := (agree.and r.ev).mono fun _ hi => hi.1 _ hi.2
    exact ⟨visReg a ha, hh.lower r.rep (ev.mono fun _ g => g.1)
      ((r.test hx).lim.congr' (ev.mono fun _ g => g.2))⟩
  · -- Equality at the top
    exact tendsto_nhds_unique_of_eventuallyEq hv.tendsto_top hor.flow.tendsto_top
      ((agree.and hd.net.base).mono fun _ hi => (hi.1 _ hi.2.top).2)

end OAI.NumberTheory.BSD.RADCOM.Deg
