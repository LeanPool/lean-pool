/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTiedGeneral

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:401-419
- step: The marginal of b over C is the mixed free lift of b/A.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3405 "b/C and b′/C are the prescribed free
extensions"). `Infra84Frame.hb` is only `SameGaloisType` with `P.assign` of `C`.
`StationaryPrescription.along` is the untied `IsFreeLift` of the assignment, which does not
give `General.IsTiedFreeMixed`. The tied reading is `P.TiedAlongGeneral` (aec.tex 3303 "for
every arrow X → X', including an arrow between eligible levels, p_{X'} is the free extension
of p_X"), already a hypothesis of `lemma_8_4`. With `MarkedPair.realizes` and the commuting
square `hsq`, `infra_82_mark_tied_general` is the marginal. No new mixed-transport stub. -/
theorem infra_84_joint_C_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hTA : P.TiedAlongGeneral) (F : Infra84Frame W P) :
    General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx) := by
  obtain ⟨e, hb⟩ := F.hb
  have hle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  exact infra_82_mark_tied_general P hTA hle F.M.incl F.M.incl_arrow F.cT F.hcT F.aC F.haC
    F.uT F.huT F.hsq F.M.b (fun j => F.uT.mapOcc (F.M.b j)) (Equiv.refl _) F.M.realEq
    F.M.realizes e hb (fun i => by simp only [Equiv.refl_apply])


end
end AEC
