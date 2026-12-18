/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84JointC
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sTiedFreeRestrictFactor

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Restrict the free lift over C along A_{H'} → C.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3412) read with the factorization `A → A_{H'} → C`. A mixed tied-free
extension over `C` restricts along `A_{H'} → C` to a same-level tied-free extension over
`A_{H'}`. The single-model form of this restriction is `infra_72_tiedFree_restrict_factor`. -/
theorem infra_84_joint_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
 {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hC : General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hfact : SystemArrow.comp B.aAH B.jAH = F.aC) :
    General.IsTiedFreeMixed B.aAH
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      ((⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  have hlev : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hνν' : F.M.μ ≤ B.base.μ := le_of_eq B.hlev'.symm
  have hν'μ : B.base.μ ≤ F.μ := B.hlev'.symm ▸ hlev
  have hι : #ι < F.M.μ := F.hM.symm ▸ hu
  have hidx : #(F.M.bIdx ⊕ ι) < F.M.μ := by
    have : Finite F.M.bIdx :=
      Finite.of_equiv _ (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    have hb : #F.M.bIdx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite _ F.M.hμ) (hb.trans_le (W.eligible_infinite _
      F.M.hμ)) hι
  exact infra_72s_tiedFree_restrict_factor hνν' hν'μ F.aC F.haC B.aAH B.haAH
    B.jAH B.hjAH hfact (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
    (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
      TupleOver K S W F.hμ F.C)
    (Equiv.refl _) hidx hC

end
end AEC
