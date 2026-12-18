/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Restrict
public import LeanPool.AbstractElementaryCategoricity.Section6.BoundedProducts

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:429-430
- step: The marginal of b over A_{H'} is the prescribed free extension.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (aec.tex 3412): "the marginal of b over A_{H'} is the prescribed free extension."
Inside `U_{H'}` this is the marked pair at `H'` (`Lemma83Conclusion`). Inside `T` it is `b/C`,
the prescribed extension, restricted along `A_{H'} → C` (`P.TiedAlongGeneral`,
`infra_82_sameGalois_restrict_general`). The same holds in `T'` through `U ≃ U'`. This is the
marginal of the mark, not the joint type of a tuple `u` with a tuple of `A_{H'}`. -/
theorem infra_84_built_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral) {F : Infra84Frame W P}
    (B : Infra84Built F) (hap : General.AmalgamationAt W F.hμ) : Infra84Marg B := by
  have hμle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hpν : (P.assign B.base.hμ B.AH).ν ≤ F.μ := by
    rw [P.assign_level]
    exact B.hlev'.symm ▸ hμle
  have one
      {Tt : W.Object F.μ F.hμ}
      (cT : SystemArrow K S (W.asSystem F.hμ F.C) (W.asSystem F.hμ Tt))
      (hcT : W.permitted (X := F.C) (Y := Tt) cT)
      (val : F.M.bIdx → Occurrence K S (W.asSystem F.hμ Tt))
      (e : F.M.bIdx ≃ (P.assign F.hμ F.C).idx)
      (hb : SameGaloisType
        (⟨F.μ, F.hμ, Tt, cT, hcT, F.M.bIdx, val⟩ : TupleOver K S W F.hμ F.C)
        (P.assign F.hμ F.C) e (Equiv.refl _)) :
      ∃ e1 : F.M.bIdx ≃ (P.assign B.base.hμ B.AH).idx,
        SameGaloisType
          ((⟨F.μ, F.hμ, Tt, cT, hcT, F.M.bIdx, val⟩ : TupleOver K S W F.hμ F.C).restrict
            B.jAH B.hjAH)
          (P.assign B.base.hμ B.AH) e1 (Equiv.refl _) := by
    let bC : TupleOver K S W F.hμ F.C := ⟨F.μ, F.hμ, Tt, cT, hcT, F.M.bIdx, val⟩
    let r1 := (P.assign F.hμ F.C).restrict B.jAH B.hjAH
    have hr1 : r1.ν = F.μ := by
      change (P.assign F.hμ F.C).ν = F.μ
      exact P.assign_level F.hμ F.C
    have hres := infra_79s_sameGalois_restrict B.jAH B.hjAH hb
    obtain ⟨hTied, -⟩ := hTA B.AH F.C B.jAH B.hjAH
    have htrans := infra_79s_trans_at hpack hap hr1 hpν (le_refl F.μ) hTied
      (SameGaloisType.symm hres)
    let eTA := (P.arity B.base.hμ B.AH).trans (P.arity F.hμ F.C).symm
    refine ⟨e.trans eTA.symm, ?_⟩
    exact infra_79s_sameGalois_reindex (SameGaloisType.symm htrans) eTA.symm
      (e.trans eTA.symm) (Equiv.refl _)
      (fun j => Equiv.symm_trans_apply e eTA.symm j)
      (fun j => (Equiv.symm_apply_apply eTA j).symm)
  obtain ⟨e, hb⟩ := F.hb
  obtain ⟨e', hb'⟩ := F.hb'
  have hT := one F.cT F.hcT (fun j => F.uT.mapOcc (F.M.b j)) e hb
  have hT' := one F.cT' F.hcT' (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))) e' hb'
  refine ⟨?_, ?_⟩
  · obtain ⟨e1, h⟩ := hT
    exact ⟨e1, h⟩
  · obtain ⟨e1, h⟩ := hT'
    exact ⟨e1, h⟩

end
end AEC
