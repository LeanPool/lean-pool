/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84JointUExt
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTiedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation

/-!
- result: Lemma 8.4, internal lemma
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: the layout tuple is tied-free along A → A_{H'}, the same arrow as the T reading.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "Lemma 7.2 determines its joint type";
aec.tex 2710 "There is a specified actual type p_B over B, called its free lift").
The layout tuple in `U_{H'}` is `IsTiedFreeMixed` along `aAH`. `hTA` is the tied reading
of the prescribed extension, already assumed by `infra_84_built`. The mark is that reading
(`infra_82_mark_tied_general`) once `F.M.μ` is identified with the level of `A_{H'}`;
`infra_84_joint_U_ext` is the extension of `(b, u)`, and `F.ready.mixed` is Lemma 7.2.
It is not the joint with a tuple `z`. -/
theorem infra_84_layout_tiedFree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
 {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι))) :
    General.IsTiedFreeMixed B.aAH
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        TupleOver K S W B.base.hμ B.AH)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  have hext := infra_84_joint_U_ext B u hu
  obtain ⟨e1, hfree⟩ := B.hfree
  suffices key :
      ∀ (κ : Cardinal.{u}) (hκ : κ = B.base.μ) (hκe : κ ∈ W.eligible)
        (X Y UH : W.Object κ hκe)
        (incl : SystemArrow K S (W.asSystem hκe X) (W.asSystem hκe Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (layU : SystemArrow K S (W.asSystem hκe Y) (W.asSystem hκe UH))
        (hlayU : W.permitted (X := Y) (Y := UH) layU)
        (aX : SystemArrow K S (W.asSystem hκe X) (W.asSystem B.base.hμ B.AH))
        (haX : W.permitted (X := X) (Y := B.AH) aX)
        (layA : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem hκe UH))
        (hlayA : W.permitted (X := B.AH) (Y := UH) layA),
        SystemArrow.comp incl layU = SystemArrow.comp aX layA →
        ∀ (b : F.M.bIdx → Occurrence K S (W.asSystem hκe Y))
          (u0 : ι → Occurrence K S (W.asSystem hκe Y))
          (eA : F.M.bIdx ≃ (P.assign hκe X).idx),
          SameGaloisType (asTuple incl hincl b) (P.assign hκe X) eA (Equiv.refl _) →
          SameGaloisType
            (⟨κ, hκe, UH, layA, hlayA, F.M.bIdx, fun j => layU.mapOcc (b j)⟩ :
              TupleOver K S W B.base.hμ B.AH)
            (P.assign B.base.hμ B.AH) e1 (Equiv.refl _) →
          IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
            (asTuple incl hincl (seqJoint b u0)) (Equiv.refl (F.M.bIdx ⊕ ι)) →
          SameGaloisType
            (asTuple incl hincl (seqJoint b u0))
            ((⟨κ, hκe, UH, layA, hlayA, F.M.bIdx ⊕ ι,
                Sum.elim (fun j => layU.mapOcc (b j)) (fun i => layU.mapOcc (u0 i))⟩ :
              TupleOver K S W B.base.hμ B.AH).restrict aX haX)
            (Equiv.refl _) (Equiv.refl _) →
          General.IsTiedFreeMixed aX
            (asTuple incl hincl (seqJoint b u0))
            (⟨κ, hκe, UH, layA, hlayA, F.M.bIdx ⊕ ι,
                Sum.elim (fun j => layU.mapOcc (b j)) (fun i => layU.mapOcc (u0 i))⟩ :
              TupleOver K S W B.base.hμ B.AH)
            (Equiv.refl (F.M.bIdx ⊕ ι)) by
    exact key F.M.μ B.hlev'.symm F.M.hμ F.M.X F.M.Y B.UH F.M.incl F.M.incl_arrow
      B.layU B.hlayU B.aAH B.haAH B.layA B.hlayA B.hglue F.M.b u F.M.realEq F.M.realizes
      hfree hiso hext
  intro κ hκ hκe X Y UH incl hincl layU hlayU aX haX layA hlayA hglue b u0 eA hA hB hiso0 hext0
  subst hκ
  have hp : hκe = B.base.hμ := proof_irrel hκe B.base.hμ
  subst hp
  have hmark := infra_82_mark_tied_general P hTA (le_refl B.base.μ) incl hincl layA hlayA
    aX haX layU hlayU hglue b (fun j => layU.mapOcc (b j)) (Equiv.refl F.M.bIdx) eA hA e1 hB
    (fun i => rfl)
  let q := asTuple incl hincl (seqJoint b u0)
  let qB : TupleOver K S W B.base.hμ B.AH :=
    ⟨B.base.μ, B.base.hμ, UH, layA, hlayA, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => layU.mapOcc (b j)) (fun i => layU.mapOcc (u0 i))⟩
  have hsrc : q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)) = asTuple incl hincl b := by
    unfold TupleOver.marginal
    congr
  have htgt : qB.marginal
      ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))) =
      asTuple layA hlayA (fun j => layU.mapOcc (b j)) := by
    unfold TupleOver.marginal
    congr
  have hmarg' : General.IsTiedFreeMixed aX
      (q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)))
      (qB.marginal ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))))
      (Equiv.refl F.M.bIdx) := by
    cases hsrc
    cases htgt
    exact hmark
  have hbFin : #F.M.bIdx < ℵ₀ := by
    have : Finite F.M.bIdx := Finite.of_equiv (Fin P.n) (eA.trans (P.arity B.base.hμ X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hlen : #q.idx < B.base.μ := by
    change #(F.M.bIdx ⊕ ι) < B.base.μ
    have hι : #ι < B.base.μ := by
      have hιM : #ι < F.ν := hu
      have : F.ν = B.base.μ := F.hM.symm.trans B.hlev'.symm
      exact this ▸ hιM
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ B.base.hμ)
      (hbFin.trans_le (W.eligible_infinite _ B.base.hμ)) hι
  have hmem : B.base.μ ∈ F.T := B.hlev'.symm ▸ (F.hM.symm ▸ F.hνT)
  obtain ⟨wι', Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated hiso0
  exact F.ready.mixed B.base.μ B.base.μ hmem hmem (le_refl _) (max ℵ₀ #q.idx) (le_max_left _ _)
    B.base.hμ B.base.hμ X B.AH aX haX q qB (Equiv.refl _) (Equiv.refl (F.M.bIdx ⊕ ι)) Z
    (le_refl _) (le_max_right _ _) hlen rfl rfl hZ hext0 hmarg'

end
end AEC
