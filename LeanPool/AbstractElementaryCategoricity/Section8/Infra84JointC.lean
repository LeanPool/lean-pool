/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84JointCMarg
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralLemma7Part2Mixed
public import LeanPool.AbstractElementaryCategoricity.Section7.InfraGaloisTransportPermitted
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:428-446
- step: Inside T, the joint with the mark is the mixed free lift over C.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- interpretation (aec.tex 3405 "b/C and b'/C are the prescribed free extensions", and
3412 "each bounded tuple of U, together with b, is isolated over A"). `F.ready.mixed` is
Lemma 7.2 at the ready levels. The extension along `uT` is the host transport, and `hsq`
rewrites `M.incl ≫ uT` to `aC ≫ cT` by `congrArg` on the whole inclusion. The marginal
hypothesis is the mark. -/
theorem infra_84_joint_C {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
 {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hpack : IsWorkingPackage W) {F : Infra84Frame W P} (_B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hmarg : General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx)) :
    General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  obtain ⟨wι, Ziso, hfrag⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
  let q := asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let qB : TupleOver K S W F.hμ F.C :=
    ⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩
  have hExt : SameGaloisType q (qB.restrict F.aC F.haC)
      (Equiv.refl _) (Equiv.refl _) := by
    have htr := infra_galois_transport_permitted F.M.incl F.M.incl_arrow F.uT F.huT
      (seqJoint F.M.b u)
    rcases htr with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, ?_, ?_⟩
    · intro v
      have hc' := hc v
      exact hc'.trans (congrArg (fun emb => (f2.onVertex v).comp emb)
        (congrArg (fun g => g.onVertex v) F.hsq))
    · intro i
      have hv' := hv i
      have hval : (⟨(seqJoint F.M.b u i).1,
          F.uT.onVertex (seqJoint F.M.b u i).1 (seqJoint F.M.b u i).2⟩ :
          Occurrence K S (W.asSystem F.hμ F.Tt)) = qB.val i := by
        cases i with
        | inl j =>
          simp [qB, seqJoint, SystemArrow.mapOcc]
          rfl
        | inr k =>
          simp [qB, seqJoint, SystemArrow.mapOcc]
          rfl
      let φ (x : Occurrence K S (W.asSystem F.hμ F.Tt)) :
          Occurrence K S (W.asSystem hρ top) :=
        ⟨x.1, f2.onVertex x.1 x.2⟩
      exact hv'.trans (congrArg φ hval)
  have hbFin : #F.M.bIdx < ℵ₀ := by
    have : Finite F.M.bIdx :=
      Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hι : #ι < F.M.μ := F.hM.symm ▸ hu
  have hlen : #q.idx < F.M.μ := by
    change #(F.M.bIdx ⊕ ι) < F.M.μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
      (hbFin.trans_le (W.eligible_infinite _ F.M.hμ)) hι
  have hmem : F.M.μ ∈ F.T := F.hM.symm ▸ F.hνT
  have hle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have h72 := F.ready.mixed F.M.μ F.μ hmem F.hμT hle
    (max ℵ₀ #q.idx) (le_max_left _ _)
  have hsrc : q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)) =
      asTuple F.M.incl F.M.incl_arrow F.M.b := by
    unfold TupleOver.marginal
    congr
  have htgt : qB.marginal ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))) =
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        TupleOver K S W F.hμ F.C) := by
    unfold TupleOver.marginal
    congr
  have hmarg' : General.IsTiedFreeMixed F.aC
      (q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)))
      (qB.marginal ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))))
      (Equiv.refl F.M.bIdx) := by
    cases hsrc
    cases htgt
    exact hmarg
  exact h72 F.M.hμ F.hμ F.M.X F.C F.aC F.haC q qB (Equiv.refl _)
    (Equiv.refl (F.M.bIdx ⊕ ι)) Ziso hle (le_max_right _ _) hlen rfl rfl
    hfrag hExt hmarg'


end
end AEC
