/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting

/-!
- result: Lemma 8.4, internal lemma
- source: source/openai-tex/build/sections/07-isolation.tex:11-12
- step: the T reading, hosted at the larger level, has a section at the level of A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 2802 "A type over an object at a smaller eligible
level is computed in a section of that level"; aec.tex 2916 "The type tp(w/A) is a small-level
type, computed by taking a level-ν section containing A and w"). The reading of `(b, u)` in
`Tt` over `A_{H'}` is hosted at `F.μ`. `infra_79s_tuple_section` supplies a host at the level
of `A_{H'}` (`F.M.μ` by `B.hlev'`). The section arrow into `Tt`, against the identity on `Tt`,
is the Galois witness. The arrow is returned so a same-level amalgam can be pushed into `Tt`
by Corollary 6.7.
The second conjunct is the `T'` reading through `iso`. Not the joint with a tuple `z`. -/
theorem infra_84_T_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
 {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (_hu : #ι < F.ν) :
    let qT :=
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH
    let qT' :=
      (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
          Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
            (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
        TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH
    ∃ (hostS hostS' : W.Object B.base.μ B.base.hμ)
      (incl : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem B.base.hμ hostS))
      (incl' : SystemArrow K S (W.asSystem B.base.hμ B.AH) (W.asSystem B.base.hμ hostS'))
      (hincl : W.permitted (X := B.AH) (Y := hostS) incl)
      (hincl' : W.permitted (X := B.AH) (Y := hostS') incl')
      (jS : SystemArrow K S (W.asSystem B.base.hμ hostS) (W.asSystem F.hμ F.Tt))
      (jS' : SystemArrow K S (W.asSystem B.base.hμ hostS') (W.asSystem F.hμ F.Tt'))
      (_hjS : W.permitted (X := hostS) (Y := F.Tt) jS)
      (_hjS' : W.permitted (X := hostS') (Y := F.Tt') jS')
      (val : (F.M.bIdx ⊕ ι) → Occurrence K S (W.asSystem B.base.hμ hostS))
      (val' : (F.M.bIdx ⊕ ι) → Occurrence K S (W.asSystem B.base.hμ hostS')),
      SystemArrow.comp incl jS = qT.incl ∧
      SystemArrow.comp incl' jS' = qT'.incl ∧
      (∀ i, jS.mapOcc (val i) = qT.val i) ∧
      (∀ i, jS'.mapOcc (val' i) = qT'.val i) ∧
      SameGaloisType qT
        (⟨B.base.μ, B.base.hμ, hostS, incl, hincl, F.M.bIdx ⊕ ι, val⟩ :
          TupleOver K S W B.base.hμ B.AH)
        (Equiv.refl (F.M.bIdx ⊕ ι)) (Equiv.refl (F.M.bIdx ⊕ ι)) ∧
      SameGaloisType qT'
        (⟨B.base.μ, B.base.hμ, hostS', incl', hincl', F.M.bIdx ⊕ ι, val'⟩ :
          TupleOver K S W B.base.hμ B.AH)
        (Equiv.refl (F.M.bIdx ⊕ ι)) (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  have hlev : B.base.μ = F.ν := B.hlev'.trans F.hM
  have hle : B.base.μ ≤ F.μ := le_of_lt (hlev.symm ▸ F.hνμ)
  have hidx : #(F.M.bIdx ⊕ ι) ≤ B.base.μ := by
    have hbFin : #F.M.bIdx < ℵ₀ := by
      have : Finite F.M.bIdx :=
        Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
      exact Cardinal.lt_aleph0_of_finite _
    have hι : #ι < B.base.μ := hlev.symm ▸ _hu
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_lt_of_lt (W.eligible_infinite _ B.base.hμ)
      (lt_of_lt_of_le hbFin (W.eligible_infinite _ B.base.hμ)) hι).le
  let qT :=
    (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
      TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH
  let qT' :=
    (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
          (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
      TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH
  have hidxT : #qT.idx ≤ B.base.μ := by
    change #(F.M.bIdx ⊕ ι) ≤ B.base.μ
    exact hidx
  have hidxT' : #qT'.idx ≤ B.base.μ := by
    change #(F.M.bIdx ⊕ ι) ≤ B.base.μ
    exact hidx
  obtain ⟨hostS, jS, incl, val, hjS, hincl, hc, hval⟩ :=
    infra_79s_tuple_section hpack F.Tt qT.incl qT.incl_arrow qT.val hle hidxT
  obtain ⟨hostS', jS', incl', val', hjS', hincl', hc', hval'⟩ :=
    infra_79s_tuple_section hpack F.Tt' qT'.incl qT'.incl_arrow qT'.val hle hidxT'
  refine ⟨hostS, hostS', incl, incl', hincl, hincl', jS, jS', hjS, hjS', val, val',
    hc, hc', hval, hval', ?_, ?_⟩
  · refine ⟨F.μ, F.hμ, F.Tt, SystemArrow.refl _, jS,
      W.structural_iso _ _ _ (W.isStructIso_refl _), hjS, ?_, ?_⟩
    · intro v
      have hright := congrArg (fun g => g.onVertex v) hc
      change (jS.onVertex v).comp (incl.onVertex v) = qT.incl.onVertex v at hright
      have hleft : ((SystemArrow.refl _).onVertex v).comp (qT.incl.onVertex v) =
          qT.incl.onVertex v :=
        Language.Embedding.refl_comp _
      exact hleft.trans hright.symm
    · intro i
      have hv := hval i
      change (⟨(qT.val i).1, ((SystemArrow.refl _).onVertex (qT.val i).1) (qT.val i).2⟩ :
          Occurrence K S (W.asSystem F.hμ F.Tt)) =
        ⟨(val i).1, jS.onVertex (val i).1 (val i).2⟩
      change qT.val i = jS.mapOcc (val i)
      exact hv.symm
  · refine ⟨F.μ, F.hμ, F.Tt', SystemArrow.refl _, jS',
      W.structural_iso _ _ _ (W.isStructIso_refl _), hjS', ?_, ?_⟩
    · intro v
      have hright := congrArg (fun g => g.onVertex v) hc'
      change (jS'.onVertex v).comp (incl'.onVertex v) = qT'.incl.onVertex v at hright
      have hleft : ((SystemArrow.refl _).onVertex v).comp (qT'.incl.onVertex v) =
          qT'.incl.onVertex v :=
        Language.Embedding.refl_comp _
      exact hleft.trans hright.symm
    · intro i
      have hv := hval' i
      change (⟨(qT'.val i).1, ((SystemArrow.refl _).onVertex (qT'.val i).1) (qT'.val i).2⟩ :
          Occurrence K S (W.asSystem F.hμ F.Tt')) =
        ⟨(val' i).1, jS'.onVertex (val' i).1 (val' i).2⟩
      change qT'.val i = jS'.mapOcc (val' i)
      exact hv.symm

end
end AEC
