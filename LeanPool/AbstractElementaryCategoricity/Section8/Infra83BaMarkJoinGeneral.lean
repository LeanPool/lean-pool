/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkTransportGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkSampleGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section8.ReflectGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the three Galois identifications compose.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The mark in `Y_H`, the sample mark over `toA`, and `p_{X_H}` as the free extension of `p_X`
are one type. REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): amalgamation at the sample
level is `hamR`, from aec.tex 2643 "At sufficiently closed levels, C has amalgamation" and aec.tex
3339 "on a further class of sufficiently closed eligible levels". The identifying equivalence is
built from the located `σ`, not from `hmarkC`.
interpretation (aec.tex 3379, 3303). -/
theorem infra_83_ba_mark_join_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (hpack : IsWorkingPackage W)
    (hamR : ∀ μ (_hμR : μ ∈ R) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ)
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx)
    (htr : SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
      (((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA))
      (Equiv.refl _) (Equiv.refl _))
    (hsam : SameGaloisType
      ((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA)
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      (σ.trans E.Sm.M.realEq) (Equiv.refl _))
    (htie : SameGaloisType (P.assign (D.hT.1 hI) (D.X I hI))
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      ((P.arity (D.hT.1 hI) (D.X I hI)).trans (P.arity E.Sm.M.hμ E.Sm.M.X).symm)
      (Equiv.refl _)) :
    ∃ realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx,
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (P.assign (D.hT.1 hI) (D.X I hI)) realEq (Equiv.refl _) := by
  classical
  let tH := asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI)
  let tS := (asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA
  let tA := (P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA
  let tX := P.assign (D.hT.1 hI) (D.X I hI)
  let g : D.bIdx I hI ≃ (P.assign E.Sm.M.hμ E.Sm.M.X).idx := σ.trans E.Sm.M.realEq
  let eTie := (P.arity (D.hT.1 hI) (D.X I hI)).trans (P.arity E.Sm.M.hμ E.Sm.M.X).symm
  let realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx :=
    σ.trans ((E.Sm.M.realEq.trans (P.arity E.Sm.M.hμ E.Sm.M.X)).trans
      (P.arity (D.hT.1 hI) (D.X I hI)).symm)
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : #I ≤ E.Sm.M.μ := by
      have h1 := W.vertex_card (D.hT.1 hI) (D.X I hI) v
      have h2 := W.vertex_card E.Sm.M.hμ E.Sm.M.X v
      exact h1.symm.le.trans
        ((Cardinal.mk_le_of_injective (toA.onVertex v).injective).trans h2.le)
    have hμR : E.Sm.M.μ ∈ R := by simpa [E.Sm.level] using E.hμR
    have hap : General.AmalgamationAt W E.Sm.M.hμ := hamR E.Sm.M.μ hμR E.Sm.M.hμ
    have htr' := infra_612s_sameGalois_trans_equiv htr g
    have hmid := infra_79s_trans_at (p := tH) (r1 := tS) (r2 := tA) (e0 := g) (e1 := g)
      (e2 := Equiv.refl _) hpack hap rfl hle
      (le_of_eq (P.assign_level E.Sm.M.hμ E.Sm.M.X)) htr' hsam
    have hjoin := infra_79s_trans_at (p := tH) (r1 := tA) (r2 := tX) (e0 := g)
      (e1 := Equiv.refl _) (e2 := eTie) hpack hap
      (P.assign_level E.Sm.M.hμ E.Sm.M.X) hle
      ((P.assign_level (D.hT.1 hI) (D.X I hI)).trans_le hle) hmid (SameGaloisType.symm htie)
    have hfold := infra_82_sgt_uncommon_general hjoin
    have hidx : g.trans eTie.symm = realEq := by
      simp only [g, eTie, realEq, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_assoc]
    exact ⟨realEq, hidx ▸ hfold⟩
  · have hS : SameGaloisType tH tX realEq (Equiv.refl _) := by
      suffices ∀ (q : TupleOver K S W (D.hT.1 hI) (D.X I hI)) (hνe : q.ν = #I)
          (hidx : q.idx = tX.idx),
          SameGaloisType tH q (realEq.trans (Equiv.cast hidx.symm)) (Equiv.refl q.idx) by
        simpa using this tX (P.assign_level (D.hT.1 hI) (D.X I hI)) rfl
      intro q hνe hidx
      obtain ⟨ν, hν, host, incl, hincl, idx, val⟩ := q
      have hνe' : ν = #I := by simpa using hνe
      subst hνe'
      have hsame : hν = D.hT.1 hI := proof_irrel _ _
      subst hsame
      have h0 : #(PEmpty.{u + 1}) < #I := by
        rw [Cardinal.mk_eq_zero]
        exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite _ (D.hT.1 hI))
      obtain ⟨ψ, hψ, -⟩ :=
        (W.diagram_iso host (D.Y I hI) (fun i : PEmpty.{u + 1} => i.elim)
          (fun i : PEmpty.{u + 1} => i.elim) h0).1
          (W.diagram_empty host (D.Y I hI))
      refine ⟨#I, D.hT.1 hI, D.Y I hI, SystemArrow.refl _, ψ,
        W.structural_iso _ _ _ (W.isStructIso_refl _),
        W.structural_iso _ _ ψ hψ, ?_, ?_⟩
      · intro v
        exact (hv ⟨v⟩).elim
      · intro k
        exact (hv ⟨(val k).1⟩).elim
    exact ⟨realEq, hS⟩

end
end AEC
