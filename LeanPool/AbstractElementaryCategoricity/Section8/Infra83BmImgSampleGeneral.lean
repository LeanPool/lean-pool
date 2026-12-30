/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmElemTermExistsGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the sample retraction is the retFn term of the matched entry.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376, 3383): "The positions representing r_i(u) in J_H ...
require only the additional index i"; "The images of u_* under the λ selected actual retractions
belong to the embedded X_H." The retraction of the entry, read in `Y_H`, is `retFn` at the new
index `i` applied to a term for the entry over `s`. In the sample that term is the actual
retraction `r_(jdx i)(y_*)`, by `hretEval`, `hjdx`, and `ExpWit83.retEval`.
Piece of `infra_83_bm_img_general`. -/
theorem infra_83_bm_img_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (jdx : I → E.AR.index) (hjdx : ∀ i, E.ix (jdx i) = B.base (B.φ i) SL.retSlot)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (_hs0 : s.Nonempty)
    (hs : 2 * (s.card + 1) ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (i : I) :
    ∃ tr : SL.L.Term ({a // a ∈ insert i s} × Fin SL.r),
      D.occH I hI ⟨y.1, (D.incl I hI).onVertex y.1 (D.ret I hI i y.1 y.2)⟩ =
          D.tH I hI (insert i s) tr ∧
        B.tv (insert i s) tr =
          E.occ ⟨y.1, E.Sm.M.incl.onVertex y.1
            ((E.AR.retr (jdx i)).onVertex y.1 ys)⟩ := by
  let : SL.L.Structure (D.EH I hI) := D.lstr I hI
  have hs1 : 2 * s.card ≤ N := by omega
  obtain ⟨t, ht⟩ := infra_83_bm_elem_term_exists_general D I hI N y s hs1 hy
  let g : ({a // a ∈ s} × Fin SL.r) → ({a // a ∈ insert i s} × Fin SL.r) :=
    fun p => (⟨p.1.val, Finset.mem_insert_of_mem p.1.property⟩, p.2)
  let ivar : {a // a ∈ insert i s} × Fin SL.r :=
    (⟨i, Finset.mem_insert_self i s⟩, SL.retSlot)
  let tr : SL.L.Term ({a // a ∈ insert i s} × Fin SL.r) :=
    Language.Term.func (SL.retFn y.1) ![Language.Term.var ivar, t.relabel g]
  refine ⟨tr, ?_, ?_⟩
  · have hargs : (fun j => Language.Term.realize (fun p => D.seq I hI p.1.val p.2)
          (![Language.Term.var ivar, t.relabel g] j)) =
        ![D.seq I hI i SL.retSlot,
          Language.Term.realize (fun p => D.seq I hI p.1.val p.2) t] := by
      funext j
      fin_cases j
      · simp [Language.Term.realize_var, ivar]
      · dsimp
        simp only [Language.Term.realize_relabel]
        apply congrArg (fun v => Language.Term.realize v t)
        funext p
        rfl
    have hret := D.hretEval I hI i y.1 y.2
    rw [show D.occH I hI ⟨y.1, y.2⟩ = D.occH I hI y from rfl, ht, EvalCol83G.tH] at hret
    simp only [EvalCol83G.tH, tr, Language.Term.realize_func, hargs, hret]
  · have hargs : (fun j => Language.Term.realize (fun p => B.base (B.φ p.1.val) p.2)
          (![Language.Term.var ivar, t.relabel g] j)) =
        ![E.ix (jdx i), E.occ ⟨y.1, ys⟩] := by
      funext j
      fin_cases j
      · simp [Language.Term.realize_var, ivar, hjdx]
      · dsimp
        simp only [Language.Term.realize_relabel]
        have : Language.Term.realize ((fun p => B.base (B.φ p.1.val) p.2) ∘ g) t = B.tv s t := by
          simp only [BMSample83.tv]
          apply congrArg (fun v => Language.Term.realize v t)
          funext p
          rfl
        rw [this]
        exact (hys t ht).symm
    simp only [BMSample83.tv, tr, Language.Term.realize_func, hargs]
    exact E.retEval (jdx i) y.1 ys

end
end AEC
