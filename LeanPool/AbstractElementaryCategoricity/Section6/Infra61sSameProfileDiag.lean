/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra61sProfileEmbed

/-!
- result: Lemma 6.1 (parameter orbits for a scheme), general working scheme
- step: one profile over the parameter support gives one diagram over the parameters
- excerpt: aec.tex 2105 "On term lists diagrams are natural: they depend only on labels and the
  order and equality pattern of all positions used, including in comparisons between eligible
  levels."; 2578 "there are at most χ diagrams of σ-tuples over a fixed parameter tuple".
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A term moved onto the positions of another term with the same vertex and label names the same
occurrence. -/
theorem orb_moved_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I = μ) {v v' : S.Vertex} (t : SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I)
    (t' : SupportTerm (Pd.fs.Lab v') (Pd.fs.arity v') I)
    (hl : (⟨v, t.label⟩ : Σ w, Pd.fs.Lab w) = ⟨v', t'.label⟩)
    (pos : Fin (Pd.fs.arity v t.label) → I) (hmono : StrictMono pos)
    (hp : ∀ a, pos a = orbPosN Pd.fs ⟨v', t'⟩ a.val) :
    (⟨v, Pd.e hμ I hI v (Pd.fs.realize v ⟨t.label, pos, hmono⟩)⟩ :
        Occurrence K S (W.asSystem hμ (Pd.pres hμ I hI))) =
      ⟨v', Pd.e hμ I hI v' (Pd.fs.realize v' t')⟩ := by
  obtain ⟨l', p', m'⟩ := t'
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp hl
  obtain rfl : t.label = l' := eq_of_heq hh
  have hpp : pos = p' := by
    funext a
    rw [hp a]
    simp [orbPosN, a.isLt]
  subst hpp
  rfl

theorem infra_61s_same_profile_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I = μ) {ι ρ : Type u} (hα : #(ι ⊕ ρ) < μ)
    (tx ty : ι → Σ v, SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I)
    (tc : ρ → Σ v, SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I)
    (h : orbTermProfile Pd.fs (orbTermSupport tc) tx = orbTermProfile Pd.fs (orbTermSupport tc)
      ty) :
    W.DiagramEq (X := Pd.pres hμ I hI) (Y := Pd.pres hμ I hI)
      (orbTermList Pd hμ I hI (Sum.elim tx tc)) (orbTermList Pd hμ I hI (Sum.elim ty tc)) := by
  classical
  have hlab : ∀ i, (⟨(tx i).1, (tx i).2.label⟩ : Σ v, Pd.fs.Lab v) = ⟨(ty i).1, (ty i).2.label⟩ :=
    fun i => congrFun (congrArg Prod.fst h) i
  obtain ⟨emb, hfixP, hmove⟩ := infra_61s_profile_embed Pd.fs (orbTermSupport tc) tx ty h
  have hU : ∀ (a : ι ⊕ ρ) b, (Sum.elim tx tc a).2.pos b ∈ orbTermSupport tc ∪ orbTermPositions tx
    := by
    rintro (i | k) b
    · exact Or.inr ⟨i, b, rfl⟩
    · exact Or.inl ⟨k, b, rfl⟩
  -- naturality of term-list diagrams (Definition 5.2(3), aec.tex 2105)
  have hn := Pd.natural hμ hμ I I hI hI hα hα (fun a => (Sum.elim tx tc a).1)
    (fun a => (Sum.elim tx tc a).2) _ hU emb
  convert hn using 1
  · funext a
    rfl
  funext a
  rcases a with i | k
  · exact (orb_moved_occ Pd hμ I hI (tx i).2 (ty i).2 (hlab i) _ _ (fun b => hmove i b)).symm
  · simp only [orbTermList, Sum.elim_inr]
    congr 2
    refine congrArg (Pd.fs.realize (tc k).1)
      (SupportTerm.ext_of_label_eq (t := (tc k).2) rfl (fun b => ?_))
    exact (hfixP _ ⟨k, b, rfl⟩).symm

end
end AEC
