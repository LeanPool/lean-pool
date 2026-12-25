/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:686-690
- step: finite character: a dependence of a on P(V_s) ∪ D_s(Y) is witnessed by a finite tuple c ⊆
  P(V_s).
- excerpt: aec.tex 4650 "Let a realize the free lift in an extension Y of V. If a is not fresh,
  finite character gives a finite tuple c ⊆ P(V_s) with a ∈ cl(c ∪ D_s(Y))."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_free_lift` by the paragraphs of the proof of Claim 11.11 (aec.tex 4648-4658). Route:
  InClosure is witnessed by a finite set; its part in the image of P(V_s) is listed by preimages.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Finite character of the closure (aec.tex 4650). -/
theorem infra_11_11_fl_finite_char {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Z Y : GeometricSystem K n L} (g : GeometricArrow K Z Y)
    (s : Finset (Fin n)) (x : (Y.vertex s).carrier)
    (hx : InClosure (Y.indep s) (g.onVertex s '' Z.inP s ∪ RelativeSpan K Y s) x) :
    ∃ (j : ℕ) (c : Fin j → (Z.vertex s).carrier), (∀ l, c l ∈ Z.inP s) ∧
      InClosure (Y.indep s) (Set.range (fun l => g.onVertex s (c l)) ∪ RelativeSpan K Y s) x := by
  classical
  obtain ⟨F, hFA, hFfin, hF⟩ := hx
  have hfin : (F ∩ g.onVertex s '' Z.inP s).Finite := hFfin.inter_of_left _
  have hpre : ∀ y ∈ F ∩ g.onVertex s '' Z.inP s, ∃ z, z ∈ Z.inP s ∧ g.onVertex s z = y :=
    fun y hy => hy.2
  let E := hfin.toFinset
  let enum : Fin E.card ≃ E := E.equivFin.symm
  refine ⟨E.card, fun l => Classical.choose (hpre _ (hfin.mem_toFinset.1 (enum l).property)),
    fun l => (Classical.choose_spec (hpre _ (hfin.mem_toFinset.1 (enum l).property))).1,
      F, ?_, hFfin, hF⟩
  intro y hy
  rcases hFA hy with hyP | hyD
  · refine Or.inl ⟨enum.symm ⟨y, hfin.mem_toFinset.2 (show y ∈ F ∩ g.onVertex s '' Z.inP s from
    ⟨hy, hyP⟩)⟩, ?_⟩
    have h := (Classical.choose_spec (hpre _ (hfin.mem_toFinset.1
      (enum (enum.symm ⟨y, hfin.mem_toFinset.2 (show y ∈ F ∩ g.onVertex s '' Z.inP s from ⟨hy,
        hyP⟩)⟩)).property))).2
    exact h.trans (congrArg Subtype.val (Equiv.apply_symm_apply enum _))
  · exact Or.inr hyD

end
end AEC
