/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BmChartDomGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the partial chart match is an order embedding.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376-3381): "Comparing two such positions requires at most
twice a fixed finite arity. ... The initial partial maps are order embeddings by the recorded
comparisons." The partial chart function is strictly monotone: the chart order of two term-named
positions is the formula `chartLt` on their terms, `BMSample83.transfer` moves it to the sample,
and `ExpWit83.lt0` / `lt2` read that as the sample order. Hence the domain order-embeds into the
sample chart. A closed term is read on a singleton, which is why the statement has `1 ≤ N`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): one statement for both chart orders. -/
theorem infra_83_bm_chart_mono_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 1 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    {src : Type u} [LinearOrder src] (cH : src → D.EH I hI)
    {tgt : Type u} [LinearOrder tgt] (cS : tgt → B.M)
    (Dom : Set src) (f : Dom → tgt)
    (hmem : ∀ a, a ∈ Dom ↔ ∃ (s : Finset I) (_ : 2 * s.card ≤ N)
        (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)), cH a = D.tH I hI s t)
    (hagree : ∀ (z : Dom) (s : Finset I) (_hs : 2 * s.card ≤ N)
        (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
        cH z.val = D.tH I hI s t → cS (f z) = B.tv s t)
    (cLt : SL.L.Relations 2)
    (hord : ∀ a b, @Language.Structure.RelMap SL.L _ (D.lstr I hI) 2 cLt ![cH a, cH b] ↔ a < b)
    (hordS : ∀ a b, @Language.Structure.RelMap SL.L _ B.str 2 cLt ![cS a, cS b] ↔ a < b) :
    ∃ e : Dom ↪o tgt, ∀ z, e z = f z := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hmono : StrictMono f := by
    intro z1 z2 hlt
    obtain ⟨s1, hs1, t1, ht1⟩ := (hmem z1.val).1 z1.property
    obtain ⟨s2, hs2, t2, ht2⟩ := (hmem z2.val).1 z2.property
    have hpair : ∃ u : Finset I, u.Nonempty ∧ u.card ≤ N ∧ s1 ⊆ u ∧ s2 ⊆ u := by
      by_cases hne : (s1 ∪ s2).Nonempty
      · exact ⟨s1 ∪ s2, hne, (Finset.card_union_le s1 s2).trans (by omega),
          Finset.subset_union_left, Finset.subset_union_right⟩
      · exact ⟨{i0}, Finset.singleton_nonempty i0, by simpa [Finset.card_singleton] using hN,
          fun x hx => (hne ⟨x, Finset.mem_union_left s2 hx⟩).elim,
          fun x hx => (hne ⟨x, Finset.mem_union_right s1 hx⟩).elim⟩
    obtain ⟨u, hne, hcard, h1u, h2u⟩ := hpair
    let t1' := t1.relabel (bundleIncl83 h1u)
    let t2' := t2.relabel (bundleIncl83 h2u)
    let ψ : SL.L.Formula ({a // a ∈ u} × Fin SL.r) := cLt.formula₂ t1' t2'
    let : SL.L.Structure (D.EH I hI) := D.lstr I hI
    have hE : ψ.Realize (fun p => D.seq I hI p.1.val p.2) := by
      simp only [ψ, Language.Formula.realize_rel₂]
      have e1 : Language.Term.realize (fun p => D.seq I hI p.1.val p.2) t1' = cH z1.val := by
        simpa [EvalCol83G.tH, t1'] using (chartDom83_tH_relabel D h1u t1).trans ht1.symm
      have e2 : Language.Term.realize (fun p => D.seq I hI p.1.val p.2) t2' = cH z2.val := by
        simpa [EvalCol83G.tH, t2'] using (chartDom83_tH_relabel D h2u t2).trans ht2.symm
      simpa [e1, e2] using (hord z1.val z2.val).2 (Subtype.coe_lt_coe.mp hlt)
    have hM := (B.transfer u hne hcard ψ).1 hE
    simp only [ψ, Language.Formula.realize_rel₂] at hM
    have v1 : Language.Term.realize (fun p => B.base (B.φ p.1.val) p.2) t1' = cS (f z1) := by
      rw [hagree z1 s1 hs1 t1 ht1, ← chartDom83_tv_relabel D B h1u t1, BMSample83.tv]
    have v2 : Language.Term.realize (fun p => B.base (B.φ p.1.val) p.2) t2' = cS (f z2) := by
      rw [hagree z2 s2 hs2 t2 ht2, ← chartDom83_tv_relabel D B h2u t2, BMSample83.tv]
    rw [v1, v2] at hM
    exact (hordS (f z1) (f z2)).1 hM
  exact ⟨OrderEmbedding.ofStrictMono f hmono, fun _ => rfl⟩

end
end AEC
