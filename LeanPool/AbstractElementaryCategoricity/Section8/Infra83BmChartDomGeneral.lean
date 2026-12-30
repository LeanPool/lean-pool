/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the partial chart match is a well-defined function on term-named positions.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The chart test of one side (J or W). A J-position is an `isChart 0` element. A W-position is
an `isChart 2` element outside `isChart 0`, the `wSlot` formula (aec.tex 3361 "a sequence ... in
each order sort"; `SampleLangData83G.slotθ`). `no = none` is the J test; `no = some (isChart 0)`
is the W test. -/
def ChartTest83 {L : FirstOrder.Language.{u, u}} {M : Type u} (inst : L.Structure M)
    (yes : L.Relations 1) (no : Option (L.Relations 1)) (x : M) : Prop :=
  @Language.Structure.RelMap L M inst 1 yes ![x] ∧
    match no with
    | none => True
    | some r => ¬ @Language.Structure.RelMap L M inst 1 r ![x]

/-- The chart test as a formula in the variables of a term. -/
def chartForm83 {L : FirstOrder.Language.{u, u}} {α : Type u}
    (yes : L.Relations 1) (no : Option (L.Relations 1)) (t : L.Term α) : L.Formula α :=
  match no with
  | none => yes.formula₁ t
  | some r => yes.formula₁ t ⊓ (r.formula₁ t).not

theorem chartForm83_realize {L : FirstOrder.Language.{u, u}} {M α : Type u} (inst : L.Structure M)
    (yes : L.Relations 1) (no : Option (L.Relations 1)) (t : L.Term α) (v : α → M) :
    @Language.Formula.Realize L M inst α (chartForm83 yes no t) v ↔
      ChartTest83 inst yes no (@Language.Term.realize L M inst α v t) := by
  let : L.Structure M := inst
  cases no with
  | none =>
      simp only [chartForm83, ChartTest83, Language.Formula.realize_rel₁, and_true]
  | some r =>
      simp only [chartForm83, ChartTest83, Language.Formula.realize_rel₁,
        Language.Formula.realize_inf, Language.Formula.realize_not]

/-- Variables of a sub-bundle, read in a larger index set. -/
def bundleIncl83 {I : Type u} {n : ℕ} {s u : Finset I} (h : s ⊆ u) :
    {a // a ∈ s} × Fin n → {a // a ∈ u} × Fin n :=
  Prod.map (fun x => ⟨x.val, h x.property⟩) id

theorem chartDom83_tH_relabel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {hI : #I ∈ D.T}
    {s u : Finset I} (hsu : s ⊆ u) (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) :
    D.tH I hI u (t.relabel (bundleIncl83 hsu)) = D.tH I hI s t := by
  let : SL.L.Structure (D.EH I hI) := D.lstr I hI
  unfold EvalCol83G.tH
  rw [Language.Term.realize_relabel]
  exact congrArg t.realize (funext fun _ => rfl)

theorem chartDom83_tv_relabel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {hI : #I ∈ D.T}
    {N : ℕ} {κ : Cardinal.{u}} (B : BMSample83 D.toEvalCol83G I hI N κ)
    {s u : Finset I} (hsu : s ⊆ u) (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) :
    B.tv u (t.relabel (bundleIncl83 hsu)) = B.tv s t := by
  rw [BMSample83.tv, BMSample83.tv, Language.Term.realize_relabel]
  exact congrArg t.realize (funext fun _ => rfl)

/-- English (Lemma 8.3 proof, aec.tex 3376-3381): "Comparing two such positions requires at most
twice a fixed finite arity. ... The specified positions match those representing an actual tuple
u_* ∈ Y. ... The initial partial maps are order embeddings by the recorded comparisons." The
domain is the chart positions whose value in the evaluation is a term over some `s` with
`2|s| ≤ N`. On that domain there is a function to the sample chart positions, sending each such
position to the sample position named by the same term. Two representations give one sample
position (`BMSample83.transfer` of the equality, then injectivity of the chart map).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): one statement for both chart orders; the
sides differ by the chart test `ChartTest83` and the coordinate map (`cJ`, or `cL` on the `W`
summand).
interpretation: `BMSample83.transfer` is stated for a nonempty support. A term over the empty
index set is closed, so it is read on a singleton (`Nonempty I`); that needs `1 ≤ N`. The assembly
takes `N = 2(q + 2)` (aec.tex 3376, the bound per entry doubled for a comparison). -/
theorem infra_83_bm_chart_dom_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 1 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    {src : Type u} (cH : src → D.EH I hI)
    {tgt : Type u} (cS : tgt → B.M) (cS_inj : Function.Injective cS)
    (yes : SL.L.Relations 1) (no : Option (SL.L.Relations 1))
    (hEH : ∀ a, ChartTest83 (D.lstr I hI) yes no (cH a))
    (hS : ∀ x, ChartTest83 B.str yes no x ↔ x ∈ Set.range cS) :
    ∃ (Dom : Set src) (f : Dom → tgt),
      (∀ a, a ∈ Dom ↔ ∃ (s : Finset I) (_ : 2 * s.card ≤ N)
          (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)), cH a = D.tH I hI s t) ∧
      ∀ (z : Dom) (s : Finset I) (_hs : 2 * s.card ≤ N)
          (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
        cH z.val = D.tH I hI s t → cS (f z) = B.tv s t := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  /- A support of size at most `N/2`, or a singleton when the term is closed. -/
  have hcarrier : ∀ (s : Finset I), 2 * s.card ≤ N →
      ∃ u : Finset I, u.Nonempty ∧ u.card ≤ N ∧ s ⊆ u := by
    intro s hs
    by_cases hne : s.Nonempty
    · exact ⟨s, hne, by omega, Finset.Subset.refl s⟩
    · refine ⟨{i0}, Finset.singleton_nonempty i0, by simpa [Finset.card_singleton] using hN, ?_⟩
      intro x hx
      exact (hne ⟨x, hx⟩).elim
  have htv : ∀ a s (hs : 2 * s.card ≤ N) (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
      cH a = D.tH I hI s t → ChartTest83 B.str yes no (B.tv s t) := by
    intro a s hs t ht
    obtain ⟨u, hne, hcard, hsu⟩ := hcarrier s hs
    let t' := t.relabel (bundleIncl83 hsu)
    have hterm : D.tH I hI u t' = cH a := (chartDom83_tH_relabel D hsu t).trans ht.symm
    let : SL.L.Structure (D.EH I hI) := D.lstr I hI
    have hform : (chartForm83 yes no t').Realize (fun p => D.seq I hI p.1.val p.2) := by
      rw [chartForm83_realize (D.lstr I hI)]
      have hr : @Language.Term.realize SL.L _ (D.lstr I hI) _
          (fun p => D.seq I hI p.1.val p.2) t' = cH a := by
        simpa [EvalCol83G.tH] using hterm
      simpa [hr] using hEH a
    have hM := (B.transfer u hne hcard (chartForm83 yes no t')).1 hform
    rw [chartForm83_realize B.str] at hM
    have hrM : @Language.Term.realize SL.L _ B.str _
        (fun p => B.base (B.φ p.1.val) p.2) t' = B.tv s t := by
      rw [← chartDom83_tv_relabel D B hsu t, BMSample83.tv]
    simpa [hrM] using hM
  have heq : ∀ a (s1 : Finset I) (hs1 : 2 * s1.card ≤ N)
      (t1 : SL.L.Term ({a // a ∈ s1} × Fin SL.r))
      (s2 : Finset I) (hs2 : 2 * s2.card ≤ N)
      (t2 : SL.L.Term ({a // a ∈ s2} × Fin SL.r)),
      cH a = D.tH I hI s1 t1 → cH a = D.tH I hI s2 t2 → B.tv s1 t1 = B.tv s2 t2 := by
    intro a s1 hs1 t1 s2 hs2 t2 ht1 ht2
    have hpair : ∃ u : Finset I, u.Nonempty ∧ u.card ≤ N ∧ s1 ⊆ u ∧ s2 ⊆ u := by
      by_cases hne : (s1 ∪ s2).Nonempty
      · refine ⟨s1 ∪ s2, hne, ?_, Finset.subset_union_left, Finset.subset_union_right⟩
        exact (Finset.card_union_le s1 s2).trans (by omega)
      · refine ⟨{i0}, Finset.singleton_nonempty i0, by simpa [Finset.card_singleton] using hN,
        ?_, ?_⟩
        · intro x hx
          exact (hne ⟨x, Finset.mem_union_left s2 hx⟩).elim
        · intro x hx
          exact (hne ⟨x, Finset.mem_union_right s1 hx⟩).elim
    obtain ⟨u, hne, hcard, hs1u, hs2u⟩ := hpair
    let t1' := t1.relabel (bundleIncl83 hs1u)
    let t2' := t2.relabel (bundleIncl83 hs2u)
    have h1 : D.tH I hI u t1' = D.tH I hI u t2' :=
      (chartDom83_tH_relabel D hs1u t1).trans ((ht1.symm.trans ht2).trans
        (chartDom83_tH_relabel D hs2u t2).symm)
    let ψ : SL.L.Formula ({a // a ∈ u} × Fin SL.r) := t1'.equal t2'
    let : SL.L.Structure (D.EH I hI) := D.lstr I hI
    have hE : ψ.Realize (fun p => D.seq I hI p.1.val p.2) := by
      simp only [ψ, Language.Formula.realize_equal, EvalCol83G.tH] at h1 ⊢
      exact h1
    have hM := (B.transfer u hne hcard ψ).1 hE
    have htv1 := chartDom83_tv_relabel D B hs1u t1
    have htv2 := chartDom83_tv_relabel D B hs2u t2
    simp only [ψ, Language.Formula.realize_equal] at hM
    exact htv1.symm.trans (hM.trans htv2)
  let Dom : Set src := {a | ∃ s : Finset I, ∃ _ : 2 * s.card ≤ N,
    ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), cH a = D.tH I hI s t}
  have hmem : ∀ a, a ∈ Dom ↔ ∃ s : Finset I, ∃ _ : 2 * s.card ≤ N,
      ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), cH a = D.tH I hI s t := by
    intro a
    simp [Dom]
  have hex : ∀ z : Dom, ∃ b : tgt, ∀ s (hs : 2 * s.card ≤ N)
      (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
      cH z.val = D.tH I hI s t → cS b = B.tv s t := by
    intro z
    obtain ⟨s0, hs0, t0, ht0⟩ := (hmem z.val).1 z.property
    have hunique : ∃! b : tgt, cS b = B.tv s0 t0 := by
      obtain ⟨b, hb⟩ := (hS (B.tv s0 t0)).1 (htv z.val s0 hs0 t0 ht0)
      exact ⟨b, hb, fun b' hb' => cS_inj (hb'.trans hb.symm)⟩
    obtain ⟨b, hb, -⟩ := hunique
    exact ⟨b, fun s hs t ht => hb.trans (heq z.val s0 hs0 t0 s hs t ht0 ht)⟩
  refine ⟨Dom, fun z => Classical.choose (hex z), hmem, ?_⟩
  intro z s hs t ht
  exact Classical.choose_spec (hex z) s hs t ht

end
end AEC
