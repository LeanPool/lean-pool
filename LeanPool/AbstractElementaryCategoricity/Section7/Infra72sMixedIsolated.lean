/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sTiedOfIsolatedMixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMiOverA
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique

/-!
- result: Lemma 7.2 (second assertion, "Moreover" clause, mixed-level form), arbitrary working
  scheme
- source: source/openai-tex/build/sections/07-isolation.tex:64-69
- step: "Moreover this type is isolated relative to u, using the same isolating fragment as q.
  The second assertion also holds when A is at a smaller eligible level than B, provided (u, c)
  and the required uniform bounds are below the level of A."
- note: single-model form is the second conjunct of `infra_72_mixed_level` (proved,
  AEC/Section7/Lemma72Mixed.lean); the first conjunct's any-scheme form is
  `infra_72s_tied_of_isolated_mixed` (proved). Hypotheses are exactly those of
  `infra_72s_tied_of_isolated_mixed`, with the isolating fragment `Z` named. Needed by Lemma 8.2
  (aec.tex 3329 "Those lists compute the transported types").
- plan (port of `infra_72_mixed_level`, steps (a)-(e)): a competitor `q''` over `B` with the
  mark marginal and the diagram over `f Z` is read over `A` (marginal over `A` from the tied
  marginal; diagram over `Z` from `hExt`), realized at level `ν`, identified with `q` by the
  isolation of `q`; then `q''` is also the tied free lift (`infra_72s_tied_of_isolated_mixed`)
  and Theorem 6.10 uniqueness (`infra_610s_unique`) identifies `q''` with `qB`.
- assembled: steps (a)-(c) are the stub `infra_72s_mi_over_A`; (d) the competitor's marginal is
  tied free (`infra_79s_tiedFreeMixed_right_congr`); (e) both are tied free lifts of `q`
  (`infra_72s_tied_of_isolated_mixed`), identified by `infra_610s_unique`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_72s_mixed_isolated {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
        {wι : Type u} (Z : wι → Occurrence K S (W.asSystem hν A)),
        ν ≤ μ → ν ∈ T → μ ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = μ →
        IsIsolatingFragment q e Z →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        IsIsolatingFragment qB (eB.symm.trans e) (General.pushParams f Z) := by
  obtain ⟨T1, hT1, h72⟩ := infra_72s_tied_of_isolated_mixed W hW R hR
  have hR1 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T2, hT2, hOA⟩ := infra_72s_mi_over_A W hW T1 hR1
  have hR2 : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hT2 hR1
  obtain ⟨T3, hT3, hU⟩ := infra_610s_unique W hW T2 hR2
  refine ⟨T3, EligibleSubclass.trans hT3 (EligibleSubclass.trans hT2 hT1), ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e wι Z hνμ hνT hμT hidx hqν hBν hZ hExt hMT
  have hν2 : ν ∈ T2 := hT3.1 hνT
  have hμ2 : μ ∈ T2 := hT3.1 hμT
  have hν1 : ν ∈ T1 := hT2.1 hν2
  have hμ1 : μ ∈ T1 := hT2.1 hμ2
  have huν : #uIdx < ν :=
    (Cardinal.mk_le_of_injective (f := fun i : uIdx => e.symm (Sum.inl i))
      (fun a b h => Sum.inl.inj (e.symm.injective h))).trans_lt hidx
  refine ⟨hZ.1.trans_le hνμ, fun q'' e'' hν'' hMargB hDEW => ?_⟩
  have hExt'' := hOA A B f hf q qB eB e Z hνμ hν2 hμ2 hidx hqν hBν hZ hExt q'' e'' hν''
    hMargB hDEW
  let eB'' : q.idx ≃ q''.idx := e.trans e''.symm
  have he'' : eB''.symm.trans e = e'' := by
    ext k
    simp [eB'']
  have hMT'' : AEC.General.IsTiedFreeMixed f (q.marginal e)
      (q''.marginal (eB''.symm.trans e)) (Equiv.refl uIdx) := by
    rw [he'']
    have H := infra_79s_tiedFreeMixed_right_congr f (q := q.marginal e)
      (qB := qB.marginal (eB.symm.trans e)) (qB' := q''.marginal e'')
      (Equiv.refl uIdx) (Equiv.refl uIdx) hMT
      hMargB huν (hνμ.trans hBν.ge) (hνμ.trans hν''.ge)
    exact (Equiv.refl_trans (Equiv.refl uIdx)) ▸ H
  have hIso : IsRelativelyIsolated q e := IsRelativelyIsolated.of_fragment hZ
  have TB := h72 A B f hf q qB eB e hνμ hν1 hμ1 hidx hqν hBν hIso hExt hMT
  have T'' := h72 A B f hf q q'' eB'' e hνμ hν1 hμ1 hidx hqν hν'' hIso hExt'' hMT''
  obtain ⟨ρ, hρ, top, g1, g2, h1, h2, hc, hv⟩ :=
    hU ν μ hνT hμT hν hμ hνμ f hf q qB q'' eB eB'' hqν hidx hBν hν'' TB T''
  refine ⟨ρ, hρ, top, g1, g2, h1, h2, hc, fun i => ?_⟩
  have hk : e''.symm i = eB''.symm.symm (e.symm i) := by
    simp [eB'']
  have h := hv (e.symm i)
  rw [← hk] at h
  exact h

end
end AEC
