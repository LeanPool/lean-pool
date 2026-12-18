/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Fragment
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76FreeLift
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Marginal
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Approx
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Restrict

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:256-264
- step: Downward transfer gives isolation of tp(b, d/A') relative to b. (aec.tex 3024, proof of
  Theorem 7.9)
- note: proof (aec.tex 2910): "By Proposition 7.3, choose a large-base isolating fragment W ⊆ B
  with |W| ≤ h(|u, c| + ℵ₀) < ν." General-scheme, mixed-level version of
  `infra_78_tied_descent_mixed` (single-model). `general_lemma_7_6` is the same-level,
  pushed-fragment form.
- excerpt: If q_B is isolated relative to u, then q_A is isolated relative to u. Here ν is
  sufficiently closed for the uniform bounds at |u, c| + ℵ₀.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 7.6, mixed levels (arbitrary scheme).** For `A ≤ B` at sufficiently closed levels
`ν ≤ λ`, a bounded `q_A` over `A` and its tied-free lift `q_B` over `B`: if `q_B` is isolated
relative to `u`, so is `q_A`. -/
theorem infra_79s_mixed_76 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : TupleOver K S W hν A) (qB : TupleOver K S W hl B)
        (e : qA.idx ≃ qB.idx) {uIdx cIdx : Type u} (eA : qA.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qB.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        General.IsTiedFreeMixed f qA qB e →
        IsRelativelyIsolated qB (e.symm.trans eA) →
        IsRelativelyIsolated qA eA := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_m76_fragment W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_m76_free_lift W hW T5 hT5
  obtain ⟨T3, h3, H3⟩ := infra_79s_m76_marginal W hW T5 hT5
  obtain ⟨T4, h4, H4⟩ := infra_79s_m76_approx W hW T5 hT5
  obtain ⟨T6, h6, H6⟩ := infra_79s_m76_restrict W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4 ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro ν l ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n6⟩ ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l6⟩ hν hl hνl A B f hf qA qB e
    uIdx cIdx eA hAν hBν hlen hgal htied hiso
  have hlenB : #qB.idx < ν := (Cardinal.mk_congr e).symm.trans_lt hlen
  obtain ⟨ιW, Wf, hWν, hWf⟩ := H1 ν l n1 l1 hν hl hνl qB (e.symm.trans eA) hBν hlenB hiso
  obtain ⟨ιZ, Z, hZν, hZ⟩ := H4 ν l n4 l4 hν hl hνl f hf Wf hWν (#qA.idx) hlen
  refine ⟨ιZ, Z, hZν, ?_⟩
  intro qA' eA' hA'ν hmarg hdiag
  have hlen' : #qA'.idx < ν := (Cardinal.mk_congr (eA.trans eA'.symm)).symm.trans_lt hlen
  obtain ⟨qB', e', hB'ν, hgal', htied'⟩ := H2 ν l n2 l2 hν hl hνl f hf qA' hA'ν hlen'
  have hmB := H3 ν l n3 l3 hν hl hνl f hf qA qA' qB qB' e e' eA eA' hAν hA'ν hBν hB'ν hlen
    hgal hgal' htied htied' hmarg
  have hdB := hZ qA qA' qB qB' e e' eA eA' hAν hA'ν hBν hB'ν le_rfl hgal hgal' htied htied' hdiag
  have hBB := hWf.2 qB' (e'.symm.trans eA') hB'ν hmB hdB
  exact H6 ν l n6 l6 hν hl hνl f hf qA qA' qB qB' e e' eA eA' hAν hA'ν hBν hB'ν hlen
    hgal hgal' htied htied' hBB

end
end AEC
