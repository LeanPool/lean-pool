/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Majority
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTiedScheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedDescent

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: tied-free lifts of types with the same u-marginal have the same u-marginal
- excerpt: aec.tex 2920 "Lift q_{A'} freely to B. The marginal on u then agrees with the marginal
  of q_B."
- proof: as in the single-model proof: if the `u`-marginals of the lifts differed, Theorem 6.6 at
  `l` (`infra_72_differing_test`) gives a separating query `Y` from `B` of size `< ν`; an
  approximation sequence of `tp(Y/A)` inside `A` (`infra_79s_id_seq`), the majority evaluation
  `infra_79s_m76_majority` for both lifts and one index outside both exception sets
  (`infra_76_two_good`) reduce the two answers to the equal marginals downstairs
  (`infra_612s_dEq_of_sameGalois`).
- note: piece of `infra_79s_mixed_76`; single-model source `the marginal block of
  infra_78_tied_descent_mixed (infra_73_differing_test, infra_78_tied_majority_mixed)`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The `u`-marginals of two tied-free lifts along `f` agree when the `u`-marginals downstairs
  agree. -/
theorem infra_79s_m76_marginal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA qA' : TupleOver K S W hν A) (qB qB' : TupleOver K S W hl B)
        (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
        (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
        General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
        SameGaloisType (qA.marginal eA) (qA'.marginal eA') (Equiv.refl uIdx) (Equiv.refl uIdx) →
        SameGaloisType (qB.marginal (e.symm.trans eA)) (qB'.marginal (e'.symm.trans eA'))
          (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T9, h9, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨Ti, hi, Hid⟩ := infra_79s_id_seq W hW T5 hT5
  refine ⟨tail.T ∩ T9 ∩ Ti, (tail.subclass.inter h9).inter hi, ?_⟩
  rintro ν l ⟨⟨hνT, n9⟩, ni⟩ ⟨⟨hlT, l9⟩, li⟩ hν hl hνl A B f hf qA qA' qB qB' e e' uIdx cIdx
    eA eA' hAν hA'ν hBν hB'ν hlen hgal hgal' htied htied' hmarg
  by_contra hneq
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hu : #uIdx < ν := by
    have hle : #uIdx ≤ #qA.idx := by
      rw [Cardinal.mk_congr eA, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact le_self_add
    exact hle.trans_lt hlen
  have hlen' : #qA'.idx < ν := (Cardinal.mk_congr (eA.trans eA'.symm)).symm.trans_lt hlen
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hlT
    (qB.marginal (e.symm.trans eA)) (qB'.marginal (e'.symm.trans eA'))
    (Equiv.refl uIdx) (Equiv.refl uIdx) hBν hB'ν (hu.trans_le hνl) hneq
  apply hnot
  have hβν : #β < ν := hβ.trans_lt ((tail.mem hνT).2.2 _ (le_max_right _ _) (max_lt hu hν0))
  obtain ⟨s1, hs1, hl1, -⟩ := Hseq ν n9 hν qA hAν hlen _ hβν
  obtain ⟨s2, hs2, hl2, -⟩ := Hseq ν n9 hν qA' hA'ν hlen' _ hβν
  let c1 := #(s1.κIndex × qA.idx)
  let c2 := #(s2.κIndex × qA'.idx)
  have hτ0 : max (max c1 c2) ℵ₀ < ν :=
    max_lt (max_lt s1.concat_bounded s2.concat_bounded) hν0
  let Q : TupleOver K S W hl B := ⟨l, hl, B, SystemArrow.refl _,
    W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), β, Y⟩
  obtain ⟨Sq, hSτ, hSl⟩ := Hid ν l ni li hν hl hνl f hf Q rfl hβν _ hτ0
  have hc1 : c1 ≤ Sq.τ := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hSτ
  have hc2 : c2 ≤ Sq.τ := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hSτ
  obtain ⟨E1, hE1, hg1⟩ := infra_79s_m76_majority hW hνl f hf qA qB e htied s1 hl1 Y hs1 hβν Sq hc1
  obtain ⟨E2, hE2, hg2⟩ := infra_79s_m76_majority hW hνl f hf qA' qB' e' htied' s2 hl2 Y hs2 hβν
    Sq hc2
  have hbd : ∀ c : Cardinal.{u}, c ≤ Sq.τ → c + ℵ₀ ≤ Sq.τ + ℵ₀ := fun c hc => add_le_add hc le_rfl
  obtain ⟨k, hk1, hk2⟩ := infra_76_two_good E1 E2 (c := Sq.τ + ℵ₀) le_add_self
    (hE1.trans (hbd _ hc1)) (hE2.trans (hbd _ hc2)) hSl
  have m1 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _
    (Sum.map (fun a => eA.symm (Sum.inl a)) id)
    (Sum.map_injective.mpr ⟨fun a b h => Sum.inl_injective (eA.symm.injective h),
      Function.injective_id⟩) (hg1 k hk1)
  have m2 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _
    (Sum.map (fun a => eA'.symm (Sum.inl a)) id)
    (Sum.map_injective.mpr ⟨fun a b h => Sum.inl_injective (eA'.symm.injective h),
      Function.injective_id⟩) (hg2 k hk2)
  have mA := infra_612s_dEq_of_sameGalois hmarg (Sq.family k) hu hβν
  have m1' : W.DiagramEq (X := qA.host) (Y := qB.host)
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qA.marginal eA) (Sq.family k)))
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qB.marginal (e.symm.trans eA)) Y)) := by
    convert m1 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  have m2' : W.DiagramEq (X := qA'.host) (Y := qB'.host)
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qA'.marginal eA') (Sq.family k)))
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qB'.marginal (e'.symm.trans eA')) Y)) := by
    convert m2 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ m1')
    (W.diagram_trans _ _ _ _ _ _ mA m2')

end
end AEC
