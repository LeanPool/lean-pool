/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Majority
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sSeqShrink
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedDescent

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded fragment Z of A controls the diagram of tied-free lifts with a bounded list of B
- excerpt: aec.tex 2916-2922 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for
  this type inside A, where τ < ν. ... Put Z = ⋃_{i<τ} ran(w_i) ⊆ A. ... Thus all but the
  prescribed bounded number of i < τ give the diagram of that candidate with w. Choose one index
  outside the two exception sets. The candidates agree on w_i, because w_i lies in Z, so their free
  lifts agree on w."
- REPAIR OF STUB DECOMPOSITION: the fragment `Z` is chosen after a bound `σ < ν` on the length of
  the tuples `q_A` (`#qA.idx ≤ σ` instead of `#qA.idx < ν`), as in the paper, where the
  approximation list is chosen for the given `(u, c)`: aec.tex 2916 "Enlarge its testing bound to
  include the arities of w and (u, c)". The only user, `infra_79s_mixed_76`, has `q_A` in hand and
  takes `σ = |q_A|`.
- proof: `Z` is the concatenation of an approximation sequence of `tp(w/A)` inside `A`
  (`infra_79s_id_seq`) at query size above `(σ + |w| + ℵ₀)⁺`; approximation sequences of `q_A`,
  `q_A'` cut to that length (`infra_69s_exists_seq`, `infra_79s_seq_shrink`) give majority
  exception sets (`infra_79s_m76_majority`) below the length of the `w`-sequence; one index outside
  both (`infra_76_two_good`) reduces the answers on `w` to the agreement over `Z`.
- note: piece of `infra_79s_mixed_76`; single-model source `infra_78_sequence_mixed +
  infra_78_tied_majority_mixed + infra_76_two_good`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- For a list `w` from `B` of size below `ν`, a list `Z` from `A` of size below `ν` such that
  tied-free lifts of types agreeing over `Z` agree over `w`. -/
theorem infra_79s_m76_approx {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        {ιW : Type u} (w : ιW → Occurrence K S (W.asSystem hl B)), #ιW < ν →
        ∀ σ, σ < ν →
        ∃ (ιZ : Type u) (Z : ιZ → Occurrence K S (W.asSystem hν A)), #ιZ < ν ∧
          ∀ (qA qA' : TupleOver K S W hν A) (qB qB' : TupleOver K S W hl B)
            (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
            (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
            qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx ≤ σ →
            SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
            SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
            General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
            W.DiagramEq (X := qA.host) (Y := qA'.host)
              (alignJoint eA (typeJoint (p := qA) Z)) (alignJoint eA' (typeJoint (p := qA') Z)) →
            W.DiagramEq (X := qB.host) (Y := qB'.host)
              (alignJoint (e.symm.trans eA) (typeJoint (p := qB) w))
              (alignJoint (e'.symm.trans eA') (typeJoint (p := qB') w)) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T9, h9, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨Ti, hi, Hid⟩ := infra_79s_id_seq W hW T5 hT5
  refine ⟨tail.T ∩ T9 ∩ Ti, (tail.subclass.inter h9).inter hi, ?_⟩
  rintro ν l ⟨⟨hνT, n9⟩, ni⟩ ⟨⟨hlT, l9⟩, li⟩ hν hl hνl A B f hf ιW w hw σ hσ
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  let lam : Cardinal.{u} := max (max σ (#ιW)) ℵ₀
  have hlam : lam < ν := max_lt (max_lt hσ hw) hν0
  have hlam0 : ℵ₀ ≤ lam := le_max_right _ _
  have hsucc : Order.succ lam < ν := by
    obtain ⟨ℓ, -, hℓ, hℓν⟩ := (tail.mem hνT).1.2.2 lam hlam
    exact (Order.succ_le_of_lt hℓ).trans_lt hℓν
  let Q : TupleOver K S W hl B := ⟨l, hl, B, SystemArrow.refl _,
    W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), ιW, w⟩
  obtain ⟨Sq, hSτ, hSl⟩ := Hid ν l ni li hν hl hνl f hf Q rfl hw _ hsucc
  refine ⟨Sq.κIndex × ιW, fun x => Sq.family x.1 x.2, Sq.concat_bounded, ?_⟩
  intro qA qA' qB qB' e e' uIdx cIdx eA eA' hAν hA'ν hBν hB'ν hlen hgal hgal' htied htied' hDE
  have hlen' : #qA'.idx ≤ σ := (Cardinal.mk_congr (eA.trans eA'.symm)).symm.le.trans hlen
  have hwl : #ιW ≤ lam := (le_max_right _ _).trans (le_max_left _ _)
  have hσl : σ ≤ lam := (le_max_left _ _).trans (le_max_left _ _)
  -- approximation sequences of `q_A`, `q_A'` of length `(lam)⁺`
  have hshort : ∀ (q : TupleOver K S W hν A), q.ν = ν → #q.idx ≤ σ →
      ∃ s : ApproximationSequence q, #ιW ≤ s.τ ∧ s.τ + ℵ₀ < #s.κIndex ∧
        #(s.κIndex × q.idx) ≤ Order.succ lam := by
    intro q hq hqσ
    obtain ⟨s0, hs0, hl0, -, hτ0⟩ := Hseq ν n9 hν q hq (hqσ.trans_lt hσ) lam hlam
    obtain ⟨s, hsτ, hsl, hsκ⟩ := infra_79s_seq_shrink s0 hl0
    have hτ : s.τ = lam := by rw [hsτ, hτ0]; exact max_eq_left hlam0
    refine ⟨s, hτ ▸ hwl, hsl, ?_⟩
    have hinf : ℵ₀ ≤ Order.succ lam := hlam0.trans (Order.le_succ _)
    have hqs : #q.idx ≤ Order.succ lam := hqσ.trans (hσl.trans (Order.le_succ _))
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hsκ, hτ0, max_eq_left hlam0,
      Cardinal.add_eq_left hlam0 hlam0]
    exact (mul_le_mul' le_rfl hqs).trans (Cardinal.mul_eq_self hinf).le
  obtain ⟨s1, hs1w, hs1l, hs1c⟩ := hshort qA hAν hlen
  obtain ⟨s2, hs2w, hs2l, hs2c⟩ := hshort qA' hA'ν hlen'
  have hwν : #ιW < ν := hw
  obtain ⟨E1, hE1, hg1⟩ := infra_79s_m76_majority hW hνl f hf qA qB e htied s1 hs1l w hs1w hwν Sq
    (hs1c.trans hSτ)
  obtain ⟨E2, hE2, hg2⟩ := infra_79s_m76_majority hW hνl f hf qA' qB' e' htied' s2 hs2l w hs2w
    hwν Sq (hs2c.trans hSτ)
  obtain ⟨k, hk1, hk2⟩ := infra_76_two_good E1 E2 (c := Sq.τ + ℵ₀) le_add_self
    (hE1.trans (add_le_add (hs1c.trans hSτ) le_rfl))
    (hE2.trans (add_le_add (hs2c.trans hSτ) le_rfl)) hSl
  have d1 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map eA.symm id)
    (Sum.map_injective.mpr ⟨eA.symm.injective, Function.injective_id⟩) (hg1 k hk1)
  have d2 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _ (Sum.map eA'.symm id)
    (Sum.map_injective.mpr ⟨eA'.symm.injective, Function.injective_id⟩) (hg2 k hk2)
  have dk := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _
    (Sum.map id (fun b : ιW => (k, b)))
    (Sum.map_injective.mpr ⟨Function.injective_id, fun a b h => (Prod.ext_iff.mp h).2⟩) hDE
  have d1' : W.DiagramEq (X := qA.host) (Y := qB.host)
      (alignJoint eA (typeJoint (p := qA) (Sq.family k)))
      (alignJoint (e.symm.trans eA) (typeJoint (p := qB) w)) := by
    convert d1 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  have d2' : W.DiagramEq (X := qA'.host) (Y := qB'.host)
      (alignJoint eA' (typeJoint (p := qA') (Sq.family k)))
      (alignJoint (e'.symm.trans eA') (typeJoint (p := qB') w)) := by
    convert d2 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  have hx : (fun j => alignJoint eA (typeJoint (p := qA)
      (fun x : Sq.κIndex × ιW => Sq.family x.1 x.2)) (Sum.map id (fun b : ιW => (k, b)) j)) =
      alignJoint eA (typeJoint (p := qA) (Sq.family k)) := by
    funext t; rcases t with t | t <;> rfl
  have hy : (fun j => alignJoint eA' (typeJoint (p := qA')
      (fun x : Sq.κIndex × ιW => Sq.family x.1 x.2)) (Sum.map id (fun b : ιW => (k, b)) j)) =
      alignJoint eA' (typeJoint (p := qA') (Sq.family k)) := by
    funext t; rcases t with t | t <;> rfl
  rw [hx, hy] at dk
  have dk' : W.DiagramEq (X := qA.host) (Y := qA'.host)
      (alignJoint eA (typeJoint (p := qA) (Sq.family k)))
      (alignJoint eA' (typeJoint (p := qA') (Sq.family k))) := dk
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1')
    (W.diagram_trans _ _ _ _ _ _ dk' d2')

end
end AEC
