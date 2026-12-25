/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an arrow A → A fixing a long approximation list of q pointwise does not change q
- excerpt: aec.tex 2876 "The approximation lists for q^0 and p lie in A_*. Their majority
  evaluations show
  that q^0 and p over A are free from A_*. Also, an isomorphism f: A_* ≃ A may be chosen to fix
  those
  bounded lists, by bounded diagram homogeneity. The transport assertion for free types then gives
  f q^0 ↾ A_* = q."
- note: piece of `infra_73s_alt2_of_block`; port of `infra_73_restrict_fixed` (AltTwoTied.lean): the
  differing test (`infra_72_differing_test`, testing theorem at arity σ) against the majority of
  the fixed
  list. The block copy A_* ≤ A followed by f: A_* ≃ A is one arrow g: A → A. "Choose an infinite χ
  large
  enough for the testing theorem at arity σ" (2866) is the bound `c`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, a fixing arrow keeps the type (any scheme).** -/
theorem infra_73s_restrict_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          SameGaloisType q (q.restrict g hg) (Equiv.refl q.idx) (Equiv.refl q.idx) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.g, tail.T, tail.subclass, ?_⟩
  intro μ hμT hμ A q hq hidx seq hc hτμ hlong g hg hfix
  by_contra hneq
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hμT q (q.restrict g hg)
    (Equiv.refl _) (Equiv.refl _) hq hq hidx hneq
  apply hnot
  have hmu := W.eligible_infinite μ hμ
  have hmax : max #q.idx ℵ₀ = #q.idx + ℵ₀ := (Cardinal.add_eq_max' le_rfl).symm
  have hβτ : #β ≤ seq.τ := hβ.trans (hmax ▸ hc)
  have hβμ : #β < μ := hβτ.trans_lt hτμ
  have hκ : #β + ℵ₀ < #seq.κIndex := (add_le_add hβτ le_rfl).trans_lt hlong
  -- the fixing arrow preserves the joint of every member of the list with `Y`
  have hpres : ∀ i, W.DiagramEq (X := A) (Y := A) (seqJoint (seq.family i) Y)
      (seqJoint (seq.family i) (General.pushParams g Y)) := by
    intro i
    have hcard : #(q.idx ⊕ β) < μ := by
      rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hmu hidx hβμ
    have h := W.diagram_preserved A A g hg (seqJoint (seq.family i) Y) hcard hcard
    have e : (fun t => (⟨(seqJoint (seq.family i) Y t).1,
        g.onVertex _ (seqJoint (seq.family i) Y t).2⟩ : Occurrence K S (W.asSystem hμ A))) =
        seqJoint (seq.family i) (General.pushParams g Y) := by
      funext t
      rcases t with j | k
      · exact hfix i j
      · rfl
    rw [e] at h
    exact h
  -- so the type on the moved query is the majority value on `Y`
  have hmaj : IsMajorityValue seq Y q.hν q.host
      (typeJoint (p := q) (General.pushParams g Y)) := by
    have hfew := infra_72_majority_eq_type seq (General.pushParams g Y) hβτ
    refine le_trans (Cardinal.mk_le_of_injective (f := fun i => ⟨i.val, fun hgood =>
      i.property (W.diagram_trans _ _ _ _ _ _ (hpres i.val) hgood)⟩) ?_) hfew
    intro a b hab
    simp only [Subtype.mk.injEq] at hab
    exact Subtype.ext hab
  have hU := infra_72_majority_unique seq Y _ _ hmaj (infra_72_majority_eq_type seq Y hβτ) hκ
  have e1 : alignJoint (Equiv.refl _) (typeJoint (p := q) Y) = typeJoint (p := q) Y :=
    funext (by rintro (j | k) <;> rfl)
  have e2 : alignJoint (Equiv.refl (q.restrict g hg).idx) (typeJoint (p := q.restrict g hg) Y) =
      typeJoint (p := q) (General.pushParams g Y) :=
    funext (by rintro (j | k) <;> rfl)
  rw [e1]
  have h' : W.DiagramEq (X := q.host) (Y := q.host) (typeJoint (p := q) Y)
      (typeJoint (p := q) (General.pushParams g Y)) := W.diagram_symm _ _ _ _ hU
  rw [← e2] at h'
  exact h'

end
end AEC
