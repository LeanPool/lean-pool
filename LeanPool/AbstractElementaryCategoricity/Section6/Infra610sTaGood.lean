/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sMoveMixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme
- step: a long approximation sequence has a row good for any two queries of size at most τ
- excerpt: eventual.pdf p. 45 "For each single query these are realized by some v_i ∈ A ⊆ B, since
  fewer than κ indices are exceptional."
- note: piece of `infra_610s_tied_at`. Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **A common good row (Theorem 6.10 proof).** For two queries in `A` of size at most `τ`,
some row of a long approximation sequence answers both as `p`. -/
theorem infra_610s_ta_good {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {A : W.Object ν hν}
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) {ι ι' : Type u}
    (Z0 : ι → Occurrence K S (W.asSystem hν A)) (Z0' : ι' → Occurrence K S (W.asSystem hν A))
    (hι : #ι ≤ seq.τ) (hι' : #ι' ≤ seq.τ) :
    ∃ j : seq.κIndex,
      W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) Z0) (seqJoint (seq.family j) Z0) ∧
      W.DiagramEq (X := p.host) (Y := A) (typeJoint (p :=
        p) Z0') (seqJoint (seq.family j) Z0') := by
  classical
  let E := {i : seq.κIndex // ¬ W.DiagramEq (X := p.host) (Y := A)
    (typeJoint Z0) (seqJoint (seq.family i) Z0)}
  let E' := {i : seq.κIndex // ¬ W.DiagramEq (X := p.host) (Y := A)
    (typeJoint Z0') (seqJoint (seq.family i) Z0')}
  by_contra hno
  push Not at hno
  let F : seq.κIndex → E ⊕ E' := fun i =>
    if h : W.DiagramEq (X := p.host) (Y := A) (typeJoint Z0) (seqJoint (seq.family i) Z0)
    then Sum.inr ⟨i, hno i h⟩ else Sum.inl ⟨i, h⟩
  have hF : Function.Injective F := by
    intro a b hab
    simp only [F] at hab
    split_ifs at hab <;> first
      | exact congrArg Subtype.val (Sum.inl_injective hab)
      | exact congrArg Subtype.val (Sum.inr_injective hab)
  have h0 : ℵ₀ ≤ seq.τ + ℵ₀ := le_add_self
  have hle : #seq.κIndex ≤ seq.τ + ℵ₀ := by
    refine (mk_le_of_injective hF).trans ?_
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add ((seq.few_exceptions Z0 hι).trans (add_le_add hι le_rfl))
      ((seq.few_exceptions Z0' hι').trans (add_le_add hι' le_rfl))).trans (add_eq_self h0).le
  exact absurd hle (not_le.mpr hlong)

end
end AEC
