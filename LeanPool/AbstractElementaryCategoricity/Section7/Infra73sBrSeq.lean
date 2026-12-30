/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an approximation list of bounded length
- excerpt: aec.tex 2866 "Choose an infinite χ large enough ... for the approximation lists for q
  and its
  marginal p ... These choices are uniform in σ. Increasing χ if necessary, all the supports in the
  chosen
  approximation lists have cardinality at most χ."; aec.tex 2868 "Let J_0 consist of the supports
  of the
  approximation lists ... Its size has a bound depending only on σ."
- note: piece of `infra_73s_br_core`. Definition 6.8 bounds the exceptional indices of every query
  (`few_exceptions`), so any subfamily of an approximation list with the same τ is again one;
  keeping
  (τ + ℵ₀)⁺ of its rows makes the list size a function of τ, as "a bound depending only on σ"
  requires.
  Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, block restriction: a sublist of length (τ + ℵ₀)⁺ is an approximation list (any
  scheme).** -/
theorem infra_73s_br_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {base : W.Object μ hμ}
    {p : TupleOver K S W hμ base} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ seq' : ApproximationSequence p, seq'.τ = seq.τ ∧
      #seq'.κIndex = Order.succ (seq.τ + ℵ₀) ∧
      ∀ k, ∃ k', seq'.family k = seq.family k' := by
  classical
  obtain ⟨X, hX⟩ := Cardinal.le_mk_iff_exists_set.mp (Order.succ_le_of_lt hlong)
  refine ⟨{
    τ := seq.τ
    κIndex := X
    family := fun i => seq.family i.val
    concat_bounded := by
      refine lt_of_le_of_lt ?_ seq.concat_bounded
      refine mk_le_of_injective (f := fun x : X × p.idx => (x.1.val, x.2)) ?_
      rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨a', ha'⟩, b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    few_exceptions := by
      intro ι Z hι
      refine le_trans ?_ (seq.few_exceptions Z hι)
      refine mk_le_of_injective (f := fun i => ⟨i.val.val, i.property⟩) ?_
      rintro ⟨⟨a, ha⟩, h⟩ ⟨⟨a', ha'⟩, h'⟩ hh
      simp only [Subtype.mk.injEq] at hh
      subst hh
      rfl }, rfl, hX, fun k => ⟨k.val, rfl⟩⟩

end
end AEC
