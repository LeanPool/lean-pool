/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: an approximation sequence can be cut down to length the successor of its query size
- excerpt: aec.tex 2916 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this
  type inside A, where τ < ν."
- note: piece of `infra_79s_m76_approx`; Definition 6.8 passes to any subfamily of the indices (the
  exception sets only shrink). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Shortening an approximation sequence.** A long approximation sequence has a subfamily of
length exactly `(τ + ℵ₀)⁺`, still an approximation sequence at the same query size. -/
theorem infra_79s_seq_shrink {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p : TupleOver K S W hμ A} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ s : ApproximationSequence p, s.τ = seq.τ ∧ s.τ + ℵ₀ < #s.κIndex ∧
      #s.κIndex = Order.succ (seq.τ + ℵ₀) := by
  classical
  have hle : Order.succ (seq.τ + ℵ₀) ≤ #seq.κIndex := Order.succ_le_of_lt hlong
  obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.mp hle
  refine ⟨⟨seq.τ, s, fun k => seq.family k.val, ?_, ?_⟩, rfl, ?_, hs⟩
  · refine lt_of_le_of_lt ?_ seq.concat_bounded
    exact Cardinal.mk_le_of_injective (f := fun x : s × p.idx => (x.1.val, x.2))
      (fun a b h => Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
  · intro ι Z hι
    refine le_trans ?_ (seq.few_exceptions Z hι)
    exact Cardinal.mk_le_of_injective
      (f := fun x => (⟨x.val.val, x.property⟩ :
        {i : seq.κIndex // ¬ W.DiagramEq (X := p.host) (Y := A)
        (typeJoint Z) (seqJoint (seq.family i) Z)}))
      (fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  · change seq.τ + ℵ₀ < #s
    rw [hs]
    exact Order.lt_succ_of_not_isMax (not_isMax _)

end
end AEC
