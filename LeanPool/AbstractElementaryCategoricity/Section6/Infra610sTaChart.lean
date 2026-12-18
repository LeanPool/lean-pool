/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme
- step: B has a well-ordered chart
- excerpt: eventual.pdf p. 45 "In a well-ordered chart of B prescribe the majority answers on every
  query of size at most τ"; p. 44 "The presentation is an object of the current scheme;
  categoricity in the package gives an isomorphism with A."
- note: piece of `infra_610s_tied_at`. The chart is the padded well-order `RetWell μ` of the
  natural presentation (Definition 5.2(3) homogeneity on the empty list gives the structural
  isomorphism). Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **A well-ordered chart (Theorem 6.10 proof).** -/
theorem infra_610s_ta_chart {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}} (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (B : W.Object μ hμ) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : Nonempty I) (_ : Fact (IsPadded I))
      (_ : WellFoundedLT I) (hI : #I = μ)
      (ψ : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ ((tail.N.atLevel hμ).pres I hI))),
      W.IsStructIso (X := B) (Y := (tail.N.atLevel hμ).pres I hI) ψ := by
  classical
  have hμinf := W.eligible_infinite μ hμ
  have hR := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  have hne : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hR]; exact (aleph0_pos.trans_le hμinf).ne')
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  let P := (tail.N.atLevel hμ).pres (RetWell μ) hR
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso B P _ _ h0).1 (W.diagram_empty B P)
  exact ⟨RetWell μ, inferInstance, hne, inferInstance, inferInstance, hR, ψ, hψ⟩

end
end AEC
