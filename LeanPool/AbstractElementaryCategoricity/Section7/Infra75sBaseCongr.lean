/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: tied freeness depends on the base tuple only through its bounded diagrams
- excerpt: aec.tex 2904 "For every bounded c in Y, Lemma 7.2 says that (b, c)/W is free from X.
  Hence x and (b, c) have product over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_75_tiedFree_base_congr`. Not a
  repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Tied freeness, base congruence (any scheme).** -/
theorem infra_75s_base_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (p : TupleOver K S W hμ A)
    {ν' : Cardinal.{u}} {hν' : ν' ∈ W.eligible} {H' : W.Object ν' hν'}
    {incl' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν' H')}
    (hincl' : W.permitted (X := A) (Y := H') incl')
    (val' : p.idx → Occurrence K S (W.asSystem hν' H'))
    (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx)
    (hD : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ A)),
      #ι < μ → W.DiagramEq (X := H') (Y := p.host)
        (typeJoint (p := (⟨ν', hν', H', incl', hincl', p.idx, val'⟩ :
          TupleOver K S W hμ A)) Z) (typeJoint (p := p) Z))
    (hT : General.IsTiedFreeMixed f p qB eB) :
    General.IsTiedFreeMixed f (⟨ν', hν', H', incl', hincl', p.idx, val'⟩ :
      TupleOver K S W hμ A) qB eB := by
  let p' : TupleOver K S W hμ A := ⟨ν', hν', H', incl', hincl', p.idx, val'⟩
  intro seq' ι Z Z0 hlong hι hιμ hmv
  let seq : ApproximationSequence p :=
    { τ := #ι
      κIndex := seq'.κIndex
      family := seq'.family
      concat_bounded := seq'.concat_bounded
      few_exceptions := fun {ι'} Z' h' => by
        have h0 := seq'.few_exceptions Z' (h'.trans hι)
        refine le_trans (Cardinal.mk_le_of_injective (f := fun s => (⟨s.val, ?_⟩ :
          {i : seq'.κIndex // ¬ W.DiagramEq (X := p'.host) (Y := A)
            (typeJoint (p := p') Z') (seqJoint (seq'.family i) Z')})) ?_) h0
        · intro hc
          apply s.property
          have d := hD Z' (h'.trans_lt hιμ)
          exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d) hc
        · intro s1 s2 h
          have h2 := congrArg Subtype.val h
          exact Subtype.ext h2 }
  have hlong' : seq.τ + ℵ₀ < #seq.κIndex :=
    show #ι + ℵ₀ < #seq'.κIndex from (add_le_add hι le_rfl).trans_lt hlong
  have T := hT seq Z Z0 hlong' le_rfl hιμ hmv
  have d := hD Z0 hιμ
  exact W.diagram_trans _ _ _ _ _ _ d T

end
end AEC
