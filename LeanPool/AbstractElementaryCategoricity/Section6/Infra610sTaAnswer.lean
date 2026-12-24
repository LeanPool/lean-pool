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
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: the majority answer on a query of B does not depend on the chosen good row
- excerpt: eventual.pdf p. 45 "Define the answer on Z to be the majority of D(v_i, Z), equivalently
  the answer p↾Z0. Equation (3) preserves every entry of the sequence, so this definition is
  independent of the chosen Z0 and retains the same exception estimate."
- note: piece of `infra_610s_tied_at`. Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Independence of the row (Theorem 6.10 proof).** On a move `Z0` into `A` of a query `Z`
of `B`, two rows that answer `Z0` as `p` have the same diagram with `Z` in `B`. -/
theorem infra_610s_ta_answer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (h : General.infra78IsMoveMixed f seq Z Z0) (i k : seq.κIndex)
    (hi : W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) Z0) (seqJoint (seq.family i) Z0))
    (hk : W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) Z0) (seqJoint (seq.family k) Z0)) :
    W.DiagramEq (X := B) (Y := B)
      (seqJoint (fun j => ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z)
      (seqJoint (fun j => ⟨(seq.family k j).1,
        f.onVertex (seq.family k j).1 (seq.family k j).2⟩) Z) := by
  have hik := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hi) hk
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (h i))
    (W.diagram_trans _ _ _ _ _ _ hik (h k))

end
end AEC
