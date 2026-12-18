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
- step: a bounded query from B is moved into A over the entire approximation sequence
- excerpt: eventual.pdf p. 45 "Given a query Z in B of size at most τ, saturation moves it into A
  over the entire sequence: there is Z0 ⊆ A, with the same enumeration, such that D(I, Z) = D(I,
  Z0). The total length |I| + |Z| is bounded. For mixed levels it is bounded at the originating
  level, and the mixed saturation clause applies."
- note: piece of `infra_610s_tied_at`. Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Moving a query over the sequence (Theorem 6.10 proof).** -/
theorem infra_610s_ta_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (hι : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A), General.infra78IsMoveMixed f seq Z Z0 := by
  classical
  let xs : seq.κIndex × p.idx → Occurrence K S (W.asSystem hν A) := fun ij => seq.family ij.1 ij.2
  obtain ⟨Z0, hZ0⟩ := infra_610s_move_mixed hW f hf hνμ xs Z seq.concat_bounded hι
  refine ⟨Z0, fun i => ?_⟩
  let ρ : p.idx ⊕ ι → (seq.κIndex × p.idx) ⊕ ι := Sum.map (fun j => (i, j)) id
  have hρ : Function.Injective ρ := Sum.map_injective.mpr
    ⟨fun a b h => (Prod.ext_iff.mp h).2, Function.injective_id⟩
  have hpre := WorkingScheme.diagramEq_precomp (W := W) A B _ _ ρ hρ hZ0
  convert hpre using 1 <;> funext t <;> cases t <;> rfl

end
end AEC
