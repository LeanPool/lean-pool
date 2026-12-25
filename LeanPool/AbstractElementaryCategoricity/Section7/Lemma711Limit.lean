/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.TiedListChain
public import LeanPool.AbstractElementaryCategoricity.Section6.LocalCharacterTied

/-!
# Lemma 7.11, limit step (tied)

At a limit stage `j` of a `TiedListWitnessingChain` (no predecessor, not the first stage), if a
finite tuple `p` over `M_j` (realized at the base level) has `tp(p/Mᵢ)` free from `A` for every
`i < j`, then `tp(p/M_j)` is free from `A`.  The paper: "local character for the finite tuple
`x` gives a proper stage `i < j` from which `x/M_j` is free; the induction hypothesis and
transitivity give freeness from `A`."  This is exactly the second clause of the tied
Proposition 6.13 (`proposition_6_13`, which packages local character + transitivity), applied to
the stages below `j` re-indexed by their order type (`Ordinal.enum`), with union `M_j`
(the `continuous` field of the chain).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}}


/-- The stages below a limit stage `j`, as a `SameLevelChain` with union `M_j`. -/
def infra711BelowChain {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A : P.scheme.Object μ hμ} {L : TupleList P.scheme hμ A} [LinearOrder L.δ]
    [WellFoundedLT L.δ] (C : TiedListWitnessingChain L) (j : WithTop L.δ)
    (hnc : ∀ i, ¬ i ⋖ j) (hex : ∃ i, i < j) : SameLevelChain P hμ := by
  classical
  let α := {i : WithTop L.δ // i < j}
  let r : α → α → Prop := (· < ·)
  let e : (k : Ordinal.{u}) → k < Ordinal.type r → α := fun k hk => Ordinal.enum r ⟨k, hk⟩
  have emono : ∀ {k k' : Ordinal.{u}} (hk : k < Ordinal.type r) (hk' : k' < Ordinal.type r),
      k ≤ k' → (e k hk).val ≤ (e k' hk').val := by
    intro k k' hk hk' hkk'
    have := (Ordinal.enum_le_enum r (o₁ := ⟨k', hk'⟩) (o₂ := ⟨k, hk⟩)).2 hkk'
    exact not_lt.1 this
  exact
  { δ := Ordinal.type r
    hlim := by
      obtain ⟨i0, hi0⟩ := hex
      have hne : Nonempty α := ⟨⟨i0, hi0⟩⟩
      have hpos : (0 : Ordinal.{u}) < Ordinal.type r :=
        pos_iff_ne_zero.2 (Ordinal.type_ne_zero_iff_nonempty.2 hne)
      refine ⟨hpos, (Order.isSuccLimit_iff _).2 ⟨not_isMin_iff.2 ⟨0, hpos⟩, ?_⟩⟩
      intro b hb
      let m : α := e b hb.lt
      apply hnc m.val
      refine ⟨m.property, fun y hmy hyj => ?_⟩
      let a : α := ⟨y, hyj⟩
      have hta : Ordinal.typein r a ≤ b := hb.le_of_lt (Ordinal.typein_lt_type r a)
      have h1 : (e _ (Ordinal.typein_lt_type r a)).val ≤ m.val := emono _ _ hta
      have h2 : e _ (Ordinal.typein_lt_type r a) = a := Ordinal.enum_typein r a
      rw [h2] at h1
      exact absurd hmy (not_lt.2 h1)
    obj := fun k hk => C.stage (e k hk).val
    le := fun hk hk' hkk' => C.step (emono hk hk' hkk')
    le_arrow := fun hk hk' hkk' => C.step_arrow _
    le_comp := fun hi hj hk hij hjk => by
      apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
    unionObj := C.stage j
    toUnion := fun k hk => C.step (e k hk).property.le
    toUnion_arrow := fun k hk => C.step_arrow _
    toUnion_comp := fun hi hj hij => by
      apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
    joint := fun x => by
      obtain ⟨v, y⟩ := x
      obtain ⟨i, h, y', hy⟩ := C.continuous j hnc hex v y
      let a : α := ⟨i, h⟩
      refine ⟨Ordinal.typein r a, Ordinal.typein_lt_type r a, ?_⟩
      have key : ∀ b : α, b = a → ∃ z : Occurrence K oneVertexShape
          (P.scheme.asSystem hμ (C.stage b.val)), pushOcc (C.step b.property.le) z = ⟨v, y⟩ := by
        rintro b rfl
        exact ⟨⟨v, y'⟩, by rw [← hy]⟩
      exact key _ (Ordinal.enum_typein r a) }


end
end AEC
