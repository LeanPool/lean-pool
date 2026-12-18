/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: a bounded query from `B` is moved into `A` over any bounded list of `A`
- excerpt: aec.tex 2710 "At every desired query size whose approximation and testing costs are
  bounded at the originating level, it is computed by transporting sufficiently long approximations
  in A."
- note: piece of `infra_610s_exist`; the transport of a query is a move into `A` (Definition 5.2(3)
  saturation, aec.tex 2389, and the one-level diagram criterion of Definition 5.2(3)); single-model
  source `infra_78_move_mixed`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Mixed move (any scheme).** For an arrow `f : A → B` from level `ν` to level `μ ≥ ν`, a list
`xs` in `A` and a query `Z` in `B`, both bounded below `ν`, there is `Z0` in `A` with the joint
diagram of `(xs, Z0)` equal to that of `(f xs, Z)`. -/
theorem infra_610s_move_mixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {α ι : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hα : #α < ν) (hι : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
      W.DiagramEq (X := A) (Y := B) (Sum.elim xs Z0)
        (Sum.elim (fun a => f.mapOcc (xs a)) Z) := by
  classical
  have hsat : IsSaturated W := hW.2.2.1
  let base : α → Occurrence K S (W.asSystem hμ B) := fun a => f.mapOcc (xs a)
  have hEqPush : W.DiagramEq (X := A) (Y := B) xs base :=
    W.diagram_preserved A B f hf xs hα (hα.trans_le hνμ)
  -- saturation (Definition 5.2(3)) realizes the joint diagram of `(f xs, Z)` over `xs` at `ν`
  obtain ⟨Zext, g, zs, hg, hzs, hzsEq⟩ :=
    hsat.saturated A B xs base (Sum.elim base Z) hα hι (fun _ => rfl) hEqPush
  have hEqZsInl : W.DiagramEq (X := A) (Y := Zext) xs (fun a => zs (Sum.inl a)) := by
    have h := W.diagram_preserved A Zext g hg xs hα hα
    have e : (fun a => zs (Sum.inl a)) = fun i => ⟨(xs i).1, g.onVertex (xs i).1 (xs i).2⟩ :=
      funext hzs
    rw [e]; exact h
  -- one level: equal diagrams are matched by a structural isomorphism `A ≃ Zext`
  obtain ⟨φ, hφiso, hφ⟩ := (W.diagram_iso A Zext xs (fun a => zs (Sum.inl a)) hα).mp hEqZsInl
  have hbij := W.isStructIso_bijective A Zext φ hφiso
  let Z0 : ι → Occurrence K S (W.asSystem hν A) := fun j =>
    ⟨(zs (Sum.inr j)).1, Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2⟩
  have hφjoint : ∀ t, zs t = φ.mapOcc (Sum.elim xs Z0 t) := by
    rintro (a | j)
    · exact hφ a
    · change zs (Sum.inr j) = ⟨(zs (Sum.inr j)).1, φ.onVertex (zs (Sum.inr j)).1
        (Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2)⟩
      rw [Function.surjInv_eq (hbij (zs (Sum.inr j)).1).2]
  have hcard : #(α ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hα hι
  have hPushφ : W.DiagramEq (X := A) (Y := Zext) (Sum.elim xs Z0) zs := by
    have h := W.diagram_preserved A Zext φ (W.structural_iso A Zext φ hφiso) (Sum.elim xs Z0)
      hcard hcard
    have heq : (fun t => (⟨(Sum.elim xs Z0 t).1, φ.onVertex _ (Sum.elim xs Z0 t).2⟩ :
        Occurrence K S (W.asSystem hν Zext))) = zs := funext fun t => (hφjoint t).symm
    rwa [heq] at h
  exact ⟨Z0, W.diagram_trans _ _ _ _ _ _ hPushφ hzsEq⟩

end
end AEC
