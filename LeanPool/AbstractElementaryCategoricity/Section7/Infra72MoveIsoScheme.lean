/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75ForthFreshpoint
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedWorkingScheme

/-!
One structural isomorphism of the two same-level objects agrees with a permitted arrow on a
bounded list and carries a pulled-back query onto the query in the target.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_72_move_iso_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    {α ι : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hα : #α < μ) (hι : #ι < μ) :
    ∃ (Z' : ι → Occurrence K S (W.asSystem hμ A))
      (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)),
      W.IsStructIso (X := A) (Y := B) ψ ∧
      (∀ a, ψ.mapOcc (xs a) = f.mapOcc (xs a)) ∧
      ∀ j, Z j = ψ.mapOcc (Z' j) := by
  classical
  let base : α → Occurrence K S (W.asSystem hμ B) := fun a => f.mapOcc (xs a)
  let ext : α ⊕ ι → Occurrence K S (W.asSystem hμ B) := Sum.elim base Z
  have hEqPush : W.DiagramEq (X := A) (Y := B) xs base := by
    have h := W.diagram_preserved A B f hf xs hα hα
    have he : (fun a => (⟨(xs a).1, f.onVertex (xs a).1 (xs a).2⟩ :
        Occurrence K S (W.asSystem hμ B))) = base := funext fun _ => rfl
    rw [he] at h
    exact h
  obtain ⟨zs, hzs, hD⟩ :=
    realize_extension_in_object W hW A B xs base ext hα hι (fun _ => rfl) hEqPush
  have hsum : #(α ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hα hι
  obtain ⟨ψ, hψ, hmatch⟩ := (W.diagram_iso A B zs ext hsum).mp hD
  refine ⟨fun j => zs (Sum.inr j), ψ, hψ, fun a => ?_, fun j => ?_⟩
  · have h := (hmatch (Sum.inl a)).symm
    have hbase : ext (Sum.inl a) = f.mapOcc (xs a) := rfl
    rw [hbase] at h
    change ψ.mapOcc (zs (Sum.inl a)) = f.mapOcc (xs a) at h
    rw [hzs a] at h
    exact h
  · have h := hmatch (Sum.inr j)
    have hZ : ext (Sum.inr j) = Z j := rfl
    rw [hZ] at h
    change Z j = ψ.mapOcc (zs (Sum.inr j)) at h
    exact h

end
end AEC
