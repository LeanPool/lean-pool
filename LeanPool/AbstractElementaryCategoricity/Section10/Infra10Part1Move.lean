/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:21-23
- step: "To evaluate that test, the free-extension construction moves c into A, over enough of
  the chosen approximations for p." ... "The mixed-level construction uses the same rule with the
  bounds taken below the input level."
- The move for an arbitrary working scheme (Definition 5.2(3) saturation, then homogeneity at the
  level of `A`); the single-model form is `infra_78_move_mixed`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A list `Z` from `B`, bounded at the level `ν` of `A`, has a copy in `A` with the same joint
diagram over a bounded list `xs` of `A` pushed along the arrow `A → B` (`ν ≤ μ`). -/
theorem infra_10_1_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hsat : IsSaturated W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {α ι : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hα : #α < ν) (hι : #ι < ν) :
    ∃ Z' : ι → Occurrence K S (W.asSystem hν A),
      W.DiagramEq (X := A) (Y := B) (Sum.elim xs Z')
        (Sum.elim (fun a => ⟨(xs a).1, f.onVertex (xs a).1 (xs a).2⟩) Z) := by
  classical
  let base : α → Occurrence K S (W.asSystem hμ B) :=
    fun a => ⟨(xs a).1, f.onVertex (xs a).1 (xs a).2⟩
  let ext : α ⊕ ι → Occurrence K S (W.asSystem hμ B) := Sum.elim base Z
  have hEqPush : W.DiagramEq (X := A) (Y := B) xs base :=
    W.diagram_preserved A B f hf xs hα (hα.trans_le hνμ)
  obtain ⟨Zext, g, zs, hg, hzs, hzsEq⟩ :=
    hsat.saturated A B xs base ext hα hι (fun _ => rfl) hEqPush
  have hPushG : W.DiagramEq (X := A) (Y := Zext) xs
      (fun a => ⟨(xs a).1, g.onVertex (xs a).1 (xs a).2⟩) :=
    W.diagram_preserved A Zext g hg xs hα hα
  have hxsZs : (fun a => (⟨(xs a).1, g.onVertex (xs a).1 (xs a).2⟩ :
      Occurrence K S (W.asSystem hν Zext))) = fun a => zs (Sum.inl a) :=
    funext fun a => (hzs a).symm
  have hEqZsInl : W.DiagramEq (X := A) (Y := Zext) xs (fun a => zs (Sum.inl a)) := by
    rw [← hxsZs]; exact hPushG
  obtain ⟨φ, hφiso, hφ⟩ := (W.diagram_iso A Zext xs (fun a => zs (Sum.inl a)) hα).mp hEqZsInl
  have hφbij := W.isStructIso_bijective A Zext φ hφiso
  have hφperm : W.permitted (X := A) (Y := Zext) φ := W.structural_iso A Zext φ hφiso
  let inv : ∀ v, ((W.asSystem hν Zext).obj v).carrier → ((W.asSystem hν A).obj v).carrier :=
    fun v z => (Equiv.ofBijective _ (hφbij v)).symm z
  have hinv : ∀ v z, φ.onVertex v (inv v z) = z :=
    fun v z => (Equiv.ofBijective _ (hφbij v)).apply_symm_apply z
  let Z' : ι → Occurrence K S (W.asSystem hν A) :=
    fun j => ⟨(zs (Sum.inr j)).1, inv _ (zs (Sum.inr j)).2⟩
  let jointA : α ⊕ ι → Occurrence K S (W.asSystem hν A) := Sum.elim xs Z'
  have hφjoint : ∀ t, zs t = ⟨(jointA t).1, φ.onVertex (jointA t).1 (jointA t).2⟩ := by
    intro t
    cases t with
    | inl a => exact hφ a
    | inr j =>
      simp only [jointA, Sum.elim_inr, Z']
      exact (congrArg (Sigma.mk (zs (Sum.inr j)).1) (hinv _ (zs (Sum.inr j)).2)).symm
  have hcard : #(α ⊕ ι) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite ν hν) hα hι
  have hPushφ : W.DiagramEq (X := A) (Y := Zext) jointA zs := by
    have h := W.diagram_preserved A Zext φ hφperm jointA hcard hcard
    have heq : (fun t => (⟨(jointA t).1, φ.onVertex (jointA t).1 (jointA t).2⟩ :
        Occurrence K S (W.asSystem hν Zext))) = zs := funext fun t => (hφjoint t).symm
    rwa [heq] at h
  exact ⟨Z', W.diagram_trans A Zext B jointA zs ext hPushφ hzsEq⟩

end
end AEC
