/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:719-724
- step: equal bounded G_L-diagrams at one level give a pointed system isomorphism of the faces,
  agreeing with a structural isomorphism carrying the one list to the other.
- excerpt: aec.tex 4456 "The comparison just obtained is an equality of G_L-diagrams ... The
  established working package therefore gives a system isomorphism F_i: Y ≃ V taking a to a_i and
  fixing the displayed tuple c. It carries every lower vertex onto its counterpart and preserves
  the pointed closure"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Diagram equality of bounded lists in two objects of one level gives a structural isomorphism
(`W.diagram_iso`), which is permitted, hence an arrow of Definition 11.1 of the faces, bijective at
every vertex (aec.tex 4456). -/
theorem infra_11_11_fl_iso_of_diag {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}} {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (Y V : W.Object μ hμ) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ Y)) (ys : α → Occurrence K S (W.asSystem hμ V))
    (hα : #α < μ) (h : W.DiagramEq (X := Y) (Y := V) xs ys) :
    ∃ (sf : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ V))
      (E : PointedSystemMap (Gd.P Y) (Gd.P V)),
      (∀ t, Function.Bijective (E.onVertex t)) ∧ SchemeFacesAgreeP E sf (Gd.F Y) (Gd.F V) ∧
      ∀ i, ys i = ⟨(xs i).1, sf.onVertex (xs i).1 (xs i).2⟩ := by
  obtain ⟨sf, hiso, hys⟩ := (W.diagram_iso Y V xs ys hα).mp h
  obtain ⟨E, hag⟩ := (Gd.permitted_iff μ μ hμ hμ Y V sf).mp (W.structural_iso Y V sf hiso)
  refine ⟨sf, E, fun t => ?_, hag, hys⟩
  obtain ⟨v, rfl⟩ := (Gd.F Y).vertex.surjective t
  obtain ⟨hv, hx⟩ := hag v
  have hcast : ∀ {a b : Finset (Fin n)} (h : a = b),
      Function.Bijective (castCarrier (Y := Gd.G V) h) := by
    intro a b h
    subst h
    exact Function.bijective_id
  have hcomp : (castCarrier hv ∘ (E.onVertex ((Gd.F Y).vertex v))) ∘ ((Gd.F Y).carrier v) =
      ((Gd.F V).carrier v) ∘ (sf.onVertex v) := funext fun x => (hx x).symm
  have hR : Function.Bijective (((Gd.F V).carrier v) ∘ (sf.onVertex v)) :=
    ((Gd.F V).carrier v).bijective.comp (W.isStructIso_bijective Y V sf hiso v)
  rw [← hcomp] at hR
  have h1 := (Function.Bijective.of_comp_iff _ ((Gd.F Y).carrier v).bijective).mp hR
  exact (Function.Bijective.of_comp_iff' (hcast hv) _).mp h1

end
end AEC
