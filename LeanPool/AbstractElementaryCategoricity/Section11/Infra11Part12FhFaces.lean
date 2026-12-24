/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhOcc

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: G_L maps agreeing with sg, sh and sg; sh compose to the map agreeing with the composite.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it
  is not named in the system structure."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: SchemeFacesAgree at each
  vertex; face vertex maps are equivalences, carriers are equivalences.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem castCarrier_trans_faces {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L} {a b c : Finset (Fin n)}
    (e1 : a = b) (e2 : b = c) (x : (Y.vertex a).carrier) :
    castCarrier e2 (castCarrier e1 x) = castCarrier (e1.trans e2) x := by
  subst e1; subst e2; rfl

theorem castCarrier_inj_faces {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L} {a b : Finset (Fin n)}
    (e : a = b) {x y : (Y.vertex a).carrier} (h : castCarrier e x = castCarrier e y) : x = y := by
  subst e; exact h

/-- Agreement with faces is compatible with composition (aec.tex 4528). -/
theorem infra_11_12_fh_faces {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {hρ : ρ ∈ W.eligible} {X : W.Object μ hμ} {U : W.Object ν hν} {Y : W.Object ρ hρ}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gx Gu Gy : GeometricSystem K n L}
    {PX : Gx.IsPointed D} {PU : Gu.IsPointed D} {PY : Gy.IsPointed D}
    (g : GeometricArrow K Gx Gu) (h : PointedSystemMap PU PY) (f : PointedSystemMap PX PY)
    (sg : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν U))
    (sh : SystemArrow K S (W.asSystem hν U) (W.asSystem hρ Y))
    (Fx : SchemeFace W hμ X Gx) (Fu : SchemeFace W hν U Gu) (Fy : SchemeFace W hρ Y Gy)
    (hg : SchemeFacesAgree g sg Fx Fu) (hh : SchemeFacesAgreeP h sh Fu Fy)
    (hf : SchemeFacesAgreeP f (SystemArrow.comp sg sh) Fx Fy) :
    ∀ t, (h.onVertex t).comp (g.onVertex t) = f.onVertex t := by
  intro t
  obtain ⟨w, rfl⟩ := Fx.vertex.surjective t
  ext z
  obtain ⟨x, rfl⟩ := (Fx.carrier w).surjective z
  obtain ⟨e1, h1⟩ := hg w
  obtain ⟨e2, h2⟩ := hh w
  obtain ⟨e3, h3⟩ := hf w
  apply castCarrier_inj_faces e3
  rw [← h3]
  change _ = Fy.carrier w (sh.onVertex w (sg.onVertex w x))
  rw [h2, h1, PointedSystemMap.onVertex_castCarrier_occ, castCarrier_trans_faces]
  rfl

end
end AEC
