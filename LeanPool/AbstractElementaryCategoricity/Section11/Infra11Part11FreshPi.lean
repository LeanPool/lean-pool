/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- step: A bounded jointly fresh list is consequently product-independent in the sense of
  Theorem 7.13.
- excerpt: aec.tex 4520 "Claim 11.10 then says that every jointly fresh finite tuple has this
  product type. A bounded jointly fresh list is consequently product-independent in the sense of
  Theorem 7.13." Every finite injective sublist of a jointly fresh list is jointly fresh, so the
  finite clause gives it the product of its singleton types (Definition 7.10).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A jointly fresh list is product-independent (Definition 7.10, tied) over the base. -/
theorem infra_11_11_fresh_pi (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hprod : FiniteFreshProduct K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y)) {ι : Type u}
    (labs : ι → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b) :
    General.ProductIndependentTied (freshList sf hsf (Gd.F Y) labs hlabs b) := by
  intro m ix hix
  obtain ⟨joint, E, hP, hS⟩ := hprod μ hμ X Y sf hsf geo m
    (fun i => labs (ix i)) (fun i => hlabs (ix i)) (fun i => b (ix i)) hpt hface
    (hfr.comp ix hix)
  exact ⟨joint, E, hP, hS⟩

end
end AEC
