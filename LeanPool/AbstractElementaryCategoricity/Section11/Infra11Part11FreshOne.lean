/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge

/-!
- result: Claim 11.11 (Free lifts preserve freshness), inside Theorem 11.9's proof
- step: the fresh singleton type at an active label is unique (Claim 11.10 for one coordinate).
- excerpt: aec.tex 4504 "For each active s, let p_{s^X} denote the unique fresh singleton type
  given by the claim"; 4506 "Bounded jointly fresh lists have a unique whole type specified by
  their labels". Proof: Claim 11.10 (`GLSchemeData.fresh`) for the one-coordinate tuple, read in
  `G_L` by `infra_11_11_type_bridge`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Two fresh singletons over `X` with the same active label have the same type over `X`. -/
theorem infra_11_11_fresh_one (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (s : Finset (Fin n)) (hs : s ∈ L)
    (a0 : ((Gd.G Y0).vertex s).carrier) (a1 : ((Gd.G Y1).vertex s).carrier)
    (hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (hfr0 : JointlyFreshIndexed g0 (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a0))
    (hfr1 : JointlyFreshIndexed g1 (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a1)) :
    SameGaloisType
      (asTuple sf0 hf0 (fun _ : PUnit.{u+1} =>
        (Gd.F Y0).toOccurrence (⟨s, hs, a0⟩ : Coordinate (Gd.G Y0))))
      (asTuple sf1 hf1 (fun _ : PUnit.{u+1} =>
        (Gd.F Y1).toOccurrence (⟨s, hs, a1⟩ : Coordinate (Gd.G Y1))))
      (Equiv.refl _) (Equiv.refl _) := by
  have hinj : Function.Injective (fun _ : Fin 1 => PUnit.unit.{u+1}) :=
    fun a b _ => Subsingleton.elim a b
  have h := Gd.fresh μ hμ (Gd.G X) (Gd.G Y0) (Gd.G Y1) (Gd.P X) (Gd.P Y0) (Gd.P Y1)
    (Gd.uniform μ hμ X) (Gd.uniform μ hμ Y0) (Gd.uniform μ hμ Y1) g0 g1 hp0 hp1 1
    (fun _ => s) (fun _ => hs) (fun _ => a0) (fun _ => a1)
    (hfr0.comp (fun _ : Fin 1 => PUnit.unit) hinj) (hfr1.comp (fun _ : Fin 1 => PUnit.unit) hinj)
  exact infra_11_11_type_bridge K S W Gd μ hμ X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1
    hface0 hface1 1 (fun _ => s) (fun _ => hs) (fun _ => a0) (fun _ => a1) h
    (fun _ : PUnit.{u+1} => 0)

end
end AEC
