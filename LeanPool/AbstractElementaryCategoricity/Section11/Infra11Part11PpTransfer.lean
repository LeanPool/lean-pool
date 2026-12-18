/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:734-736
- step: Claim 11.10 then says that every jointly fresh finite tuple has this product type.
- excerpt: aec.tex 4462 "Claim 11.10 then says that every jointly fresh finite tuple has this
  product type." Two jointly fresh k-tuples with the same labels have the same type over X: Claim
  11.10 (`GLSchemeData.fresh`) read in `G_L` by `infra_11_11_type_bridge` (the k-coordinate version
  of `infra_11_11_fresh_one`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_pp_transfer (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gd.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gd.G Y1).vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed g0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed g1 labs hlabs b1) :
    SameGaloisType ((freshList sf0 hf0 (Gd.F Y0) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b0 j.down)).subConcat k ULift.up)
      ((freshList sf1 hf1 (Gd.F Y1) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b1 j.down)).subConcat k ULift.up)
      (Equiv.refl _) (Equiv.refl _) := by
  have h := Gd.fresh μ hμ (Gd.G X) (Gd.G Y0) (Gd.G Y1) (Gd.P X) (Gd.P Y0) (Gd.P Y1)
    (Gd.uniform μ hμ X) (Gd.uniform μ hμ Y0) (Gd.uniform μ hμ Y1) g0 g1 hp0 hp1 k
    labs hlabs b0 b1 hfr0 hfr1
  exact infra_11_11_type_bridge K S W Gd μ hμ X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1
    hface0 hface1 k labs hlabs b0 b1 h (fun p : (Σ _ : Fin k, PUnit.{u+1}) => p.1)

end
end AEC
