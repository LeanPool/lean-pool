/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpChain
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpTransfer

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-740
- step: Claim 11.10 then says that every jointly fresh finite tuple has this product type.
- note: REPAIR OF STUB DECOMPOSITION (Dec 14): takes `hlift : TiedLiftLevels W T` (Theorem 6.10
  free lifts exist at the levels; aec.tex 2773 "We use the refinements of the eligible levels
  required in Section 6."), and is assembled from `infra_11_11_pp_chain` (the product realized by a
  chain of free lifts, jointly fresh) and `infra_11_11_pp_transfer` (Claim 11.10: same type as b).
- excerpt: Realize a finite product successively by free lifts along a chain of extensions. The
  assertion just proved puts each new coordinate in a complementary piece over the preceding
  system. Extending pieces along the chain makes the whole tuple jointly fresh over X. Claim 11.10
  then says that every jointly fresh finite tuple has this product type.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_product_pos (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (k : ℕ) (_hk : k ≠ 0) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y))
    (hfr : JointlyFreshIndexed geo labs hlabs b) :
    ∃ (joint : TupleOver K S W (Tail.mem hT hμ) X)
      (E : (Σ i : Fin k, ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i)).idx) ≃ joint.idx),
      General.IsFiniteProductTied k (fun i => (freshList sf hsf (Gd.F Y)
          (fun j : ULift.{u} (Fin k) => labs j.down) (fun j => hlabs j.down)
          (fun j => b j.down)).one (ULift.up i)) joint E ∧
      SameGaloisType ((freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).subConcat k ULift.up) joint E
        (Equiv.refl joint.idx) := by
  obtain ⟨Y', sf', hsf', geo', hpt', hface', c, hc, hprod⟩ :=
    infra_11_11_pp_chain K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo hpt hface k
      labs
      hlabs b hfr
  exact ⟨(freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => labs j.down)
      (fun j => hlabs j.down) (fun j => c j.down)).subConcat k ULift.up, Equiv.refl _, hprod,
    infra_11_11_pp_transfer K S W Gd μ (Tail.mem hT hμ) X Y Y' sf
    hsf sf' hsf' geo geo' hpt hpt' hface hface' k labs hlabs b c hfr hc⟩

end
end AEC
