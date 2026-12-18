/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11PpStep

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-731
- step: the whole chain, by induction on the length of the tuple.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of
  extensions."
- note: induction on k: the empty tuple is its own empty product in Y; each further coordinate is
  one `infra_11_11_pp_step`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_pp_chain (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfree : FreeLiftFresh K S W Gd T hT) (hlift : TiedLiftLevels W T)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (geo : GeometricArrow K (Gd.G X) (Gd.G Y))
    (hpt : geo.IsPointed (Gd.P X) (Gd.P Y))
    (hface : SchemeFacesAgree geo sf (Gd.F X) (Gd.F Y)) :
    ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
      (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier),
      JointlyFreshIndexed geo labs hlabs b →
      infra1111PpChain K S W Gd X Y sf hsf k labs hlabs b := by
  intro k
  induction k with
  | zero =>
    intro labs hlabs b hfr
    exact ⟨Y, sf, hsf, geo, hpt, hface, b, hfr, ⟨fun p => Fin.elim0 p.1⟩⟩
  | succ k ih =>
    intro labs hlabs b hfr
    exact infra_11_11_pp_step K S W hpack Gd hD hls0 T hT hfree hlift μ hμ X Y sf hsf geo k labs
      hlabs b
      hpt hface hfr (ih _ _ _ (hfr.comp Fin.castSucc (Fin.castSucc_injective k)))

end
end AEC
