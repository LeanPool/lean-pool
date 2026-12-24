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
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-734
- step: the invariant of the chain realizing a finite product by successive free lifts.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of
  extensions. The assertion just proved puts each new coordinate in a complementary piece over the
  preceding system. Extending pieces along the chain makes the whole tuple jointly fresh over X."
- note: definition, not a hole. `infra1111PpChain ... k labs b` says: some extension `Y'` of `X`
  (pointed, faces agreeing) carries coordinates `c` with the labels of `b`, jointly fresh over `X`,
  whose tuple over `X` is the tied finite product of the singleton types of `b` (the joint is the
  tuple of `c` itself, coordinates identified by the identity).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The chain invariant of Claim 11.11's product clause. -/
def infra1111PpChain (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X Y : W.Object μ hμ)
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier) : Prop :=
  ∃ (Y' : W.Object μ hμ) (sf' : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y'))
    (hsf' : W.permitted (X := X) (Y := Y') sf') (geo' : GeometricArrow K (Gd.G X) (Gd.G Y')),
    geo'.IsPointed (Gd.P X) (Gd.P Y') ∧ SchemeFacesAgree geo' sf' (Gd.F X) (Gd.F Y') ∧
    ∃ c : ∀ i, ((Gd.G Y').vertex (labs i)).carrier,
      JointlyFreshIndexed geo' labs hlabs c ∧
      General.IsFiniteProductTied k (fun i =>
        (freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i))
        ((freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => c j.down)).subConcat k ULift.up) (Equiv.refl _)

end
end AEC
