/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1113

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:868-875
- step: the definitions of the back-and-forth: the second assertion read on objects of G_L, and its
  invariant (a common subextension of the two targets).
- excerpt: aec.tex 4492 "Identify the two bases with X, and keep the prescribed bijections of all
  complementary pieces. ... Construct alternating isomorphisms between subextensions of the two
  targets. Initially use id_X. Maintain the invariant that the complementary pieces in each current
  subextension are subsets of the specified target pieces, and that the current isomorphism agrees
  with their prescribed bijections."
- note: definition, not a hole. REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along
  aec.tex 4424 and 4492-4496 (Dec 15). INTERPRETATION: the current isomorphism between
  subextensions U1 ⊆ Y and U2 ⊆ Z is recorded as one object U of G_L with arrows U → Y and U → Z
  over X (U2 is the image of U → Z, and the isomorphism is the composite U1 ≅ U ≅ U2); its
  complementary pieces over X go into the specified pieces CY and CZ, matched by e.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The second assertion of Theorem 11.9 at one level, for objects of the scheme `G_L` with
their own faces (aec.tex 4492 "Identify the two bases with X"). -/
def infra119SchemeAmalgam (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) : Prop :=
  ∀ (X Y Z : W.Object μ hμ)
    (sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)),
    W.permitted (X := X) (Y := Y) sfY → W.permitted (X := X) (Y := Z) sfZ →
    ∀ (fY : GeometricArrow K (Gd.G X) (Gd.G Y)) (fZ : GeometricArrow K (Gd.G X) (Gd.G Z)),
      fY.IsPointed (Gd.P X) (Gd.P Y) → fZ.IsPointed (Gd.P X) (Gd.P Z) →
      SchemeFacesAgree fY sfY (Gd.F X) (Gd.F Y) → SchemeFacesAgree fZ sfZ (Gd.F X) (Gd.F Z) →
      ∀ (CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
        (CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier),
        IsPieceExtension fY CY → IsPieceExtension fZ CZ →
        ∀ (e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs),
          ∃ g : GeometricArrow K (Gd.G Y) (Gd.G Z), g.IsPointed (Gd.P Y) (Gd.P Z) ∧
            (∀ t, Function.Bijective (g.onVertex t)) ∧
            (∀ t x, g.onVertex t (fY.onVertex t x) = fZ.onVertex t x) ∧
            ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.val = (e s hs y).val

/-- A stage of the back-and-forth (aec.tex 4492 "Maintain the invariant"): an object `U` of
`G_L` over `X` with arrows into both targets over `X`; the complementary pieces `C` of `X → U`
go into the specified pieces `CY`, `CZ`, and the two images of each are matched by `e`. -/
structure Infra119Stage (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} (sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (fY : GeometricArrow K (Gd.G X) (Gd.G Y)) (fZ : GeometricArrow K (Gd.G X) (Gd.G Z))
    (CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    (CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier)
    (e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs) where
  /-- The intermediate object compared with the two prescribed target systems. -/
  U : W.Object μ hμ
  /-- The system arrow from the original source into the intermediate object. -/
  sxu : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U)
  hxu : W.permitted (X := X) (Y := U) sxu
  /-- The corresponding geometric arrow from the original system. -/
  xu : GeometricArrow K (Gd.G X) (Gd.G U)
  xu_pointed : xu.IsPointed (Gd.P X) (Gd.P U)
  xu_faces : SchemeFacesAgree xu sxu (Gd.F X) (Gd.F U)
  /-- The system arrow from the intermediate object to the first target. -/
  suy : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Y)
  huy : W.permitted (X := U) (Y := Y) suy
  /-- The pointed comparison with the first target system. -/
  uy : PointedSystemMap (Gd.P U) (Gd.P Y)
  uy_faces : SchemeFacesAgreeP uy suy (Gd.F U) (Gd.F Y)
  /-- The system arrow from the intermediate object to the second target. -/
  suz : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z)
  huz : W.permitted (X := U) (Y := Z) suz
  /-- The pointed comparison with the second target system. -/
  uz : PointedSystemMap (Gd.P U) (Gd.P Z)
  uz_faces : SchemeFacesAgreeP uz suz (Gd.F U) (Gd.F Z)
  comp_y : SystemArrow.comp sxu suy = sfY
  comp_z : SystemArrow.comp sxu suz = sfZ
  geo_y : ∀ t x, uy.onVertex t (xu.onVertex t x) = fY.onVertex t x
  geo_z : ∀ t x, uz.onVertex t (xu.onVertex t x) = fZ.onVertex t x
  /-- The chosen sets of points at selected faces of the intermediate object. -/
  C : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier
  hC : IsPieceExtension xu C
  C_y : ∀ s (hs : s ∈ L) x, x ∈ C s hs → uy.onVertex s x ∈ CY s hs
  C_z : ∀ s (hs : s ∈ L) x, x ∈ C s hs → uz.onVertex s x ∈ CZ s hs
  C_e : ∀ s (hs : s ∈ L) x (hx : x ∈ C s hs),
    (e s hs ⟨uy.onVertex s x, C_y s hs x hx⟩).val = uz.onVertex s x

/-- The later stage `B` extends the earlier stage `A`: the coherent isomorphisms agree
(aec.tex 4496 "these countably many coherent isomorphisms"). -/
def Infra119Stage.Le {Gd : GLSchemeData W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (A B : Infra119Stage Gd sfY sfZ fY fZ CY CZ e) : Prop :=
  ∀ t (a : ((Gd.G A.U).vertex t).carrier), ∃ b : ((Gd.G B.U).vertex t).carrier,
    B.uy.onVertex t b = A.uy.onVertex t a ∧ B.uz.onVertex t b = A.uz.onVertex t a

end
end AEC
