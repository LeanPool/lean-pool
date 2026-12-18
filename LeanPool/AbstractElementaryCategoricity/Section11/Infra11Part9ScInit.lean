/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:871
- step: the initial stage: X itself, with the identity.
- excerpt: aec.tex 4492 "Initially use id_X."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496
  (Dec 15). Proved (Dec 15): U = X with the identity (a structural isomorphism, hence permitted),
  the given arrows into Y and Z, and no complementary pieces.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_init
    (Gd : GLSchemeData W D n L) (_hD : D.ProductAxioms) (_hls0 : ls K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (_hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (_hCY : IsPieceExtension fY CY) (_hCZ : IsPieceExtension fZ CZ)
    (hsfY : W.permitted (X := X) (Y := Y) sfY) (hsfZ : W.permitted (X := X) (Y := Z) sfZ)
    (hfYa : SchemeFacesAgree fY sfY (Gd.F X) (Gd.F Y))
    (hfZa : SchemeFacesAgree fZ sfZ (Gd.F X) (Gd.F Z)) :
    Nonempty (Infra119Stage Gd sfY sfZ fY fZ CY CZ e) := by
  refine ⟨{
    U := X
    sxu := SystemArrow.refl _
    hxu := W.structural_iso X X _ (W.isStructIso_refl X)
    xu := GeometricArrow.idArrow (Gd.G X)
    xu_pointed := fun t => by ext a; rfl
    xu_faces := fun v => ⟨rfl, fun x => rfl⟩
    suy := sfY
    huy := hsfY
    uy := fY.toPointedSystemMap hfY
    uy_faces := fun v => hfYa v
    suz := sfZ
    huz := hsfZ
    uz := fZ.toPointedSystemMap hfZ
    uz_faces := fun v => hfZa v
    comp_y := SystemArrow.ext fun v => by ext x; rfl
    comp_z := SystemArrow.ext fun v => by ext x; rfl
    geo_y := fun t x => rfl
    geo_z := fun t x => rfl
    C := fun _ _ => ∅
    hC := fun s hs => ⟨Set.disjoint_empty _, by
      rw [Set.union_empty]
      ext y
      simp [GeometricArrow.idArrow, Language.Embedding.refl_apply]⟩
    C_y := fun s hs x hx => by simp at hx
    C_z := fun s hs x hx => by simp at hx
    C_e := fun s hs x hx => by simp at hx }⟩

end
end AEC
