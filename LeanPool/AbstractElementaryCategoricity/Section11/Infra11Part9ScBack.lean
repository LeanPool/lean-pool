/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScForth

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:888-889
- step: a back step: the forth step with the two targets interchanged.
- excerpt: aec.tex 4494 "A back step applies the same construction with the roles interchanged."
- note: Proved (Dec 15): `infra_11_9_sc_forth` applied to the stage with Y and Z exchanged and the
  matching inverted (`Infra119Stage.swap` / `unswap`). REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The stage seen from the other side: the two targets exchanged, the matching inverted. -/
def Infra119Stage.swap {Gd : GLSchemeData W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (A : Infra119Stage Gd sfY sfZ fY fZ CY CZ e) :
    Infra119Stage Gd sfZ sfY fZ fY CZ CY (fun s hs => (e s hs).symm) where
  U := A.U
  sxu := A.sxu
  hxu := A.hxu
  xu := A.xu
  xu_pointed := A.xu_pointed
  xu_faces := A.xu_faces
  suy := A.suz
  huy := A.huz
  uy := A.uz
  uy_faces := A.uz_faces
  suz := A.suy
  huz := A.huy
  uz := A.uy
  uz_faces := A.uy_faces
  comp_y := A.comp_z
  comp_z := A.comp_y
  geo_y := A.geo_z
  geo_z := A.geo_y
  C := A.C
  hC := A.hC
  C_y := A.C_z
  C_z := A.C_y
  C_e := fun s hs x hx => by
    have h2 : e s hs ⟨A.uy.onVertex s x, A.C_y s hs x hx⟩ =
        ⟨A.uz.onVertex s x, A.C_z s hs x hx⟩ := Subtype.ext (A.C_e s hs x hx)
    rw [← Equiv.eq_symm_apply] at h2
    rw [← h2]

/-- Back from the other side. -/
def Infra119Stage.unswap {Gd : GLSchemeData W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (A : Infra119Stage Gd sfZ sfY fZ fY CZ CY (fun s hs => (e s hs).symm)) :
    Infra119Stage Gd sfY sfZ fY fZ CY CZ e where
  U := A.U
  sxu := A.sxu
  hxu := A.hxu
  xu := A.xu
  xu_pointed := A.xu_pointed
  xu_faces := A.xu_faces
  suy := A.suz
  huy := A.huz
  uy := A.uz
  uy_faces := A.uz_faces
  suz := A.suy
  huz := A.huy
  uz := A.uy
  uz_faces := A.uy_faces
  comp_y := A.comp_z
  comp_z := A.comp_y
  geo_y := A.geo_z
  geo_z := A.geo_y
  C := A.C
  hC := A.hC
  C_y := A.C_z
  C_z := A.C_y
  C_e := fun s hs x hx => by
    have h2 : (e s hs).symm ⟨A.uy.onVertex s x, A.C_y s hs x hx⟩ =
        ⟨A.uz.onVertex s x, A.C_z s hs x hx⟩ := Subtype.ext (A.C_e s hs x hx)
    rw [Equiv.symm_apply_eq] at h2
    rw [← h2]

theorem infra_11_9_sc_back
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hμT : μ ∈ T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hω : ℵ₀ < μ)
    (A : Infra119Stage Gd sfY sfZ fY fZ CY CZ e) {ι : Type u}
    (d : ι → Σ t : Finset (Fin n), ((Gd.G Z).vertex t).carrier) (hd : #ι < μ) :
    ∃ B : Infra119Stage Gd sfY sfZ fY fZ CY CZ e, A.Le B ∧
      ∀ i, ∃ x, B.uz.onVertex (d i).1 x = (d i).2 := by
  obtain ⟨B', hle, hcov⟩ := infra_11_9_sc_forth Gd hD hls0 hlam hfZ hfY hCZ hCY T hT hμT
    hchosen hembed hω A.swap d hd
  refine ⟨B'.unswap, fun t a => ?_, hcov⟩
  obtain ⟨b, h1, h2⟩ := hle t a
  exact ⟨b, h2, h1⟩

end
end AEC
