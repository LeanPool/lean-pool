/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Hop.Mix

/-! # Tints, spots and chunks of a certificate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

open scoped Classical in
/-- The grouping of the problem `A` whose groups are `A.X`, `A.Y`, `A.Z` with identity maps and edge
relation `A.edge`. -/
def grouping (A : Problem ι) : Grouping A where
  X := A.X
  Y := A.Y
  Z := A.Z
  gx := id
  gy := id
  gz := id
  E := A.edge

variable (h : ℝ)

open scoped Classical in
/-- The tint `⟨C.q, h, C.δ, (1 - C.δ) / C.δ⟩`. -/
def tint : Tint := ⟨C.q,h,C.δ,(1-C.δ)/C.δ⟩
open scoped Classical in
/-- The face `C.δ⁻¹ • coord none`. -/
def χ : Face ι := C.δ⁻¹ • coord none

open scoped Classical in
/-- The subtype of indices `i` with `C.y i = y`. -/
abbrev fiber (y : A.Y) := {i // C.y i = y}
open scoped Classical in
/-- The chunk with parameters `1`, `1` and `Nat.card (C.fiber y)`. -/
def chunk (y : A.Y) : Chunk := ⟨1,1,Nat.card (C.fiber y)⟩
open scoped Classical in
/-- The equivalence between the lanes of `C.chunk y` and the fiber over `y`, from the inverse of a
finite equivalence with `Fin`. -/
def lane (y : A.Y) : (C.chunk y).Lane ≃ C.fiber y := (Finite.equivFin _).symm
open scoped Classical in
/-- The index `(C.lane y j).val` of the lane `j`. -/
def idAt {y} (j : (C.chunk y).Lane) := (C.lane y j).val

open scoped Classical in
/-- The spot `spot (C.K i) 0 (1 - C.δ) h (C.x i)`. -/
def X (i : C.I) := spot (C.K i) 0 (1-C.δ) h (C.x i)
open scoped Classical in
/-- The spot `spot (A.sy y) 0 C.δ h y`. -/
def Y (y : A.Y) := spot (A.sy y) 0 C.δ h y
open scoped Classical in
/-- The spot `spot (A.sz (C.z i)) (C.shift i h) 1 h (C.z i)`. -/
def Z (i : C.I) := spot (A.sz (C.z i)) (C.shift i h) 1 h (C.z i)

open scoped Classical in
/-- The real number `(1 - 4 * C.q) * h * (C.K i).mass`. -/
def a (i : C.I) := (1-4*C.q)*h*(C.K i).mass
open scoped Classical in
/-- The real number `(1 - 4 * C.q) * h / C.δ * (A.sy y).mass`. -/
def b (y : A.Y) := (1-4*C.q)*h/C.δ*(A.sy y).mass

open scoped Classical in
/-- Shared scalar Y multiplying many X, one lane per matched edge
using this Y. Slots worth rates `a` (X), `b` (Y) by collar mass. -/
def facet (y : A.Y) : Facet (grouping A) where
  c := C.chunk y
  r := Sum.elim (fun p => C.a h (C.idAt p.2)) (fun _ => C.b h y)
  χ := C.χ
  x _ j := C.X h (C.idAt j)
  y _ _ := C.Y h y
  z _ j := C.Z h (C.idAt j)

namespace Works
variable {C h} (g : C.Works h)
include g

open scoped Classical in
lemma tiny : 0 < C.δ ∧ C.δ ≤ C.q ∧ C.q ≤ 1/10^6 ∧ 0 < h ∧ h ≤ C.q :=
  ⟨g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le⟩

open scoped Classical in
lemma pos_w : 0 < (C.tint h).w := by dsimp only [tint]; cash [g.tiny]

open scoped Classical in
lemma hue : (C.tint h).Good :=
  ⟨g.pos,g.le,g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos_w.le,
    fun e => (g.pos_w.ne' e).elim⟩

open scoped Classical in
lemma gx (i : C.I) :
    Facet.GoodX (grouping A) (C.tint h) C.χ (C.a h i) (C.X h i) := by
  have t := g.tiny
  refine ⟨spot_good (by cash) (by cash) (Sector.zero_mem_cone _),
    spot_offers (by cash) g.pos g.le (by cash)
      (by cash [(C.K i).mass_pos] unfold [a]),?_,?_,?_,fun e => (g.pos_w.ne' e).elim⟩
  · exact fun _ hp => ⟨_,rfl,Sector.cone_mono (g.cert.subset i)
      (cuff_cone (Sector.zero_mem_cone _) hp)⟩
  · intro p hp
    dsimp only [tint]
    cash [cuff_vert hp]
  · intro _ p hp
    simp only [χ, smul_apply, coord_apply, smul_eq_mul, tint]
    cash [cuff_vert hp]

open scoped Classical in
lemma gy (y : A.Y) :
    Facet.GoodY (grouping A) (C.tint h) C.χ (C.b h y) (C.Y h y) := by
  have t := g.tiny
  refine ⟨spot_good (by cash) (by cash) (Sector.zero_mem_cone _),
    spot_offers (by cash) g.pos g.le (by cash) le_rfl,
    fun _ hp => ⟨_,rfl,cuff_cone (Sector.zero_mem_cone _) hp⟩,?_,?_⟩
  · intro p hp
    dsimp only [tint]
    cash [cuff_vert hp]
  · intro p hp
    simp only [χ, smul_apply, coord_apply, smul_eq_mul, tint]
    cash [cuff_vert hp]

open scoped Classical in
lemma gz (i : C.I) :
    Facet.GoodZ (grouping A) (C.tint h) (C.Z h i) := by
  have t := g.tiny
  have v := C.shift_in i g.pos
  refine ⟨spot_good zero_lt_one (by cash) (interior_subset v),?_,?_,
    fun e => (g.pos_w.ne' e).elim⟩
  · intro p hp
    have h1 : p ∈ interior (A.sz (C.z i)).cone := by
      simpa using Sector.interior_add v hp.2
    refine interior_mono ?_ h1
    exact fun _ h => ⟨_,rfl,h⟩
  · intro p hp
    dsimp only [tint]
    cash [cuff_vert hp]

open scoped Classical in
omit g in
lemma row (y : A.Y) :
    (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) =
      ∑ᶠ i : C.fiber y, C.a h i.val := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv (C.lane y) (f := fun i => C.a h i.val)

open scoped Classical in
/-- Scalar rate requirement follows from Hop load. -/
lemma wet (y : A.Y) :
    (C.chunk y).Wet (C.facet h y).r C.q := by
  have t := g.tiny
  refine ⟨by cash,by cash,?_,fun _ => Or.inl ⟨rfl,rfl,fun i k => ?_⟩⟩
  · rintro (⟨i,j⟩|⟨k,i⟩)
    · change 0 < C.a h (C.idAt j)
      cash [(C.K (C.idAt j)).mass_pos] unfold [a]
    · change 0 < C.b h y
      cash [(A.sy y).mass_pos] unfold [b]
  · change (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) ≤ _ * C.b h y
    rw [row]
    unfold a
    rw [← mul_finsum]
    cash [g.cert.load y,(A.sy y).mass_pos] unfold [b,fiber]

open scoped Classical in
omit g in
lemma location {y : A.Y} (j : (C.chunk y).Lane) :
    C.y (C.idAt j) = y := (C.lane y j).property

open scoped Classical in
lemma facet_good (y : A.Y) :
    (C.facet h y).Good (C.tint h) := by
  refine ⟨g.wet y,fun _ _ => g.gx _,fun _ _ => g.gy _,fun _ _ => g.gz _,?_,?_⟩
  · intro _ _ j
    have e := g.cert.match_edge (C.idAt (y := y) j)
    have at_lane : C.y (C.idAt j) = y := location j
    rw [at_lane] at e
    exact e
  · intro _ _ j p hp r hr
    have m := g.mix (C.idAt (y := y) j) p hp r
    have at_lane : C.y (C.idAt j) = y := location j
    rw [at_lane] at m
    exact ⟨m hr,zero_add _,zero_add _⟩

end Works
end Hop.Cert
end OAI.NumberTheory.EllipticRank.Apex
