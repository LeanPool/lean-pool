/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Tints
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.Rect

/-! # Facet data for a tint -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

open scoped Classical in
/-- The tint `⟨s.q, s.h, s.δ, 0⟩` of the specification `s`. -/
def Spec.tint (s : Spec ι) : Tint := ⟨s.q,s.h,s.δ,0⟩

open scoped Classical in
omit [Fintype ι] in
lemma Spec.Valid.tint (g : s.Valid) : s.tint.Good :=
  ⟨g.h_pos,g.h_le,g.δ_pos,(show s.δ ≤ s.q by cash [g.cashbox]),
    g.q_le,le_rfl,fun _ => g.δ_le⟩

namespace Grid
variable (L : Grid s B)

open scoped Classical in
/-- The real number `(1 - s.q) * dens ι B.Rx * ∏ k, L.wx k`. -/
def α := (1-s.q)*dens ι B.Rx * ∏ k, L.wx k
open scoped Classical in
/-- The real number `(1 - s.q) * dens ι B.Ry * ∏ k, L.wy k`. -/
def β := (1-s.q)*dens ι B.Ry * ∏ k, L.wy k

open scoped Classical in
/-- The chunk with parameters `L.l`, `L.m` and `Nat.card B.J`. -/
def chunk : Chunk := ⟨L.l,L.m,Nat.card B.J⟩
open scoped Classical in
/-- The equivalence between the lanes of `L.chunk` and `B.J` given by the inverse of a finite
equivalence with `Fin`. -/
def lane : L.chunk.Lane ≃ B.J := (Finite.equivFin _).symm

variable (a : L.Key)

open scoped Classical in
/-- The spot for `x` at indices `i`, `j` with data `L.X a j`, `B.x i j`, `B.fx i j` and `L.sx a j`.
-/
def x (i : B.I) (j : B.J) : Spot ι G.X :=
  ⟨L.X a j,B.x i j,B.fx i j,L.sx a j⟩
open scoped Classical in
/-- The spot for `y` at indices `r`, `i` with data `L.Y a`, `B.y r i`, `B.fy r i` and `L.sy a`. -/
def y (r : B.R) (i : B.I) : Spot ι G.Y :=
  ⟨L.Y a,B.y r i,B.fy r i,L.sy a⟩
open scoped Classical in
/-- The spot for `z` at indices `r`, `j` with data `L.Z a j`, `B.z r j`, `B.fz r j` and `L.sz a j`.
-/
def z (r : B.R) (j : B.J) : Spot ι G.Z :=
  ⟨L.Z a j,B.z r j,B.fz r j,L.sz a j⟩

open scoped Classical in
/-- Rectangular facet indexed by joint palette color. Uses one labeled
column batch, one labeled row batch, and the original lanes. -/
def facet : Facet G where
  c := L.chunk
  r := Sum.elim (fun _ => L.α) (fun _ => L.β)
  χ := B.χ
  x i j := L.x a (L.column a i) (L.lane j)
  y r i := L.y a (L.line a r) (L.column a i)
  z r j := L.z a (L.line a r) (L.lane j)

namespace Good

variable {L} (g : L.Good)
include g

open scoped Classical in
lemma gx (i j) : Facet.GoodX G s.tint B.χ L.α (L.x a i j) := by
  have small := g.spec.cashbox
  have rig p (hp : p ∈ L.X a j) := g.x_dom hp none
  simp_rw [g.block.C_none,g.block.w_none] at rig
  have hi p (hp : p ∈ L.X a j) : 1/2 < p none := by cash [rig p hp]
  refine ⟨Spot.rect_good (by norm_num) hi (g.block.fx_cont ..) (L.sx_cont ..),
    Spot.rect_money (by norm_num) hi g.wx_pos g.spec.q_pos g.block.Rx_pos
      (fun _ hp => g.block.radius_x _ _ (g.x_dom hp)),
    fun _ hp => g.block.cover_x _ _ _ (g.x_dom hp),?_,
    fun h => (lt_irrefl (0:ℝ) h).elim,fun _ => rig⟩
  intro p hp
  change _ ≤ 2*s.q
  cash [rig p hp]

open scoped Classical in
lemma gy (r i) : Facet.GoodY G s.tint B.χ L.β (L.y a r i) := by
  have small := g.spec.cashbox
  have sh p (hp : p ∈ L.Y a) := g.block.vert_y p (g.y_dom hp)
  have hi p (hp : p ∈ L.Y a) : s.δ/2 < p none := by cash [sh p hp]
  refine ⟨Spot.rect_good (by cash) hi (g.block.fy_cont ..) (L.sy_cont ..),
    Spot.rect_money (by cash) hi g.wy_pos g.spec.q_pos g.block.Ry_pos
      (fun _ hp => g.block.radius_y _ (g.y_dom hp)),
    fun _ hp => g.block.cover_y _ _ _ (g.y_dom hp),sh,?_⟩
  intro p hp
  exact (g.block.χ_y p (g.y_dom hp)).trans (show _ ≤ s.h/2 by cash)

open scoped Classical in
lemma gz (r j) : Facet.GoodZ G s.tint (L.z a r j) := by
  have small := g.spec.cashbox
  have rig p (hp : p ∈ L.Z a j) := g.z_dom hp none
  simp only [Pi.add_apply, g.block.C_none, g.block.D_none, Block.wz, g.spec.axes_none, ↓reduceIte,
      g.block.w_none] at rig
  have hi p (hp : p ∈ L.Z a j) : 1/2 < p none := by cash [rig p hp]
  refine ⟨Spot.rect_good (by norm_num) hi (g.block.fz_cont ..) (L.sz_cont ..),
    ?_,?_,fun _ => rig⟩
  · intro _ hp
    refine interior_mono ?_ (g.z_interior hp)
    exact fun p => g.block.cover_z _ _ _
  · intro p hp
    change _ ≤ 2*s.q
    cash [rig p hp]

open scoped Classical in
lemma rate_ratio : L.α = B.load * L.β := by
  have := g.block.Rx_pos
  have := g.block.Ry_pos
  have := g.block.t_pos
  simp only [α,β,Block.load,dens,wy,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,div_pow,dim]
  field_simp

open scoped Classical in
lemma wet : L.chunk.Wet (L.facet a).r s.q := by
  have hq : 0 < 1-s.q := by cash [g.spec.q_le]
  have pa : 0 < L.α := mul_pos (mul_pos hq (dens_pos _ g.block.Rx_pos))
    (Finset.prod_pos fun _ _ => g.wx_pos _)
  have pb : 0 < L.β := mul_pos (mul_pos hq (dens_pos _ g.block.Ry_pos))
    (Finset.prod_pos fun _ _ => g.wy_pos _)
  refine ⟨g.spec.q_pos,by cash [g.spec.q_le],?_,fun hn =>
    Or.inr ⟨_,_,pa,pb,fun _ _ => rfl,fun _ _ => rfl,g.size,?_⟩⟩
  · rintro (_ | _)
    · exact pa
    · exact pb
  · rw [g.rate_ratio, add_comm,← one_add_mul,← mul_assoc,mul_comm _ (1+B.load)]
    exact mul_le_mul_of_nonneg_right (g.rows hn) pb.le

open scoped Classical in
lemma facet : (L.facet a).Good s.tint :=
  ⟨g.wet _,fun _ _ => g.gx ..,fun _ _ => g.gy ..,fun _ _ => g.gz ..,
    fun _ _ _ => g.block.match_edge ..,
    fun _ _ _ _ hp _ hq =>
      ⟨add hp hq,g.block.score_eq _ _ _ _ (g.x_dom hp) _ (g.y_dom hq)
        (g.z_dom (add hp hq)),L.add_score ..⟩⟩

end Good
end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
