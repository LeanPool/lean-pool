/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Template
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Test

/-!
# Charts over the stock
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}

variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}

namespace Template
open Wing Tile Chart Word

variable (T : Template M S) (P : Stock S)

open scoped Classical in
/-- The product object `T.F * T.A`. -/
abbrev spectator := T.F * T.A
open scoped Classical in
/-- The product of `M.X` with the spectator object. -/
abbrev V := M.X * T.spectator
open scoped Classical in
/-- The product `M.X * T.F`. -/
abbrev Y := M.X * T.F
open scoped Classical in
/-- The product of two copies of `T.Y`. -/
abbrev H := T.Y * T.Y

open scoped Classical in
lemma rankSpectator : T.spectator.rk = 1 := by
  rw [spectator,rk_mul,T.rkF,T.rkA,inv_mul_cancel₀ M.pos.ne']

open scoped Classical in
lemma rankAux : T.H.rk = 1 := by
  rw [H,Y,rk_mul,rk_mul,T.rkF,mul_inv_cancel₀ M.pos.ne',one_mul]

open scoped Classical in
/-- The chart `T.a` moved to the placement of the core tile of vertex `v`. -/
def root (v) := T.a.move (P.place (core v))

open scoped Classical in
/-- The chart `T.f` moved to the placement of the wing tile `w`. -/
def tail (w) := T.f.move (P.place (wing w))

open scoped Classical in
lemma moved_point (w) :
    (M.point S.y).move (P.place (wing w)) = M.point (P.pin w) :=
  M.point_move ..

open scoped Classical in
omit [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C] in
private lemma apart_move {X Y : C.Ob} {x : Chart X} {y : Chart Y}
    (h : x #⊥ y) (σ) : x.move σ #⊥ y.move σ := by
  change Disjoint (x.word.move σ).set (y.word.move σ).set
  rw [set_move,set_move]
  exact Disjoint.image h (Letter.inj _).injOn (Set.subset_univ _) (Set.subset_univ _)

open scoped Classical in
@[wt] lemma point_tail (w) : M.point (P.pin w) #⊥ T.tail P w := by
  rw [← moved_point]; exact apart_move T.d₁ _

open scoped Classical in
/-- The join of the point chart at the pin of wing `w` with its tail chart. -/
def fin (w : Wing) : Chart T.Y := M.point (P.pin w) ⋈ₒ T.tail P w

open scoped Classical in
lemma root_colors (v) : (T.root P v).word.colors ⊆ P.zone (core v) := by
  change (T.a.word.move _).colors ⊆ _
  rw [colors_move]
  exact Set.image_mono T.colors_a

open scoped Classical in
lemma fin_colors (w) : (T.fin P w).word.colors ⊆ P.zone (wing w) := by
  have d : Disjoint (M.point (P.pin w)).word.set (T.f.word.move (P.place (wing w))).set :=
    T.point_tail P w
  change ((M.point _).word.join (T.f.word.move _) d).colors ⊆ _
  rw [colors_join,M.point_colors,colors_move]
  exact Set.union_subset (Set.singleton_subset_iff.mpr (P.pin_in w)) (Set.image_mono T.colors_f)

open scoped Classical in
@[wt] lemma root_fin (v w) : T.root P v #⊥ T.fin P w :=
  Word.disjoint_colors ((P.cw v w).mono (T.root_colors P v) (T.fin_colors P w))

open scoped Classical in
lemma root_root {v v'} (ne : v ≠ v') : T.root P v #⊥ T.root P v' :=
  Word.disjoint_colors ((P.sep (fun h => ne (Tile.core.inj h))).mono
    (T.root_colors P _) (T.root_colors P _))

open scoped Classical in
lemma fin_fin {w w'} (ne : w ≠ w') : T.fin P w #⊥ T.fin P w' :=
  Word.disjoint_colors ((P.sep (fun h => ne (Tile.wing.inj h))).mono
    (T.fin_colors P _) (T.fin_colors P _))

open scoped Classical in
lemma root_pair (v w) : T.a.move (P.pair v w) = T.root P v :=
  T.a.move_eq ((P.pair_core v w).mono T.colors_a)

open scoped Classical in
lemma tail_pair (v w) : T.f.move (P.pair v w) = T.tail P w :=
  T.f.move_eq ((P.pair_wing v w).mono T.colors_f)

open scoped Classical in
omit [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C] in
private lemma move_two {X Y : C.Ob} {x x' : Chart X} {y y' : Chart Y} {σ}
    {d : x #⊥ y} {e : x' #⊥ y'}
    (hx : x.move σ = x') (hy : y.move σ = y') :
    (x.join y d).move σ = x'.join y' e := by
  subst x'; subst y'; exact move_join ..

open scoped Classical in
lemma plays_pair (v w) : (T.root P v ⋈ₒ T.fin P w).Plays T.d (P.D v w) := by
  have pt : (M.point S.y).move (P.pair v w) = M.point (P.pin w) := by
    rw [M.point_move,P.pair_wing v w S.star.has]; rfl
  have e : (T.a.join ((M.point S.y).join T.f T.d₁) T.d₂).move (P.pair v w) =
      (T.root P v ⋈ₒ T.fin P w) :=
    move_two (T.root_pair ..) (move_two pt (T.tail_pair ..))
  rw [← e]
  exact T.plays.move _

open scoped Classical in
lemma root_cut (v) : (T.root P v).cut = (P.tile (core v)).cut := by
  rw [root,Chart.cut,move_e,T.ea]; rfl

open scoped Classical in
lemma tail_cut (w) : (T.tail P w).cut = (P.tile (wing w)).cut := by
  rw [tail,Chart.cut,move_e,T.ef]; rfl

open scoped Classical in
lemma point_cut (w) : (M.point (P.pin w)).cut = ⊤ := by rw [Chart.cut,M.point_e,im_one]

open scoped Classical in
lemma fin_cut (w) : (T.fin P w).cut = (P.tile (wing w)).cut := by
  rw [fin,join_cut,point_cut,T.tail_cut,top_inf_eq]

open scoped Classical in
@[wt] lemma root_tail (v w) : T.root P v #⊥ T.tail P w := by
  have h := T.root_fin P v w
  unfold fin at h; wt

open scoped Classical in
@[wt] lemma root_point (v w) : T.root P v #⊥ M.point (P.pin w) := by
  have h := T.root_fin P v w
  unfold fin at h; wt

open scoped Classical in
/-- The join of the tail chart of vertex `v` with its root chart. -/
@[implicit_reducible] def spec (v : Vertex) : Chart T.spectator :=
  T.tail P (here v) ⋈ₒ T.root P v

open scoped Classical in
@[wt] lemma point_spec (v) : M.point (P.pin (here v)) #⊥ T.spec P v := by
  unfold spec; wt

open scoped Classical in
/-- The join of the point chart at the pin of vertex `v` with its spectator chart. -/
def node (v : Vertex) : Chart T.V :=
  M.point (P.pin (here v)) ⋈ₒ T.spec P v

open scoped Classical in
@[wt] lemma adj_sep (c) : T.fin P (aux c false) #⊥ T.fin P (aux c true) :=
  T.fin_fin P (by simp)

open scoped Classical in
/-- The join of the two final charts of the auxiliary wings with flag `c`. -/
def adj (c : Bool) : Chart T.H :=
  T.fin P (aux c false) ⋈ₒ T.fin P (aux c true)

open scoped Classical in
lemma node_node {v v'} (ne : v ≠ v') : T.node P v #⊥ T.node P v' := by
  have rr := T.root_root P ne
  have ff := T.fin_fin P (show here v ≠ here v' by simpa)
  unfold fin at ff; unfold node spec; wt

open scoped Classical in
@[wt] lemma node_fin (v c b) : T.node P v #⊥ T.fin P (aux c b) := by
  have ff := T.fin_fin P (show here v ≠ aux c b by simp)
  unfold fin at ff; unfold node spec fin; wt

open scoped Classical in
@[wt] lemma node_adj (v c) : T.node P v #⊥ T.adj P c := by unfold adj; wt

open scoped Classical in
lemma adj_adj {c c'} (ne : c ≠ c') : T.adj P c #⊥ T.adj P c' := by
  have h (b b') := T.fin_fin P (show aux c b ≠ aux c' b' by simp [ne])
  unfold adj; wt

open scoped Classical in
lemma node_cut (v) :
    (T.node P v).cut = (P.tile (wing (here v))).cut ⊓ (P.tile (core v)).cut := by
  rw [node, join_cut, point_cut, top_inf_eq, spec, join_cut, tail_cut, root_cut]

open scoped Classical in
lemma adj_cut (c) :
    (T.adj P c).cut = (P.tile (wing (aux c false))).cut ⊓ (P.tile (wing (aux c true))).cut := by
  rw [adj, join_cut, fin_cut, fin_cut]

open scoped Classical in
@[wt] lemma layout_sep (b : Layout) : T.node P b.v #⊥ T.node P b.u :=
  T.node_node P b.ne

open scoped Classical in
/-- The chart of `V * V * H` joining two node charts and the adjacency chart of a layout. -/
def triple (b : Layout) : Chart (T.V * T.V * T.H) :=
  T.node P b.v ⋈ₒ T.node P b.u ⋈ₒ T.adj P b.c

open scoped Classical in
@[wt] lemma apart01 : T.node P 0 #⊥ T.node P 1 := T.node_node P (by decide)
open scoped Classical in
@[wt] lemma apart02 : T.node P 0 #⊥ T.node P 2 := T.node_node P (by decide)
open scoped Classical in
@[wt] lemma apart12 : T.node P 1 #⊥ T.node P 2 := T.node_node P (by decide)
open scoped Classical in
@[wt] lemma apartTF : T.adj P false #⊥ T.adj P true := T.adj_adj P (by decide)

open scoped Classical in
/-- The chart of the pair host joining the three node charts and both adjacency charts. -/
def pair : Chart (pairHost T.V T.H) :=
  T.node P 0 ⋈ₒ T.node P 1 ⋈ₒ (T.node P 2 ⋈ₒ (T.adj P false ⋈ₒ T.adj P true))

open scoped Classical in
private lemma vertex_cases (v : Vertex) : v = 0 ∨ v = 1 ∨ v = 2 := by
  revert v; decide

open scoped Classical in
lemma pair_cut : (T.pair P).cut = P.U := by
  simp only [pair, join_cut, node_cut, adj_cut]
  apply le_antisymm
  · rw [P.le_U]
    intro i x hx
    simp only [Cut.mem_inf] at hx
    obtain ⟨⟨⟨h0,c0⟩,h1,c1⟩,⟨h2,c2⟩,⟨a00,a01⟩,a10,a11⟩ := hx
    rcases i with v | (_|_)
    · rcases vertex_cases v with rfl|rfl|rfl <;> assumption
    · rename_i v; rcases vertex_cases v with rfl|rfl|rfl <;> assumption
    · rename_i c b; cases c <;> cases b <;> assumption
  · simp only [le_inf_iff, P.sub_tile, and_self]

end Template
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
