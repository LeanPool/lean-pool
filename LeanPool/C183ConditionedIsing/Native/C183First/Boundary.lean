/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183First.Forward

/-! The actual short cut carriers of the three elementary supports. The
explicit boundary cycles are in the genuine periodic dual bond graph. -/

@[expose] public section

namespace C183First
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
/-- The elementary pocket shapes given by a single site or an east- or north-pointing domino. -/
inductive PocketShape | single | east | north
  deriving DecidableEq

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
/-- The sites occupied by the elementary pocket with base point `x`. -/
def shapeSites (k : PocketShape) (x : Point L) : Finset (Point L) :=
  match k with
  | .single => {x}
  | .east => {x,x+C183Cold.east}
  | .north => {x,x+C183Cold.north}

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
/-- The perimeter of an elementary pocket, four for a singleton and six for a domino. -/
def shapeSize : PocketShape→ℕ
  | .single => 4
  | .east => 6
  | .north => 6

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
/-- The ordered periodic bond list around the chosen elementary pocket. -/
def shapeBoundary (k : PocketShape) (x y : ZMod L) : List (Bond L) :=
  match k with
  | .single => [(false,(x-1,y)),(true,(x,y)),(false,(x,y)),(true,(x,y-1))]
  | .east => [(false,(x-1,y)),(true,(x,y)),(true,(x+1,y)),(false,(x+1,y)),
      (true,(x+1,y-1)),(true,(x,y-1))]
  | .north => [(false,(x-1,y)),(false,(x-1,y+1)),(true,(x,y+1)),(false,(x,y+1)),
      (false,(x,y)),(true,(x,y-1))]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
private theorem cut_support_toggle (P : Finset (Point L)) (x y : ZMod L) (b : Bool) :
    (b,(x,y))∈gridCuts (pocketGridOf P) ↔
    ((x,y)∈P ↔ (if b then (x,y+1) else (x+1,y))∈P) → False := by
  rw [mem_grid_cuts]
  cases b <;> simp only [gradient, Bool.false_eq_true, ↓reduceIte, vertical, horizontal]
  all_goals
    change (bval (if _ then !false else false) - bval (if (x,y)∈P then !false else false) ≠ 0) ↔ _
    split <;> split <;> simp_all [bval]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
omit [NeZero L] in
private theorem local_shift_noncoincidences (L3 : 3 ≤ L) (x : ZMod L) :
    x-1≠x ∧ x≠x-1 ∧ x+1≠x ∧ x≠x+1 ∧ x+1≠x-1 ∧ x-1≠x+1 ∧
      x+1+1≠x ∧ x≠x+1+1 ∧ x+1+1≠x+1 ∧ x+1≠x+1+1 := by
  have h := step_one_nonzero (L:=L) L3
  have h2 := step_two_nonzero (L:=L) L3
  have a : x-1≠x := by rw [sub_eq_add_neg]; exact add_ne_left.mpr (neg_ne_zero.mpr h)
  have b : x+1≠x := add_ne_left.mpr h
  have c : x+1≠x-1 := by
    intro eq
    have qq := (eq_sub_iff_add_eq.mp eq)
    apply h2
    exact add_left_cancel (by simpa only [add_assoc,add_zero] using qq : x+(1+1)=x+0)
  have d : x+1+1≠x := by
    rw [add_assoc]
    exact add_ne_left.mpr h2
  have e : x+1+1≠x+1 := add_ne_left.mpr h
  exact ⟨a,a.symm,b,b.symm,c,c.symm,d,d.symm,e,e.symm⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
private theorem physical_boundary_chain {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} (W : List α) (path : W.IsChain G.Adj) :
    Frontier G W.toFinset := by
  intro S ne sub small
  by_contra! no
  have hh (a b : α) (ha : a∈W) (hb : b∈W) (ad : G.Adj a b) : a∈S ↔ b∈S := by
    constructor
    · intro ha'
      by_contra hb'
      exact no a ha' b (List.mem_toFinset.mpr hb) hb' ad
    · intro hb'
      by_contra ha'
      exact no b hb' a (List.mem_toFinset.mpr ha) ha' ad.symm
  have chain := path.imp_of_mem_imp hh
  have uniform {w : List α} (h : w.IsChain (fun a b=>a∈S ↔ b∈S)) :
      ∀ a∈w,∀ b∈w,a∈S ↔ b∈S := by
    induction h with
    | nil => simp
    | singleton a => simp
    | @cons_cons a b w e c ih =>
      intro u hu v hv
      rcases List.mem_cons.mp hu with ue|hu <;> rcases List.mem_cons.mp hv with ve|hv
      · subst u; subst v; exact Iff.rfl
      · subst u; exact e.trans (ih _ List.mem_cons_self _ hv)
      · subst v; exact (ih _ hu _ List.mem_cons_self).trans e.symm
      · exact ih _ hu _ hv
  obtain ⟨p,hp⟩ := ne
  have sup : W.toFinset⊆S := fun q hq=>
    (uniform chain p (List.mem_toFinset.mp (sub hp)) q (List.mem_toFinset.mp hq)).mp hp
  exact (not_le_of_gt small) (card_le_card sup)

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_shape_perimeter (L3 : 3 ≤ L) (k : PocketShape) (p : Point L) :
    (gridCuts (pocketGridOf (shapeSites k p))).card=shapeSize k := by
  have a := axis_steps_distinct (L:=L) L3
  have nn : (C183Cold.north : Point L) ≠ -C183Cold.east := by
    intro e
    apply a.2.2.2.2.2
    rw [e,neg_neg]
  cases k
  · exact actual_single_pocket_perimeter L3 p
  · have h := actual_physical_pocket_perimeter_from_internal (pocketGridOf (shapeSites .east p))
    rw [actual_physical_pocket_sites_roundtrip] at h
    change ((gridCuts (pocketGridOf {p,p+C183Cold.east})).card:ℝ)=_ at h
    have pc : (shapeSites .east p).card=2 := by
      apply member_domino_card _ a.1
      exact mem_image.mpr ⟨p,mem_univ _,rfl⟩
    rw [pc] at h
    change _=
      4*(↑(2:ℕ):ℝ)-2*(insideBonds {p,p+C183Cold.east} _+insideBonds {p,p+C183Cold.east} _) at h
    rw [inside_along _ _ a.1 a.2.2.1,inside_across _ _ _ a.1 a.2.1 a.2.2.2.2.1.symm nn] at h
    norm_num at h
    exact_mod_cast h
  · have h := actual_physical_pocket_perimeter_from_internal (pocketGridOf (shapeSites .north p))
    rw [actual_physical_pocket_sites_roundtrip] at h
    change ((gridCuts (pocketGridOf {p,p+C183Cold.north})).card:ℝ)=_ at h
    have pc : (shapeSites .north p).card=2 := by
      apply member_domino_card _ a.2.1
      exact mem_image.mpr ⟨p,mem_univ _,rfl⟩
    rw [pc] at h
    change _=
      4*(↑(2:ℕ):ℝ)-2*(insideBonds {p,p+C183Cold.north} _+insideBonds {p,p+C183Cold.north} _) at h
    rw [inside_along _ _ a.2.1 a.2.2.2.1,inside_across _ _ _ a.2.1 a.1 a.2.2.2.2.1 a.2.2.2.2.2] at h
    norm_num at h
    exact_mod_cast h

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
private theorem geometric_boundary_subset (L3 : 3 ≤ L) (k : PocketShape) (x y : ZMod L) :
    (shapeBoundary k x y).toFinset ⊆ gridCuts (pocketGridOf (shapeSites k (x,y))) := by
  obtain ⟨xa,xb,xc,xd,xe,xf,xg,xh,xi,xj⟩ := local_shift_noncoincidences L3 x
  obtain ⟨ya,yb,yc,yd,ye,yf,yg,yh,yi,yj⟩ := local_shift_noncoincidences L3 y
  intro e he
  cases k <;>
    simp only [shapeBoundary,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at he
  · rcases he with rfl|rfl|rfl|rfl
    all_goals
      rw [cut_support_toggle]
      simp [shapeSites,xa,xc,ya,yc]
  · rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      rw [cut_support_toggle]
      simp [shapeSites,xa,xc,xd,xf,xg,xi,ya,yc]
  · rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      rw [cut_support_toggle]
      simp [shapeSites,xa,xc,ya,yc,yd,yf,yg,yi]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
omit [NeZero L] in
private theorem geometric_boundary_nodup (L3 : 3 ≤ L) (k : PocketShape) (x y : ZMod L) :
    (shapeBoundary k x y).Nodup := by
  obtain ⟨xa,xb,xc,xd,xe,xf,_,_,_,_⟩ := local_shift_noncoincidences L3 x
  obtain ⟨ya,yb,yc,yd,ye,yf,_,_,_,_⟩ := local_shift_noncoincidences L3 y
  cases k <;> simp [shapeBoundary,xa,xc,xd,xf,yb,yc,yd,ye]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
omit [NeZero L] in
private theorem geometric_boundary_chain (L3 : 3 ≤ L) (k : PocketShape) (x y : ZMod L) :
    (shapeBoundary k x y).IsChain (bondGraph L).Adj := by
  have xa : x≠x+1 := (local_shift_noncoincidences L3 x).2.2.2.1
  have ya : y≠y+1 := (local_shift_noncoincidences L3 y).2.2.2.1
  cases k
  · refine .cons_cons ⟨by simp, ⟨(x-1,y),Or.inl rfl,Or.inr rfl⟩⟩
      (.cons_cons ⟨by simp, ⟨(x,y),Or.inl rfl,Or.inl rfl⟩⟩
      (.cons_cons ⟨by simp, ⟨(x,y-1),Or.inr rfl,Or.inl rfl⟩⟩ (.singleton _)))
  · refine .cons_cons ⟨by simp, ⟨(x-1,y),Or.inl rfl,Or.inr rfl⟩⟩
      (.cons_cons ⟨by simp [xa], ⟨(x,y),Or.inl rfl,Or.inr (by simp)⟩⟩
      (.cons_cons ⟨by simp, ⟨(x+1,y),Or.inl rfl,Or.inl rfl⟩⟩
      (.cons_cons ⟨by simp, ⟨(x+1,y-1),Or.inr rfl,Or.inl rfl⟩⟩
      (.cons_cons ⟨by simp [Ne.symm xa], ⟨(x,y-1),Or.inr (by simp),Or.inl rfl⟩⟩ (.singleton _)))))
  · refine .cons_cons ⟨by simp [ya], ⟨(x-1,y),Or.inl rfl,Or.inr (by simp)⟩⟩
      (.cons_cons ⟨by simp, ⟨(x-1,y+1),Or.inl rfl,Or.inr rfl⟩⟩
      (.cons_cons ⟨by simp, ⟨(x,y+1),Or.inl rfl,Or.inl rfl⟩⟩
      (.cons_cons ⟨by simp [Ne.symm ya], ⟨(x,y),Or.inr (by simp),Or.inl rfl⟩⟩
      (.cons_cons ⟨by simp, ⟨(x,y-1),Or.inr rfl,Or.inl rfl⟩⟩ (.singleton _)))))

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem literal_elementary_cut_boundary (L3 : 3 ≤ L) (k : PocketShape) (x y : ZMod L) :
    gridCuts (pocketGridOf (shapeSites k (x,y)))=(shapeBoundary k x y).toFinset := by
  symm
  apply eq_of_subset_of_card_le (geometric_boundary_subset L3 k x y)
  rw [actual_shape_perimeter L3,List.toFinset_card_of_nodup (geometric_boundary_nodup L3 k _ _)]
  cases k <;> simp [shapeSize,shapeBoundary]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem native_elementary_grid_is_canonical {R : ℕ} (r : R ≤ L) (k : PocketShape)
    (sz : shapeSize k < R) (L3 : 3 ≤ L) (p : Point L) :
    canonicalShort r (pocketGridOf (shapeSites k p)) := by
  obtain ⟨x,y⟩ := p
  have eq := literal_elementary_cut_boundary L3 k x y
  apply (canonical_iff_intrinsic_compact_contour r _).mpr
  have c := actual_shape_perimeter L3 k (x,y)
  refine ⟨card_pos.mp (by rw [c]; cases k <;> simp [shapeSize]),?_,c ▸ sz,?_⟩
  · rw [eq]
    exact physical_boundary_chain _ (geometric_boundary_chain L3 k x y)
  · intro i j hh
    change bval (thermalSupport false (shapeSites k (x,y)) i j)=0
    suffices n : (i,j)∉shapeSites k (x,y) by simp [thermalSupport,bval,n]
    intro e
    have pos : ∃ b : Bool,(b,(i,j))∈(shapeBoundary k x y).toFinset := by
      cases k
      · have hj : (i,j)=(x,y) := by simpa [shapeSites] using e
        rw [hj]
        exact ⟨true,by simp [shapeBoundary]⟩
      · have hj : (i,j)=(x,y)∨(i,j)=(x+1,y) := by simpa [shapeSites] using e
        rcases hj with h|h <;> rw [h] <;> exact ⟨true,by simp [shapeBoundary]⟩
      · have hj : (i,j)=(x,y)∨(i,j)=(x,y+1) := by simpa [shapeSites] using e
        rcases hj with h|h <;> rw [h] <;> exact ⟨false,by simp [shapeBoundary]⟩
    obtain ⟨b,hb⟩ := pos
    rw [←eq] at hb
    exact hh.elim (fun t=>t (mem_image_of_mem _ hb)) (fun t=>t (mem_image_of_mem _ hb))

end
end C183First
