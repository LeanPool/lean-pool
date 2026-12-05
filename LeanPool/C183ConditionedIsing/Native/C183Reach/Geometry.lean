/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Compat.Rooted

/-! Actual modular reach of every native short compact pocket. Signed
integer offsets give true torus boxes without needing a chosen lift,
injectivity of the box parametrization, or a geodesic minimizer. -/

@[expose] public section

namespace C183Reach
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
/-- The second coordinate is obtained from the first by an integer shift of magnitude at most `n`,
modulo `L`. -/
def axisShift (n : ℕ) (x y : ZMod L) : Prop :=
  ∃ i : ℤ,i.natAbs≤n ∧ y=x+(i:ZMod L)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
/-- Both torus coordinates differ by integer shifts of magnitude at most `n`. -/
def squareShift (n : ℕ) (x y : Point L) : Prop :=
  axisShift n x.1 y.1 ∧ axisShift n x.2 y.2

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem axis_shift_refl (n : ℕ) (x : ZMod L) : axisShift n x x :=
  ⟨0,by simp,by simp⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem axis_shift_plus (x : ZMod L) : axisShift 1 x (x+1) :=
  ⟨1,by simp,by simp⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem axis_shift_minus (x : ZMod L) : axisShift 1 x (x-1) :=
  ⟨-1,by decide,by simp [sub_eq_add_neg]⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem axis_shift_symm {n : ℕ} {x y : ZMod L} (h : axisShift n x y) : axisShift n y x := by
  obtain ⟨i,hi,yi⟩ := h
  refine ⟨-i,by simpa only [Int.natAbs_neg] using hi,?_⟩
  rw [yi,Int.cast_neg]
  abel

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem axis_shift_add {m n : ℕ} {x y z : ZMod L}
    (h : axisShift m x y) (k : axisShift n y z) : axisShift (m+n) x z := by
  obtain ⟨i,hi,yi⟩ := h
  obtain ⟨j,hj,zj⟩ := k
  refine ⟨i+j,(Int.natAbs_add_le i j).trans (Nat.add_le_add hi hj),?_⟩
  rw [zj,yi,Int.cast_add,add_assoc]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem axis_shift_mono {m n : ℕ} {x y : ZMod L} (le : m ≤ n) (h : axisShift m x y) :
    axisShift n x y := by
  obtain ⟨i,hi,eq⟩ := h
  exact ⟨i,hi.trans le,eq⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem square_shift_refl (n : ℕ) (x : Point L) : squareShift n x x :=
  ⟨axis_shift_refl n _,axis_shift_refl n _⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem square_shift_mono {m n : ℕ} {x y : Point L} (le : m ≤ n) (h : squareShift m x y) :
    squareShift n x y := ⟨axis_shift_mono le h.1,axis_shift_mono le h.2⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem square_shift_symm {n : ℕ} {x y : Point L} (h : squareShift n x y) :
    squareShift n y x := ⟨axis_shift_symm h.1,axis_shift_symm h.2⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem square_shift_add {m n : ℕ} {x y z : Point L}
    (h : squareShift m x y) (k : squareShift n y z) : squareShift (m+n) x z :=
  ⟨axis_shift_add h.1 k.1,axis_shift_add h.2 k.2⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem native_incident_shift {e : Bond L} {x : Point L} (h : incident e x) :
    squareShift 1 e.2 x := by
  rcases h with rfl|h
  · exact square_shift_refl 1 _
  · rw [h]
    cases b : e.1
    · exact ⟨axis_shift_refl 1 _,axis_shift_minus _⟩
    · exact ⟨axis_shift_minus _,axis_shift_refl 1 _⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem native_contact_tail_shift {e f : Bond L} (h : meet e f) :
    squareShift 2 e.2 f.2 := by
  obtain ⟨x,ex,fx⟩ := h
  exact square_shift_add (native_incident_shift ex) (square_shift_symm (native_incident_shift fx))

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem physical_anchor_tail_shift (u : Grid L) :
    squareShift 1 (gridRoot u).2 (physicalAnchor u) := by
  rcases physical_anchor_is_endpoint u with h|h
  · rw [h]
    exact square_shift_refl 1 _
  · rw [h]
    unfold primalHead
    cases b : (gridRoot u).1
    · exact ⟨axis_shift_plus _,axis_shift_refl 1 _⟩
    · exact ⟨axis_shift_refl 1 _,axis_shift_plus _⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem native_walk_tail_shift {e f : Bond L} (w : (bondGraph L).Walk e f)
    {b : Bond L} (h : b ∈ w.support) : squareShift (2*w.length) e.2 b.2 := by
  induction w with
  | @nil x =>
    have eq : b=x := by simpa using h
    subst b
    exact square_shift_refl _ _
  | @cons x y z a trail ih =>
    rw [SimpleGraph.Walk.support_cons,List.mem_cons] at h
    rcases h with rfl|h
    · exact square_shift_refl _ _
    · have reach := square_shift_add (native_contact_tail_shift a.2) (ih h)
      apply square_shift_mono ?_ reach
      simp only [SimpleGraph.Walk.length_cons]
      omega

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem native_support_anchor_reach {R : ℕ} {r : R ≤ L} {u : Grid L}
    (can : canonicalShort r u) {e : Bond L} (he : e ∈ gridCuts u) :
    squareShift (4*(gridCuts u).card+1) (physicalAnchor u) e.2 := by
  have rt := grid_root_mem can
  have fr := ((canonical_iff_intrinsic_compact_contour r u).mp can).2.1
  obtain ⟨w,ws,wl⟩ := whole_connected_walk fr rt
  have hw : e∈w.support := by
    have q := congrArg (fun A : Finset (Bond L)=>e∈A) ws
    exact (@List.mem_toFinset (Bond L) (fun _ _=>Classical.propDecidable _) w.support e).mp
      (Eq.mpr q he)
  have reach := square_shift_add (square_shift_symm (physical_anchor_tail_shift u))
      (native_walk_tail_shift w hw)
  rw [wl] at reach
  exact square_shift_mono (by omega) reach

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem original_compact_pocket_anchor_reach {R : ℕ} {r : R ≤ L} {u : Grid L}
    (can : canonicalShort r u) (x : Point L) (hi : u x.1 x.2 ≠ 0) :
    squareShift (4*(gridCuts u).card+1) (physicalAnchor u) x := by
  have vanish := ((canonical_iff_intrinsic_compact_contour r u).mp can).2.2.2
  have hx : x.1∈(gridCuts u).image (fun e=>e.2.1) := by
    by_contra n
    exact hi (vanish x.1 x.2 (Or.inl n))
  have hy : x.2∈(gridCuts u).image (fun e=>e.2.2) := by
    by_contra n
    exact hi (vanish x.1 x.2 (Or.inr n))
  obtain ⟨e,he,ex⟩ := mem_image.mp hx
  obtain ⟨f,hf,fy⟩ := mem_image.mp hy
  exact ⟨ex ▸ (native_support_anchor_reach can he).1,fy ▸ (native_support_anchor_reach can hf).2⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem contacting_pocket_anchor_reach {R : ℕ} {r : R ≤ L} {u v : Grid L}
    (cu : canonicalShort r u) (cv : canonicalShort r v)
    {e f : Bond L} (he : e ∈ gridCuts u) (hf : f ∈ gridCuts v) (m : meet e f) :
    squareShift (4*((gridCuts u).card+(gridCuts v).card+1)) (physicalAnchor u)
      (physicalAnchor v) := by
  have h := square_shift_add (square_shift_add (native_support_anchor_reach cu he)
    (native_contact_tail_shift m)) (square_shift_symm (native_support_anchor_reach cv hf))
  exact square_shift_mono (by omega) h

end
end C183Reach
