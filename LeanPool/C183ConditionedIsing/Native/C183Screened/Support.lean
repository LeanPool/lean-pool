/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Screened.Screen

/-! Physical mixed support agreement for each true short connected tuple
whose entire support lies in a cut-free square. Wrong remote candidates
and truncation tails are not identified with the full mixed logarithm here. -/

@[expose] public section

namespace C183Screened
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
/-- No cut bond of the background has its launching site in the specified square. -/
def cutFreeSquare (B : Mark L) (x : Point L) (D : ℕ) : Prop :=
  ∀ e∈cutBonds B,¬squareShift D x e.2

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
theorem mark_constant_across_uncut_physical_bond (B : Mark L) (e : Bond L)
    (h : e ∉ cutBonds B) : B (primalHead e).1 (primalHead e).2=B e.2.1 e.2.2 := by
  have nz : flux B e=0 := by by_contra n; exact h ((mem_cut B e).mpr n)
  have z : gradient (bits B) e=0 := nz
  rw [gradient_head_minus_launch] at z
  exact bval_inj (sub_eq_zero.mp z)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
theorem signed_bounded_path_constant {A : Type*} (f : ℤ → A) (D : ℕ)
    (step : ∀ k : ℤ,k.natAbs≤D→f k=f (k+1)) (j : ℤ) (hj : j.natAbs≤D) : f j=f 0 := by
  revert hj
  induction j using Int.induction_on with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have q : ((k:ℤ)+1).natAbs=k+1 := by omega
    rw [q] at hk
    have h : (k:ℤ).natAbs≤D := by simpa using Nat.le_of_succ_le hk
    exact (step k h).symm.trans (ih h)
  | pred k ih =>
    intro hk
    have q : (-(k:ℤ)-1).natAbs=k+1 := by omega
    rw [q] at hk
    have h : (-(k:ℤ)).natAbs≤D := by simpa using Nat.le_of_succ_le hk
    have e := step (-(k:ℤ)-1) (q.symm ▸ hk)
    rw [sub_add_cancel] at e
    exact e.trans (ih h)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
theorem identical_background_inside_native_cut_free_square (B : Mark L)
    (x y : Point L) (D : ℕ) (clear : cutFreeSquare B x D)
    (inSquare : squareShift D x y) : B y.1 y.2=B x.1 x.2 := by
  obtain ⟨⟨i,hi,e1⟩,⟨j,hj,e2⟩⟩ := inSquare
  have horizontal : B (x.1+(i:ZMod L)) x.2=B x.1 x.2 := by
    let f (k : ℤ) := B (x.1+(k:ZMod L)) x.2
    have step (k : ℤ) (hk : k.natAbs≤D) : f k=f (k+1) := by
      let e : Bond L := (false,(x.1+(k:ZMod L),x.2))
      have sq : squareShift D x e.2 := ⟨⟨k,hk,rfl⟩,axis_shift_refl _ _⟩
      have w := (mark_constant_across_uncut_physical_bond B e (fun h=>clear e h sq)).symm
      simpa [e,primalHead,f,Int.cast_add,add_assoc] using w
    simpa [f] using signed_bounded_path_constant f D step i hi
  have vertical : B y.1 (x.2+(j:ZMod L))=B y.1 x.2 := by
    let f (k : ℤ) := B y.1 (x.2+(k:ZMod L))
    have step (k : ℤ) (hk : k.natAbs≤D) : f k=f (k+1) := by
      let e : Bond L := (true,(y.1,x.2+(k:ZMod L)))
      have sq : squareShift D x e.2 := ⟨⟨i,hi,e1⟩,⟨k,hk,rfl⟩⟩
      have w := (mark_constant_across_uncut_physical_bond B e (fun h=>clear e h sq)).symm
      simpa [e,primalHead,f,Int.cast_add,add_assoc] using w
    simpa [f] using signed_bounded_path_constant f D step j hj
  exact (e2 ▸ vertical).trans (e1.symm ▸ horizontal)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
theorem local_physical_pocket_support_agrees (β J t : ℝ) (a B : Mark L)
    (x : Point L) (D : ℕ) (clear : cutFreeSquare B x (D + 2)) (u : Grid L)
    (supported : ∀ e ∈ gridCuts u, squareShift D x e.2)
    (anchored : squareShift D x (physicalAnchor u)) :
    separated (gridCuts u) (cutBonds B) ∧
      ∀ c,nativeOneActivity β J t a B u c=
        nativeOneActivity β J t a (fun _ _=>B x.1 x.2) u c := by
  constructor
  · intro e he g hg meet
    exact clear g hg (square_shift_add (supported e he) (native_contact_tail_shift meet))
  · have aeq := identical_background_inside_native_cut_free_square B x (physicalAnchor u) (D+2)
      clear (square_shift_mono (by omega) anchored)
    intro c
    cases c <;> simp [nativeOneActivity,pocketOdd,anchorRead,bits,aeq]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
theorem actual_connected_short_tuple_lifts_to_local_mixed_background
    (β J t : ℝ) (a B : Mark L)
    {R : ℕ} {r : R ≤ L} {n : ℕ} (L4 : 4 ≤ L) (x : Point L) (D : ℕ)
    (xs : AtomSequence (fun _ _ => B x.1 x.2) r n) (root : Fin n)
    (rootx : physicalAnchor (xs root).val.1 = x) (live : nativeConnectedSigned xs ≠ 0)
    (small : (∑ j, atomPerimeter (xs j)) ≤ D) (clear : cutFreeSquare B x (14 * D + 2)) :
    ∃ ys : AtomSequence B r n,
      (∀ j,(ys j).val=(xs j).val) ∧
      nativeConnectedSigned ys=nativeConnectedSigned xs ∧
      (∏ j,atomWeight β J t a (ys j))=∏ j,atomWeight β J t a (xs j) := by
  have atSite (j : Fin n) (y : Point L) (q : actualPocketRegion (xs j).val.1 y) :
      squareShift (14*D) x y := by
    have h := nonzero_path_reaches_actual_pocket_region L4 xs live root j q
    rw [rootx] at h
    exact square_shift_mono (Nat.mul_le_mul_left 14 small) h
  have ag (j : Fin n) :=
    local_physical_pocket_support_agrees β J t a B x (14*D) clear (xs j).val.1
      (fun e he=>atSite j e.2 (Or.inl ⟨e,he,rfl⟩))
      (atSite j (physicalAnchor (xs j).val.1)
        (Or.inr (by rw [physical_anchor_is_in_pocket (xs j).property.1]; exact one_ne_zero)))
  let ys : AtomSequence B r n := fun j=>⟨(xs j).val,(xs j).property.1,(ag j).1⟩
  refine ⟨ys,fun _=>rfl,?_,?_⟩
  · rfl
  · apply prod_congr rfl
    intro j _
    exact (ag j).2 (xs j).val.2

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
theorem homogeneous_native_cut_set_empty (b : Bool) :
    cutBonds (fun (_ _ : ZMod L)=>b)=∅ := by
  ext e
  obtain ⟨d,p⟩ := e
  cases d <;> simp [mem_cut,flux,bits,horizontal,vertical]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
/-- Anchored atom tuples with bounded total perimeter and nonzero connected coefficient. -/
abbrev shortAnchorTuple (B : Mark L) {R : ℕ} (r : R ≤ L)
    (x : Point L) (D m : ℕ) :=
  {xs : AtomSequence B r (m+1) //
    physicalAnchor (xs 0).val.1=x ∧
    (∑ j,atomPerimeter (xs j))≤D ∧ nativeConnectedSigned xs≠0}

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
/-- The factorial-normalized connected weight sum over the truncated anchored tuples. -/
def nativeTruncatedAnchorCharge (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (D m : ℕ) : ℝ :=
  (∑ xs : shortAnchorTuple B r x D m,
    nativeConnectedSigned xs.val*(∏ j,atomWeight β J t a (xs.val j)))/(Nat.factorial (m+1):ℝ)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color in
open C183Walls C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose in
theorem exact_truncated_mixed_homogeneous_anchor_charge
    (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L)
    (L4 : 4 ≤ L) (x : Point L) (D m : ℕ) (clear : cutFreeSquare B x (14 * D + 2)) :
    nativeTruncatedAnchorCharge β J t a B r x D m=
      nativeTruncatedAnchorCharge β J t a (fun _ _=>B x.1 x.2) r x D m := by
  let B0 : Mark L := fun _ _=>B x.1 x.2
  let X := shortAnchorTuple B0 r x D m
  let Y := shortAnchorTuple B r x D m
  have hasLift (z : X) :=
    actual_connected_short_tuple_lifts_to_local_mixed_background β J t a B L4 x D z.val
      0 z.property.1 z.property.2.2 z.property.2.1 clear
  let liftFree (z : X) : AtomSequence B r (m+1) := (hasLift z).choose
  have prop (z : X) (j : Fin (m+1)) : (liftFree z j).val=(z.val j).val :=
    (hasLift z).choose_spec.1 j
  let F (z : X) : Y := ⟨liftFree z,by
    refine ⟨?_,?_,?_⟩
    · rw [prop]; exact z.property.1
    · calc
        _=(∑ j,atomPerimeter (z.val j)) := by
          apply sum_congr rfl
          intro j _
          unfold atomPerimeter
          rw [prop]
        _≤D := z.property.2.1
    · rw [(hasLift z).choose_spec.2.1]
      exact z.property.2.2⟩
  let drop (z : Y) : AtomSequence B0 r (m+1) := fun j=>⟨(z.val j).val,(z.val j).property.1,by
    have empty : cutBonds B0=∅ := homogeneous_native_cut_set_empty (B x.1 x.2)
    rw [empty]
    intro _ _ u hu _
    simp at hu⟩
  let G (z : Y) : X := ⟨drop z,z.property⟩
  let e : X≃Y := ⟨F,G,
    fun z=>Subtype.ext (funext fun j=>Subtype.ext (prop z j)),
    fun z=>Subtype.ext (funext fun j=>Subtype.ext (prop (G z) j))⟩
  unfold nativeTruncatedAnchorCharge
  let v (z : Y) := nativeConnectedSigned z.val*(∏ j,atomWeight β J t a (z.val j))
  change (∑ z : Y,v z)/(Nat.factorial (m+1):ℝ)=_
  rw [←e.sum_comp v]
  refine congrArg (fun w : ℝ => w / (Nat.factorial (m + 1) : ℝ)) ?_
  apply sum_congr rfl
  intro z _
  have wt := (hasLift z).choose_spec.2
  change nativeConnectedSigned (liftFree z)*(∏ j,atomWeight β J t a (liftFree z j))=
    nativeConnectedSigned z.val*(∏ j,atomWeight β J t a (z.val j))
  rw [wt.1,wt.2]

end
end C183Screened
