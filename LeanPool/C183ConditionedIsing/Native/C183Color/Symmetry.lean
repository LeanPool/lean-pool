/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Color.Family

/-! Exact spin/mark sign symmetry of the actual physical mixed short
partition and total homogeneous short pressure. This treats globally
complement-symmetric laws; no sitewise centered pressure density or
biased spatial reflection is asserted. -/

@[expose] public section

namespace C183Color
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- Transports active bonds along an equality of cut sets. -/
def moveActive {s v : Mark L} (h : cutBonds s = cutBonds v) : Active s ≃ Active v where
  toFun e := ⟨e.val,(mem_cut _ _).mp (h ▸ (mem_cut _ _).mpr e.property)⟩
  invFun e := ⟨e.val,(mem_cut _ _).mp (h.symm ▸ (mem_cut _ _).mpr e.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem move_active_relation {s v : Mark L} (h : cutBonds s = cutBonds v)
    {e f : Active s} (p : Relation.EqvGen (fun x y : Active s=>meet x.val y.val) e f) :
    Relation.EqvGen (fun x y : Active v=>meet x.val y.val) (moveActive h e) (moveActive h f) := by
  induction p with
  | rel a b h' => exact .rel _ _ h'
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- Transports the connected wall components along an equality of cut sets. -/
def moveWall {s v : Mark L} (h : cutBonds s = cutBonds v) : Wall s ≃ Wall v :=
  Quotient.congr (moveActive h) (fun a b=>by
    constructor
    · intro q; exact move_active_relation h q
    · intro q
      have e := move_active_relation h.symm q
      exact e)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem move_wall_of {s v : Mark L} (h : cutBonds s = cutBonds v) (e : Active s) :
    moveWall h (wallOf s e)=wallOf v (moveActive h e) := rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem carried_wall_same_bonds {s v : Mark L} (h : cutBonds s = cutBonds v) (c : Wall s) :
    wallBonds v (moveWall h c)=wallBonds s c := by
  ext e
  constructor
  · intro he
    obtain ⟨n,p⟩ := (mem_wall _ _ _).mp he
    have m : flux s e≠0 := ((moveActive h).symm ⟨e,n⟩).property
    have eq : moveWall h (wallOf s ⟨e,m⟩)=moveWall h c := by
      rw [move_wall_of]
      exact p
    exact (mem_wall _ _ _).mpr ⟨m,(moveWall h).injective eq⟩
  · intro he
    obtain ⟨n,rfl⟩ := (mem_wall _ _ _).mp he
    rw [move_wall_of]
    exact (mem_wall _ _ _).mpr ⟨(moveActive h ⟨e,n⟩).property,rfl⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem same_cuts_same_flux {s v : Mark L} (h : cutBonds s = cutBonds v) (e : Bond L) :
    flux s e=flux v e := by
  have m : flux s e≠0 ↔ flux v e≠0 := by rw [←mem_cut,←mem_cut,h]
  by_cases z : flux s e=0
  · have q : flux v e=0 := by simpa [z] using m.symm
    rw [z,q]
  · rw [nonzero_bit_eq_one z,nonzero_bit_eq_one (m.mp z)]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem carried_canonical_pocket {s v : Mark L} (h : cutBonds s = cutBonds v) (c : Wall s)
    (sh : (wallBonds s c).card < L) (sh' : (wallBonds v (moveWall h c)).card < L) :
    pocket s c sh=pocket v (moveWall h c) sh' := by
  let p := moveWall h c
  have wc : wallBonds v p=wallBonds s c := carried_wall_same_bonds h c
  have hv := pocket_spec v p sh'
  have rs (e : Bond L) : C183Walls.restrict v p e=C183Walls.restrict s c e := by
    unfold C183Walls.restrict
    rw [wc,←same_cuts_same_flux h e]
  apply pocket_unique s c sh _ _ (pocket_spec s c sh)
  refine ⟨hv.1.trans ?_,hv.2.1.trans ?_,?_⟩
  · funext x y; exact rs (false,(x,y))
  · funext x y; exact rs (true,(x,y))
  · intro x y outside
    apply hv.2.2 x y
    simpa [columns,rows,wc] using outside

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem carried_short_filling {s v : Mark L} (h : cutBonds s = cutBonds v)
    {R : ℕ} (r : R ≤ L) : shortFilling s r=shortFilling v r := by
  unfold shortFilling
  apply Fintype.sum_equiv (moveWall h)
  intro c
  have wc := carried_wall_same_bonds h c
  by_cases p : (wallBonds s c).card<R
  · have q : (wallBonds v (moveWall h c)).card<R := by rwa [wc]
    rw [dite_eq_left p,dite_eq_left q]
    exact carried_canonical_pocket h c _ _
  · have q : ¬(wallBonds v (moveWall h c)).card<R := by rwa [wc]
    rw [dite_eq_right p,dite_eq_right q]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
omit [NeZero L] in
theorem inverted_bits (s : Mark L) : bits (invert s)=bits s+1 := by
  funext x y
  unfold bits invert rowAction
  have a : (1:F₂)+1=0 := by decide
  cases k : s x y <;> simp [k,turn,bval,Pi.add_apply,a]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem long_background_inverts (s : Mark L) {R : ℕ} (r : R ≤ L) :
    longBackground (invert s) r=invert (longBackground s r) := by
  funext x y
  apply bval_inj
  change bits (longBackground (invert s) r) x y=bits (invert (longBackground s r)) x y
  rw [long_background_bits,inverted_bits,inverted_bits,
    carried_short_filling (inverted_same_cuts s) r,long_background_bits]
  simp only [Pi.add_apply,Pi.sub_apply]
  abel

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem short_cuts_invert (s : Mark L) {R : ℕ} (r : R ≤ L) :
    shortCuts (invert s) R=shortCuts s R := by
  unfold shortCuts
  rw [inverted_same_cuts,←long_background_cuts (invert s) r,
    long_background_inverts s r,inverted_same_cuts,long_background_cuts]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
omit [NeZero L] in
theorem piece_energy_invert_both (β J t : ℝ) (a s : Mark L) (E : Finset (Bond L)) :
    pieceEnergy β J t (invert a) (invert s) E=pieceEnergy β J t a s E := by
  have q (e : Bond L) : bondRead (invert a) (invert s) e=bondRead a s e := by
    cases h : e.1 <;> simp [bondRead,h,invert_spin]; ring
  unfold pieceEnergy
  simp_rw [q]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem mixed_short_partition_exact_flip (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R ≤ L) :
    nativeMixedShortΞ β J t (invert a) (invert B) r=nativeMixedShortΞ β J t a B r := by
  rw [positive_unsplit_mixed_partition,positive_unsplit_mixed_partition]
  let e : Mark L≃Mark L := (rowAction_involution (fun _=>false)).toPerm invert
  rw [←e.sum_comp (fun s=>if longBackground s r=invert B then
      Real.exp (pieceEnergy β J t (invert a) s (shortCuts s R)) else 0)]
  apply sum_congr rfl
  intro s _
  change (if longBackground (invert s) r=invert B then
      Real.exp (pieceEnergy β J t (invert a) (invert s) (shortCuts (invert s) R)) else 0)=_
  rw [long_background_inverts,short_cuts_invert s r,piece_energy_invert_both]
  by_cases z : longBackground s r=B
  · simp [z]
  · have n : invert (longBackground s r)≠invert B := fun q=>z (e.injective q)
    simp [z,n]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The short pressure of the all-true background minus that of the all-false background. -/
def nativeHomogeneousPressureDifference (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  shortPressure β J t a (fun _ _=>true) r-shortPressure β J t a (fun _ _=>false) r

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem homogeneous_pressure_flip_odd (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) :
    nativeHomogeneousPressureDifference β J t (invert a) r=
      -nativeHomogeneousPressureDifference β J t a r := by
  unfold nativeHomogeneousPressureDifference shortPressure
  have tf : invert (fun (_ _ : ZMod L)=>false)=(fun _ _=>true) := rfl
  have ft : invert (fun (_ _ : ZMod L)=>true)=(fun _ _=>false) := rfl
  rw [←tf, mixed_short_partition_exact_flip β J t a (fun _ _=>false) r,
    ←ft,mixed_short_partition_exact_flip β J t a (fun _ _=>true) r]
  abel

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem exact_complement_symmetric_pressure_centering (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (law : Mark L → ℝ) (symmetric : ∀ a, law (invert a) = law a) :
    (∑ a : Mark L,law a*nativeHomogeneousPressureDifference β J t a r)=0 := by
  let e : Mark L≃Mark L := (rowAction_involution (fun _=>false)).toPerm invert
  have q := e.sum_comp (fun a=>law a*nativeHomogeneousPressureDifference β J t a r)
  change (∑ a : Mark L,law (invert a)*nativeHomogeneousPressureDifference β J t (invert a) r)=_ at q
  simp_rw [symmetric,homogeneous_pressure_flip_odd,mul_neg,sum_neg_distrib] at q
  linarith

end
end C183Color
