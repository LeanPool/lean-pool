/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Cuts

/-! DRE9's bias-preserving spatial mark inversion. This is not the
spin-complement symmetry and does not assume a fair mark distribution. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- A site of the square torus, given by two cyclic coordinates. -/
abbrev Point (L : ℕ) := ZMod L×ZMod L

open Classical Finset C183X C183Dipole in
/-- Pull a word back along the involution sending a site `p` to `c - p`. -/
def reflection (c : Point L) (a : Mark L) : Mark L :=
  fun x y=>a (c.1-x) (c.2-y)

open Classical Finset C183X C183Dipole in
/-- The reflection parameter translated one step in the first coordinate. -/
def siteCenter (c : Point L) : Point L := (c.1+1,c.2)

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem reflection_involutive (c : Point L) : Function.Involutive
    (reflection c : Mark L→Mark L) := by
  intro a
  funext x y
  simp [reflection,sub_sub_cancel]

open Classical Finset C183X C183Dipole in
theorem reflect_sum {G : Type*} [Fintype G] [AddCommGroup G] (d : G) (f : G → ℝ) :
    (∑ x,f (d-x))=∑ x,f x := by
  let e := (show Function.Involutive (fun x : G=>d-x) from fun _=>sub_sub_cancel ..).toPerm _
  exact Equiv.sum_comp e f

open Classical Finset C183X C183Dipole in
theorem reflect_sum_grid (c : Point L) (f : ZMod L → ZMod L → ℝ) :
    (∑ x,∑ y,f (c.1-x) (c.2-y))=∑ x,∑ y,f x y := by
  simp_rw [reflect_sum c.2]
  exact reflect_sum c.1 (fun x=>∑ y,f x y)

open Classical Finset C183X C183Dipole in
theorem reflect_magnet (c : Point L) (s : Mark L) :
    magnet (reflection c s)=magnet s :=
  reflect_sum_grid c (fun x y=>spin (s x y))

open Classical Finset C183X C183Dipole in
theorem reverse_horizontal_sum (s : Mark L) :
    (∑ x,∑ y,spin (s x y)*spin (s (x-1) y))=
      ∑ x,∑ y,spin (s x y)*spin (s (x+1) y) := by
  have e := torus_shift_sum (fun x=>∑ y,spin (s x y)*spin (s (x-1) y)) 1
  rw [←e]
  simp only [add_sub_cancel_right]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact mul_comm _ _

open Classical Finset C183X C183Dipole in
theorem reverse_vertical_sum (s : Mark L) :
    (∑ x,∑ y,spin (s x y)*spin (s x (y-1)))=
      ∑ x,∑ y,spin (s x y)*spin (s x (y+1)) := by
  apply sum_congr rfl
  intro x _
  have e := torus_shift_sum (fun y=>spin (s x y)*spin (s x (y-1))) 1
  rw [←e]
  simp only [add_sub_cancel_right]
  apply sum_congr rfl
  intro y _
  exact mul_comm _ _

open Classical Finset C183X C183Dipole in
theorem reflected_exchange (c : Point L) (s : Mark L) :
    exchange (reflection c s)=exchange s := by
  unfold exchange reflection
  simp only [sub_add_eq_sub_sub]
  rw [reflect_sum_grid c (fun x y=>spin (s x y)*spin (s (x-1) y)+spin (s x y)*spin (s x (y-1)))]
  simp only [sum_add_distrib]
  rw [reverse_horizontal_sum,reverse_vertical_sum]

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem reflected_field (t : ℝ) (c : Point L) (a : Mark L) (x y : ZMod L) :
    physicalField t (reflection c a) x y=
      -physicalField t a ((siteCenter c).1-x) ((siteCenter c).2-y) := by
  unfold physicalField reflection siteCenter
  have h : c.1-(x-1)=c.1+1-x := by abel
  have k : c.1+1-x-1=c.1-x := by abel
  simp only [h,k]
  ring

open Classical Finset C183X C183Dipole in
/-- Reflect a thermal word at the translated parameter and invert its spins. -/
def reflectThermal (c : Point L) (s : Mark L) : Mark L :=
  invert (reflection (siteCenter c) s)

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem reflect_thermal_involutive (c : Point L) :
    Function.Involutive (reflectThermal c : Mark L→Mark L) := by
  intro s
  funext x y
  simp [reflectThermal,invert,reflection,rowAction,turn,sub_sub_cancel]

open Classical Finset C183X C183Dipole in
theorem reflect_thermal_magnet (c : Point L) (s : Mark L) :
    magnet (reflectThermal c s)= -magnet s := by
  rw [reflectThermal,magnet_invert,reflect_magnet]

open Classical Finset C183X C183Dipole in
theorem reflect_interaction (t : ℝ) (c : Point L) (a s : Mark L) :
    interaction t (reflection c a) (reflectThermal c s)=interaction t a s := by
  unfold interaction
  simp only [reflectThermal,reflected_field,invert_spin,reflection,neg_mul_neg]
  exact reflect_sum_grid (siteCenter c) (fun x y=>physicalField t a x y*spin (s x y))

open Classical Finset C183X C183Dipole in
theorem reflected_native_exponent (β J t : ℝ) (c : Point L) (a s : Mark L) :
    nativeExponent β J t (reflection c a) (reflectThermal c s)=nativeExponent β J t a s := by
  unfold nativeExponent
  rw [reflect_interaction,reflectThermal,exchange_invert,reflected_exchange]

open Classical Finset C183X C183Dipole in
theorem strict_partition_space_invert (β J t : ℝ) (c : Point L) (a : Mark L) (side : Bool) :
    strictPartition β J t (reflection c a) side=strictPartition β J t a (!side) := by
  let e := (reflect_thermal_involutive c).toPerm (reflectThermal c)
  unfold strictPartition
  rw [←Equiv.sum_comp e (fun σ=>
    if 0<spin side*magnet σ then Real.exp (nativeExponent β J t (reflection c a) σ) else 0)]
  apply sum_congr rfl
  intro s _
  change (if 0<spin side*magnet (reflectThermal c s) then
    Real.exp (nativeExponent β J t (reflection c a) (reflectThermal c s)) else 0)=_
  have eq : spin side*(-magnet s)=spin (!side)*magnet s := by cases side <;> simp [spin]
  rw [reflect_thermal_magnet,reflected_native_exponent,eq]

open Classical Finset C183X C183Dipole in
theorem strict_odds_space_odd (β J t : ℝ) (c : Point L) (a : Mark L) :
    actualOdds β J t (reflection c a)= -actualOdds β J t a := by
  have p := strict_positive β J t a true
  have n := strict_positive β J t a false
  unfold actualOdds
  rw [strict_partition_space_invert,strict_partition_space_invert]
  change Real.log (strictPartition β J t a false/strictPartition β J t a true)=_
  rw [Real.log_div n.ne' p.ne',Real.log_div p.ne' n.ne']
  ring

open Classical Finset C183X C183Dipole in
theorem fixed_spatial_odds_zero (β J t : ℝ) (c : Point L) {a : Mark L} (h : reflection c a = a) :
    actualOdds β J t a=0 := by
  have r := strict_odds_space_odd β J t c a
  rw [h] at r
  linarith

open Classical Finset C183X C183Dipole in
/-- The word with the background spin flipped at the sites `u` and `v`. -/
def exceptions (background : Bool) (u v : Point L) : Mark L :=
  fun x y=>if (x,y)=u ∨ (x,y)=v then !background else background

open Classical Finset C183X C183Dipole in
theorem swap_reflected_center {G : Type*} [AddCommGroup G] (u v w : G) :
    u+v-w=u ↔ w=v := by
  rw [sub_eq_iff_eq_add]
  constructor
  · intro h
    exact (add_left_cancel h).symm
  · intro h
    rw [h]

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem exceptions_reflected_fixed (background : Bool) (u v : Point L) :
    reflection (u+v) (exceptions background u v)=exceptions background u v := by
  funext x y
  unfold reflection exceptions
  change (if u+v-(x,y)=u ∨ u+v-(x,y)=v then !background else background)=_
  have d := swap_reflected_center v u (x,y)
  rw [add_comm v u] at d
  simp only [swap_reflected_center u v (x,y),d,or_comm]

open Classical Finset C183X C183Dipole in
theorem two_minority_strict_odds_zero (β J t : ℝ) (background : Bool) (u v : Point L) :
    actualOdds β J t (exceptions background u v)=0 :=
  fixed_spatial_odds_zero β J t (u+v) (exceptions_reflected_fixed background u v)

open Classical Finset C183X C183Dipole in
theorem constant_strict_odds_zero (β J t : ℝ) (b : Bool) :
    actualOdds β J t (constantThermal L b)=0 :=
  fixed_spatial_odds_zero β J t ((0,0):Point L) rfl

end
end C183Cold
