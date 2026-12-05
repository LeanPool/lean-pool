/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Spatial

/-! A seam-free filling on the genuine periodic square lattice. A closed
bond field carried on fewer than L row and column labels has a unique filling
zero on the two reference lines, supported on their small projection product. -/

@[expose] public section

namespace C183Walls
noncomputable section
variable {L : ℕ} [NeZero L]
open Classical Finset C183Cold in
/-- The field of two elements used for spin bits and bond differences. -/
abbrev F₂ := ZMod 2
open Classical Finset C183Cold in
/-- A two-coordinate field of bits on the square torus. -/
abbrev Grid (L : ℕ) := ZMod L → ZMod L → F₂
open Classical Finset C183Cold in
/-- A primal bond indexed by its direction bit and starting site. -/
abbrev Bond (L : ℕ) := Bool × Point L

open Classical Finset C183Cold in
/-- Encode a Boolean as zero or one in the field of two elements. -/
def bval (b : Bool) : F₂ := if b then 1 else 0

open Classical Finset C183Cold in
/-- Take the forward difference of the grid in the first coordinate. -/
def horizontal (u : Grid L) : Grid L := fun x y=>u (x+1) y-u x y
open Classical Finset C183Cold in
/-- Take the forward difference of the grid in the second coordinate. -/
def vertical (u : Grid L) : Grid L := fun x y=>u x (y+1)-u x y
open Classical Finset C183Cold in
/-- The two edge fields give equal sums along the two forward paths across each plaquette. -/
def closed (h v : Grid L) : Prop :=
  ∀ x y,h x y + v (x+1) y = v x y + h x (y+1)

open Classical Finset C183Cold in
omit [NeZero L] in
theorem field_closed (u : Grid L) : closed (horizontal u) (vertical u) := by
  intro x y
  unfold horizontal vertical
  abel

open Classical Finset C183Cold in
/-- Sum the first `n` values of the cyclic bit field, starting at zero. -/
def cyclePrefix (f : ZMod L → F₂) (n : ℕ) : F₂ := ∑ k ∈ range n, f (k:ZMod L)
open Classical Finset C183Cold in
/-- Take the prefix sum up to the least natural representative of the cyclic index. -/
def integralCycle (f : ZMod L → F₂) (x : ZMod L) : F₂ := cyclePrefix f x.val

open Classical Finset C183Cold in
theorem cycle_step (f : ZMod L → F₂) (full : cyclePrefix f L = 0) (x : ZMod L) :
    integralCycle f (x+1)-integralCycle f x=f x := by
  have hx := ZMod.val_lt x
  have r : (x+1:ZMod L)=((x.val+1:ℕ):ZMod L) := by simp
  unfold integralCycle
  by_cases lt : x.val+1<L
  · rw [r,ZMod.val_natCast_of_lt lt,cyclePrefix, Finset.sum_range_succ,←cyclePrefix,
      ZMod.natCast_zmod_val]
    abel
  · have e : x.val+1=L := by omega
    rw [r,e,ZMod.natCast_self,ZMod.val_zero,cyclePrefix,Finset.range_zero,Finset.sum_empty]
    have q : cyclePrefix f x.val+f x=0 := by
      have full' : cyclePrefix f (x.val+1)=0 := (congrArg (cyclePrefix f) e).trans full
      rw [cyclePrefix,Finset.sum_range_succ,ZMod.natCast_zmod_val] at full'
      exact full'
    calc
      _ = (cyclePrefix f x.val+f x)-cyclePrefix f x.val := by rw [q]
      _ = _ := by abel

open Classical Finset C183Cold in
theorem cycle_const {A : Type*} (f : ZMod L → A) (h : ∀ x, f (x + 1) = f x)
    (x : ZMod L) : f x=f 0 := by
  have all : ∀ n : ℕ, f (n:ZMod L)=f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_succ,h] using ih
  simpa using all x.val

open Classical Finset C183Cold in
theorem cycle_period_shift (f : ZMod L → F₂) :
    (∑ i ∈ range L,f ((i:ZMod L)+1))=cyclePrefix f L := by
  have swap (g : ZMod L→F₂) :
      cyclePrefix g L=∑ z : ZMod L,g z := by
    unfold cyclePrefix
    refine Finset.sum_bij (fun i _=>(i:ZMod L)) (fun _ _=>mem_univ _) ?_ ?_ (by simp)
    · intro i hi j hj e
      have eq := congrArg ZMod.val e
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using eq
    · intro z _
      exact ⟨z.val,mem_range.mpr (ZMod.val_lt z),ZMod.natCast_zmod_val z⟩
  change cyclePrefix (fun z=>f (z+1)) L=cyclePrefix f L
  rw [swap,swap]
  exact Equiv.sum_comp (Equiv.addRight (1:ZMod L)) f

open Classical Finset C183Cold in
theorem vertical_period (h v : Grid L) (cl : closed h v) (v0 : ∀ y, v 0 y = 0)
    (x : ZMod L) : cyclePrefix (v x) L=0 := by
  have eq (u : ZMod L) : cyclePrefix (v (u+1)) L=cyclePrefix (v u) L := by
    have E := Finset.sum_congr (s₁:=range L) rfl (fun i _=>cl u (i:ZMod L))
    simp only [sum_add_distrib,cycle_period_shift] at E
    change cyclePrefix (h u) L+cyclePrefix (v (u+1)) L=
      cyclePrefix (v u) L+cyclePrefix (h u) L at E
    exact add_left_cancel (E.trans (add_comm _ _))
  rw [cycle_const (fun i=>cyclePrefix (v i) L) eq x]
  simp [cyclePrefix,v0]

open Classical Finset C183Cold in
omit [NeZero L] in
theorem closed_prefix (h v : Grid L) (cl : closed h v) (x : ZMod L) (n : ℕ) :
    cyclePrefix (v (x+1)) n - cyclePrefix (v x) n = h x (n:ZMod L)-h x 0 := by
  induction n with
  | zero => simp [cyclePrefix]
  | succ n ih =>
    have eq (g : ZMod L→F₂) : cyclePrefix g (n+1)=cyclePrefix g n+g (n:ZMod L) := sum_range_succ _ _
    have c := cl x (n:ZMod L)
    rw [eq,eq,Nat.cast_succ]
    calc
      _ = (cyclePrefix (v (x+1)) n-cyclePrefix (v x) n) +
          (v (x+1) (n:ZMod L)-v x (n:ZMod L)) := by abel
      _ = _ := by
        have d : v (x+1) (n:ZMod L)-v x (n:ZMod L)=h x ((n:ZMod L)+1)-h x (n:ZMod L) := by
          calc
            _ = (h x (n:ZMod L)+v (x+1) (n:ZMod L))-(v x (n:ZMod L)+h x (n:ZMod L)) := by abel
            _ = _ := by rw [c]; abel
        rw [ih,d]
        abel

open Classical Finset C183Cold in
/-- Integrate the vertical field from row zero at each column. -/
def seamPotential (v : Grid L) (x y : ZMod L) : F₂ := integralCycle (v x) y

open Classical Finset C183Cold in
theorem seam_gradient (h v : Grid L) (cl : closed h v)
    (h0 : ∀ x, h x 0 = 0) (v0 : ∀ y, v 0 y = 0) :
    horizontal (seamPotential v)=h ∧ vertical (seamPotential v)=v := by
  constructor
  · funext x y
    simpa [horizontal,seamPotential,integralCycle,h0] using closed_prefix h v cl x y.val
  · funext x y
    exact cycle_step (v x) (vertical_period h v cl v0 x) y

open Classical Finset C183Cold in
theorem compact_filling (h v : Grid L) (cl : closed h v) (X Y : Finset (ZMod L))
    (xc : X.card < L) (yc : Y.card < L) (hz : ∀ x y, y ∉ Y → h x y = 0)
    (vz : ∀ x y, x ∉ X → v x y = 0) :
    ∃ u : Grid L, horizontal u=h ∧ vertical u=v ∧ ∀ x y,
      (x∉X ∨ y∉Y) → u x y=0 := by
  have ex (A : Finset (ZMod L)) (c : A.card<L) : ∃ z,z∉A := by
    by_contra! q
    exact (not_lt_of_ge (by simpa [ZMod.card] using
      (card_le_card (show (univ:Finset (ZMod L))⊆A from fun z _=>q z)))) c
  obtain ⟨x₀,hx⟩ := ex X xc
  obtain ⟨y₀,hy⟩ := ex Y yc
  let H : Grid L := fun x y=>h (x+x₀) (y+y₀)
  let V : Grid L := fun x y=>v (x+x₀) (y+y₀)
  have c : closed H V := by
    intro x y
    simpa only [H,V,add_right_comm x 1 x₀,add_right_comm y 1 y₀] using cl (x+x₀) (y+y₀)
  have h0 : ∀ x,H x 0=0 := fun x=>by simpa [H] using hz (x+x₀) y₀ hy
  have v0 : ∀ y,V 0 y=0 := fun y=>by simpa [V] using vz x₀ (y+y₀) hx
  have e := seam_gradient H V c h0 v0
  let w := seamPotential V
  have wX (x y) (nx : x+x₀∉X) : w x y=0 := by
    simp [w,seamPotential,integralCycle,cyclePrefix,V,vz _ _ nx]
  have wY (x y) (ny : y+y₀∉Y) : w x y=0 := by
    have E (z : ZMod L) : w (z+1) y=w z y := by
      have a := congrFun (congrFun e.1 z) y
      apply sub_eq_zero.mp
      simpa [horizontal,w,H,hz _ _ ny] using a
    rw [cycle_const (fun z=>w z y) E]
    exact wX 0 y (by simpa using hx)
  refine ⟨fun x y=>w (x-x₀) (y-y₀),?_,?_,?_⟩
  · funext x y
    have a := congrFun (congrFun e.1 (x-x₀)) (y-y₀)
    simpa [horizontal,w,H,sub_add_eq_add_sub] using a
  · funext x y
    have a := congrFun (congrFun e.2 (x-x₀)) (y-y₀)
    simpa [vertical,w,V,sub_add_eq_add_sub] using a
  · intro x y hxy
    obtain nx|ny := hxy
    · exact wX _ _ (by simpa using nx)
    · exact wY _ _ (by simpa using ny)

open Classical Finset C183Cold in
/-- The actual two-coordinate lattice gradient determines a field up to
one constant, including at both periodic seams. -/
theorem gradient_constant (u w : Grid L) (hx : horizontal u = horizontal w)
    (hy : vertical u = vertical w) :
    ∀ x y,u x y-w x y=u 0 0-w 0 0 := by
  intro x y
  calc
    _ = u 0 y-w 0 y := cycle_const (fun z=>u z y-w z y) (fun z=>by
      have r := congrFun (congrFun hx z) y
      unfold horizontal at r
      change u (z+1) y-w (z+1) y=u z y-w z y
      calc
        _ = (u (z+1) y-u z y)-(w (z+1) y-w z y)+(u z y-w z y) := by abel
        _ = _ := by rw [r,sub_self,zero_add]) x
    _ = _ := cycle_const (fun z=>u 0 z-w 0 z) (fun z=>by
      have r := congrFun (congrFun hy 0) z
      unfold vertical at r
      change u 0 (z+1)-w 0 (z+1)=u 0 z-w 0 z
      calc
        _ = (u 0 (z+1)-u 0 z)-(w 0 (z+1)-w 0 z)+(u 0 z-w 0 z) := by abel
        _ = _ := by rw [r,sub_self,zero_add]) y

end
end C183Walls
