/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Aniso.Cost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! True short-wall signs from the literal primal spin, including nested
components in a mixed (possibly winding) long background. Constancy
along a dual-connected component is proved by the four primal ports
of each plaquette, not assumed by a nesting or perimeter order. -/

@[expose] public section

namespace C183Color
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- Walls whose bond count is strictly below the cutoff. -/
abbrev Short (s : Mark L) (R : ℕ) := {c : Wall s // (wallBonds s c).card<R}

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The canonical binary pocket filling of a short wall. -/
def shortGrid (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : Grid L :=
  pocket s c.val (c.property.trans_le r)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The grid value at the launching site of a bond. -/
def launch (u : Grid L) (e : Bond L) : F₂ := u e.2.1 e.2.2

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- A chosen bond belonging to the wall. -/
def rootBond (s : Mark L) (c : Wall s) : Bond L := (wall_nonempty s c).choose

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem root_mem (s : Mark L) (c : Wall s) : rootBond s c∈wallBonds s c :=
  (wall_nonempty s c).choose_spec

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem gradient_shortGrid (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R)
    (e : Bond L) :
    gradient (shortGrid s r c) e=C183Walls.restrict s c.val e := by
  have p := pocket_spec s c.val (c.property.trans_le r)
  unfold shortGrid gradient
  obtain ⟨b,x,y⟩ := e
  cases b
  · simpa [wallH] using congrFun (congrFun p.1 x) y
  · simpa [wallV] using congrFun (congrFun p.2.1 x) y

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
omit [NeZero L] in
theorem incident_launch_agrees (u : Grid L) (p : Point L) (e : Bond L)
    (he : incident e p) (flat : ∀ f, incident f p → gradient u f = 0) :
    launch u e=u p.1 p.2 := by
  obtain ⟨d,x,y⟩ := e
  rcases he with h|h
  · subst p
    rfl
  · cases d
    · have h' : p=(x,y-1) := h
      subst p
      have z := flat (true,(x,y-1)) (Or.inl rfl)
      change u x (y-1+1)-u x (y-1)=0 at z
      rw [sub_add_cancel] at z
      exact sub_eq_zero.mp z
    · have h' : p=(x-1,y) := h
      subst p
      have z := flat (false,(x-1,y)) (Or.inl rfl)
      change u (x-1+1) y-u (x-1) y=0 at z
      rw [sub_add_cancel] at z
      exact sub_eq_zero.mp z

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem launch_constant_on_wall (u : Grid L) (s : Mark L) (c : Wall s)
    (flat : ∀ e ∈ wallBonds s c, ∀ f, meet e f → gradient u f = 0)
    {e f : Bond L} (he : e ∈ wallBonds s c) (hf : f ∈ wallBonds s c) :
    launch u e=launch u f := by
  obtain ⟨en,ec⟩ := (mem_wall _ _ _).mp he
  obtain ⟨fn,fc⟩ := (mem_wall _ _ _).mp hf
  let E : Active s := ⟨e,en⟩
  let F : Active s := ⟨f,fn⟩
  have er : Relation.EqvGen (fun g h : Active s=>meet g.val h.val) E F :=
    Quotient.exact (ec.trans fc.symm)
  have walk (A B : Active s) (h : Relation.EqvGen (fun g h : Active s=>meet g.val h.val) A B) :
      wallOf s A=c → wallOf s B=c ∧ launch u A.val=launch u B.val := by
    induction h with
    | rel A B meetAB =>
      intro ac
      have ee : Relation.EqvGen (fun g h : Active s=>meet g.val h.val) A B := .rel _ _ meetAB
      have ab : wallOf s A=wallOf s B := Quotient.sound ee
      have bc : wallOf s B=c := ab.symm.trans ac
      obtain ⟨p,ap,bp⟩ := meetAB
      have mp : A.val∈wallBonds s c := (mem_wall _ _ _).mpr ⟨A.property,ac⟩
      have loc (g : Bond L) (hg : incident g p) : gradient u g=0 := flat _ mp _ ⟨p,ap,hg⟩
      exact ⟨bc,(incident_launch_agrees u p A.val ap loc).trans
        (incident_launch_agrees u p B.val bp loc).symm⟩
    | refl A => intro ac; exact ⟨ac,rfl⟩
    | symm A B hb ih =>
      intro bc
      have ab : wallOf s A=wallOf s B := Quotient.sound hb
      have h := ih (ab.trans bc)
      exact ⟨ab.trans bc,h.2.symm⟩
    | trans A B C ab bc ih1 ih2 =>
      intro ac
      have h1 := ih1 ac
      have h2 := ih2 h1.1
      exact ⟨h2.1,h1.2.trans h2.2⟩
  exact (walk E F er ec).2

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The spin grid with the selected short pocket removed in binary arithmetic. -/
def externalGrid (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : Grid L :=
  bits s-shortGrid s r c

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The spin sign obtained by decoding a binary value. -/
def paritySign (u : F₂) : ℝ := spin (decode u)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem paritySign_zero : paritySign (0:F₂) = -1 := by
  unfold paritySign decode
  rw [ite_eq_right (zero_ne_one : (0:F₂)≠1)]
  rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem paritySign_one : paritySign (1:F₂)=1 := by
  unfold paritySign decode
  rw [ite_eq_left rfl]
  rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem paritySign_mul (a b : F₂) : paritySign (a+b)= -paritySign a*paritySign b := by
  fin_cases a <;> fin_cases b
  · change paritySign ((0:F₂)+0)= -paritySign (0:F₂)*paritySign 0
    norm_num [paritySign_zero]
  · change paritySign ((0:F₂)+1)= -paritySign (0:F₂)*paritySign 1
    norm_num [paritySign_zero,paritySign_one]
  · change paritySign ((1:F₂)+0)= -paritySign (1:F₂)*paritySign 0
    norm_num [paritySign_zero,paritySign_one]
  · change paritySign ((1:F₂)+1)= -paritySign (1:F₂)*paritySign 1
    rw [show (1:F₂)+1=0 by decide,paritySign_zero,paritySign_one]
    norm_num

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The sign multiplier taking binary zero to one and binary one to minus one. -/
def flipSign (u : F₂) : ℝ := -paritySign u

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem flip_sign_zero : flipSign (0:F₂)=1 := by norm_num [flipSign,paritySign_zero]
open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem flip_sign_add (a b : F₂) : flipSign (a+b)=flipSign a*flipSign b := by
  rw [flipSign,paritySign_mul]
  unfold flipSign
  ring

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem flip_sign_finset {I : Type*} (A : Finset I) (u : I → F₂) :
    flipSign (∑ i∈A,u i)=∏ i∈A,flipSign (u i) := by
  induction A using Finset.induction_on with
  | empty => simp [flip_sign_zero]
  | @insert j A hj ih => rw [sum_insert hj,prod_insert hj,flip_sign_add,ih]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The flip sign of the external grid at the selected wall root. -/
def externalSign (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : ℝ :=
  flipSign (launch (externalGrid s r c) (rootBond s c.val))

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem external_flat (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R)
    {e f : Bond L} (he : e ∈ wallBonds s c.val) (m : meet e f) :
    gradient (externalGrid s r c) f=0 := by
  obtain ⟨p,ep,fp⟩ := m
  rw [externalGrid,gradient_sub,gradient_shortGrid,keep_at_occupied_vertex s c.val he ep fp]
  change flux s f-flux s f=0
  exact sub_self _

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem own_external_launch (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R)
    {e : Bond L} (he : e ∈ wallBonds s c.val) :
    flipSign (launch (externalGrid s r c) e)=externalSign s r c := by
  unfold externalSign
  rw [launch_constant_on_wall (externalGrid s r c) s c.val
    (fun e he f m=>external_flat s r c he m) he (root_mem s c.val)]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The spin configuration obtained by decoding the short pocket grid. -/
def pocketSpin (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : Mark L :=
  fun x y=>decode (shortGrid s r c x y)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem own_actual_jump (a s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R)
    {e : Bond L} (he : e ∈ wallBonds s c.val) :
    bondRead a s e=externalSign s r c*bondRead a (pocketSpin s r c) e := by
  cases z : e.1
  · have flat := external_flat s r c he (show meet e e from ⟨e.2,Or.inl rfl,Or.inl rfl⟩)
    have eext : externalGrid s r c (e.2.1+1) e.2.2 =
        externalGrid s r c e.2.1 e.2.2 := by
      apply sub_eq_zero.mp
      simpa [gradient,z,horizontal] using flat
    have sf (x y : ZMod L) :
        spin (s x y)=flipSign (externalGrid s r c x y)*spin (pocketSpin s r c x y) := by
      have bb : bits s x y=externalGrid s r c x y+shortGrid s r c x y := by
        simp [externalGrid,Pi.sub_apply,sub_add_cancel]
      have e' := paritySign_mul (externalGrid s r c x y) (shortGrid s r c x y)
      have k : decode (bits s x y)=s x y := bval_inj ((bval_decode _).trans rfl)
      rw [←bb,paritySign,k] at e'
      exact e'
    simp only [bondRead,z,Bool.false_eq_true,ite_false,sf,eext]
    have sig := own_external_launch s r c he
    change flipSign (externalGrid s r c e.2.1 e.2.2)=externalSign s r c at sig
    rw [sig]
    ring
  · simp [bondRead,z]

end
end C183Color
