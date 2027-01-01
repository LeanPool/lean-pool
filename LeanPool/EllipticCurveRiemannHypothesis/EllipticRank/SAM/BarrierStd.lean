/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Hinge

/-! # Standard barrier permutations on seeds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj

namespace Barrier.Std

open _root_.OAI.NumberTheory.EllipticRank.SAM.Path

variable {I J A : Type} {n : ℕ}

open scoped Classical in
/-- A family `r : A → Perm A` is regular if for every `a` the map `u ↦ r u a` is bijective. -/
def Regular (r : A → Equiv.Perm A) := ∀ a, Function.Bijective (fun u => r u a)

open scoped Classical in
/-- A chosen regular family of permutations of `A` when one exists, and the constant identity family
otherwise. -/
def rot (A : Type) : A → Equiv.Perm A :=
  if h : ∃ r : A → Equiv.Perm A, Regular r then h.choose else fun _ => .refl _

open scoped Classical in
theorem regular (A : Type) [Finite A] [Nonempty A] : Regular (rot A) := by
  let _ := Fintype.ofFinite A
  let n := Fintype.card A
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : A ≃ Fin n := Fintype.equivFin A
  have h : ∃ r : A → Equiv.Perm A, Regular r := by
    refine ⟨fun u => e.trans ((Equiv.addLeft (e u)).trans e.symm), fun a => ?_⟩
    exact (e.trans ((Equiv.addRight (e a)).trans e.symm)).bijective
  rw [rot,dite_eq_left h]; exact h.choose_spec

open scoped Classical in
/-- The type `(Fin n → J × Bool) × A` of trails of length `n` together with a point of `A`. -/
abbrev W (n : ℕ) (J A : Type) := (Fin n → J × Bool) × A
open scoped Classical in
/-- The type of seeds `I × W n J A`. -/
abbrev Seed (n : ℕ) (I J A : Type) := I × W n J A

open scoped Classical in
/-- Refresh part of residual, holding the left walk segment (through vertex k)
fixed when applied in frame at k. -/
def left (k : Fin n) (u : W n J A) : Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r < k then .refl _ else rot _ (u.1 r)).prodCongr (rot A u.2)

open scoped Classical in
/-- Complementary refresh, holding right fixed. -/
def right (k : Fin n) (u : W n J A) : Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r < k then rot _ (u.1 r) else .refl _).prodCongr (.refl A)

open scoped Classical in
theorem both (k : Fin n) [Finite J] [Nonempty J] [Finite A] [Nonempty A]
    (w : W n J A) : Function.Bijective fun u => left k u (right k u w) := by
  let e (α : Type) [Finite α] [Nonempty α] (x : α) :=
    Equiv.ofBijective _ (regular α x)
  let E := (Equiv.piCongrRight fun r => e _ (w.1 r)).prodCongr (e A w.2)
  convert E.bijective using 1
  funext u
  refine Prod.ext ?_ rfl
  funext r
  by_cases h : r < k <;> simp [left,right,h,E,e]

open scoped Classical in
/-- The permutation of `W n J A` swapping `false` and `true` in the Boolean part of coordinate `k`
and fixing everything else. -/
def flip (k : Fin n) : Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r=k then (Equiv.refl J).prodCongr (Equiv.swap false true)
    else .refl _).prodCongr (.refl A)

open scoped Classical in
/-- change vertex frame without changing residual walk data -/
def change (g : A → Equiv.Perm I) : Equiv.Perm (I × A) where
  toFun z := (g z.2 z.1,z.2)
  invFun z := ((g z.2).symm z.1,z.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable (p : J → Equiv.Perm I)

open scoped Classical in
/-- The permutation of seeds obtained by `change` from `fun w => stepK p (w.1 k)`, acting through
coordinate `k` of the trail. -/
def crossed (k : Fin n) : Equiv.Perm (Seed n I J A) :=
  change fun w => stepK p (w.1 k)

open scoped Classical in
/-- Flip laziness at crossing, holding right fixed. Works in kth vertex frame. -/
def swap (k : Fin n) : Equiv.Perm (Seed n I J A) :=
  (crossed p k).trans (((Equiv.refl I).prodCongr (flip k)).trans (crossed p k).symm)

open scoped Classical in
theorem swap_vertex (k : Fin n) (z : Seed n I J A) (j : J) (b : Bool) (h : z.2.1 k = (j, b)) :
    (swap p k z).1 = (if b then p j else (p j).symm) z.1 := by
  cases b <;> simp [swap,crossed,change,flip,h,stepK]

open scoped Classical in
/-- The permutation of seeds obtained by `change` from `fun w => follow (stepK p) w.1 t`, following
the trail for `t` steps. -/
def frame (t : ℕ) : Equiv.Perm (Seed n I J A) :=
  change fun w => follow (stepK p) w.1 t

open scoped Classical in
/-- The type of tickets `(Bool × Bool) × W n J A`. -/
abbrev Ticket (n : ℕ) (J A : Type) := (Bool × Bool) × W n J A

open scoped Classical in
/-- The permutation of seeds `Hinge.Std.move (left k) (right k) (swap p k) t` selected by the ticket
`t`. -/
def act (k : Fin n) (t : Ticket n J A) : Equiv.Perm (Seed n I J A) :=
  Hinge.Std.move (left k) (right k) (swap p k) t

open scoped Classical in
/-- The permutation `act p k t` conjugated by the frame permutation `frame p k`. -/
def gate (k : Fin n) (t : Ticket n J A) : Equiv.Perm (Seed n I J A) :=
  (frame p k.val).trans ((act p k t).trans (frame p k.val).symm)

open scoped Classical in
/-- The vertex reached from the seed `z` by following `stepK p` along its trail for `s` steps,
starting at `z.1`. -/
def vertex (s : ℕ) (z : Seed n I J A) := follow (stepK p) z.2.1 s z.1

open scoped Classical in
theorem vertex_step (s : ℕ) (sn : s < n) (z : Seed n I J A) :
    vertex p (s+1) z = stepK p (z.2.1 ⟨s,sn⟩) (vertex p s z) := by simp [vertex,follow,sn]

open scoped Classical in
theorem along {s t : ℕ} (l : s ≤ t) (tn : t ≤ n) {z w : Seed n I J A}
    (e : ∀ r : Fin n, s ≤ r.val → r.val < t → z.2.1 r = w.2.1 r) :
    vertex p s z = vertex p s w ↔ vertex p t z = vertex p t w := by
  induction t, l using Nat.le_induction with
  | base => rfl
  | succ t st ih =>
    rw [ih (by omega) (fun _ a b => e _ a (by omega)),
      vertex_step _ t tn, vertex_step _ t tn,e _ st (show t < t+1 from by omega)]
    exact (Equiv.apply_eq_iff_eq _).symm

open scoped Classical in
theorem fixed (k : Fin n) (t : Ticket n J A) (z : Seed n I J A) (s : ℕ) (sn : s ≤ n)
    (h : t.1.1 = true ↔ k.val < s) :
    vertex p s (gate p k t z) = vertex p s z := by
  have f : frame p k.val (gate p k t z) = act p k t (frame p k.val z) := by simp [gate]
  have v := congrArg Prod.fst f
  change vertex p k.val (gate p k t z) = _ at v
  have w := congrArg Prod.snd f
  change (gate p k t z).2 = _ at w
  rcases t with ⟨⟨_|_,b⟩,u⟩
  · simp only [Bool.false_eq_true, false_iff, not_lt] at h
    apply (along p h k.isLt.le ?_).mpr v
    intro r _ l; rw [w]
    have : r < k := l
    simp [act,Hinge.Std.move,left,this,frame,change]
  · simp only [true_iff] at h
    cases b
    · apply (along p h.le sn ?_).mp v
      intro r l _; rw [w]
      have : ¬r < k := not_lt_of_ge (show k ≤ r from l)
      simp [act,Hinge.Std.move,right,this,frame,change]
    · refine (along p (show k.val+1 ≤ s from h) sn ?_).mp ?_
      · intro r l _; rw [w]
        have : r ≠ k := by intro e; rw [e] at l; omega
        simp [act,Hinge.Std.move,swap,crossed,change,flip,this,frame]
      · rw [vertex_step _ _ k.isLt,vertex_step _ _ k.isLt,w,v]
        exact (Equiv.apply_symm_apply _ _)

end Barrier.Std
end OAI.NumberTheory.EllipticRank.SAM
