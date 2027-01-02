/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Reef.Trio

/-! # Ports and braiding of messages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

open scoped Classical in
/-- Three distinct points `a`, `b` and `c` of `A`, the ports. -/
structure Ports (A : Type) where
  /-- The first port, a point of `A`. -/
  a : A
  /-- The second port, distinct from `a`. -/
  b : A
  /-- The third port, distinct from `a` and `b`. -/
  c : A
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Ports
variable {A : Type} (p : Ports A)
open scoped Classical in
/-- The type `A → Bool` of messages. -/
abbrev Msg (A) := A → Bool

open scoped Classical in
/-- The triple `(u p.a, u p.b, u p.c)` of values of the message `u` at the three ports. -/
def key (u : Msg A) : Trio := (u p.a,u p.b,u p.c)

open scoped Classical in
/-- The message `u` with its values at the three ports replaced by the triple `v (p.key u)`. -/
def set (v : Trio → Trio) (u : Msg A) : Msg A :=
  let t := v (p.key u)
  fun i => if i = p.a then t.1 else if i = p.b then t.2.1 else if i = p.c then t.2.2 else u i

open scoped Classical in
@[simp] theorem key_set (v u) : p.key (p.set v u) = v (p.key u) := by
  simp [key,set,p.ab.symm,p.ac.symm,p.bc.symm]

open scoped Classical in
theorem perm_back (v : Equiv.Perm Trio) (u) : p.set v.symm (p.set v u) = u := by
  funext i
  rw [set]; simp only [key_set,Equiv.symm_apply_apply]
  split_ifs <;> simp_all [key,set]

open scoped Classical in
/-- The permutation of messages applying the permutation `v` of triples at the three ports. -/
def perm (v : Equiv.Perm Trio) : Equiv.Perm (Msg A) :=
  ⟨p.set v,p.set v.symm,p.perm_back v,p.perm_back v.symm⟩

open scoped Classical in
theorem beam (x y z) (h : Trio.basis x y z) :
    ∃ v : Equiv.Perm (Msg A), ∀ u, p.key (v u) = (x (p.key u),y (p.key u),z (p.key u)) := by
  let f (i : Trio) := (x i,y i,z i)
  exact ⟨p.perm (Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j e; simp only [Prod.mk.injEq, f] at e; exact h i j e.1 e.2.1 e.2.2))),p.key_set _⟩

open scoped Classical in
/-- The permutation of messages replacing the value at port `a` by the exclusive or of the values at
`a` and `b`. -/
def braid : Equiv.Perm (Msg A) :=
  Function.Involutive.toPerm (fun u i => if i = p.a then u p.a ^^ u p.b else u i)
    (by intro u; funext i; by_cases h : i = p.a <;> simp [h,p.ab.symm])

end Ports

open scoped Classical in
/-- Three distinct positions. -/
@[internal] def Pier (A : NSA.Obj.{0}) : NSA.Obj.{0} := ★(Ports A)

namespace Pier
variable {A : NSA.Obj.{0}} (p : Pier A)

open scoped Classical in
/-- The internal first port `p.a`. -/
@[internal] def fst : A := ★(p.a)
open scoped Classical in
/-- The internal second port `p.b`. -/
@[internal] def snd : A := ★(p.b)
open scoped Classical in
/-- The internal third port `p.c`. -/
@[internal] def thd : A := ★(p.c)
open scoped Classical in
/-- The internal permutation of packets transferring `p.braid`. -/
@[internal] def braid : HPerm (Packet A) := ★(p.braid)
open scoped Classical in
/-- The internal finite set `{p.a, p.b}`. -/
@[internal] def pair : HFinset A := ★({p.a,p.b})

open scoped Classical in
theorem ne12 : fst p ≠ snd p := by standardize; exact p.ab
open scoped Classical in
theorem ne3 : thd p ∉ pair p := by standardize; simp [p.ac.symm,p.bc.symm]
open scoped Classical in
theorem pair_size : HFinset.card (pair p) = 2 := by standardize; simp [p.ab]

open scoped Classical in
theorem pure : Pure (braid p) (pair p) := by
  unfold Pure Preserves; standardize
  simp only [Finset.mem_insert, Finset.mem_singleton, Ports.braid, Function.Involutive.coe_toPerm,
    forall_eq_or_imp, ↓reduceIte, ↓forallImpEq, p.ab.symm, forall_const, and_congr_left_iff,
    ite_eq_right_iff, IsEmpty.forall_iff, and_true, not_or, and_imp, not_true_eq_false, or_true]
  intro x y h; rw [h]; simp

open scoped Classical in
/-- The internal map on seas sending `u` to `fun r _ => w (p.key (u r))`, the form `w` applied to
the ports. -/
@[internal] def castForm (w : Form) : Sea A ⟶ᵢ Sea A :=
  ★(fun u r _ => w (p.key (u r)))

open scoped Classical in
/-- The proposition that `q` acts at the point `i` as the form `w` read at the first port, `q u r i
= castForm p w u r (fst p)` for all `u` and `r`. -/
def At (w : Form) (q : HPerm (Sea A)) (i : A) :=
  ∀ u r, q u r i = castForm p w u r (fst p)

open scoped Classical in
theorem beam (x y z) (h : Trio.basis x y z) :
    ∃ q, At p x q (fst p) ∧ At p y q (snd p) ∧ At p z q (thd p) := by
  unfold At; standardize
  obtain ⟨v,e⟩ := p.beam _ _ _ h
  exact ⟨Equiv.arrowCongr (Equiv.refl _) v,
    fun u r => congrArg Prod.fst (e (u r)),
    fun u r => congrArg (Prod.fst ∘ Prod.snd) (e (u r)),
    fun u r => congrArg (Prod.snd ∘ Prod.snd) (e (u r))⟩

open scoped Classical in
theorem xor {x y w : Form} {q}
    (h : At p x q (fst p)) (k : At p y q (snd p)) (e : ∀ i, w i = (x i ^^ y i)) :
    At p w (hetrans q (align (braid p))) (fst p) := by
  unfold At at *; standardize with h k
  simp [Equiv.arrowCongr_apply,Ports.braid,h,k,e]

end Pier
end OAI.NumberTheory.RankCircuits.XTR.Reef
