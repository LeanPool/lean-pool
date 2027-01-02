/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.SplicePi

/-! # Binary products of cables -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

attribute [local instance] topSmall

namespace Cable
variable {r : Reel}

/-- The cable obtained by composing the plug of `a` with the arrow `f`. -/
def send (a : Cable r) {w} (f : r.K.Arr a.w w) : Cable r :=
  ⟨_,_,f.comp a.plug⟩

@[legal] theorem legal_send : Legal (@send r) := by unfold send; legal

theorem send_edge (a : Cable r) {w} (f : r.K.Arr a.w w) (Z) :
    (send a f).edge Z = (a.edge Z).image f := by
  dsimp only [send,edge]
  ext
  simp [Zone.mem_image,HX.act_comp]

/-- The standard two-element index type. -/
abbrev Two := fixed Bool
/-- The element `false` of the two-element type `Two`. -/
abbrev west : Two := std false
/-- The element `true` of the two-element type `Two`. -/
abbrev east : Two := std true
theorem west_ne_east : west ≠ east := by standardize; decide
theorem cases_two (i : Two) : i = west ∨ i = east := by standardize; cases i <;> simp

/-- The product of the two-indexed cable family, pushed to the binary product wire. -/
def both (c : Two → Cable r) : Cable r :=
  (pi c).send
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east))

@[legal] theorem legal_both : Legal (@both r) := by unfold both; legal

theorem both_edge {c : Two → Cable r} (hc : Legal c) (Z) :
    (both c).edge Z = ((c west).edge Z).prod ((c east).edge Z) := by
  apply (send_edge (pi c)
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east)) Z).trans
  simp only [pi_edge _ hc]
  change (Zone.pi (fun i => (c i).edge Z)).image
    ((Knobs.eval _ west).pair (Knobs.eval _ east)) = _
  ext y
  simp (disch := licit) only [Zone.mem_image, Zone.mem_pi, act_pair, Pin.act_eval, Zone.mem_prod]
  constructor
  · rintro ⟨x,hx,rfl⟩; simp [hx]
  · rintro ⟨h,k⟩
    refine ⟨r.C.act (Knobs.single _ west) y.fst + r.C.act (Knobs.single _ east) y.snd,
      fun i => ?_,?_⟩
    · rcases cases_two i with rfl|rfl
      <;> simp (disch := first | exact west_ne_east | exact west_ne_east.symm | licit) [h,k]
    · simp (disch := first | exact west_ne_east | exact west_ne_east.symm | licit)

open scoped Classical in
/-- The `Two`-indexed family sending `west` to `a` and the other element to `b`. -/
def laid (a b : Cable r) (i : Two) : Cable r := if i = west then a else b
open scoped Classical in
@[legal] theorem legal_laid : Legal (@laid r) := by unfold laid; legal

open scoped Classical in
theorem laid_w (a b : Cable r) : laid a b west = a := by simp [laid]
open scoped Classical in
theorem laid_e (a b : Cable r) : laid a b east = b := by simp [laid,Ne.symm west_ne_east]

open scoped Classical in
/-- The binary product of two cables. -/
def prod (a b : Cable r) : Cable r :=
  (both (laid a b)).force (Knobs.prod a.w b.w) (by
    change Knobs.prod (laid a b west).w (laid a b east).w = _
    rw [laid_w,laid_e])

open scoped Classical in
@[legal] theorem legal_prod : Legal (@prod r) := by unfold prod; legal

open scoped Classical in
theorem prod_edge (a b : Cable r) (Z) :
    (prod a b).edge Z = (a.edge Z).prod (b.edge Z) := by
  refine eq_of_heq ((edge_congr _ (both <| laid a b) (force_eq ..) Z).trans ?_)
  refine (heq_of_eq (both_edge (c := laid a b) (by legal) Z)).trans ?_
  suffices ∀ a' b' : Cable r, a' = a → b' = b →
      HEq ((a'.edge Z).prod (b'.edge Z)) ((a.edge Z).prod (b.edge Z)) from
    this _ _ (laid_w a b) (laid_e a b)
  rintro _ _ rfl rfl; rfl

end Cable

end OAI.NumberTheory.EllipticRank.Low
