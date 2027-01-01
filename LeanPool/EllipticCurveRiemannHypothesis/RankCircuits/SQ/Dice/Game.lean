/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Dice.Dial

/-! # Dice games built from coins and switches -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}

open scoped Classical in
/-- Game data (before specifying a stage). Cards can be grouped in
pairs to accommodate overlapping bands; at most one active in each group. -/
structure Game (k : Setup z) (I : Deck) where
  /-- The bank of slots of the game. -/
  b : Bank k I
  /-- The map assigning to each index its group representative. -/
  group : I → I
  /-- The Boolean side of each index, distinguishing the two members of a group. -/
  side : I → Bool
  pair {i j} : group i = group j → side i = side j → i = j
  apart {i j} : group i ≠ group j → (b.s i).Apart (b.s j)
  /-- The off trial assigned to each index. -/
  off : I → Trial k
  /-- The element of `z.G.R` for each index, with `2 * p i` satisfying `Trial.Light`. -/
  p : I → z.G.R
  ok (i : I) : Trial.Light k (2 * p i)

namespace Game

variable (a : Game k I)

open scoped Classical in
@[legal] theorem legal_group : Legal a.group := legal_all _
open scoped Classical in
@[legal] theorem legal_p : Legal a.p := legal_all _

open scoped Classical in
theorem prob (i) : 0 < a.p i ∧ a.p i ≤ 1/3 ∧ k.W.Mod (a.p i).val⁻¹ := by
  xrtrop only [(a.ok i).pos,(a.ok i).bound,(a.ok i).small]

open scoped Classical in
/-- Offset domain. -/
abbrev O (i) := (a.off i).D

open scoped Classical in
@[legal] theorem legal_O : Legal a.O := legal_all _

open scoped Classical in
/-- Offset expectation. -/
abbrev mean (i) := (a.off i).avg

open scoped Classical in
@[legal] theorem legal_mean : Legal a.mean := Deck.legal_pi fun _ => Trial.legal_avg _

open Trial

open scoped Classical in
/-- The family of trials on `I ⊕ I ⊕ I`: fair half coins, then the coins `a.ok i`, then the switches
`a.off`. -/
def panel : I ⊕ I ⊕ I → Trial k :=
  Sum.elim (fun _ => (Light.half k).coin) (Sum.elim (fun i => (a.ok i).coin) a.off)

open scoped Classical in
/-- A draw realising the panel of trials, chosen from `make a.panel`. -/
def draw := (make a.panel).choose

open scoped Classical in
/-- Draw domain. -/
abbrev D := a.draw.D

open scoped Classical in
/-- Overall expectation. -/
abbrev avg := a.draw.avg

open scoped Classical in
@[legal] theorem legal_avg : Legal a.avg := Trial.legal_avg _

open scoped Classical in
/-- The dial of the draw reading the trial `a.panel j`. -/
def dial (j) : a.draw.Dial (a.panel j) := (make a.panel).choose_spec.choose j

open scoped Classical in
theorem free (i j) : i ≠ j → (a.dial i).Free (a.dial j) :=
  (make a.panel).choose_spec.choose_spec i j

open scoped Classical in
/-- The dial of the draw reading the half coin of the group of `i`. -/
def flip (i : I) : a.draw.Dial (Light.half k).coin := a.dial (.inl i)

open scoped Classical in
/-- The dial of the draw reading the coin `a.ok i`. -/
def push (i) : a.draw.Dial (a.ok i).coin := a.dial (.inr (.inl i))

open scoped Classical in
/-- The dial of the draw reading the switch `a.off i`. -/
def knob (i) : a.draw.Dial (a.off i) := a.dial (.inr (.inr i))

open scoped Classical in
/-- Index `i` is active at the draw `d` when its group coin reads its side and its push coin reads
`true`. -/
def active (i : I) (d : a.D) : Prop :=
  (a.flip (a.group i)).read d = std (a.side i) ∧ (a.push i).read d = std true

open scoped Classical in
/-- Offset chosen on a card. -/
def pick (i) (d : a.D) : a.O i := (a.knob i).read d

open scoped Classical in
/-- Force activation with prescribed offset. -/
def force (i) (o : a.O i) (d : a.D) : a.D :=
  (a.flip (a.group i)).turn (std (a.side i)) ((a.push i).turn (std true) ((a.knob i).turn o d))

open scoped Classical in
@[legal] theorem legal_active : Legal a.active := Deck.legal_pi fun i => by unfold active; legal
open scoped Classical in
@[legal] theorem legal_pick : Legal a.pick := Deck.legal_pi fun _ => Dial.legal_read _
open scoped Classical in
@[legal] theorem legal_force : Legal a.force := Deck.legal_pi fun i => by unfold force; legal

open scoped Classical in
theorem unique {i j d} (h : a.active i d) (h' : a.active j d) (e : a.group i = a.group j) :
    i = j := a.pair e (std_injective (by rw [← h.1,← h'.1,e]))

open scoped Classical in
theorem pf (i j) : (a.push i).Free (a.flip j) :=
  a.free (.inr (.inl i)) (.inl j) (by simp)

open scoped Classical in
@[simp] theorem active_force (i o d) : a.active i (a.force i o d) := by
  exact ⟨Dial.set ..,(a.pf _ _ _ _).trans (Dial.set ..)⟩

open scoped Classical in
@[simp] theorem pick_force (i o d) : a.pick i (a.force i o d) = o := by
  have f : (a.knob i).Free (a.flip (a.group i)) :=
    a.free (.inr (.inr i)) (.inl _) (by simp)
  have p : (a.knob i).Free (a.push i) :=
    a.free (.inr (.inr i)) (.inr (.inl i)) (by simp)
  exact (f _ _).trans ((p _ _).trans (Dial.set ..))

open scoped Classical in
theorem read_force (i o d) (j)
    (f : j ≠ .inl (a.group i)) (p : j ≠ .inr (.inl i)) (m : j ≠ .inr (.inr i)) :
    (a.dial j).read (a.force i o d) = (a.dial j).read d := by
  have hf : (a.dial j).Free (a.flip (a.group i)) := a.free _ _ f
  have hp : (a.dial j).Free (a.push i) := a.free _ _ p
  have hm : (a.dial j).Free (a.knob i) := a.free _ _ m
  exact (hf _ _).trans ((hp _ _).trans (hm _ _))

open scoped Classical in
theorem pick_other {i j} (h : j ≠ i) (o d) :
    a.pick j (a.force i o d) = a.pick j d :=
  a.read_force i o d (.inr (.inr j)) (by simp) (by simp) (by simp [h])

open scoped Classical in
theorem active_other {i j} (h : a.group j ≠ a.group i) (o d) :
    a.active j (a.force i o d) = a.active j d := by
  have hj : j ≠ i := fun e => h (congrArg _ e)
  have e : (a.flip (a.group j)).read (a.force i o d) = (a.flip (a.group j)).read d :=
    a.read_force i o d (.inl (a.group j)) (by simp [h]) (by simp) (by simp)
  have e' : (a.push j).read (a.force i o d) = (a.push j).read d :=
    a.read_force i o d (.inr (.inl j)) (by simp) (by simp [hj]) (by simp)
  rw [active,e,e']; rfl

open scoped Classical in
theorem active_of_force {i j} (h : j ≠ i) {o d} (p : a.active j (a.force i o d)) :
    a.active j d :=
  (a.active_other (fun e => h (a.unique p (a.active_force ..) e)) o d).mp p

open scoped Classical in
/-- Probability law on activation. -/
theorem law (i : I) (f : a.D → z.G.R) (hf : Legal f := by legal) :
    a.avg (fun d => if a.active i d then f d else 0) =
      a.p i * a.mean i (fun o => a.avg fun d => f (a.force i o d)) := by
  let t := a.flip (a.group i)
  let u := a.push i
  let b := a.side i
  let g d := if u.read d = std true then f d else 0
  let r d := f (t.turn (std b) d)
  have tf : u.Free t := a.pf _ _
  calc
    _ = a.draw.avg (fun d => if t.read d = std b then g d else 0) := by
      focus_sum
      intro d
      by_cases h : t.read d = std b
      · rw [ite_eq_left h]
        exact ite_congr (propext (and_iff_right h)) (fun _ => rfl) fun _ => rfl
      · rw [ite_eq_right h,ite_eq_right fun q => h q.1]
    _ = _ := by
      rw [t.condition b g, show (if b then (1:z.G.R)/2 else 1-1/2) = 1/2 by split <;> cash only]
      rw [show (fun d => g (t.turn (std b) d)) = fun d =>
          if u.read d = std true then r d else 0 from
        funext fun d => ite_congr (congrArg (· = std true) (tf _ _)) (fun _ => rfl) fun _ => rfl]
      rw [u.condition true r, ite_eq_left rfl, ← mul_assoc,
          show 1/2*(2*a.p i) = a.p i by cash only, (a.knob i).law _]
      rfl

open scoped Classical in
theorem born (i : I) (f : a.D → z.G.R) (off : ∀ d, ¬ a.active i d → f d = 0)
    (hf : Legal f := by legal) :
    a.avg f = a.p i * a.avg (fun d => a.mean i fun o => f (a.force i o d)) := by
  refine Eq.trans ?_ ((a.law i f).trans
    (congrArg _ ((a.off i).swap a.draw _)))
  focus_sum
  intro d
  split
  · rfl
  · exact off d ‹_›

open scoped Classical in
/-- The finite set of indices active at the draw `d`. -/
def set (d : a.D) : Finset I := Finset.univ.filter fun i => a.active i d

open scoped Classical in
@[simp] theorem mem_set (d i) : i ∈ a.set d ↔ a.active i d := by simp [set]

end Game

end OAI.NumberTheory.RankCircuits.SQ.Setup
