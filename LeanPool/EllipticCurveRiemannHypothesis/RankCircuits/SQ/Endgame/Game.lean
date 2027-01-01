/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Endgame.Tableau

/-! # The sweep game on a tableau -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable (t : Tableau k I)

open scoped Classical in
/-- The deck with the points `I ⊕ Bool`. -/
def pack (I : Type) [Fintype I] : Deck := ⟨I ⊕ Bool⟩

open scoped Classical in
/-- The main point `i`, the left summand. -/
def main (i : I) : pack I := Sum.inl i
open scoped Classical in
/-- The anchor point `j`, the right summand. -/
def anchor (j : Bool) : pack I := Sum.inr j

open scoped Classical in
/-- Defines a family on the pack from families on the main points and the anchors. -/
def stack {P : pack I → Sort*} (f : ∀ i, P (main i)) (g : ∀ j, P (anchor j)) :
    ∀ i, P i
  | .inl i => f i
  | .inr j => g j

open scoped Classical in
theorem stack_sum (f : pack I → ℝˢ) :
    ∑ i, f i = (∑ i, f (main i)) + (f (anchor false) + f (anchor true)) := by
  let g : I ⊕ Bool → ℝˢ := f
  change (∑ i : I ⊕ Bool, g i) = _
  rw [Fintype.sum_sum_type,Fintype.sum_bool, add_comm (g (Sum.inr true))]
  rfl

open scoped Classical in
/-- Anchor speed in payment units. -/
def peg : Bool → ℝˢ
  | false => t.lam
  | true => t.b

open scoped Classical in
@[scoped trop_trigger peg] theorem peg_size (j) :
    0 < t.peg j ∧ 1 ≼ t.peg j ∧ t.peg j ≼ t.b := by
  cases j <;> simp only [peg] <;> xtrop

open scoped Classical in
theorem force :
    0 ≤ (∑ i, t.hw i * (-t.r i)) +
      ((t.lam / t.a.nu * t.a.nu * t.m.v) + t.b / t.a.nu * t.a.nu * t.m.v) := by
  have s : (∑ i, t.hw i * (-t.r i)) ≼ t.ε :=
    growth_sum _ (fun _ => by xtrop)
  xtrop

open scoped Classical in
/-- The sweep on the pack with the slots of the tableau at the main points and the anchor slot at
the two anchors. -/
def game : Sweep k (pack I) where
  s := stack t.s (fun _ => t.a)
  group := stack main (fun _ => anchor false)
  side := stack (fun _ => false) id
  pair := by
    rintro (i|j) (i'|j')
    · exact fun e _ => e
    · intro e; cases e
    · intro e; cases e
    · exact fun _ e => congrArg anchor e
  apart := by
    rintro (i|j) (i'|j') h
    · exact t.valid.fair.apart (fun e => h (congrArg main e))
    · exact (apart_cross (t.valid.cross i)).2
    · exact (apart_cross (t.valid.cross i')).1
    · exact (h rfl).elim
  good := stack t.good (fun _ => t.valid.anchor.good)
  A := 40*t.m.v
  stop := 6*t.m.v
  η := t.η
  wall := stack (fun _ => 12*t.m.v) (fun _ => 2*t.m.v)
  radius := stack t.r (fun _ => 20*t.m.v)
  fine := t.fine
  span_ok := by xtrop
  stop_ok := by xtrop
  wall_ok := by rintro (i|j) <;> simp only [stack] <;> xtrop
  radius_ok := by rintro (i|j) <;> simp only [stack] <;> xtrop
  room := by xtrop +cash
  cover := by rintro (i|j) <;> simp only [stack] <;> xtrop +cash
  aligned := by simpa using t.mark_ofNat 40
  stop_mark := by simpa using t.mark_ofNat 6
  wall_mark := by
    rintro (i|j) <;> simp only [stack]
    · simpa using t.mark_ofNat 12
    · simpa using t.mark_ofNat 2
  radius_mark := by
    rintro (i|j)
    · exact t.r_mark i
    · simpa [stack] using t.mark_ofNat 20
  kappa := k.g.v⁻¹
  alpha := stack t.α (fun j => t.peg j / t.a.nu)
  tilt_ok := by xtrop
  speed_ok := by
    rintro (i|j) <;> simp only [stack]
    · xtrop
    · xtrop only [t.valid.anchor.good]
  limit := by rintro (i|j) <;> simp only [stack] <;> xtrop +cash
  bias := stack (fun i => -t.r i) (fun _ => t.m.v)
  bias_mark := stack (fun i => (t.r_mark i).neg) (fun _ => t.mark)
  bias_bound := by rintro (i|j) <;> simp only [stack] <;> xtrop +cash
  trigger := by
    rintro (i|j)
    · exact Or.inl rfl
    · right; simp only [stack]; xtrop +cash
  force := by rw [stack_sum]; exact t.force

open scoped Classical in
/-- The ridge of the game between the main points `I` and the anchors `Bool`. -/
def ridge : t.game.Ridge I Bool where
  cover := Equiv.refl _
  link i _ := ⟨fun h => (by cases h), t.valid.cross i⟩
  co _ _ := rfl

open scoped Classical in
theorem whole (j) : t.game.Whole (anchor j) := by
  change 6*t.m.v + 2*t.m.v ≤ 20*t.m.v; xtrop +cash

open scoped Classical in
theorem tall (i j) : t.game.Tall (main i) (anchor j) :=
  ⟨t.whole _, show 12*t.m.v + t.r i + 2*t.m.v ≤ 20*t.m.v by xtrop +cash⟩

open scoped Classical in
theorem span_eq : t.game.A = 40*t.m.v := rfl
open scoped Classical in
theorem stop_eq : t.game.stop = 6*t.m.v := rfl
open scoped Classical in
theorem tilt_eq : t.game.kappa = k.g.v⁻¹ := rfl
open scoped Classical in
theorem slot_eq (i) : t.game.s (main i) = t.s i := rfl
open scoped Classical in
theorem anchor_eq (j) : t.game.s (anchor j) = t.a := rfl
open scoped Classical in
theorem radius_eq (i) : t.game.radius (main i) = t.r i := rfl
open scoped Classical in
theorem speed_eq (i) : t.game.alpha (main i) = t.α i := rfl

open scoped Classical in
theorem peg_eq (j) :
    t.game.alpha (anchor j) * (t.game.s (anchor j)).nu = t.peg j :=
  div_mul_cancel₀ _ (ne_of_gt t.a.nu_pos)

open scoped Classical in
theorem activation_eq (i) :
    t.game.activation (main i) =ₐ[t.m.v] t.p i := by
  rw [Sweep.activation, radius_eq, speed_eq]; xtrop +cash

open scoped Classical in
theorem rate_hh (i i') :
    t.game.rate (main i) (main i') = t.vw i * t.hw i' := by
  simp only [Sweep.rate,slot_eq,speed_eq,vw,hw]; ring

open scoped Classical in
theorem rate_ha (i j) :
    t.game.rate (main i) (anchor j) = t.vw i * t.peg j := by
  rw [Sweep.rate,speed_eq,slot_eq,vw,← t.peg_eq j]; ring

open scoped Classical in
theorem stipend_h (i) :
    t.game.stipend (main i) =ₐ[t.m.v] 2 * t.blot i := by
  rw [Sweep.stipend,slot_eq,tilt_eq,span_eq,blot]; xtrop +cash [t.activation_eq i]

open scoped Classical in
theorem short_a (j) :
    t.m.Tiny (t.game.activation (anchor j) * (t.game.s (anchor j)).mu) := by
  change t.m.Tiny (2 * (t.peg j / t.a.nu) * (20*t.m.v) * t.a.mu)
  xtrop

open scoped Classical in
theorem stipend_a (j) : t.m.Tiny (t.game.stipend (anchor j)) := by
  rw [Sweep.stipend,anchor_eq,tilt_eq,span_eq]
  have e : t.game.activation (anchor j) = 2 * (t.peg j / t.a.nu) * (20*t.m.v) := rfl
  xtrop

open scoped Classical in
theorem stipend :
    (∑ i, t.game.stipend i) =ₐ[t.m.v] 2*t.J := by
  have h : (∑ i, t.game.stipend (main i)) =ₐ[t.m.v] 2*t.J := by
    rw [J,Finset.mul_sum]
    focus_sum
    intro i; exact t.stipend_h _
  rw [stack_sum]
  xtrop [t.stipend_a true, t.stipend_a false]

open scoped Classical in
theorem pool_height (i) : t.m.Mod (t.game.activation i * (t.game.s i).nu) := by
  cases i with
  | inl i =>
    change t.m.Mod (t.game.activation (main i) * (t.s i).nu)
    xtrop only [t.activation_eq i]
  | inr j =>
    change t.m.Mod (2 * (t.peg j / t.a.nu) * (20*t.m.v) * t.a.nu)
    xtrop

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
