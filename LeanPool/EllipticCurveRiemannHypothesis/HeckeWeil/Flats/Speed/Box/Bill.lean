/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box.Quote

/-!
# Marks and summary fields

Each of our two phases has a vector of keys. Aggregate just
the data we need for coefficients, tails and transport room.
Price equation for movement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp

variable {c : Scale}

open scoped Classical in
@[scoped oom_hint] lemma s_lower (c : Scale) : c.s ≥ ⌜1000000000000000000⌝ * c.dT := by oom

open scoped Classical in
/-- Slot indices of a focus, `Fin f.b`. -/
@[oom_inline] abbrev Slot (f : Focus c) := Fin f.b
open scoped Classical in
/-- Permutations of the slots. -/
abbrev Perm (f : Focus c) := Equiv.Perm (Slot f)

open scoped Classical in
/-- A first-phase key for every slot. -/
@[oom_inline] abbrev Data.Book₁ (g : Data c) (f : Focus c) := Slot f → g.K₁ f
open scoped Classical in
/-- A second-phase key for every slot. -/
@[oom_inline] abbrev Data.Book₂ (g : Data c) (f : Focus c) := Slot f → g.K₂ f

variable {I A : Type} [Fintype I] {w b : ℕ}

open scoped Classical in
/-- The sum of the exponents of a family of keys. -/
@[wire_rule] def exponent (K : I → Key A w b) : ℤ := ∑ i, (K i).exponent.val

open scoped Classical in
@[oom_hint] lemma exponent_le (K : I → Key A w b) :
    (exponent K).natAbs ≤ Nat.card I * b := by
  unfold exponent
  oom

namespace Data
variable (g : Data c) (f : Focus c) (K : g.Book₁ f) (H : g.Book₂ f)

open scoped Classical in
/-- Traffic in one family (links or closures). -/
@[wire_rule, oom_hint] def flow (t : Bool) :=
  ∑ i, (g.traffic (K i) t + g.traffic (H i) t)

open scoped Classical in
/-- The total flow of `f`, `K`, `H` summed over all `t`. -/
@[wire_rule, oom_hint] def transport := ∑ t, g.flow f K H t

open scoped Classical in
/-- Combined exponent and counters; room from transport, roughly
link traffic as a number of recursive calls. -/
def score : BoxScore f where
  exp := ⟨exponent K + exponent H, by oom⟩
  room := ⟨32 + g.transport f K H / f.hop, by oom⟩
  log := fun i j => ⟨∑ s, g.meter f (K s) (H s) i j, by oom⟩

open scoped Classical in
@[wire_rule] lemma score_gates :
    Gates (fun p : _ × _ => g.score f p.1 p.2)
      (f.hop * c.S ^ ⌜100000⌝) := by
  unfold score
  wire
  oom

open scoped Classical in
lemma room_price :
    (g.score f K H).room.val * (f.hop : ℝ) ≤
      32 * f.hop + g.transport f K H := by
  norm_cast
  rw [score]
  dsimp
  rw [add_mul]
  gcongr
  exact Nat.div_mul_le_self ..

open scoped Classical in
lemma score_ticks :
    ticks (g.score f K H).meter = ∑ i, ticks (g.meter f (K i) (H i)) := by
  simp [score, Score.meter, ticks, Finset.sum_add_distrib]

open scoped Classical in
/-- Every first-phase key is valid for the first stamp. -/
def Valid₁ := ∀ i, (g.stamp₁ f).valid (K i)
open scoped Classical in
/-- Every second-phase key is valid for the second stamp of the color determined by the matching
first key. -/
def Valid₂ := ∀ i, (g.stamp₂ f (g.color f (K i))).valid (H i)

open scoped Classical in
/-- The total movement of the first and second phase keys. -/
def moves : ℝ := (∑ i, g.movement (K i)) + ∑ i, g.movement (H i)

open scoped Classical in
lemma charges_sum :
    ∑ i, (charges g.market (K i) + charges g.market (H i)) =
      g.moves f K H + g.transport f K H := by
  rw [transport]
  unfold flow
  rw [Finset.sum_comm (γ := Bool)]
  simp only [g.split_charge, moves, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]
  ring

open scoped Classical in
/-- The budget left for a box score: a base allowance plus a toll on its ticks, minus its room times
the hop. -/
def purse (s : BoxScore f) :=
  (2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f + 39 * f.hop + toll c * (ticks s.meter : ℝ) -
      s.room.val * (f.hop : ℝ))

open scoped Classical in
/-- Since charges include both movement and transport, we get
particularly low movement cost if there's a lot of room. -/
lemma moves_le (v₁ : g.Valid₁ f K) (v₂ : g.Valid₂ f K H) :
    g.moves f K H ≤ g.purse f (g.score f K H) := by
  have bill := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => g.charge_pair f (K i) (H i) (v₁ i) (v₂ i))
  rw [g.charges_sum] at bill
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, ← g.score_ticks, mul_add,
    g.system_credit] at bill
  have h := g.room_price f K H
  unfold purse Focus.hop at *
  rw [Nat.cast_mul] at h ⊢
  linear_combination h + bill

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
