/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Capacity
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Localize

/-! # Clock shifts of owners, stores and boards -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

namespace Alphabet

variable {s : Alphabet}

/-- The owner `j` with its time increased by `d`. -/
def Owner.tick (j : s.Owner) (d : ℝ) : s.Owner :=
  { j with time := d + j.time }

/-- The socket sending a store to the store with the same local identifier whose owner has time
increased by `d`. -/
def tick (d : ℝ) : s.Socket :=
  ⟨fun x => ⟨x.owner.tick d,x.localId⟩,by
    rintro ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩; simp [Owner.tick]⟩

end Alphabet

variable {s : AlphabetH} (d e : ℝˢ)

open scoped Classical in
/-- The internal form of `Owner.tick`: the owner `j` with its time increased by `d`. -/
@[internal] def Owner.tick (j : Owner s) (d : ℝˢ) : Owner s := ★(j.tick d)
open scoped Classical in
/-- The internal form of the clock socket `Alphabet.tick d`. -/
@[internal] def clk (d : ℝˢ) : Socket s := ★(Alphabet.tick d)
open scoped Classical in
/-- The board of owners obtained by advancing each owner of `D` by `d`. -/
@[internal] def Board.tick (D : Board s) (d : ℝˢ) : Board s :=
  ★(D.image (fun j => j.tick d))

open scoped Classical in
/-- Simultaneous shift: owner times and variable times. -/
@[internal] def hop (d : ℝˢ) : Op s := post (clk d) d

open scoped Classical in
/-- Shift even observation offsets. -/
@[internal] def Guard.tick (g : Guard s) (d : ℝˢ) : Guard s :=
  g.move (clk d) d

open scoped Classical in
@[simp] theorem Owner.tick_zero (j : Owner s) : j.tick 0 = j := by
  standardize; simp [Alphabet.Owner.tick]

open scoped Classical in
theorem Owner.tick_tick (j : Owner s) : (j.tick d).tick e = j.tick (e+d) := by
  standardize; simp [Alphabet.Owner.tick,add_assoc]

open scoped Classical in
theorem Owner.tick_inj : Function.Injective (fun j : Owner s => j.tick d) :=
  Function.LeftInverse.injective (g := fun j => j.tick (-d)) (fun j => by simp [Owner.tick_tick])

open scoped Classical in
@[simp] theorem clk_zero : (clk 0 : Socket s) = Socket.id s := by
  standardize; ext x; simp [Alphabet.tick,Alphabet.Owner.tick]

open scoped Classical in
theorem clk_clk : (clk e : Socket s).comp (clk d) = clk (e+d) := by
  standardize; ext x; simp [Alphabet.tick,Alphabet.Owner.tick,add_assoc]

open scoped Classical in
@[simp] theorem hop_zero : (hop 0 : Op s) = 1 := by simp [hop]

open scoped Classical in
theorem hop_hop : (hop e : Op s) * hop d = hop (e+d) := by
  simp [hop,Op.post_mul_post,clk_clk]

namespace Guard

variable (g h : Guard s)

open scoped Classical in
@[simp] theorem tick_zero : g.tick 0 = g := by simp [tick,Guard.move]

open scoped Classical in
theorem tick_tick : (g.tick d).tick e = g.tick (e+d) := by
  simp [tick,move_move,clk_clk]

open scoped Classical in
@[simp] theorem sup_tick : (g ⊔ h).tick d = g.tick d ⊔ h.tick d := by simp [tick,move]

open scoped Classical in
@[simp] theorem tick_see {a : Target s} (r : Sensor a) (t x) :
    ({see r t x} : Guard s).tick d = {see r (t+d) (hop d ⋆ₑ x)} := by
  simp [tick,move,hop]

end Guard

namespace Board
variable (D E : Board s)

open scoped Classical in
theorem mem_tick {j} : j ∈ D.tick d ↔ ∃ i ∈ D, Owner.tick i d = j := by
  standardize; exact Finset.mem_image

open scoped Classical in
@[simp] theorem tick_zero : D.tick 0 = D := by
  apply HFinset.ext; intro; simp [mem_tick]

open scoped Classical in
theorem tick_tick : (D.tick d).tick e = D.tick (e+d) := by
  standardize; rw [Finset.image_image]
  exact Finset.image_congr fun i _ => by simp [Alphabet.Owner.tick,add_assoc]

open scoped Classical in
@[simp] theorem sup_tick : (D ⊔ E).tick d = D.tick d ⊔ E.tick d := by
  standardize; exact Finset.image_union ..

open scoped Classical in
@[simp] theorem only_tick (i : Owner s) : ({i} : Board s).tick d = {i.tick d} := by
  standardize; exact Finset.image_singleton ..

open scoped Classical in
theorem tick_mono {D E : Board s} (l : D ≤ E) : D.tick d ≤ E.tick d :=
  sup_eq_right.mp (by rw [← sup_tick,sup_eq_right.mpr l])

open scoped Classical in
theorem tick_card : HFinset.card (D.tick d) ≤ HFinset.card D := by
  standardize; exact Finset.card_image_le

end Board
end OAI.NumberTheory.EllipticRank.Engine
