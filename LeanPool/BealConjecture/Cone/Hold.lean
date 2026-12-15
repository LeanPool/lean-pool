/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Cone.Separation

/-! # Hold in the Cone development -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {L : PriceModel} {X Y Z : Type} {b c d : Body L X}

open scoped Classical in
/-- `b` holds `c`, i.e., absorbs a copy. -/
@[expose] def Holds (b c : Body L X) : Prop := b+c ≤ b

open scoped Classical in
theorem Holds.eq (h : Holds b c) : b+c = b := le_antisymm h (b.le_add c)

open scoped Classical in
theorem Holds.mono (h : Holds b c) (hd : d ≤ c) : Holds b d :=
  (add_le_add le_rfl hd).trans h

open scoped Classical in
theorem Holds.add (h : Holds b c) (k : Holds b d) : Holds b (c+d) := by
  rw [Holds,← add_assoc,h.eq]; exact k

open scoped Classical in
theorem Holds.left (h : Holds b c) (d : Body L X) : Holds (d+b) c := by
  rw [Holds,add_assoc,h.eq]

open scoped Classical in
theorem Holds.right (h : Holds b c) (d : Body L X) : Holds (b+d) c := by
  rw [add_comm]; exact h.left _

open scoped Classical in
theorem Holds.comap (h : Holds b c) (f : Y → X) : Holds (b.comap f) (c.comap f) := by
  rw [Holds,← comap_add,h.eq]

open scoped Classical in
theorem Holds.shift (h : Holds b c) (p : Plane) : Holds (b.shift p) (c.shift p) := by
  rw [Holds,← add_shift,h.eq]

open scoped Classical in
theorem Holds.in_sum {I : Type*} {s : Finset I} {v : I → Body L X}
    {i : I} (h : Holds (v i) c) (hi : i ∈ s) :
    Holds (∑ i ∈ s, v i) c := by
  rw [← Finset.add_sum_erase _ _ hi]; exact h.right _

variable [Finite X] {p : Plane} {S : Finset Plane} {f : X → Y}

open scoped Classical in
theorem holds_view {V : View Plane X} : Holds (view L V) (view L V) :=
  (view_add_self ..).le

open scoped Classical in
theorem holds_tap : Holds (tap L p f) (tap L p f) := holds_view

open scoped Classical in
theorem holds_taps : Holds (taps L S f) (taps L S f) := holds_view

open scoped Classical in
theorem Holds.sep (h : Holds b c) (hc : c.Sep) : b.Sep := by
  rw [← h.eq]; exact hc.add_left _

open scoped Classical in
theorem Holds.at_mem (h : Holds b (taps L S f)) (hp : p ∈ S) :
    Holds b (tap L p f) := h.mono (tap_le_taps _ _ hp)

open scoped Classical in
theorem Holds.union {T : Finset Plane} (h : Holds b (taps L S f)) (k : Holds b (taps L T f)) :
    Holds b (taps L (S ∪ T) f) := by
  rw [taps_union]; exact h.add k

open scoped Classical in
/-- On-site interchange under side information. -/
theorem Holds.swap {g g' : X → Z} (h : Holds b (taps L S f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + taps L S g = b + taps L S g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg (fun V => b + view L V)
  ext p x y
  simp only [View.rel_sup, View.rel_copies, ← imp_and]
  exact imp_congr_right fun _ => and_congr_right (he x y)

open scoped Classical in
theorem Holds.swap_tap {g g' : X → Z} (h : Holds b (tap L p f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he

open scoped Classical in
theorem taps_congr {g : X → Z} (he : ∀ x y, f x = f y ↔ g x = g y) :
    taps L S f = taps L S g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mpr))
    (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mp))

open scoped Classical in
theorem taps_split {I : Type} [Fintype I] {Z : I → Type} (g : ∀ i, X → Z i)
    (h : ∀ x y, f x = f y ↔ ∀ i, g i x = g i y) :
    taps L S f = ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  apply congrArg
  ext p x y
  simp only [View.rel_copies,h,View.rel_join]
  exact forall_comm

open scoped Classical in
theorem taps_insert (p : Plane) (S : Finset Plane) (f : X → Y) :
    taps L (insert p S) f = tap L p f + taps L S f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]

end OAI.NumberTheory.Beal.Cone.Proof
