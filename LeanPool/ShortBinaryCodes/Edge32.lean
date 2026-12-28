/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Edge32Hit3
public import LeanPool.ShortBinaryCodes.Edge32Hit5
public import LeanPool.ShortBinaryCodes.Hyper32Rep
public import LeanPool.ShortBinaryCodes.Mark32Radius

/-!
The two known mark-2 representatives have the same full weight spectrum. The
permutation in `Rebuild32.across_even` already matches their weight-20 words.
Here we compute the common number of four-sets hitting every weight-20 support
and record it with inequivalence, nonextendibility and covering radius eleven.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Edge32
open Finset Sep32 Sharp32 Sharp32.Orbit32 Mass32 Deep32 Hyper32
open Hit32 (transversals)
noncomputable section

/-- Weight frequencies for mark 2, including zero outside the listed weights. -/
def frequency (t : ℕ) : ℕ :=
  if t = 0 then 1 else if t = 12 then 150 else if t = 13 then 160 else
  if t = 16 then 271 else if t = 17 then 256 else if t = 20 then 90 else
  if t = 21 then 96 else 0

/-- The specified frequencies at every natural weight. -/
def Spectrum (C : Space 32) : Prop := ∀ t : ℕ, countAt C t = frequency t

/-- An upper bound on all nearest distances with a centre attaining it. -/
def Radius (C : Space 32) (r : ℕ) : Prop :=
  (∀ y : W, ∃ x : C, wt (x.val + y) ≤ r) ∧ ∃ y : W, layer C y r

/-- Projective witnesses with the same spectrum, transversal count and deep hole. -/
def Example (C : Space 32) : Prop :=
  far C ∧ Module.finrank B C = 10 ∧ Projective C ∧
    (∃ x : C, wt x.val = 12) ∧ Spectrum C ∧ transversals C = 10085 ∧
    ¬ Liftable C ∧ Radius C 11 ∧ layer C ones 11

open scoped Classical in
private theorem marked_spectrum (e : Bool) : Spectrum (Mark32.rep (e, 2)) := by
  let C := Mark32.rep (e, 2)
  have family : Mark32.Family C := Mark32.valid (e, 2)
  have tab : Bisect32.Counts C 150 160 271 256 90 96 := by
    have t := Bisect32.model_table e 2
    unfold Bisect32.Table at t
    rw [ite_eq_right (by decide : (2 : Mark32.Tag) ≠ 0),
      ite_eq_right (by decide : (2 : Mark32.Tag) ≠ 3),
      ite_eq_right (by decide : Bisect32.paired 2 ≠ true)] at t
    exact t
  obtain ⟨a12, a13, a16, a17, a20, a21⟩ := tab
  have a0 : countAt C 0 = 1 := by
    let : Fintype C := Fintype.ofFinite C
    have zero (x : C) : wt x.val = 0 ↔ x = 0 := by
      rw [Class32.wt_zero_iff]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    unfold countAt
    exact card_eq_one.mpr ⟨0, by ext x; simp [zero]⟩
  change Spectrum C
  intro t
  unfold frequency
  split_ifs with h0 h12 h13 h16 h17 h20 h21
  · rw [h0, a0]
  · rw [h12, a12]
  · rw [h13, a13]
  · rw [h16, a16]
  · rw [h17, a17]
  · rw [h20, a20]
  · rw [h21, a21]
  unfold countAt
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have wtEq := (mem_filter.mp hx).2
  have listed := Bisect32.all_weights C family x.val x.property
  omega

open scoped Classical in
private theorem witness (e : Bool) (t : transversals (Mark32.rep (e, 2)) = 10085) :
    Example (Mark32.rep (e, 2)) := by
  let C := Mark32.rep (e, 2)
  have h : Mark32.Family C := Mark32.valid (e, 2)
  have p : Projective C := (Mark32.model_projective e 2).mpr (by decide)
  have s : Spectrum C := marked_spectrum e
  have word : ∃ x : C, wt x.val = 12 := Bisect32.has_weight (by rw [s 12]; decide)
  obtain ⟨ge, m⟩ := Bisect32.radius C h
  rw [ite_eq_right ((Mark32.projective_iff C).mp p).1] at m
  have atOnes : layer C ones 11 := (layer_iff C ones 11).mpr m
  have cover : Radius C 11 := by
    refine ⟨?_, ones, atOnes⟩
    intro y
    obtain ⟨x, hx⟩ := nearest C y
    exact ⟨x, hx.trans_le ((ge y).trans_eq m)⟩
  have outside : ¬ Liftable C := by
    intro extension
    obtain ⟨y, hy⟩ := (radius_iff_extension C h.1 h.2.1).mpr extension
    have le := ge y
    omega
  exact ⟨h.1, h.2.1, p, word, s, t, outside, cover, atOnes⟩

/-- The full weight spectrum and the weight-20 four-set count together fail to
distinguish these two inequivalent nonextendible codes. -/
theorem collision :
    ∃ C E : Space 32,
      Example C ∧ Example E ∧
      (∀ t : ℕ, countAt C t = countAt E t) ∧
      transversals C = 10085 ∧ transversals E = 10085 ∧
      ¬ Equivalent C E := by
  refine ⟨_, _, witness false Y3.hits_four, witness true Y5.hits_four, ?_,
    Y3.hits_four, Y5.hits_four, ?_⟩
  · intro t
    exact (marked_spectrum false t).trans (marked_spectrum true t).symm
  · intro h
    have ne : ((false, 2) : Mark32.Idx) ≠ (true, 2) := by decide
    exact ne (Mark32.unique (false, 2) (true, 2) h)

end
end LeanPool.ShortBinaryCodes.General.Edge32
