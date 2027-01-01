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

public import LeanPool.ShortBinaryCodes.Peer32MetricPoly
public import LeanPool.ShortBinaryCodes.Peer32MetricPath

/-! A comparison on the five binary basis points is a comparison on all positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- Additivity of a map in binary coordinates. -/
def LXor (g : I → I) := ∀ x y, g (x ^^^ y) = g x ^^^ g y

theorem mon_xor (i : Y) (x : C) : LXor (mon i x) := by
  cases x with
  | none => exact fun _ _ => rfl
  | some x => exact h_xor _ _

theorem add_xor {f g : I → I} (a : LXor f) (b : LXor g) : LXor (add f g) := by
  intro x y
  simp only [add,a x y,b x y]
  apply Fin.ext
  simp only [Fin.xor_val_of_two_pow (w := 5)]
  rw [Nat.xor_assoc,Nat.xor_assoc,← Nat.xor_assoc (f y).val,(Nat.xor_comm (f y).val),Nat.xor_assoc]

theorem poly_xor (c : Y → C) : LXor (poly c) :=
  add_xor (add_xor (add_xor (add_xor (mon_xor _ _) (mon_xor _ _))
    (mon_xor _ _)) (mon_xor _ _)) (mon_xor _ _)

theorem path_xor (w : PathWord) : LXor ⇑(travel w) := by
  intro x y
  have eq : travel w (x ^^^ y) = (travel w x ^^^ travel w y) ^^^ travel w 0 :=
    travel_aff w x y
  rw [eq,travel_zero]
  exact (by decide +kernel : ∀ x : I, x ^^^ 0 = x) _

/-- The contribution of one bit to the expansion of a coordinate. -/
def oneBit (x : I) (j : Y) : I := if x.val.testBit j.val then columns j else 0

theorem basis_ext (c : Y → C) (w : PathWord)
    (v : ∀ j : Y, poly c (columns j) = travel w (columns j)) :
    poly c = ⇑(travel w) := by
  have k : poly c 0 = travel w 0 := by
    have z : (0:I) = columns 0 ^^^ columns 0 := rfl
    calc
      _ = poly c (columns 0 ^^^ columns 0) := congrArg _ z
      _ = _ := by rw [poly_xor c _ _,v,← path_xor w _ _,← z]
  funext x
  have m : ∀ i, poly c (oneBit x i) = travel w (oneBit x i) := by
    intro i
    unfold oneBit
    split
    · exact v _
    · exact k
  have ex : ∀ u : I, u =
      oneBit u 0 ^^^ oneBit u 1 ^^^ oneBit u 2 ^^^ oneBit u 3 ^^^ oneBit u 4 := by
    decide +kernel
  rw [ex x]
  simp only [show ∀ a b, poly c (a ^^^ b) = poly c a ^^^ poly c b from poly_xor c,
    show ∀ a b, travel w (a ^^^ b) = travel w a ^^^ travel w b from path_xor w,m]

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
