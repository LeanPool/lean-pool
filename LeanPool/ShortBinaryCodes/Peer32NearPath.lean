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

public import LeanPool.ShortBinaryCodes.Peer32Neighbours
public import LeanPool.ShortBinaryCodes.Peer32MetricCert
public import LeanPool.ShortBinaryCodes.Peer32Path

/-! Normalized representatives of walks, including the backtracking walks to the source. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Metric
open Sep32 Sharp32 Hyper32
open Group32 (I)
open scoped Fin.CommRing
noncomputable section

/-- The type visited after the given number of steps, starting at the first parent. -/
def phy : ℕ → Bool
  | 0 => false
  | n+1 => !(phy n)

/-- Rotation parameter for a step of the path. -/
def col (w : PathWord) : ℕ → X
  | 0 => 0
  | 1 => w.x
  | 2 => w.y
  | 3 => w.z
  | _ => w.t

/-- Coordinate map up to the specified step of the path. -/
def stem (w : PathWord) : ℕ → P
  | 0 => h w.u w.v
  | n+1 => advance (phy n) (stem w n) (col w n)

/-- Position permutation for an encoded path with its final stabilizer factor. -/
def lift (n : ℕ) (k : ℕ) : P :=
  let w := unpack k
  h w.a w.b * stem w n

theorem fixed_h (s : Bool) (a : X) (i : Y) :
    visit s (h a i) = side s := by
  apply fixed
  change h a i ∈ isometries (side s)
  rw [side_group]
  exact h3 _ _

theorem lift_drop (s : Bool) (a : X) (i : Y) (p : P) :
    visit s (h a i * p) = visit s p := by
  unfold visit
  rw [acted_mul]
  exact congrArg (acted · p) (fixed_h s a i)

theorem stem_walk (n : ℕ) (w : PathWord) : Walk n D3 (visit (phy n) (stem w n)) := by
  induction n with
  | zero =>
    rw [stem,fixed_h]
    exact Walk.nil _
  | succ n ih =>
    exact ih.tail (Metric.edge _ _ _)

theorem arrive (n k : ℕ) (a : X) (i : Y) :
    Walk n D3 (visit (phy n) (lift n k * h a i)) := by
  have p : Walk n D3 (visit (phy n) (lift n k)) := by
    unfold lift
    dsimp only
    rw [lift_drop]
    exact stem_walk _ _
  have q := p.map (h a i)
  rw [fixed (show Carries D3 D3 (h a i) from h3 a i)] at q
  unfold visit at q ⊢
  rwa [← acted_mul] at q

/-- An affine coordinate permutation fixing the origin. -/
def lin (p : P) := p ∈ affine ∧ p 0 = 0

theorem lin.mul {x y : P} (u : lin x) (v : lin y) : lin (x*y) :=
  ⟨affine.mul_mem u.1 v.1,by rw [Equiv.Perm.mul_apply,v.2,u.2]⟩

theorem lin.xor {p : P} (l : lin p) : LXor ⇑p := by
  intro x y
  have q : p (x ^^^ y) = p x ^^^ p y ^^^ p 0 := l.1 x y
  rw [q,l.2]
  exact (by decide +kernel : ∀ v : I, v ^^^ 0 = v) _

theorem lin_h (a : X) (i : Y) : lin (h a i) := ⟨h_aff a i,h_zero a i⟩

theorem lin_next {p : P} (s : Bool) (l : lin p) (a : X) : lin (advance s p a) := by
  have m : lin (Metric.link s) := by
    cases s
    · exact ⟨match_mem,rfl⟩
    · exact ⟨affine.inv_mem match_mem,rfl⟩
  exact m.mul ((lin_h _ _).mul l)

theorem lin_lift (n k : ℕ) : lin (lift n k) := by
  have e (w : PathWord) (m : ℕ) : lin (stem w m) := by
    induction m with
    | zero => exact lin_h _ _
    | succ _ ih => exact lin_next _ ih _
  exact (lin_h _ _).mul (e _ _)

theorem same_basis {p q : I → I} (a : LXor p) (b : LXor q)
    (v : ∀ j : Y, p (columns j) = q (columns j)) : p = q := by
  have k : p 0 = q 0 := by
    have z : (0:I) = columns 0 ^^^ columns 0 := rfl
    calc
      _ = p (columns 0 ^^^ columns 0) := congrArg _ z
      _ = _ := by rw [a _ _,v,← b _ _,← z]
  funext x
  have m : ∀ i, p (oneBit x i) = q (oneBit x i) := by
    intro i
    unfold oneBit
    split
    · exact v _
    · exact k
  have ex : ∀ u : I, u =
      oneBit u 0 ^^^ oneBit u 1 ^^^ oneBit u 2 ^^^ oneBit u 3 ^^^ oneBit u 4 := by
    decide +kernel
  rw [ex x]
  unfold LXor at a b
  simp only [a,b,m]

/-- Table lookup for the change of type at a step. -/
def fastLink (s : Bool) (x : I) : I := get (if s then ntab else mtab) x

theorem eq_fastLink (s : Bool) (x : I) : fastLink s x = Metric.link s x := by
  cases s
  · exact forward_correct x
  · exact backward_correct x

/-- Apply a path prefix to one coordinate by table lookup. -/
def travelFrom (w : PathWord) (x : I) : ℕ → I
  | 0 => fast w.u w.v x
  | n+1 => fastLink (phy n) (fast (col w n) 0 (travelFrom w x n))

theorem stem_value (w : PathWord) (x : I) (n : ℕ) : travelFrom w x n = stem w n x := by
  induction n with
  | zero => exact fast_correct _ _ _
  | succ n ih =>
    rw [travelFrom,ih,fast_correct,eq_fastLink]
    rfl

/-- Evaluate the permutation for an encoded path on a coordinate. -/
def localValue (n k : ℕ) (x : I) : I :=
  let w := unpack k
  fast w.a w.b (travelFrom w x n)

theorem lift_value (n k : ℕ) (x : I) : localValue n k x = lift n k x := by
  simp only [localValue,fast_correct,stem_value]
  rfl

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
