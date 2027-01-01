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

public import LeanPool.ShortBinaryCodes.Peer32Chart

/-! All squares through a fixed edge, from a small checked table. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

/-- Index for the opposite side of the square in the local chart. -/
def partner : X → X :=
    ![1, 0, 0, 12, 0, 10, 24, 25,
      0, 18, 20, 21, 17, 22, 19, 0,
      0, 6, 5, 28, 9, 26, 11, 0,
      3, 14, 13, 0, 7, 0, 0]
/-- Auxiliary index for the return step in the square check. -/
private def nextIndex : X → X :=
    ![0, 0, 0, 14, 0, 11, 28, 17,
      0, 26, 22, 5, 25, 20, 3, 0,
      0, 7, 21, 24, 13, 18, 10, 0,
      19, 12, 9, 0, 6, 0, 0]
/-- Rotation exponent for the square check. -/
private def shift : X → X :=
    ![1, 0, 0, 25, 0, 22, 19, 12,
      0, 21, 13, 18, 7, 10, 24, 0,
      0, 28, 11, 6, 26, 9, 5, 0,
      14, 3, 20, 0, 17, 0, 0]
/-- Frobenius exponent for the square check. -/
private def twist : X → Y := ![0,0,0,3,0,4,3,2,0,4,4,1,3,1,2,0,0,3,4,2,4,1,1,0,3,2,1,0,2,0,0]

/-- Evaluate the chart after an initial rotation. -/
def extend (k j : X) (x : I) := bend k (fast j 0 x)
theorem extended (k j : X) : extend k j = ⇑(step53 (A j) k) := by
  funext x
  simp [extend,step53,bend_eq,B,A,fast_correct]

/-- An admissible result of the partner lookup, allowing its two exceptional values. -/
def eligible (j : X) (t : ℕ) : Prop := t = 31 ∨ t = 0 ∨
  partner ⟨t%31,Nat.mod_lt _ (by decide)⟩ = j

private instance (j : X) (t : ℕ) : Decidable (eligible j t) := by
  unfold eligible
  infer_instance

open scoped Classical in
theorem found_step (j : X) (hj : j ≠ 0) (k : X) :
    eligible j (find (key ⇑(step53 (A j) k))) := by
  rw [← extended]
  exact (by decide +kernel : ∀ a : X, a ≠ 0 → ∀ b : X,
    eligible a (find (key (extend b a)))) j hj k

open scoped Classical in
theorem force_pair {i j : X} (hi : i ≠ 0) (hj : j ≠ 0)
    (g : Across (left j) (right i)) : partner i = j := by
  obtain ⟨k,w⟩ := neighbours53 (p:=A j) g
  let p := step53 (A j) k
  have a := act D3 (B i)
  change acted D3 (B i) = acted D3 p at w
  rw [w] at a
  have u : p * (B i)⁻¹ ∈ isometries D3 := (act D3 p).trans a.symm
  have q : p 0 = 0 := by
    change matchPerm⁻¹ (h k 0 (matchPerm (h j 0 0))) = _
    rw [h_zero,show matchPerm 0 = 0 from rfl,h_zero]
    rfl
  have z : (p * (B i)⁻¹) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,show (B i)⁻¹ 0 = 0 from
      (B i).symm_apply_eq.mpr (B0 i).symm,q]
  obtain ⟨a,b,r⟩ := h_exhaust _ u z
  have e : p = h a b * B i := by rw [← r,inv_mul_cancel_right]
  have h : eligible j (find (key p)) := found_step j hj k
  rw [e,key_h _ (B0 _),found] at h
  change i.val = 31 ∨ i.val = 0 ∨ partner _ = j at h
  rcases h with h|h|h
  · omega
  · exact (hi (Fin.ext h)).elim
  · exact (congrArg partner (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)).trans h

open scoped Classical in
theorem build_pair (i : X) (hi : partner i ≠ 0) :
    Across (left (partner i)) (right i) := by
  have v : ∀ t : X, partner t ≠ 0 → ∀ x : I,
      extend (nextIndex t) (partner t) x = fast (shift t) (twist t) (bend t x) :=
    by decide +kernel
  have q : step53 (A (partner i)) (nextIndex i) = h (shift i) (twist i) * B i := by
    apply Equiv.ext
    intro x
    have e := v i hi x
    rw [extended,fast_correct,bend_eq] at e
    exact e
  have u := edge53 (A (partner i)) (nextIndex i)
  rw [q,acted_mul,fixed (show Carries D3 D3 (h (shift i) (twist i)) from h3 _ _)] at u
  exact u

open scoped Classical in
theorem bridge {i j : X} (hi : i ≠ 0) (hj : j ≠ 0) :
    Across (left j) (right i) ↔ partner i = j := by
  refine ⟨force_pair hi hj,?_⟩
  rintro rfl
  exact build_pair _ hj

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
