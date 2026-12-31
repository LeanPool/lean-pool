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

public import LeanPool.ShortBinaryCodes.Peer32MetricH

/-! Words of length five joining an exponent-three parent to an exponent-five parent. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- Existence of a five-step walk from the first parent using only edges between types. -/
def Five (E : Space 32) : Prop :=
  ∃ U V W X : Space 32, Across D3 U ∧ Across U V ∧ Across V W ∧ Across W X ∧ Across X E

/-- Update of the coordinate permutation on going from the first type to the second. -/
def step35 (p : P) (a : X) (i : Y) := matchPerm * (h a i * p)
/-- Update of the coordinate permutation on the return step. -/
def step53 (p : P) (a : X) := matchPerm⁻¹ * (h a 0 * p)

theorem edge35 (p : P) (a : X) (i : Y) :
    Across (acted D3 p) (acted D5 (step35 p a i)) := by
  have e := across_start.map (h a i * p)
  rw [← acted_mul,acted_mul D3,fixed (show Carries D3 D3 (h a i) from h3 a i)] at e
  exact e

theorem edge53 (p : P) (a : X) :
    Across (acted D5 p) (acted D3 (step53 p a)) := by
  have e := (across_start.map (step53 p a)).flip
  unfold step53 at e
  rw [← acted_mul,mul_inv_cancel_left,acted_mul D5,
      fixed (show Carries D5 D5 (h a 0) from h5 _ _)] at e
  exact e

/-- Parameters for the five-step walk and the endpoint transformation. -/
structure PathWord where
  /-- Rotation exponent for the second step, returning to type 3. -/
  x : X
  /-- Rotation exponent for the third step, leaving type 3. -/
  y : X
  /-- Rotation exponent for the fourth step, returning to type 3. -/
  z : X
  /-- Rotation exponent for the fifth step, leaving type 3. -/
  t : X
  /-- Rotation exponent of the final left multiplier. -/
  a : X
  /-- Frobenius exponent of the final left multiplier. -/
  b : Y
  /-- Rotation exponent for the first step. -/
  u : X
  /-- Frobenius exponent for the first step. -/
  v : Y

/-- Permutation obtained by following the steps specified by the path word. -/
def travel (w : PathWord) : P :=
  let P1 := step35 1 w.u w.v
  let P2 := step53 P1 w.x
  let P3 := step35 P2 w.y 0
  let P4 := step53 P3 w.z
  let P5 := step35 P4 w.t 0
  h w.a w.b * P5

theorem travel_aff (w : PathWord) : travel w ∈ affine := by
  have p35 (p : P) (hp : p ∈ affine) (a i) :
      step35 p a i ∈ affine := affine.mul_mem match_mem (affine.mul_mem (h_aff a i) hp)
  have p53 (p : P) (hp : p ∈ affine) (a) :
      step53 p a ∈ affine := affine.mul_mem (affine.inv_mem match_mem)
        (affine.mul_mem (h_aff a 0) hp)
  exact affine.mul_mem (h_aff _ _) (p35 _ (p53 _ (p35 _ (p53 _ (p35 _ affine.one_mem
    _ _) _) _ _) _) _ _)

theorem travel_zero (w : PathWord) : travel w 0 = 0 := by
  have m : matchPerm 0 = 0 := rfl
  have n : matchPerm⁻¹ 0 = 0 := rfl
  simp only [travel,step35,step53,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,m,n,h_zero]

theorem travel_five (w : PathWord) : Five (acted D5 (travel w)) := by
  let P1 := step35 1 w.u w.v
  let P2 := step53 P1 w.x
  let P3 := step35 P2 w.y 0
  let P4 := step53 P3 w.z
  let P5 := step35 P4 w.t 0
  have first := edge35 1 w.u w.v
  rw [acted_id] at first
  change Five (acted D5 (h w.a w.b * P5))
  rw [acted_mul,fixed (show Carries D5 D5 (h w.a w.b) from h5 _ _)]
  exact ⟨_,_,_,_,first,edge53 P1 w.x,edge35 P2 w.y 0,edge53 P3 w.z,edge35 P4 w.t 0⟩

theorem five_move (E : Space 32) (e : Five E) (u : X) (v : Y) :
    Five (acted E (h u v)) := by
  obtain ⟨U,V,W,Z,a,b,c,d,f⟩ := e
  have g := a.map (h u v)
  rw [fixed (show Carries D3 D3 (h u v) from h3 _ _)] at g
  exact ⟨_,_,_,_,g,b.map _,c.map _,d.map _,f.map _⟩

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
