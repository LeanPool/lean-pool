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

public import LeanPool.ShortBinaryCodes.Peer32NearPath

/-! Semilinear orbits of normalized endpoints, including two exceptional short orbits. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Metric
open Sep32 Sharp32 Hyper32
open Group32 (I)
open scoped Fin.CommRing
noncomputable section

/-- Flag distinguishing the initial vertex. -/
def source (k : ℕ) : Bool := k.testBit 56

/-- Row key, with a reserved value for the initial vertex. -/
def key (k : ℕ) : ℕ := if source k then 32768 else tagOf k

/-- The coordinate map prescribed by the row. -/
def model (k : ℕ) (z : I) : I := if source k then z else fastPoly (wordCoeff k) z

/-- Auxiliary exponents for the short orbit check. -/
def shiftShort (k : ℕ) (j : Y) : X × Y × X :=
  if tagOf k = 1023 then (0,j,0)
  else ![(0,0,0),(29,4,8),(28,3,12),(12,2,14),(4,1,15)] j

/-- Basis identities certifying the reduction for a short orbit. -/
def ShortOK (k : ℕ) : Prop :=
  ∀ j r : Y, model k (fast 0 j (columns r)) =
    fast (shiftShort k j).1 (shiftShort k j).2.1
      (model k (fast (shiftShort k j).2.2 0 (columns r)))

instance (k : ℕ) : Decidable (ShortOK k) := by unfold ShortOK; infer_instance

/-- Compatibility with the basis images and orbit conditions for this walk length. -/
def Valid (n k : ℕ) : Prop :=
  (∀ j : Y, localValue n k (columns j) = model k (columns j)) ∧
    (source k = true ∨ (stable (wordCoeff k) (large k) ∧ (large k=true ∨ ShortOK k)))

instance (n k : ℕ) : Decidable (Valid n k) := by unfold Valid; infer_instance

theorem form_xor (k : ℕ) : LXor (model k) := by
  by_cases s : source k = true
  · intro x y; simp [model,s]
  · intro x y; simpa only [model,ite_eq_right s,fastPoly_eq] using poly_xor (wordCoeff k) x y

variable {n k t : ℕ} {a b : X} {i j : Y}

theorem Valid.eval (v : Valid n k) (x : I) : model k x = lift n k x := by
  have e := same_basis (lin_lift n k).xor (form_xor k)
    (by simpa only [lift_value] using v.1)
  exact congrFun e.symm x

theorem Valid.trivial (v : Valid n k) (s : source k = true) : lift n k = 1 := by
  apply Equiv.Perm.ext
  intro x
  rw [← v.eval]
  simp [model,s]

theorem Valid.good (v : Valid n k) (s : source k ≠ true) :
    Good (wordCoeff k) (large k) :=
  ⟨rfl,rfl,(v.2.resolve_left s).1⟩

theorem Valid.normal (v : Valid n k) (s : source k ≠ true) :
    poly (wordCoeff k) = ⇑(lift n k) := by
  funext x
  simpa only [model,ite_eq_right s,fastPoly_eq] using v.eval x

/-- A vertex represented by the row and a point stabilizer element. -/
def point (n k : ℕ) (a : X) (i : Y) := visit (phy n) (lift n k * h a i)

theorem short_rel (v : Valid n k) (r : ShortOK k) (j : Y) :
    lift n k * h 0 j = h (shiftShort k j).1 (shiftShort k j).2.1 *
      (lift n k * h (shiftShort k j).2.2 0) := by
  have eq := same_basis ((lin_lift n k).mul (lin_h 0 j)).xor
    ((lin_h (shiftShort k j).1 (shiftShort k j).2.1).mul
      ((lin_lift n k).mul (lin_h (shiftShort k j).2.2 0))).xor
    (by intro x; simpa only [Equiv.Perm.mul_apply,fast_correct,v.eval] using r j x)
  exact Equiv.Perm.ext (congrFun eq)

theorem short_reduce (v : Valid n k) (r : ShortOK k) (a : X) (i : Y) :
    ∃ b : X, point n k a i = point n k b 0 := by
  let t := shiftShort k i
  let d := doublePower (-i)*a
  have e : h a i = h 0 i * h d 0 := by
    rw [h_mul,zero_add,add_zero]
    unfold d
    rw [← mul_assoc,← power_add,add_neg_cancel,show doublePower 0 = 1 from rfl,one_mul]
  refine ⟨t.2.2+d,?_⟩
  rw [point,e,← mul_assoc,short_rel v r i,mul_assoc,lift_drop,mul_assoc,h_mul,
      show doublePower 0 = 1 from rfl,one_mul,add_zero]
  rfl

theorem collision (e : point n k a i = point n t b j) :
    ∃ x y, lift n k = h x y * lift n t *
      h (b + doublePower j * (-(doublePower (-i)*a))) (j + -i) := by
  have p := act (side (phy n)) (lift n k * h a i)
  unfold point visit at e
  rw [e] at p
  let f := lift n k * h a i
  let g := lift n t * h b j
  have v : f * g⁻¹ ∈ isometries (side (phy n)) := p.trans (act _ _).symm
  rw [side_group] at v
  have z : (f * g⁻¹) 0 = 0 := by
    have eq : g⁻¹ 0 = 0 := by
      apply g.injective
      change g (g.symm 0) = _
      unfold g
      rw [Equiv.apply_symm_apply,((lin_lift n t).mul (lin_h b j)).2]
    rw [Equiv.Perm.mul_apply,eq]
    exact ((lin_lift n k).mul (lin_h a i)).2
  obtain ⟨x,y,ix⟩ := h_exhaust _ v z
  have q := congrArg (fun p : P => p * g * (h a i)⁻¹) ix
  rw [inv_mul_cancel_right] at q
  unfold f g at q
  rw [mul_inv_cancel_right,← mul_assoc,mul_assoc _ (h b j),h_inv,h_mul] at q
  exact ⟨x,y,q⟩

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
