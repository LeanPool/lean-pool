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

public import LeanPool.ShortBinaryCodes.Peer32NearSegment

/-! Verify all outgoing edges of one orbit by using its representative and 31 rotations. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Metric
open Sep32 Sharp32 Hyper32
open Group32 (I)
open scoped Fin.CommRing
noncomputable section

/-- A 32-bit certificate consists of two semilinear adjustments and
the destination index. The four exponents occur in the low twenty bits. -/
def leftScale (j : ℕ) : X := ⟨(j &&& 31)%31,Nat.mod_lt _ (by decide)⟩
/-- Left Frobenius exponent in a transition certificate. -/
def leftFrob (j : ℕ) : Y := ⟨((j >>> 5) &&& 31)%5,Nat.mod_lt _ (by decide)⟩
/-- Right rotation exponent in a transition certificate. -/
def rightScale (j : ℕ) : X := leftScale (j >>> 10)
/-- Right Frobenius exponent in a transition certificate. -/
def rightFrob (j : ℕ) : Y := leftFrob (j >>> 10)
/-- Row index of the target orbit. -/
def index (j : ℕ) := j >>> 20

/-- Evaluate a change of coordinates described by a transition witness. -/
def targetValue (s : Bool) (k : ℕ) (r : X) (j : ℕ) (z : I) :=
  let seed := fast (rightScale j) (rightFrob j) z
  let step := fastLink s (fast r 0 (model k seed))
  fast (leftScale j) (leftFrob j) step

/-- Check the target index and the required equality on basis vectors. -/
def Correct (n k : ℕ) (r : X) (j t m : ℕ) : Prop :=
  index j < m ∧ ∀ i : Y, targetValue (phy n) k r j (columns i) =
    model (cell t (index j)) (columns i)

instance (n k : ℕ) (r : X) (j t m : ℕ) : Decidable (Correct n k r j t m) := by
  unfold Correct
  infer_instance

variable {a b t m u n k j : ℕ} {r : X}

theorem transition (v : Valid n k) (w : Valid (n + 1) (cell t (index j)))
    (e : Correct n k r j t m) :
    h (leftScale j) (leftFrob j) * advance (phy n) (lift n k) r *
      h (rightScale j) (rightFrob j) = lift (n+1) (cell t (index j)) := by
  have g := same_basis (((lin_h (leftScale j) (leftFrob j)).mul
      (lin_next (phy n) (lin_lift n k) r)).mul (lin_h (rightScale j) (rightFrob j))).xor
    (lin_lift (n+1) (cell t (index j))).xor
    (by
      intro i
      simpa only [targetValue,fast_correct,v.eval,eq_fastLink,w.eval,
        Equiv.Perm.mul_apply,advance] using e.2 i)
  exact Equiv.Perm.ext (congrFun g)

theorem landed (v : Valid n k) (seg : Area (n + 1) t 0 m a b u)
    (e : Correct n k r j t m) (x : X) (i : Y) :
    Covered (n+1) t m (visit (!(phy n)) (advance (phy n) (lift n k * h x i) r)) := by
  let l := h (leftScale j) (leftFrob j)
  let q := h (rightScale j) (rightFrob j)
  have step : l * advance (phy n) (lift n k) r * q = lift (n+1) (cell t (index j)) :=
    transition v (seg.1 _ (Nat.zero_le _) e.1).1 e
  have part : ∃ c d, h c d = q⁻¹ * h x i := by
    unfold q
    rw [h_inv,h_mul]
    exact ⟨_,_,rfl⟩
  obtain ⟨c,d,cd⟩ := part
  refine ⟨index j,Nat.zero_le _,e.1,member.mpr ⟨c,d,?_⟩⟩
  rw [point,← step,cd,← mul_assoc _ q⁻¹,mul_inv_cancel_right,mul_assoc,lift_drop]
  rw [phy,advance,advance,mul_assoc,mul_assoc]

/-- Extract the 32-bit certificate of one outgoing edge. -/
def cert (line : ℕ) (a : X) := (line >>> (32*a.val)) &&& 0xffffffff

/-- A verified transition witness for each of the 31 outgoing edges. -/
def ClosedRow (n k t m line : ℕ) := ∀ r : X, Correct n k r (cert line r) t m

instance (n k t m line : ℕ) : Decidable (ClosedRow n k t m line) := by
  unfold ClosedRow
  infer_instance

theorem full_step {E D : Space 32} {line : ℕ} (v : Valid n k)
    (seg : Area (n + 1) t 0 m a b u) (c : ClosedRow n k t m line)
    (f : E ∈ image n k) (g : Across E D) :
    Covered (n+1) t m D := by
  obtain ⟨x,i,rfl⟩ := member.mp f
  obtain ⟨d,rfl⟩ := neighbours g
  exact landed v seg (c d) x i

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
