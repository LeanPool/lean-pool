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

public import LeanPool.ShortBinaryCodes.Peer32MetricPacked
public import LeanPool.ShortBinaryCodes.Peer32MetricBasis
public import LeanPool.ShortBinaryCodes.Peer32MetricCount

/-!
A decidable certificate checker. The checked list proves a lower bound on the number of
distinct endpoints.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- Four internal powers of R followed by the two point-stabilizer corrections. -/
def unpack (k : ℕ) : PathWord :=
  let slot (i : ℕ) := (k >>> (5*i)) &&& 31
  let x (i : ℕ) : X := ⟨slot i % 31, Nat.mod_lt _ (by decide)⟩
  let y (i : ℕ) : Y := ⟨slot i % 5, Nat.mod_lt _ (by decide)⟩
  ⟨x 0,x 1,x 2,x 3,x 4,y 5,x 6,y 7⟩

/-- Decode a coefficient digit as an exponent or zero. -/
def symbol (k : ℕ) : C := if e : k < 31 then some ⟨k,e⟩ else none

/-- Read all five coefficients from a witness row. -/
def wordCoeff (k : ℕ) : Y → C :=
  ![some 0, some 0, symbol (k >>> 51), symbol ((k >>> 46) &&& 31), symbol ((k >>> 41) &&& 31)]

/-- The flag selecting the larger endpoint count. -/
def large (k : ℕ) := k.testBit 40
/-- Read the polynomial tag from the row. -/
def tagOf (k : ℕ) := tag (wordCoeff k)

/-- Check the tag bound, normalization and equality of basis images in one row. -/
def rowOK (lo k : ℕ) : Prop :=
  lo ≤ tagOf k ∧ stable (wordCoeff k) (large k) ∧
    ∀ j : Y, fastPoly (wordCoeff k) (columns j) = forward (unpack k) (columns j)

instance (lo k : ℕ) : Decidable (rowOK lo k) := by unfold rowOK; infer_instance

theorem row (lo k : ℕ) (h : rowOK lo k) :
    Segment lo (tagOf k + 1) (size (large k)) := by
  let r : Witness := ⟨wordCoeff k,large k,unpack k,
    ⟨rfl,rfl,h.2.1⟩,basis_ext _ _ (by simpa only [fastPoly_eq,forward_eq] using h.2.2)⟩
  exact single r lo h.1

/-- Verify a sequence of rows with prescribed tag bounds and total endpoint count. -/
def audit : List ℕ → ℕ → ℕ → ℕ → Bool
  | [],lo,hi,m => decide (lo = hi ∧ m = 0)
  | k::ks,lo,hi,m =>
      decide (rowOK lo k ∧ size (large k) ≤ m) &&
      audit ks (tagOf k + 1) hi (m-size (large k))

theorem certified (ks : List ℕ) (lo hi m : ℕ) (h : audit ks lo hi m = true) :
    Segment lo hi m ∧ lo ≤ hi := by
  induction ks generalizing lo m with
  | nil =>
    rw [audit,decide_eq_true_eq] at h
    exact ⟨⟨∅,h.2.symm,by simp⟩,h.1.le⟩
  | cons k ks ih =>
    rw [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨seg,le⟩ := ih _ _ h.2
    have lower := Nat.le.step h.1.1.1
    have cert := glue (row lo k h.1.1) seg lower le
    rw [Nat.add_sub_of_le h.1.2] at cert
    exact ⟨cert,Nat.le_trans lower le⟩

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
