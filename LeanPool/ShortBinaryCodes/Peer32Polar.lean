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
public import LeanPool.ShortBinaryCodes.Peer32MetricPath

/-! Dual coordinate changes for the two orientations of an edge. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Polar
open Group32 Metric

/-- The row x stores the 32 bits Tr(x y), in the polynomial basis.
Only the symmetry, separation and permutation identities below are used. -/
def table : I → ℕ :=
  ![0,1437226410,252702960,1520805210,
    3425907660,2576967270,3275539260,2526451350,
    2774181210,4042322160,2857719210,4294901760,
    1768527510,1019462460,1717986918,869020620,
    1010580540,1771465110,859032780,1721342310,
    4027518960,2779077210,4278255360,2863311530,
    2573637990,3435973836,2523490710,3284352060,
    1431677610,16776960,1515870810,267390960]

/-- Binary trace pairing of two coordinates. -/
def b (x y : I) := (table x).testBit y.val

theorem flip_b : ∀ x y, b x y = b y x := by decide +kernel

private theorem unique_test :
    ∀ x y, b x 1 = b y 1 → b x 2 = b y 2 → b x 4 = b y 4 →
      b x 8 = b y 8 → b x 16 = b y 16 → x = y := by
  decide +kernel

/-- Two changes of coordinates fixing zero and jointly preserving the trace pairing. -/
structure Coupled (p q : P) : Prop where
  left : p 0 = 0
  right : q 0 = 0
  test : ∀ x y, b (p x) (q y) = b x y

variable {p q r s : P}

theorem Coupled.unit : Coupled 1 1 := ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Coupled.swap (a : Coupled p q) : Coupled q p :=
  ⟨a.right,a.left,fun x y => (flip_b _ _).trans ((a.test y x).trans (flip_b _ _))⟩

theorem Coupled.mul (a : Coupled p q) (c : Coupled r s) : Coupled (p*r) (q*s) := by
  refine ⟨?_,?_,?_⟩
  · rw [Equiv.Perm.mul_apply,c.left,a.left]
  · rw [Equiv.Perm.mul_apply,c.right,a.right]
  · intro x y
    exact (a.test (r x) (s y)).trans (c.test x y)

theorem Coupled.pow (a : Coupled p q) (n : ℕ) : Coupled (p^n) (q^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Coupled.unit
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem Coupled.inv (a : Coupled p q) : Coupled p⁻¹ q⁻¹ := by
  have z (f : P) (u : f 0 = 0) : f⁻¹ 0 = 0 :=
    f.injective ((f.apply_symm_apply _).trans u.symm)
  refine ⟨z _ a.left,z _ a.right,?_⟩
  intro x y
  simpa using (a.test (p⁻¹ x) (q⁻¹ y)).symm

theorem Coupled.unique (a : Coupled p q) (c : Coupled p s) : q = s := by
  apply Equiv.ext
  intro x
  have eq (y : I) : b (q x) y = b (s x) y := by
    obtain ⟨z,rfl⟩ := p.surjective y
    exact (a.swap.test x z).trans (c.swap.test x z).symm
  exact unique_test _ _ (eq 1) (eq 2) (eq 4) (eq 8) (eq 16)

theorem rotation : Coupled R R⁻¹ :=
  ⟨rfl,rfl,by decide +kernel⟩

theorem square : Coupled frobenius frobenius :=
  ⟨rfl,rfl,by decide +kernel⟩

theorem aligned : Coupled matchPerm matchPerm⁻¹ :=
  ⟨rfl,rfl,by decide +kernel⟩

theorem semilinear (a : X) (i : Y) : Coupled (h a i) (h (-a) i) := by
  have t : (R⁻¹ : P) ^ a.val = R ^ (-a).val := by
    have e := h_inv a 0
    have d : doublePower 0 = 1 := rfl
    simpa [h,d,inv_pow] using e
  unfold h
  rw [← t]
  exact (rotation.pow _).mul (square.pow _)

open scoped Classical in
theorem stabilizer (a : Coupled p q) (k : p ∈ isometries D3) : q ∈ isometries D3 := by
  obtain ⟨r,i,rfl⟩ := h_exhaust _ k a.left
  rw [a.unique (semilinear r i)]
  exact h3 _ _

end Polar

end
end LeanPool.ShortBinaryCodes.General.Peer32
