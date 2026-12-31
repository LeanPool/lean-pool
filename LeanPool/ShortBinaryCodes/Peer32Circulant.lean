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

public import LeanPool.ShortBinaryCodes.Peer32Thin

/-! Two-point rigidity of the local circulant by four invariant refinements. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

/-- An automorphism of the local circulant. -/
def RingIso (f : Equiv.Perm X) :=
  ∀ i j, signed (j-i) ↔ signed (f j - f i)

open scoped Classical in
/-- A colour invariant. The modulus merely keeps the intermediate integers small. -/
def refineColour (c : X → ℕ) (i : X) :=
  (17 * c i + ∑ j : X, if signed (j-i) then c j ^ 2 else 0) % 4093

/-- Read the twelve-bit colour at a cyclic index. -/
private def unpack (t : ℕ) (i : X) := (t >>> (12*i.val)) &&& 4095

/-- Initial colouring distinguishing the fixed pair. -/
private def c0 := unpack 4099
/-- Colour table after one refinement. -/
private def c1 := unpack
  ((0x0000000000000000000000000000000000000a00900100900000000100900000 <<< 256) +
   0x000000000000100a00900000000000000000100900000000100900100a01a034)
/-- Colour table after two refinements. -/
private def c2 := unpack
  ((0x00000000000000000000000000000000000e82c433bdc1d0b815a3bdc1d0b60a <<< 256) +
   0x40b81460ca3cfe82c4316a0a61580a40b6309c3115a158309c313cfe82d7c92a)
/-- Colour table after three refinements. -/
private def c3 := unpack
  ((0x00000000000000000000000000000000000d778efb0ce35092328dba0c04c172 <<< 256) +
   0xc3874a5404f91d9d1bd1f18000d672c156db067efba10eb28cc1fb766b52ea44)
/-- Colour table after four refinements. -/
private def c4 := unpack
  ((0x0000000000000000000000000000000000033b1d0180b4c262735e3b8fa612c2 <<< 256) +
   0xe81c3e2c5f8b5611840faee25d16fc86951e46e3fd935e528cb39a149b343be3)

open scoped Classical in
theorem local_fixed {f : Equiv.Perm X} (p : RingIso f) (e : f 0 = 0) (u : f 1 = 1) :
    ∀ x, f x = x := by
  have step (c d : X → ℕ) (eq : ∀ i, refineColour c i = d i)
      (h : ∀ x, c (f x) = c x) (x : X) : d (f x) = d x := by
    rw [← eq,← eq,refineColour,refineColour,h x,
        ← Equiv.sum_comp f (fun j => if signed (j-f x) then c j ^ 2 else 0)]
    simp only [h,← p x]
  have a : ∀ x, c0 (f x) = c0 x := by
    have k : ∀ i : X, c0 i = if i = 0 then 3 else if i = 1 then 1 else 0 :=
      by decide +kernel
    intro i
    have e0 : f i = 0 ↔ i = 0 := by rw [← e,f.injective.eq_iff,e]
    have e1 : f i = 1 ↔ i = 1 := by rw [← u,f.injective.eq_iff,u]
    simp only [k,e0,e1]
  have a1 := step c0 c1 (by decide +kernel) a
  have a2 := step c1 c2 (by decide +kernel) a1
  have a3 := step c2 c3 (by decide +kernel) a2
  have a4 := step c3 c4 (by decide +kernel) a3
  have g : ∀ i j : X, c4 i = c4 j → i = j := by decide +kernel
  exact fun x => g _ _ (a4 x)

theorem local_linear {f : Equiv.Perm X} (p : RingIso f) (e : f 0 = 0) :
    signed (f 1) ∧ ∀ x : X, f x = f 1 * x := by
  have a := p 0 1
  rw [e,sub_zero,sub_zero] at a
  have h := a.mp (by decide +kernel)
  refine ⟨h,?_⟩
  have v : ∀ q : X, signed q → ∃ b : X, signed b ∧ b*q = 1 ∧ q*b = 1 :=
    by decide +kernel
  obtain ⟨b,hb,bq,qb⟩ := v _ h
  let g : Equiv.Perm X := {
    toFun := fun x => b * f x
    invFun := fun x => f.symm (f 1*x)
    left_inv := fun x => by dsimp only; rw [← mul_assoc,qb,one_mul,Equiv.symm_apply_apply]
    right_inv := fun x => by dsimp only; rw [Equiv.apply_symm_apply,← mul_assoc,bq,one_mul] }
  have k : RingIso g := by
    intro i j
    change _ ↔ signed (b * f j - b * f i)
    rw [← mul_sub,p i j]
    exact (by decide +kernel : ∀ q : X, signed q → ∀ t : X, signed t ↔ signed (q*t)) _ hb _
  have z : g 0 = 0 := by change b * f 0 = 0; rw [e,mul_zero]
  intro x
  have w : b * f x = x := local_fixed k z bq x
  conv_rhs => rw [← w,← mul_assoc,qb,one_mul]

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
