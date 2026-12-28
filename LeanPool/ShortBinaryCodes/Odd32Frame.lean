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

public import LeanPool.ShortBinaryCodes.Odd32Cover

/-! Three tables represent a supplement to the code in a translation-stable subspace. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Odd32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

/-- Packed linear part L and quadratic part Q of a code, with a quadratic
supplement A and two cubic blocks B,C. -/
structure Tables where
  /-- Packed table of linear code components. -/
  L : ℕ
  /-- Packed table of quadratic code components. -/
  Q : ℕ
  /-- Quadratic supplement, packed by label. -/
  A : ℕ
  /-- First cubic supplement, packed by label. -/
  B : ℕ
  /-- Second cubic supplement, packed by label. -/
  C : ℕ

namespace Tables
variable (f : Tables)

open scoped Classical in
/-- 11 low bits are enough for a codeword. -/
def code (k : ℕ) :=
  (if k % 2 = 0 then 0 else 4294967295) ^^^ load f.L (idx (k >>> 1)) ^^^
    load f.Q (idx (k >>> 6))

/-- The packed sum of one entry from each of the three supplementary tables. -/
def extra (a b c : I) := load f.A a ^^^ load f.B b ^^^ load f.C c

/-- Decode a packed index into a code contribution and a supplementary contribution. -/
def unpack (k : ℕ) :=
  f.code k ^^^ f.extra (idx (k >>> 11)) (idx (k >>> 16)) (idx (k >>> 21))

open scoped Classical in
/-- Words expressible as a codeword plus a sum from the supplementary tables. -/
def frame (D : Space 32) (x : W) : Prop :=
  ∃ w ∈ D, ∃ a b c : I, x = w + digits (f.extra a b c)

open scoped Classical in
/-- Checks for membership of encoded words, the zero entry and additivity of the supplement. -/
structure Data (D : Space 32) : Prop where
  inD : ∀ k, digits (f.code k) ∈ D
  zero : f.extra 0 0 0 = 0
  ha : addTable f.A
  hb : addTable f.B
  hc : addTable f.C

variable {f} {D : Space 32}

theorem unpack_mem (h : f.Data D) (k : ℕ) : f.frame D (digits (f.unpack k)) :=
  ⟨_,h.inD k,_,_,_,xor_add _ _⟩

open scoped Classical in
theorem contains_D (h : f.Data D) {w : W} (hw : w ∈ D) : f.frame D w := by
  refine ⟨w,hw,0,0,0,?_⟩
  rw [h.zero,show digits 0 = 0 from funext (by decide +kernel),add_zero]

theorem frame_add (h : f.Data D) (x y : W) (hx : f.frame D x) (hy : f.frame D y) :
    f.frame D (x + y) := by
  obtain ⟨d,hd,a,b,c,rfl⟩ := hx
  obtain ⟨e,he,i,j,k,rfl⟩ := hy
  refine ⟨d+e,D.add_mem hd he,join a i,join b j,join c k,?_⟩
  simp only [extra,xor_add,digits_add h.ha,digits_add h.hb,digits_add h.hc]
  ac_rfl

open scoped Classical in
theorem stable_by {p : P} (h : f.Data D) (g : p ∈ isometries D)
    (lift : ∀ z : ℕ, z = f.A ∨ z = f.B ∨ z = f.C →
      ∀ i : I, f.frame D (pull p (digits (load z i)))) :
    Stable (f.frame D) p := by
  rintro x ⟨w,hw,a,b,c,rfl⟩
  simp only [extra,xor_add,map_add]
  exact frame_add h _ _ (contains_D h (((show Carries D D p from g) w).mp hw))
    (frame_add h _ _ (frame_add h _ _ (lift _ (Or.inl rfl) a)
      (lift _ (Or.inr (Or.inl rfl)) b)) (lift _ (Or.inr (Or.inr rfl)) c))

/-- Image of a label under a packed transition table. -/
def step (r : ℕ) (i : I) := idx (load r i)

/-- The transition table encodes the action of the fixed rotation on a word table. -/
abbrev rotates (r z : ℕ) :=
  ∀ i j : I, (load z i).testBit (R j).val = (load z (step r i)).testBit j.val

theorem rotation {r z : ℕ} (h : rotates r z) (n : ℕ) (i : I) :
    pull (R ^ n) (digits (load z i)) = digits (load z ((step r)^[n] i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    change pull R (pull (R ^ n) (digits (load z i))) = _
    rw [ih]
    funext j
    change digits _ (R j) = _
    simp only [digits,h]

/-- Rotation tables for the three supplements and the orbit reduction for the first table. -/
structure Motion (f : Tables) where
  /-- Label transition for the action of the rotation on table `A`. -/
  a : ℕ
  /-- Label transition for the action of the rotation on table `B`. -/
  b : ℕ
  /-- Label transition for the action of the rotation on table `C`. -/
  c : ℕ
  rotA : rotates a f.A
  rotB : rotates b f.B
  rotC : rotates c f.C
  orbitA : ∀ i : I, ∃ n : ℕ, ∃ j : Fin 2, (step a)^[n] i = idx j.val

theorem perm_extra (m : f.Motion) (n : ℕ) (a b c : I) :
    pull (R^n) (digits (f.extra a b c)) =
    digits (f.extra ((step m.a)^[n] a) ((step m.b)^[n] b) ((step m.c)^[n] c)) := by
  simp only [extra,xor_add,map_add,rotation m.rotA,rotation m.rotB,rotation m.rotC]

open scoped Classical in
theorem rotation_stable (g : R ∈ isometries D) (m : f.Motion) : Stable (f.frame D) R := by
  rintro x ⟨w,hw,a,b,c,rfl⟩
  refine ⟨pull R w,((show Carries D D R from g) w).mp hw,
    step m.a a,step m.b b,step m.c c,?_⟩
  rw [map_add]
  apply congrArg (pull R w + ·)
  simpa only [pow_one,Function.iterate_one] using perm_extra m 1 a b c

/-- Extract the eleven-bit index of the proposed nearby codeword. -/
def picked (w : Fin 2 → I → ℕ) (j : Fin 2) (b c : I) := (w j b >>> (11*c.val)) % 2048

/-- Every reduced odd-word case has a proposed codeword within distance seven. -/
abbrev checks (f : Tables) (w : Fin 2 → I → ℕ) :=
  ∀ (j : Fin 2) (b c : I),
    pop (f.code (picked w j b c) ^^^ (1 ^^^ f.extra (idx j.val) b c)) ≤ 7

open scoped Classical in
theorem reduced (h : f.Data D) (g : R ∈ isometries D) (m : f.Motion)
    {wit : Fin 2 → I → ℕ} (hw : f.checks wit)
    (x : W) (hx : f.frame D x) : Close D (unit 0 + x) := by
  obtain ⟨v,hv,a,b,c,rfl⟩ := hx
  rw [← add_assoc,add_comm (unit 0) v,add_assoc]
  apply close_shift _ hv
  obtain ⟨n,j,hj⟩ := m.orbitA a
  apply close_pull (p := R^n) ((isometries D).pow_mem g n)
  have z : pull (R^n) (unit 0) = unit 0 := by simpa only [zero_fixed] using unit_pull (R^n) 0
  rw [map_add,z,perm_extra m,hj]
  set b' := (step m.b)^[n] b
  set c' := (step m.c)^[n] c
  have hp := hw j b' c'
  rw [pop_eq,xor_add,xor_add] at hp
  exact ⟨⟨_,h.inD (picked wit j b' c')⟩,hp⟩

end Tables

end
end LeanPool.ShortBinaryCodes.General.Odd32
