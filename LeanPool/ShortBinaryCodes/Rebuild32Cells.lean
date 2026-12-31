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

public import LeanPool.ShortBinaryCodes.Rebuild32Tally
public import LeanPool.ShortBinaryCodes.Rebuild32Invariant

/-! All 1024 bit positions represent different actual codewords. A counted
coordinate set is contained in exactly two of the minimum supports. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
noncomputable section

open Odd32 (pop pop_eq digits)
open Hit32 (cell bits)

/-- Decode a word from its two five-bit coefficient blocks. -/
def decode (l q t : ℕ) := digits (bits l q (idx (t / 32)) (idx t))

theorem unpack {t : ℕ} (h : t < 1024) :
    cell (idx (t/32)) (idx t) = t := by
  simp only [cell,idx]
  omega

theorem use_cell (a b : I) (l q : ℕ) :
    decode l q (cell a b) = digits (bits l q a b) := by
  have e : idx (cell a b / 32) = a := by ext; simp only [idx,cell]; omega
  have r : idx (cell a b) = b := by ext; simp only [idx,cell]; omega
  rw [decode,e,r]

open scoped Classical in
/-- The two coefficient blocks generate exactly the words of the specified code. -/
def Words (C : Space 32) (l q : ℕ) :=
  ∀ x : W, x ∈ C ↔ ∃ a b : I, x = digits (bits l q a b)

variable {C : Space 32} {m : I → ℕ} {l q : ℕ}

open scoped Classical in
theorem decoded_mem (h : Words C l q) (t : ℕ) : decode l q t ∈ C :=
  (h _).mpr ⟨_,_,rfl⟩

open scoped Classical in
theorem decode_all (h : Words C l q) (w : W) (hw : w ∈ C) :
    ∃ t : ℕ, t < 1024 ∧ decode l q t = w := by
  obtain ⟨a,b,rfl⟩ := (h _).mp hw
  exact ⟨cell a b,by unfold cell; omega,use_cell a b l q⟩

open scoped Classical in
theorem distinct_bits (h : Words C l q) (k : Module.finrank (ZMod 2) C = 10)
    {a b : ℕ} (ha : a < 1024) (hb : b < 1024) (e : decode l q a = decode l q b) :
    a = b := by
  let f : Fin 1024 → C := fun i => ⟨_,decoded_mem h i.val⟩
  have t : Function.Surjective f := by
    rintro ⟨w,r⟩
    obtain ⟨u,v,z⟩ := decode_all h w r
    exact ⟨⟨u,v⟩,Subtype.ext z⟩
  let : Fintype C := Fintype.ofFinite _
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨t,by rw [Fintype.card_fin,Module.card_eq_pow_finrank (K := ZMod 2),k,ZMod.card]; decide⟩
  have eq : (⟨a,ha⟩ : Fin 1024) = ⟨b,hb⟩ := bij.1 (Subtype.ext e)
  exact congrArg Fin.val eq

open scoped Classical in
/-- The index is within the mask and passes all selected coordinate checks. -/
def active (m : I → ℕ) (s : Finset I) (t : ℕ) :=
  (2 ^ 1024 - 1 : ℕ).testBit t = true ∧ ∀ i ∈ s, (m i).testBit t = true

open scoped Classical in
/-- The word has weight twelve in this code and contains all selected positions. -/
def target (C : Space 32) (s : Finset I) (w : W) :=
  w ∈ low C ∧ ∀ i ∈ s, w i ≠ 0

open scoped Classical in
theorem test (b : bitSpec m l q) (t : ℕ) (r : t < 1024) (i : I) :
    (m i).testBit t = true ↔ wt (decode l q t) = 12 ∧ decode l q t i ≠ 0 := by
  have e := b (idx (t/32)) (idx t) i
  rw [unpack r,pop_eq] at e
  rw [e]
  simp [decode,digits]

open scoped Classical in
theorem active_iff (w : Words C l q) (b : bitSpec m l q) (s : Finset I) (hs : s.Nonempty)
    (t : ℕ) : active m s t ↔ t < 1024 ∧ target C s (decode l q t) := by
  rw [active,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  constructor
  · rintro ⟨r,f⟩
    obtain ⟨i,hi⟩ := hs
    exact ⟨r,⟨decoded_mem w _,((test b _ r _).mp (f i hi)).1⟩,
      fun j hj => ((test b _ r _).mp (f j hj)).2⟩
  rintro ⟨r,⟨_,v⟩,u⟩
  exact ⟨r,fun i hi => (test b _ r _).mpr ⟨v,u i hi⟩⟩

end
end LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
