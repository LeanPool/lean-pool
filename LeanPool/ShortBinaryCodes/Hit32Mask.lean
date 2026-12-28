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

public import LeanPool.ShortBinaryCodes.Hit32Words

/-! A verified bit mask for the weight-20 words missed at each coordinate. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hit32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Odd32 (I idx load digits xor_add join addTable digits_add pop pop_eq)
open Sharp32.Orbit32

/-- A set bit in the mask at i records an encoded word of weight 20 that vanishes at i. -/
abbrev bitSpec (m : I → ℕ) (l q : ℕ) :=
  ∀ a b i : I, (m i).testBit (cell a b) =
    (decide (pop (bits l q a b) = 20) && !(bits l q a b).testBit i.val)

theorem correct_bit {m : I → ℕ} {l q : ℕ} (h : bitSpec m l q) (a b i : I) :
    (m i).testBit (cell a b) = true ↔
    wt (digits (bits l q a b)) = 20 ∧ digits (bits l q a b) i = 0 := by
  rw [h,pop_eq]
  simp [digits]

private theorem unpack {t : ℕ} (ht : t < 1024) : ∃ a b : I, t = cell a b := by
  exact ⟨⟨t/32,by omega⟩,idx t,by simp only [cell,idx]; omega⟩

open scoped Classical in
theorem correct_mask {C : Space 32} {m : I → ℕ} {l q : ℕ}
    (span : ∀ x : W, x ∈ C ↔ ∃ a b : I, x = digits (bits l q a b))
    (h : bitSpec m l q) (s : Finset I) (hs : s.Nonempty) :
    hits C s ↔ covered m (2 ^ 1024 - 1) s := by
  constructor
  · intro hh t ht
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at ht
    obtain ⟨a,b,rfl⟩ := unpack ht
    have hm := (span _).mpr ⟨a,b,rfl⟩
    have out (i : I) (hi : i ∈ s) (hn : ¬ (wt (digits (bits l q a b)) = 20 ∧
        digits (bits l q a b) i = 0)) : ∃ j ∈ s, (m j).testBit (cell a b) = false :=
      ⟨i,hi,Bool.eq_false_iff.mpr (mt (correct_bit h a b i).mp hn)⟩
    by_cases hw : wt (digits (bits l q a b)) = 20
    · obtain ⟨i,hi,hn⟩ := hh ⟨_,hm⟩ hw
      exact out i hi fun e => hn e.2
    · obtain ⟨i,hi⟩ := hs
      exact out i hi fun e => hw e.1
  · rintro hh ⟨x,hx⟩ hw
    obtain ⟨a,b,rfl⟩ := (span x).mp hx
    obtain ⟨i,hi,hn⟩ := hh (cell a b)
      (by rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; unfold cell; omega)
    refine ⟨i,hi,?_⟩
    intro he
    have := (correct_bit h a b i).mpr ⟨hw,he⟩
    simp [this] at hn

open scoped Classical in
theorem compute {C : Space 32} {m : I → ℕ} {l q : ℕ}
    (span : ∀ x : W, x ∈ C ↔ ∃ a b : I, x = digits (bits l q a b))
    (h : bitSpec m l q) : transversals C = tally m 32 4 (2 ^ 1024 - 1) := by
  have hh : positions 32 = univ := by ext; simp [positions]
  rw [tally_eq m 32 le_rfl,hh,transversals]
  congr 1
  apply filter_congr
  intro s hs
  apply correct_mask span h
  exact card_pos.mp (by rw [(mem_powersetCard.mp hs).2]; decide)

end
end LeanPool.ShortBinaryCodes.General.Hit32
