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

public import LeanPool.ShortBinaryCodes.Fold32Moment
import Mathlib.Tactic.Ring

/-! At even length the unnormalised energy determines the dimension. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
noncomputable section

private theorem not_higher {a b : ℤ} {k l : ℕ} (ha : a % 2 = 1)
    (h : a * 2 ^ k = b * 2 ^ l) : ¬k < l := by
  intro lt
  obtain ⟨s,hs⟩ : ∃ s, l = k + s + 1 := ⟨l - (k+1), by omega⟩
  have eq : a * 2 ^ k = (2 * (b * 2 ^ s)) * 2 ^ k := by
    rw [h,hs,pow_succ,pow_add]
    ring
  have cancel := mul_right_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0)) eq
  omega

theorem rank_of_energy {n k : ℕ} (C : Space n) (hn : n % 2 = 0)
    {a : ℤ} (ha : a % 2 = 1) (h : energy C = a * 2 ^ k) :
    Module.finrank (ZMod 2) C = k := by
  rw [energy_eq] at h
  have odd : ((n : ℤ) + 1 + 2 * ((pairs C : ℤ) - parityCount C)) % 2 = 1 := by omega
  have lower := not_higher odd h
  have upper := not_higher ha h.symm
  omega

theorem rank32 (C : Space 32) (h : energy C = 31744) :
    Module.finrank (ZMod 2) C = 10 :=
  rank_of_energy C (by decide) (a := 31) (by decide) (by rw [h]; decide)

end
end LeanPool.ShortBinaryCodes.General.Fold32
