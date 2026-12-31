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

public import LeanPool.ShortBinaryCodes.Fold32Rank
public import LeanPool.ShortBinaryCodes.Fold32Boundary

/-! For even lengths a single unnormalised energy identifies the
dimension and a puncturing to an even code with distinct columns. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
noncomputable section

variable {n : ℕ}

theorem even_energy_iff (C : Space n) (hn : n % 2 = 0) (k : ℕ) :
    energy C = ((n : ℤ) - 1) * 2 ^ k ↔
      Module.finrank (ZMod 2) C = k ∧ ∃ i, IsParity C i ∧ SeparatedOff C i := by
  constructor
  · intro h
    have odd : ((n : ℤ) - 1) % 2 = 1 := by omega
    have dim := rank_of_energy C hn odd h
    exact ⟨dim,(energy_min_iff C).mp (by rw [dim]; exact h)⟩
  · rintro ⟨dim,h⟩
    rw [← dim]
    exact (energy_min_iff C).mpr h

private theorem coeff_eq (a b c d : ℕ) (h : a + d = b + c) :
    (n : ℤ) + 1 + 2 * ((a : ℤ) - c) = (n : ℤ) + 1 + 2 * ((b : ℤ) - d) := by omega

theorem equal_energy_iff (C D : Space n) (hn : n % 2 = 0) :
    energy C = energy D ↔
      Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) D ∧
      pairs C + parityCount D = pairs D + parityCount C := by
  constructor
  · intro h
    rw [energy_eq D] at h
    have dim := rank_of_energy C hn (by omega) h
    rw [energy_eq C,dim] at h
    have eq := mul_right_cancel₀
      (pow_ne_zero (Module.finrank (ZMod 2) D) (by decide : (2 : ℤ) ≠ 0)) h
    exact ⟨dim,by omega⟩
  · rintro ⟨dim,eq⟩
    rw [energy_eq C,energy_eq D,dim,coeff_eq (n := n) _ _ _ _ eq]

end
end LeanPool.ShortBinaryCodes.General.Fold32
