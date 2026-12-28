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

public import LeanPool.ShortBinaryCodes.Tail32Bijection

/-! Endpoint sets and their full cardinalities, with no chosen mark in
the statement. The local tail condition is the only additional premise. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32 Mass32
noncomputable section

open scoped Classical in
theorem uncovered_card_congr {C E : Space 32} (g : Equivalent C E) :
    Nat.card {i : Fin 32 // uncovered C i} =
      Nat.card {i : Fin 32 // uncovered E i} := by
  obtain ⟨p,hp⟩ := g
  have step (j : Fin 32) : uncovered E j ↔ uncovered C (p j) := by
    constructor
    · intro h w hw tw
      exact h _ ((hp w).mp hw) ((pull_weight p w).trans tw)
    · intro h w hw tw
      let v := (pull p).symm w
      have t : pull p v = w := (pull p).apply_symm_apply _
      have hv : v ∈ C := (hp v).mpr (by change pull p v ∈ E; rwa [t])
      have wt' : wt v = 12 := by rw [← pull_weight p v,t,tw]
      rw [← t]
      exact h v hv wt'
  exact (Nat.card_congr (Equiv.subtypeEquiv p step)).symm

open scoped Classical in
theorem number_uncovered (C : Space 32) (h : Family C) :
    Nat.card {i : Fin 32 // uncovered C i} = if Repeated C then 2 else 1 := by
  obtain ⟨j,g⟩ := covers C h
  rw [uncovered_card_congr g,Mark32.rep,model_uncovered]
  simp only [(kind j C g).2.1]

open scoped Classical in
theorem repeated_nonzero (C : Space 32) (h : Family C) (hr : Repeated C) : ¬ZeroCol C := by
  obtain ⟨j,g⟩ := covers C h
  have a := (kind j C g).2.1.mp hr
  intro z
  have b := (kind j C g).1.mp z
  exact (by decide : (3 : Tag) ≠ 0) (a.symm.trans b)

open scoped Classical in
theorem projective_centers (C : Space 32) (h : Family C) (t : Tail C) (hp : Projective C) :
    Nat.card {y : W // distance C y = 11} = 2 * 1024 := by
  obtain ⟨nz,nr⟩ := (projective_iff C).mp hp
  rw [eleven_card C h t nz,number_uncovered C h,ite_eq_right nr]

open scoped Classical in
theorem repeated_centers (C : Space 32) (h : Family C) (t : Tail C) (hr : Repeated C) :
    Nat.card {y : W // distance C y = 11} = 3 * 1024 := by
  rw [eleven_card C h t (repeated_nonzero C h hr),number_uncovered C h,ite_eq_left hr]

open scoped Classical in
theorem farthest_iff (C : Space 32) (h : Family C) (t : Tail C) (y : W) :
    distance C y = distance C ones ↔ y + ones ∈ C ∨
      (¬ZeroCol C ∧ ∃ i : Fin 32, uncovered C i ∧ y + ones + unit i ∈ C) := by
  rw [(radius C h).2]
  by_cases z : ZeroCol C
  · rw [ite_eq_left z,distance_eq_twelve_iff C h z]
    simp only [z,not_true_eq_false,false_and,or_false]
  · rw [ite_eq_right z,distance_eq_eleven_iff C h t z,and_iff_right z]

open scoped Classical in
theorem farthest_card (C : Space 32) (h : Family C) (t : Tail C) :
    Nat.card {y : W // distance C y = distance C ones} =
      (if ZeroCol C then 1 else if Repeated C then 3 else 2) * 1024 := by
  rw [(radius C h).2]
  by_cases z : ZeroCol C
  · rw [ite_eq_left z,ite_eq_left z,zero_centers C h z,one_mul]
  · rw [ite_eq_right z,ite_eq_right z]
    by_cases r : Repeated C
    · rw [ite_eq_left r]
      exact repeated_centers C h t r
    · rw [ite_eq_right r]
      exact projective_centers C h t ((projective_iff C).mpr ⟨z,r⟩)

end
end LeanPool.ShortBinaryCodes.General.Bisect32
