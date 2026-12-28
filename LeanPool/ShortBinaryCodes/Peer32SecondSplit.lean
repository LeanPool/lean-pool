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

public import LeanPool.ShortBinaryCodes.Peer32OverlapCount

/-! Universal 310+310 split and failure of distance regularity at radius two. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Sharp32 Layer
noncomputable section

theorem overlap_equiv (f : Equiv.Perm (Space 32))
    (h : ∀ X Y, Across X Y ↔ Across (f X) (f Y)) (D E : Space 32) :
    overlap D E = overlap (f D) (f E) :=
  Nat.card_congr (Equiv.subtypeEquiv f (fun K => and_congr (h D K) (h E K)))

theorem second_split (D : Space 32) (d : Optimal D) :
    Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 1} = 310 ∧
    Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 2} = 310 ∧
    ∀ E, Shell 2 D E → overlap D E = 1 ∨ overlap D E = 2 := by
  obtain ⟨f,e,h⟩ := homogeneous D D3 d opt3
  have sh (E) : Shell 2 D E ↔ Shell 2 D3 (f E) := by
    rw [← e]
    exact and_congr (Walk.through f h)
      (forall_congr' (fun _ => imp_congr (Walk.through f h) Iff.rfl))
  have ov (E) : overlap D E = overlap D3 (f E) := by
    rw [← e]
    exact overlap_equiv f h D E
  have c (k : ℕ) : Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = k} =
      Nat.card {E : Space 32 // Shell 2 D3 E ∧ overlap D3 E = k} :=
    Nat.card_congr (Equiv.subtypeEquiv f (fun E => and_congr (sh E)
      (by rw [ov E])))
  refine ⟨(c 1).trans first_half,(c 2).trans second_half,fun E g => ?_⟩
  rw [ov]
  exact (pair_shell.mp ((sh E).mp g)).imp one_of_pair two_of_pair

theorem unequal_intersections (D : Space 32) (d : Optimal D) :
    ¬ ∃ m : ℕ, ∀ E, Shell 2 D E → overlap D E = m := by
  rintro ⟨m,h⟩
  obtain ⟨a,b,_⟩ := second_split D d
  have aa : 0 < Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 1} := by omega
  have bb : 0 < Nat.card {E : Space 32 // Shell 2 D E ∧ overlap D E = 2} := by omega
  obtain ⟨⟨X,p,q⟩⟩ := (Nat.card_pos_iff.mp aa).1
  obtain ⟨⟨Y,r,s⟩⟩ := (Nat.card_pos_iff.mp bb).1
  have hx := h X p
  have hy := h Y r
  omega

end
end LeanPool.ShortBinaryCodes.General.Peer32
