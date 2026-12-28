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

public import LeanPool.ShortBinaryCodes.Rebuild32Count
public import LeanPool.ShortBinaryCodes.Rebuild32Number
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check30
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check31
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check32
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check33
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check34
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check35
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check36
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check37
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check38
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check39
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check50
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check51
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check52
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check53
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check54
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check55
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check56
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check57
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check58
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check59

/-! A single four-point statistic recognizes all nineteen minimum-support
families up to a permutation of the positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
noncomputable section

open Mark32

open scoped Classical in
/-- Four-set incidence count indexed by the base and the inserted column. -/
def value (x : Idx) : ℕ :=
  if x.1 then ![310,10615,10050,4655,10474,9430,10277,9356,9398,10311] x.2
  else ![155,10240,10050,4285,10114,9493,10289,9417,9451,10264] x.2

theorem at_rep (x : Idx) : statistic (Mark32.rep x) = value x := by
  obtain ⟨e,i⟩ := x
  cases e <;> fin_cases i
  · exact (compute (valid (false,0)).2.1 Check30.words Check30.matches_mask).trans
      Check30.answer
  · exact (compute (valid (false,1)).2.1 Check31.words Check31.matches_mask).trans
      Check31.answer
  · exact (compute (valid (false,2)).2.1 Check32.words Check32.matches_mask).trans
      Check32.answer
  · exact (compute (valid (false,3)).2.1 Check33.words Check33.matches_mask).trans
      Check33.answer
  · exact (compute (valid (false,4)).2.1 Check34.words Check34.matches_mask).trans
      Check34.answer
  · exact (compute (valid (false,5)).2.1 Check35.words Check35.matches_mask).trans
      Check35.answer
  · exact (compute (valid (false,6)).2.1 Check36.words Check36.matches_mask).trans
      Check36.answer
  · exact (compute (valid (false,7)).2.1 Check37.words Check37.matches_mask).trans
      Check37.answer
  · exact (compute (valid (false,8)).2.1 Check38.words Check38.matches_mask).trans
      Check38.answer
  · exact (compute (valid (false,9)).2.1 Check39.words Check39.matches_mask).trans
      Check39.answer
  · exact (compute (valid (true,0)).2.1 Check50.words Check50.matches_mask).trans
      Check50.answer
  · exact (compute (valid (true,1)).2.1 Check51.words Check51.matches_mask).trans
      Check51.answer
  · exact (compute (valid (true,2)).2.1 Check52.words Check52.matches_mask).trans
      Check52.answer
  · exact (compute (valid (true,3)).2.1 Check53.words Check53.matches_mask).trans
      Check53.answer
  · exact (compute (valid (true,4)).2.1 Check54.words Check54.matches_mask).trans
      Check54.answer
  · exact (compute (valid (true,5)).2.1 Check55.words Check55.matches_mask).trans
      Check55.answer
  · exact (compute (valid (true,6)).2.1 Check56.words Check56.matches_mask).trans
      Check56.answer
  · exact (compute (valid (true,7)).2.1 Check57.words Check57.matches_mask).trans
      Check57.answer
  · exact (compute (valid (true,8)).2.1 Check58.words Check58.matches_mask).trans
      Check58.answer
  · exact (compute (valid (true,9)).2.1 Check59.words Check59.matches_mask).trans
      Check59.answer

theorem lookup {C : Space 32} (x : Idx) (e : Equivalent C (Mark32.rep x)) :
    statistic C = value x := (invariant (Diagram.same e)).trans (at_rep x)

theorem complete {C E : Space 32} (c : Family C) (e : Family E) :
    Diagram C E ↔ statistic C = statistic E := by
  refine ⟨invariant,fun h => ?_⟩
  obtain ⟨x,f⟩ := Mark32.covers _ c
  obtain ⟨y,g⟩ := Mark32.covers _ e
  rw [lookup x f,lookup y g] at h
  have t := (by decide +kernel : ∀ i j : Idx,
    value i = value j → i = j ∨ i.2 = 2 ∧ j.2 = 2) x y h
  exact (Diagram.same f).trans (((diagram_iff x y).mpr t).trans (Diagram.same g.symm))

theorem exceptional {C : Space 32} (c : Family C) :
    (∃ E, Family E ∧ low C = low E ∧ ¬ Equivalent C E) ↔ statistic C = 10050 := by
  obtain ⟨x,f⟩ := Mark32.covers _ c
  rw [alt_not_equiv x f,lookup x f]
  exact (by decide +kernel : ∀ i : Idx, i.2 = 2 ↔ value i = 10050) x

end
end LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
