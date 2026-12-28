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

public import LeanPool.ShortBinaryCodes.Hyper32Rep
public import LeanPool.ShortBinaryCodes.Hit32
public import LeanPool.ShortBinaryCodes.Hyper32Sample0
public import LeanPool.ShortBinaryCodes.Hyper32Sample1
public import LeanPool.ShortBinaryCodes.Hyper32Sample2
public import LeanPool.ShortBinaryCodes.Hyper32Sample3
public import LeanPool.ShortBinaryCodes.Hyper32Sample4
import Mathlib.Tactic.FinCases

/-! The four-point statistic distinguishes the nine candidates. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

open Hit32 (transversals invariant)

/-- Map a catalogue index to its complement or hyperplane index. -/
def slot : Fin 9 → Fin 4 ⊕ Fin 5 :=
  ![.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4]

/-- The representative in the specified slot of the nine-class catalogue. -/
def nine (i : Fin 9) : Space 32 := family (slot i)

/-- Four-set transversal counts in the order of the nine representatives. -/
def score : Fin 9 → ℕ := ![230,930,305,1085,270,240,390,280,160]

theorem nine_score (i : Fin 9) : transversals (nine i) = score i := by
  fin_cases i
  · exact Hit32.Check0.answer
  · exact Hit32.Check1.answer
  · exact Hit32.Check2.answer
  · exact Hit32.Check3.answer
  · exact Sample0.answer
  · exact Sample1.answer
  · exact Sample2.answer
  · exact Sample3.answer
  · exact Sample4.answer

theorem score_injective : Function.Injective score :=
  fun {i j} => (show ∀ a b : Fin 9, score a = score b → a = b by decide +kernel) i j

theorem nine_unique (i j : Fin 9) (h : Equivalent (nine i) (nine j)) : i = j := by
  apply score_injective
  rw [← nine_score,← nine_score]
  exact invariant h

theorem model_distinct (i j : Fin 5) (h : Equivalent (model i) (model j)) : i = j := by
  let embed : Fin 5 → Fin 9 := ![4,5,6,7,8]
  have e (k : Fin 5) : nine (embed k) = model k := by fin_cases k <;> rfl
  have g : embed i = embed j := nine_unique _ _ (by rwa [e,e])
  exact (show ∀ a b : Fin 5, embed a = embed b → a = b by
    unfold embed; decide +kernel) i j g

end
end LeanPool.ShortBinaryCodes.General.Hyper32
