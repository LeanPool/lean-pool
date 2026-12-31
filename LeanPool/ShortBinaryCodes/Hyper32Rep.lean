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

public import LeanPool.ShortBinaryCodes.Hyper32Iso
public import LeanPool.ShortBinaryCodes.Deep32
import Mathlib.Tactic.FinCases

/-! Reduction of all extendible distance-twelve ten-dimensional codes to nine representatives. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

/-- A supercode uses the same 32 labelled positions. -/
def Liftable (C : Space 32) :=
  ∃ D : Space 32, far D ∧ Module.finrank B D = 11 ∧ C ≤ D

/-- An extendible ten-dimensional code of minimum distance at least twelve. -/
def Eligible (C : Space 32) :=
  far C ∧ Module.finrank B C = 10 ∧ Liftable C

theorem of_parent {C D : Space 32} (kc : Module.finrank B C = 10)
    (hd : far D) (kd : Module.finrank B D = 11) (le : C ≤ D) : Eligible C := by
  refine ⟨?_,kc,D,hd,kd,le⟩
  intro x hx
  exact hd ⟨x.val,le x.property⟩
    (fun e => hx (Subtype.ext (congrArg (fun y : D => y.val) e)))

theorem lift_complement (C : Space 32) (h : Allowed C)
    (k : Module.finrank B C = 10) : Eligible C := by
  have he := extension_spec C h k
  exact of_parent k (extended_far _ he.1) he.2 (le_extension C)

open scoped Classical in
theorem of_cut (r : Rows) (hr : Good r) (t : Point) (k : Fin 10) :
    Eligible (cut r t k) ∧ ones ∈ cut r t k := by
  have h := cut_rank r hr t k
  exact ⟨of_parent h.2 (extended_far _ hr.2.1) hr.2.2 h.1,one_cut r t k⟩

open scoped Classical in
theorem model_spec (i : Fin 5) : Eligible (model i) ∧ ones ∈ model i := by
  fin_cases i
  · exact of_cut rows3 good3 first 0
  · exact of_cut rows3 good3 together 0
  · exact of_cut rows5 good5 first 0
  · exact of_cut rows5 good5 together 0
  · exact of_cut rows3 good3 second 5

open scoped Classical in
theorem avoiding (C : Space 32) (h : Eligible C) (ho : ones ∉ C) :
    Allowed C := by
  obtain ⟨y,hy⟩ := (radius_iff_extension C h.1 h.2.1).mpr h.2.2
  exact ((far_iff_flip C h.1 h.2.1 ho y).mp (le_of_eq hy.symm)).1

/-- The four complements followed by the five hyperplanes containing the all-ones word. -/
def family : Fin 4 ⊕ Fin 5 → Space 32 := Sum.elim rep model

theorem valid (i : Fin 4 ⊕ Fin 5) : Eligible (family i) := by
  rcases i with i|i
  · exact lift_complement (rep i) (rep_spec i).2.1 (rep_spec i).2.2.1
  · exact (model_spec i).1

end
end LeanPool.ShortBinaryCodes.General.Hyper32
