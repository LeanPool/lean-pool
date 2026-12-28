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

public import LeanPool.BinaryThreeWeight.QuadProject
public import LeanPool.BinaryThreeWeight.QuadCatalogue

/-! The projection filter runs on the kernel-checked list of 131 layers. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset Anchor

/-- Combined catalogue for first positive values 1 through 8. -/
def series0 := anchorList1 ++ anchorList2 ++ anchorList3 ++
  anchorList4 ++ anchorList5 ++ anchorList6 ++ anchorList7 ++ anchorList8
theorem quad_trial0 : series0.all listTrial = true := by decide +kernel
/-- Combined catalogue for first positive values 9 through 16. -/
def series1 := anchorList9 ++ anchorList10 ++ anchorList11 ++
  anchorList12 ++ anchorList13 ++ anchorList14 ++ anchorList15 ++ anchorList16
-- Check each first positive value independently, then join the original series.
private theorem trialAt9 : anchorList9.all listTrial = true := by decide +kernel
private theorem trialAt10 : anchorList10.all listTrial = true := by decide +kernel
private theorem trialAt11 : anchorList11.all listTrial = true := by decide +kernel
private theorem trialAt12 : anchorList12.all listTrial = true := by decide +kernel
private theorem trialAt13 : anchorList13.all listTrial = true := by decide +kernel
private theorem trialAt14 : anchorList14.all listTrial = true := by decide +kernel
private theorem trialAt15 : anchorList15.all listTrial = true := by decide +kernel
private theorem trialAt16 : anchorList16.all listTrial = true := rfl

theorem quad_trial1 : series1.all listTrial = true := by
  simp only [series1, List.all_append, trialAt9, trialAt10, trialAt11, trialAt12, trialAt13,
    trialAt14, trialAt15, trialAt16, Bool.and_self]
/-- Combined catalogue for first positive values 17 through 24. -/
def series2 := anchorList17 ++ anchorList18 ++ anchorList19 ++
  anchorList20 ++ anchorList21 ++ anchorList22 ++ anchorList23 ++ anchorList24
theorem quad_trial2 : series2.all listTrial = true := by decide +kernel
/-- Combined catalogue for first positive values 25 through 32. -/
def series3 := anchorList25 ++ anchorList26 ++ anchorList27 ++
  anchorList28 ++ anchorList29 ++ anchorList30 ++ anchorList31 ++ anchorList32
theorem quad_trial3 : series3.all listTrial = true := by decide +kernel
/-- Combined catalogue for first positive values 33 through 40. -/
def series4 := anchorList33 ++ anchorList34 ++ anchorList35 ++
  anchorList36 ++ anchorList37 ++ anchorList38 ++ anchorList39 ++ anchorList40
theorem quad_trial4 : series4.all listTrial = true := by decide +kernel
/-- Combined catalogue for first positive values 41 through 48. -/
def series5 := anchorList41 ++ anchorList42 ++ anchorList43 ++
  anchorList44 ++ anchorList45 ++ anchorList46 ++ anchorList47 ++ anchorList48
theorem quad_trial5 : series5.all listTrial = true := by decide +kernel
/-- Combined catalogue for first positive values 49 through 56. -/
def series6 := anchorList49 ++ anchorList50 ++ anchorList51 ++
  anchorList52 ++ anchorList53 ++ anchorList54 ++ anchorList55 ++ anchorList56
theorem quad_trial6 : series6.all listTrial = true := by decide +kernel
/-- Combined catalogue for first positive values 57 through 63. -/
def series7 := anchorList57 ++ anchorList58 ++ anchorList59 ++
  anchorList60 ++ anchorList61 ++ anchorList62 ++ anchorList63
theorem quad_trial7 : series7.all listTrial = true := by decide +kernel
theorem trials : catalogue.all listTrial = true := by
  have e : catalogue =
      series0 ++ series1 ++ series2 ++ series3 ++ series4 ++ series5 ++ series6 ++ series7 := by
    simp only [catalogue,series0,series1,series2,series3,series4,series5,series6,series7,
        List.append_assoc]
  rw [e]
  simp only [List.all_append,quad_trial0,quad_trial1,quad_trial2,quad_trial3,quad_trial4,
      quad_trial5,quad_trial6,quad_trial7,Bool.and_self]

open scoped Classical in
theorem project_quad {P : Prefix} (c : Candidate 1 P)
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → score P ≤ score (g.act a P)) :
    ∃ v ∈ quadCharts, (P 0).image value = v.1.toFinset ∧ Represents P v.2 := by
  obtain ⟨L,mem,im⟩ := catalogue_covers c mn
  obtain ⟨w,k,e⟩ := listTrial_sound c im (List.all_eq_true.mp trials _ mem)
  exact ⟨_,k,im,e⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
