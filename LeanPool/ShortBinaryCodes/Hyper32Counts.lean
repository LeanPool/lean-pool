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

public import LeanPool.ShortBinaryCodes.Hyper32Class
public import LeanPool.ShortBinaryCodes.Hyper32MassLayer
import Mathlib.Tactic.FinCases

/-! Stabilizers, labelled extension counts and the deepest cosets of the nine classes. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

open Group32 (order order_congr card3 card5 complement_automorphisms)
open Hit32 (transversals invariant)

theorem in_three :
    parentsIn D3 (model 0) = 1 ∧ parentsIn D3 (model 1) = 2 ∧ parentsIn D3 (model 4) = 1 :=
  three_parents _ _ _ _ card3
    (member_cut rows3 good3 first 0) (member_cut rows3 good3 together 0)
    (member_cut rows3 good3 second 5) census3.2

theorem in_five :
    parentsIn D5 (model 2) = 1 ∧ parentsIn D5 (model 3) = 2 ∧ parentsIn D5 (model 4) = 1 := by
  have h := census5.2
  change order (model 2) = 10 ∧ order (model 3) = 20 ∧ order (cut rows3 second 5) = 160 ∧
    orbitSize D5 (model 2) = 496 ∧ orbitSize D5 (model 3) = 496 ∧
    orbitSize D5 (cut rows3 second 5) = 31 at h
  rw [← order_congr shared,← orbit_congr (Equivalent.refl D5) shared] at h
  have e := three_parents _ _ _ _ card5
    (member_cut rows5 good5 first 0) (member_cut rows5 good5 together 0)
    (member_cut rows5 good5 second 5) h
  rw [parents_congr (Equivalent.refl _) shared] at e
  exact e

open scoped Classical in
private theorem absent3 (i : Fin 5) (a : i ≠ 0) (b : i ≠ 1) (c : i ≠ 4) :
    parentsIn D3 (model i) = 0 := by
  apply (parents_zero_iff _ _ (model_spec i).1.2.1 (model_spec i).2).mpr
  rintro E ⟨le,k,one⟩ he
  rcases cover3 E ⟨le,k,one⟩ with e|e|e
  · exact separate i 0 a (he.symm.trans e)
  · exact separate i 1 b (he.symm.trans e)
  · exact separate i 4 c (he.symm.trans e)

open scoped Classical in
private theorem absent5 (i : Fin 5) (a : i ≠ 2) (b : i ≠ 3) (c : i ≠ 4) :
    parentsIn D5 (model i) = 0 := by
  apply (parents_zero_iff _ _ (model_spec i).1.2.1 (model_spec i).2).mpr
  rintro E ⟨le,k,one⟩ he
  rcases cover5 E ⟨le,k,one⟩ with e|e|e
  · exact separate i 2 a (he.symm.trans e)
  · exact separate i 3 b (he.symm.trans e)
  · exact separate i 4 c (he.symm.trans e)

/-- Orders of the coordinate automorphism groups of the nine representatives. -/
def sizes : Fin 9 → ℕ := ![5,155,5,155,10,20,10,20,160]
/-- Numbers of labelled parents containing each of the nine representatives. -/
def degrees : Fin 9 → ℕ := ![1,1,1,1,1,2,1,2,2]

theorem self_order (i : Fin 5) : order (model i) = limits i := by
  fin_cases i
  · exact census3.2.1
  · exact census3.2.2.1
  · exact census5.2.1
  · exact census5.2.2.1
  · exact census3.2.2.2.1

open scoped Classical in
theorem complement_entry (i : Fin 4) : order (rep i) =
    (if i.val % 2 = 0 then 5 else 155) ∧ parentCount (rep i) = 1 := by
  have h := (rep_spec i).2
  exact ⟨by rw [complement_automorphisms _ h.1 h.2.1,h.2.2],parent_unique _ h.1 h.2.1⟩

theorem self_degree (i : Fin 5) : parentCount (model i) = ![1,2,1,2,2] i := by
  rw [parent_sum]
  fin_cases i
  · exact congrArg₂ Nat.add (in_three.1) (absent5 0 (by decide) (by decide) (by decide))
  · exact congrArg₂ Nat.add (in_three.2.1) (absent5 1 (by decide) (by decide) (by decide))
  · exact congrArg₂ Nat.add (absent3 2 (by decide) (by decide) (by decide)) (in_five.1)
  · exact congrArg₂ Nat.add (absent3 3 (by decide) (by decide) (by decide)) (in_five.2.1)
  · exact congrArg₂ Nat.add (in_three.2.2) (in_five.2.2)

theorem entry (i : Fin 9) : order (nine i) = sizes i ∧ parentCount (nine i) = degrees i := by
  fin_cases i
  · exact complement_entry 0
  · exact complement_entry 1
  · exact complement_entry 2
  · exact complement_entry 3
  · exact ⟨self_order 0,self_degree 0⟩
  · exact ⟨self_order 1,self_degree 1⟩
  · exact ⟨self_order 2,self_degree 2⟩
  · exact ⟨self_order 3,self_degree 3⟩
  · exact ⟨self_order 4,self_degree 4⟩

theorem read_row (C : Space 32) (hc : Eligible C) (i : Fin 9)
    (ht : transversals C = score i) :
    order C = sizes i ∧ parentCount C = degrees i ∧
      Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = degrees i ∧
      Nat.card {y : W // layer C y 12} = degrees i * 1024 := by
  have eq := (classified C hc i).mpr ht
  obtain ⟨a,b⟩ := layer_twelve C hc.1 hc.2.1
  have n := (parentCount_congr eq).trans (entry i).2
  exact ⟨(order_congr eq).trans (entry i).1,n,a.trans n,b.trans (congrArg (· * 1024) n)⟩

end
end LeanPool.ShortBinaryCodes.General.Hyper32
