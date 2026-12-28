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

public import LeanPool.ShortBinaryCodes.Min32RankBounds
public import LeanPool.ShortBinaryCodes.Min32RankRealize
public import LeanPool.ShortBinaryCodes.Min32RankRows36
public import LeanPool.ShortBinaryCodes.Min32RankRows37
public import LeanPool.ShortBinaryCodes.Min32RankRows56
public import LeanPool.ShortBinaryCodes.Min32RankRows57
public import LeanPool.ShortBinaryCodes.Min31Example
import Mathlib.LinearAlgebra.Dimension.Free

/-! Sharp minimum-word ranks for all four extremal length-32 classes. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

private theorem of_dimension (C : Space 32) (k : ℕ) (h : k ≤ Module.finrank B C) :
    ∃ D : Space 32, D ≤ C ∧ Module.finrank B D = k := by
  have bound : Module.finrank B (Fin k → B) ≤ Module.finrank B C := by
    simpa only [Module.finrank_fin_fun] using h
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp bound
  let g := C.subtype.comp f
  have inj : Function.Injective g := C.subtype_injective.comp hf
  refine ⟨g.range, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (f x).property
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]

theorem exact_high (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (k : ℕ) (le : k ≤ 10) (high : 8 ≤ k + zeros C) : sharpRank C k k := by
  have eq (D : Space 32) (h : D ≤ C) (r : Module.finrank B D = k) :
      lowRank D = k := by
    exact (rank_at D (sufficient C hw hk D h (by omega))).trans r
  obtain ⟨D,h,r⟩ := of_dimension C k (by omega)
  exact ⟨fun E f t => (eq E f t).ge, D, h, r, eq D h r⟩

private theorem zero_case (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (hz : 0 < zeros C) : sharpRank C 6 5 := by
  have transfer (e : Bool) (h : Equivalent (Mark32.base e) C) : Min31.SixExample C := by
    obtain ⟨p,hp⟩ := h
    apply Min31.Witness.realize (Min31.Witness.checked e) _ (pull p).toLinearMap
    · intro w hw
      exact (hp w).mp hw
    · intro w _
      exact pull_weight p w
  have cert : Min31.SixExample C := by
    obtain ⟨i,hi⟩ := (zeros_pos_iff C).mp hz
    rcases Pin32.classify_zero C hw hk i hi with e|e
    · exact transfer false e.equivalent.symm
    · exact transfer true e.equivalent.symm
  obtain ⟨D,h,r,_,_,_,e,_⟩ := cert
  exact ⟨fun E f s => padded_floor C E hw hz f s, D, h, r, e⟩

private theorem full_case (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (hz : zeros C = 0) : sharpRank C 6 4 ∧ sharpRank C 7 6 := by
  obtain ⟨j,q⟩ := rep_covers C hw hk
  have index : j = 0 ∨ j = 2 := by
    have a := q.zeros
    rw [hz,(rep_spec j).2.2.2] at a
    omega
  have transfer (e : Bool) (eq : Equivalent (Test.model e) C)
      {v u w : ℕ} (h₆ : Test.Checked (Test.model e) false v u w)
      {v' u' w' : ℕ} (h₇ : Test.Checked (Test.model e) true v' u' w') :
      sharpRank C 6 4 ∧ sharpRank C 7 6 := by
    obtain ⟨D,h,r,b⟩ := Test.upper h₆ eq
    obtain ⟨E,g,s,c⟩ := Test.upper h₇ eq
    exact ⟨⟨fun D' h' r' => six_floor C D' hw h' r', D, h, r,
        le_antisymm b (six_floor C D hw h r)⟩,
      ⟨fun E' g' s' => seven_floor C E' hw g' s', E, g, s,
        le_antisymm c (seven_floor C E hw g s)⟩⟩
  rcases index with rfl|rfl
  · exact transfer false q.symm Test.Rows36.checked Test.Rows37.checked
  · exact transfer true q.symm Test.Rows56.checked Test.Rows57.checked

open scoped Classical in
/-- The minimum possible rank of the weight-twelve span for every
subcode dimension from six through ten. -/
theorem rank_profile (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10) :
    sharpRank C 6 (if zeros C = 0 then 4 else 5) ∧
    sharpRank C 7 (if zeros C = 0 then 6 else 7) ∧
    ∀ k : ℕ, 8 ≤ k → k ≤ 10 → sharpRank C k k := by
  refine ⟨?_, ?_, fun k h e => exact_high C hw hk k e (by omega)⟩
  · split
    · rename_i hz
      exact (full_case C hw hk hz).1
    · exact zero_case C hw hk (by omega)
  · split
    · rename_i hz
      exact (full_case C hw hk hz).2
    · exact exact_high C hw hk 7 (by decide) (by omega)

open scoped Classical in
/-- For each prescribed parent, every subcode at or above the threshold
is generated by its minimum words. One dimension below it a counterexample
exists in that same parent. -/
theorem generation_threshold (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10) :
    (∀ D : Space 32, D ≤ C → 8 ≤ Module.finrank B D + zeros C →
      Submodule.span B {w | w ∈ D ∧ wt w = 12} = D) ∧
    ∃ D : Space 32, D ≤ C ∧ Module.finrank B D + zeros C = 7 ∧
      Submodule.span B {w | w ∈ D ∧ wt w = 12} < D := by
  refine ⟨sufficient C hw hk, ?_⟩
  have proper (D : Space 32) (lt : lowRank D < Module.finrank B D) :
      Submodule.span B {w | w ∈ D ∧ wt w = 12} < D := by
    exact lt_of_le_of_ne (Submodule.span_le.mpr fun _ hx => hx.1) fun eq =>
      lt.ne (rank_at D eq)
  by_cases z : zeros C = 0
  · obtain ⟨D,h,r,e⟩ := (full_case C hw hk z).2.2
    exact ⟨D,h,by omega,proper D (by omega)⟩
  · obtain ⟨D,h,r,e⟩ := (zero_case C hw hk (by omega)).2
    have := zeros_le_one _ hw hk
    exact ⟨D,h,by omega,proper D (by omega)⟩

end
end LeanPool.ShortBinaryCodes.General.Min32
