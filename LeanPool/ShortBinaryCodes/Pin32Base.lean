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

public import LeanPool.ShortBinaryCodes.Four32
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Puncturing at a marked coordinate, with no support or simplicity hypothesis. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Finset Sharp32
noncomputable section

open scoped Classical in
/-- No word of weight twelve uses the indicated position. -/
def uncovered (C : Space 32) (i : Fin 32) : Prop :=
  ∀ w ∈ C, wt w = 12 → w i = 0

open scoped Classical in
/-- The indicated coordinate gives the parity of every word. -/
def parityAt (C : Space 32) (i : Fin 32) : Prop :=
  ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0

/-- Erase position i, retaining the inherited order on the other positions. -/
def puncture (i : Fin 32) : (Fin 32 → ZMod 2) →ₗ[ZMod 2] (Fin 31 → ZMod 2) where
  toFun w j := w (i.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
/-- Erase the value at i but retain all 32 coordinate labels. -/
def clear (i : Fin 32) : (Fin 32 → ZMod 2) →ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun w j := if j = i then 0 else w j
  map_add' x y := by funext j; by_cases e : j = i <;> simp [e]
  map_smul' c x := by funext j; by_cases e : j = i <;> simp [e]

@[simp] theorem clear_self (i : Fin 32) (w : Fin 32 → ZMod 2) :
    clear i w i = 0 := by simp [clear]

open scoped Classical in
theorem clear_other {i j : Fin 32} (h : j ≠ i) (w : Fin 32 → ZMod 2) :
    clear i w j = w j := by simp [clear,h]

@[simp] theorem puncture_clear (i : Fin 32) (w : Fin 32 → ZMod 2) :
    puncture i (clear i w) = puncture i w := by
  funext j
  exact clear_other (Fin.succAbove_ne i j) w

open scoped Classical in
theorem wt_puncture (i : Fin 32) (w : Fin 32 → ZMod 2) :
    wt w = (if w i = 0 then 0 else 1) + wt (puncture i w) := by
  simp only [wt,card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  apply congrArg₂ Nat.add
  · by_cases e : w i = 0 <;> simp [e]
  · rfl

open scoped Classical in
theorem wt_clear (i : Fin 32) (w : Fin 32 → ZMod 2) :
    wt (clear i w) = wt (puncture i w) := by
  rw [wt_puncture i (clear i w),clear_self,puncture_clear,ite_eq_left rfl,zero_add]

open scoped Classical in
theorem puncture_inj (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (i : Fin 32) : ∀ x ∈ C, ∀ y ∈ C, puncture i x = puncture i y → x = y := by
  intro x hx y hy eq
  by_contra ne
  have h := hd ⟨x-y,C.sub_mem hx hy⟩ (fun e =>
    ne (sub_eq_zero.mp (congrArg (fun a : C => a.val) e)))
  change 12 ≤ wt (x-y) at h
  rw [wt_puncture i,map_sub,eq,sub_self] at h
  have z : wt (0 : Fin 31 → ZMod 2) = 0 := by simp [wt]
  rw [z] at h
  split at h <;> omega

open scoped Classical in
theorem clear_inj (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (i : Fin 32) : ∀ x ∈ C, ∀ y ∈ C, clear i x = clear i y → x = y := by
  intro x hx y hy eq
  apply puncture_inj C hd i x hx y hy
  simpa only [puncture_clear] using congrArg (puncture i) eq

open scoped Classical in
private theorem rank_of_inj {n : ℕ} (C : Space 32)
    (f : (Fin 32 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (inj : ∀ x ∈ C, ∀ y ∈ C, f x = f y → x = y) :
    Module.finrank (ZMod 2) (C.map f) = Module.finrank (ZMod 2) C := by
  have h : Function.Injective (f.comp C.subtype) := by
    intro x y eq
    exact Subtype.ext (inj x.val x.property y.val y.property eq)
  have e := (LinearEquiv.ofInjective _ h).finrank_eq.symm
  rwa [LinearMap.range_comp,Submodule.range_subtype] at e

open scoped Classical in
theorem rank_puncture (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (i : Fin 32) :
    Module.finrank (ZMod 2) (C.map (puncture i)) = Module.finrank (ZMod 2) C :=
  rank_of_inj C _ (puncture_inj C hd i)

open scoped Classical in
theorem rank_clear (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (i : Fin 32) :
    Module.finrank (ZMod 2) (C.map (clear i)) = Module.finrank (ZMod 2) C :=
  rank_of_inj C _ (clear_inj C hd i)

open scoped Classical in
theorem puncture_ne (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (i : Fin 32) {w : Fin 32 → ZMod 2} (hw : w ∈ C) (ne : w ≠ 0) :
    puncture i w ≠ 0 := by
  intro eq
  exact ne (puncture_inj C hd i w hw 0 C.zero_mem (eq.trans (map_zero _).symm))

open scoped Classical in
theorem puncture_iff (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (i : Fin 32) :
    uncovered C i ↔ ∀ x : C.map (puncture i), x ≠ 0 → 12 ≤ wt x.val := by
  constructor
  · intro h x hx
    obtain ⟨w,hw,eq⟩ := x.property
    have ne : w ≠ 0 := by
      intro he
      rw [he,map_zero] at eq
      exact hx (Subtype.ext eq.symm)
    have a : 12 ≤ wt w :=
      hd ⟨w,hw⟩ (fun e => ne (congrArg (fun a : C => a.val) e))
    have b := wt_puncture i w
    rw [← eq]
    by_cases e : w i = 0
    · rw [ite_eq_left e] at b
      omega
    · have n : wt w ≠ 12 := fun t => e (h _ hw t)
      rw [ite_eq_right e] at b
      omega
  · intro h w hw hw12
    have ne : w ≠ 0 := by
      intro e
      simp [e,wt] at hw12
    let x : C.map (puncture i) := ⟨_,w,hw,rfl⟩
    have a : 12 ≤ wt (puncture i w) := h x (fun he =>
      puncture_ne C hd i hw ne (congrArg (fun z : C.map (puncture i) => z.val) he))
    have b := wt_puncture i w
    by_contra hn
    rw [ite_eq_right hn] at b
    omega

open scoped Classical in
theorem deletion_iff (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (i : Fin 32) :
    uncovered C i ↔
      (∀ x : C.map (puncture i), x ≠ 0 → 12 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) (C.map (puncture i)) = 10 := by
  rw [and_iff_left ((rank_puncture C hd i).trans hk)]
  exact puncture_iff C hd i

end
end LeanPool.ShortBinaryCodes.General.Pin32
