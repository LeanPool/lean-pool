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

public import LeanPool.BinaryThreeWeight.DoubleRaw
public import LeanPool.BinaryThreeWeight.ProjectiveClosed
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-! A common translation of columns preserves the squared amplitude.
No support, projectivity, symmetry or weight realization is assumed. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight
namespace Unrestricted.Repeat
open Finset Bias

open scoped Classical in
theorem missing (A : Generator) : ∃ l : Frequency, ∀ i : Position, ∃ x, A x i ≠ l x := by
  let dual : V → Frequency := fun v => {
    toFun := fun x => ∑ i, v i * x i
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro a x
      simp [mul_left_comm,Finset.mul_sum] }
  have inj : Function.Injective dual := by
    intro v w e
    funext i
    have h := DFunLike.congr_fun e (Pi.single i 1)
    simpa [dual,Pi.single_apply] using h
  by_contra! h
  let f (i : Position) : Frequency := (LinearMap.proj i).comp A
  have sur : Function.Surjective f := by
    intro l
    obtain ⟨i,x⟩ := h l
    exact ⟨i,LinearMap.ext x⟩
  let _ : Fintype Frequency := Fintype.ofSurjective f sur
  have c := (Fintype.card_le_of_injective _ inj).trans (Fintype.card_le_of_surjective _ sur)
  rw [card] at c
  norm_num [Position] at c

open scoped Classical in
theorem Square.project {g : V → ℤ} {A : Generator} (h : Square g A) : FiniteInstance := by
  obtain ⟨l,t⟩ := missing A
  have q := h.shifted l
  have lift : Lift g (shift A l) := by
    refine ⟨?_,q.separate,q.eq⟩
    intro i
    obtain ⟨x,ne⟩ := t i
    exact ⟨x,(by decide : ∀ a b : ZMod 2, a ≠ b → a+b ≠ 0) _ _ ne⟩
  exact ⟨g,_,⟨q.zero,q.pm,q.cubic,lift.total,lift.bound⟩,lift⟩

open scoped Classical in
theorem reduction (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) : FiniteInstance := by
  let e : V ≃ₗ[ZMod 2] C := LinearEquiv.ofFinrankEq _ _ (by
    rw [dim,Module.finrank_fin_fun])
  let A : Generator := C.subtype.comp e.toLinearMap
  let g (x : V) := phase (e x)
  have sq : ∀ x, (amplitude A x)^2 = 32 - 32*g x + if x = 0 then 2304 else 0 := by
    · intro x
      rw [amp]
      change (48 - 2 * (weight (e x).val : ℤ))^2 =
        32 - 32 * phase (e x) + if x = 0 then 2304 else 0
      by_cases z : x = 0
      · subst x; norm_num [phase,weight,hammingNorm]
      have ne : e x ≠ 0 := fun t => z (e.injective (t.trans (map_zero e).symm))
      rcases hw _ ne with w|w|w <;> norm_num [phase,z,w]
  refine Square.project (g := g) (A := A) ⟨?_,fun x => phase_pm _,?_,sq⟩
  · simp [g,phase,weight,hammingNorm]
  intro u v
  refine ⟨fun x => polar (e u) (e v) (e x),?_,?_,?_⟩
  · intro x; dsimp only [polar]; split <;> simp
  · intro x y
    simp only [map_add,polar_add]
  · intro x
    have eq (z : V) : diff g u z = q (e u) (e z) := by simp only [diff,q,g,map_add]
    change diff g u x * diff g u (x+v) = diff g u 0 * diff g u (0+v) * polar (e u) (e v) (e x)
    simp only [eq,map_add,map_zero,zero_add]
    rw [difference hw]
    unfold q
    simp [phase,weight,hammingNorm]

end Unrestricted.Repeat

open scoped Classical in
theorem arbitrary_dimension_bound (C : Code) (hw : AllowedWeights C) :
    Module.finrank (ZMod 2) C ≤ 8 := by
  have le := dimension_le_nine C hw
  have ne : Module.finrank (ZMod 2) C ≠ 9 := fun d =>
    Unrestricted.no_finite_instance (Unrestricted.Repeat.reduction C d hw)
  omega

theorem maximum_arbitrary_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,w,d⟩
  rintro _ ⟨C,w,rfl⟩
  exact arbitrary_dimension_bound C w

theorem maximum_arbitrary_three :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,w,Example8.realizes,d⟩
  rintro _ ⟨C,w,_,rfl⟩
  exact arbitrary_dimension_bound C w

end LeanPool.BinaryThreeWeight
