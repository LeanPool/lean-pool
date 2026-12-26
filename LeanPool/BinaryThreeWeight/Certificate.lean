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

public import LeanPool.BinaryThreeWeight.NormalForm
public import LeanPool.BinaryThreeWeight.Radical
import all LeanPool.BinaryThreeWeight.Moments
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Specification of the two remaining finite checks. Neither is assumed
as an axiom. The middle step, from affine coverage to a single *linear*
normal form, and the transfer back to codes are proved here. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

/-- A linear automorphism of the nine-dimensional binary space. -/
abbrev Change := V ≃ₗ[ZMod 2] V

/-- After an affine change of variables, `g` agrees with one of the eight representatives. -/
def Covered (g : V → ℤ) : Prop :=
  ∃ (i : Fin 8) (e : Change) (a : V), ∀ x, g (e (x+a)) = representative i x

open scoped Classical in
/-- Eight affine families suffice. Duplicates between them are allowed. -/
def Coverage : Prop :=
  ∀ g : V → ℤ, IsSign g → (∀ u, IsQuad (diff g u)) → ∑ x, g x = -184 → Covered g

/-- Infeasibility for just the explicit model, with no classification premise. -/
def NoColumns : Prop := ¬∃ A : Generator, Lift model A

theorem affine_transform {g f : V → ℤ} (e : Change) (a : V)
    (h : ∀ x, g (e (x + a)) = f x) (l : Frequency) :
    transform g (l.comp e.symm.toLinearMap) = bitSign (l a) * transform f l := by
  let t := (Equiv.addRight a).trans e.toEquiv
  unfold transform
  rw [← Equiv.sum_comp t (fun x => g x * bitSign ((l.comp e.symm.toLinearMap) x)),mul_sum]
  apply sum_congr rfl
  intro x _
  change g (e (x+a)) * bitSign (l (e.symm (e (x+a)))) = _
  rw [h,e.symm_apply_apply,map_add,
    show bitSign (l x + l a) = bitSign (l x) * bitSign (l a) from sign_add _ _]
  ring

open scoped Classical in
theorem Spectrum.normalize {g : V → ℤ} (s : Spectrum g) (h : Covered g) :
    ∃ e : Change, ∀ x, g (e x) = model x := by
  obtain ⟨i,e,a,eq⟩ := h
  have test (j : Fin 9) : ∃ n : ℤ, 0 ≤ n ∧
      bitSign (a j) * transform (representative i) (LinearMap.proj j) = 72 - 32*n := by
    have u := s.frequencies ((LinearMap.proj j).comp e.symm.toLinearMap)
    rwa [affine_transform e a eq] at u
  by_cases zero : i = 0
  · subst i
    have z : a = 0 := by
      funext j
      obtain ⟨n,nn,hj⟩ := test j
      change bitSign (a j) * transform model (LinearMap.proj j) = _ at hj
      rw [model_transform] at hj
      change a j = 0
      by_contra ne
      rw [bitSign,ite_eq_right ne] at hj
      split at hj <;> omega
    subst a
    exact ⟨e,fun x => by simpa only [add_zero,model] using eq x⟩
  obtain ⟨n,nn,w⟩ := test (forbidden i)
  rw [obstruction i zero,bitSign] at w
  split at w <;> omega

theorem Lift.change {g f : V → ℤ} {A : Generator} (h : Lift g A) (e : Change)
    (eq : ∀ x, g (e x) = f x) : Lift f (A.comp e.toLinearMap) := by
  constructor
  · intro i
    obtain ⟨y,hy⟩ := h.full i
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,hy⟩
  · intro i j ne
    obtain ⟨y,hy⟩ := h.separate i j ne
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,hy⟩
  intro x
  have w := h.square (e x)
  simp only [eq, map_eq_zero_iff e e.injective] at w
  exact w

theorem model_sign : IsSign model := by
  have aux (n : ℕ) (ms : List ℕ) : evaluate n ms = 1 ∨ evaluate n ms = -1 := by
    induction ms with
    | nil => left; rfl
    | cons m ms ih =>
      rw [evaluate]
      split <;> omega
  exact fun _ => aux _ _

open scoped Classical in
theorem model_no_units {A : Generator} (h : Lift model A) (j : Fin 9) (hj : j.val < 6) :
    pairs A (LinearMap.proj j) = 0 := by
  have t := h.spectrum_eq (LinearMap.proj j)
  have ne : (LinearMap.proj j : Frequency) ≠ 0 := by
    intro z
    have e := DFunLike.congr_fun z (fun _ => 1)
    exact one_ne_zero (show (1 : ZMod 2) = 0 from e)
  rw [model_transform,ite_eq_left hj,ite_eq_right ne] at t
  omega

/-- The remaining equivalence is conditional on affine coverage. -/
theorem finite_iff_model (cov : Coverage) :
    FiniteInstance ↔ ∃ A : Generator, Lift model A := by
  constructor
  · rintro ⟨g,A,s,h⟩
    obtain ⟨e,eq⟩ := s.normalize (cov g s.pm s.cubic s.total)
    exact ⟨_,h.change e eq⟩
  rintro ⟨A,h⟩
  apply exists_iff.mp
  refine ⟨A.range,?_,⟨?_,?_⟩,h.allowed model_sign⟩
  · rw [LinearMap.finrank_range_of_inj (h.injective model_sign),Module.finrank_fin_fun]
  · intro i
    obtain ⟨x,hx⟩ := h.full i
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  · intro i j ne
    obtain ⟨x,hx⟩ := h.separate i j ne
    exact ⟨⟨A x,x,rfl⟩,hx⟩

theorem exclusion_of_checks (cov : Coverage) (no : NoColumns) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C := by
  rw [exists_iff,finite_iff_model cov]
  exact no

theorem maximum_of_checks (cov : Coverage) (no : NoColumns) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  rw [maximum_iff,finite_iff_model cov]
  exact no

theorem three_weight_maximum_of_checks (cov : Coverage) (no : NoColumns) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,Example8.projective,w,Example8.realizes,d⟩
  rintro _ ⟨C,pr,hw,_,rfl⟩
  exact (maximum_of_checks cov no).2 ⟨C,pr,hw,rfl⟩

/-- The inclusion of the three high coordinates into the last three slots. -/
def high : Axis where
  toFun t := ![0,0,0,0,0,0,t 0,t 1,t 2]
  map_add' x y := by funext j; fin_cases j <;> simp
  map_smul' c x := by funext j; fin_cases j <;> simp

theorem high_injective : Function.Injective high := by
  intro x y h
  funext j
  fin_cases j
  · exact congrFun h 6
  · exact congrFun h 7
  · exact congrFun h 8

theorem model_axis (t : B) : model (high t) = bitSign (t 0 + t 1 + t 2) := by
  obtain ⟨i,rfl⟩ := octet.surjective t
  revert i
  decide +kernel

open scoped Classical in
/-- The sum of the projections for the two-bit blocks that vanish in `z`. -/
def plane (z : Fin 64) : Tag :=
  (if z.val &&& 3 = 0 then (LinearMap.proj 0 : Tag) else 0) +
  (if z.val &&& 12 = 0 then (LinearMap.proj 1 : Tag) else 0) +
  (if z.val &&& 48 = 0 then (LinearMap.proj 2 : Tag) else 0)

theorem model_planes (z : Fin 64) (t : B) :
    model (bits z.val + high t) = model (bits z.val) * bitSign (plane z t) := by
  obtain ⟨i,rfl⟩ := octet.surjective t
  revert i z
  decide +kernel

open scoped Classical in
theorem balanced {A : Generator} (h : Lift model A)
    (z : Fin 64) (hz : z.val = 21 ∨ z.val = 42) (b : Tag) :
    layer A high b (bits z.val) = 0 := by
  have f : model (bits z.val) = 1 := by
    rcases hz with e|e <;> rw [e] <;> decide +kernel
  have p : plane z = 0 := by
    rcases hz with e|e <;> simp [plane,e]
  have off (t : B) : bits z.val + high t ≠ 0 := by
    intro r
    rcases hz with e|e
    · rw [e] at r; have v := congrFun r 0; exact one_ne_zero (show (1 : ZMod 2) = 0 from v)
    · rw [e] at r; have v := congrFun r 1; exact one_ne_zero (show (1 : ZMod 2) = 0 from v)
  have t := h.paired model_sign high _ off _ (model_planes z) b
  rw [p,add_zero,f] at t
  omega

end LeanPool.BinaryThreeWeight.Unrestricted
