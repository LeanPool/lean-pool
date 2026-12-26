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

public import LeanPool.BinaryThreeWeight.CubicClasses.TwistTriple
public import LeanPool.BinaryThreeWeight.SliceRank
public import LeanPool.BinaryThreeWeight.Slices
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Translate to the exceptional coset of a marked derivative.
This does not require a spectrum bound or a sign normalization at zero. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Twist
open Finset Bias Flats Slice

/-- Two independent forms that vanish on the direction and cut out the negative set of its
multiplicative difference. -/
def Plane (g : V → ℤ) (u : V) (a b : Frequency) : Prop :=
  (∀ c d : ZMod 2, ∃ x, a x = c ∧ b x = d) ∧
  a u = 0 ∧ b u = 0 ∧
  (∀ x, diff g u x = -1 ↔ a x = 0 ∧ b x = 0)

open scoped Classical in
theorem shift_plane {g : V → ℤ} (pm : IsSign g) {u : V} (m : Marked g u 128) :
    ∃ (w : V) (a b : Frequency), Plane (fun x => g (w+x)) u a b := by
  let R := rad (diff g u)
  obtain ⟨w,hw⟩ := marked_negative_coset pm m
  obtain ⟨p,sur,ker⟩ := quotient_pair R m.2.2
  let a : Frequency := (LinearMap.proj 0).comp p
  let b : Frequency := (LinearMap.proj 1).comp p
  have hu : u ∈ R := by
    refine ⟨1,fun x => ?_⟩
    rw [diff,diff,add_assoc,double,add_zero,mul_comm,mul_one]
  have pu := (ker u).mpr hu
  refine ⟨w,a,b,?_,congrFun pu 0,congrFun pu 1,?_⟩
  · intro i j
    obtain ⟨x,h⟩ := sur ![i,j]
    exact ⟨x,congrFun h 0,congrFun h 1⟩
  intro x
  have e : diff (fun z => g (w+z)) u x = diff g u (w+x) := by simp [diff,add_assoc]
  rw [e,hw,← ker]
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩
  rintro ⟨ha,hb⟩
  funext j
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl
  · exact ha
  exact hb

open scoped Classical in
theorem six_size {g : V → ℤ} {a b l : Frequency} {u : V}
    (p : Plane g u a b) (lu : l u = 1) : Fintype.card (subgroup a b l) = 64 :=
  Slice.size_of_joint_surjective p.1 p.2.1 p.2.2.1 lu

open scoped Classical in
/-- Common kernel of the three forms, viewed as a binary submodule. -/
def flat (a b l : Frequency) := a.ker ⊓ b.ker ⊓ l.ker

open scoped Classical in
theorem coordinates {g : V → ℤ} {a b l : Frequency} {u : V}
    (p : Plane g u a b) (lu : l u = 1) :
    Nonempty (Six ≃ₗ[ZMod 2] ↥(flat a b l)) := by
  have d : Fintype.card ↥(flat a b l) = 64 := six_size p lu
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at d
  have eq : Module.finrank (ZMod 2) ↥(flat a b l) = 6 :=
    (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective d
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [eq,Module.finrank_fin_fun])⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Twist
