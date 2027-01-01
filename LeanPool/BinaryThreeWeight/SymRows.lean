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

public import LeanPool.BinaryThreeWeight.PrefixRows
import all LeanPool.BinaryThreeWeight.Moments
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Symmetries act on an assignment even after the high labels were
normalized and a translated column became zero. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint
open Finset
/-- The field of two elements for the linear changes of coordinates. -/
abbrev F := ZMod 2

/-- Projection to the first six coordinates. -/
def first : V →ₗ[F] K where
  toFun x := ![x 0,x 1,x 2,x 3,x 4,x 5]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

/-- Projection to the last three coordinates. -/
def last : V →ₗ[F] B where
  toFun x := ![x 6,x 7,x 8]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

private theorem fst_low (z : K) : first (low z) = z := by
  funext i; fin_cases i <;> rfl
private theorem snd_low (z : K) : last (low z) = 0 := by
  funext i; fin_cases i <;> rfl
private theorem fst_high (t : B) : first (high t) = 0 := by
  funext i; fin_cases i <;> rfl
private theorem snd_high (t : B) : last (high t) = t := by
  funext i; fin_cases i <;> rfl

/-- A symmetry preserving the model and layer restrictions under a triangular coordinate change. -/
structure Sym where
  /-- Linear change of the six low coordinates. -/
  E : K ≃ₗ[F] K
  /-- Linear change of the three high coordinates. -/
  H : B ≃ₗ[F] B
  /-- Linear map adding a contribution from the low coordinates to the high ones. -/
  S : K →ₗ[F] B
  /-- The combined coordinate change preserves the model value. -/
  model_eq : ∀ z t, model (low (E z) + high (H t + S z)) = model (low z + high t)
  /-- Transporting a tag by the inverse of `H` preserves its prescribed layer size. -/
  size_eq : ∀ s b, size s (b.comp H.symm.toLinearMap) = size s b
  /-- Each of the four small tags remains small under this transport. -/
  keep : ∀ b, small b → small (b.comp H.symm.toLinearMap)
  /-- The inverse of `E` pulls each coordinate projection back to a coordinate projection. -/
  unit : ∀ j : Fin 6, ∃ k : Fin 6,
    (LinearMap.proj j : Point).comp E.symm.toLinearMap = LinearMap.proj k

namespace Sym
variable (g : Sym) (a : Point)

/-- Pull a tag back along the inverse change of high coordinates. -/
def back (b : Tag) : Tag := b.comp g.H.symm.toLinearMap
/-- The point translation combining the chosen origin and the shear at this tag. -/
def delta (b : Tag) : Point := a.comp g.E.toLinearMap + (g.back b).comp g.S
/-- Transport a point by the low coordinate change and the tag-dependent translation. -/
def move (b : Tag) (u : Point) : Point := u.comp g.E.toLinearMap + g.delta a b
open scoped Classical in
/-- Transport the layers of a prefix by the symmetry and chosen origin. -/
noncomputable def act (P : Prefix) : Prefix := fun b => (P (g.back b)).image (g.move a b)

/-- Apply the coordinate change and add the chosen low functional to every column. -/
def lift (D : Generator) : Generator where
  toFun x i := D (low (g.E (first x)) + high (g.H (last x) + g.S (first x))) i +
    a (g.E (first x))
  map_add' x y := by
    funext i
    simp only [map_add,Pi.add_apply]
    ac_rfl
  map_smul' c x := by
    funext i
    simp only [map_smul, ← smul_add,Pi.smul_apply,RingHom.id_apply]

private theorem tags (D : Generator) (b : Tag) (i : Position) :
    tagged (g.lift a D) high b i ↔ tagged D high (g.back b) i := by
  have high_eq (t : B) : g.lift a D (high t) i = D (high (g.H t)) i := by
    simp [lift,fst_high,snd_high]
  unfold tagged
  simp_rw [high_eq]
  constructor
  · intro h t
    simpa [back] using h (g.H.symm t)
  · intro h t
    simpa [back] using h (g.H t)

theorem row_move (D : Generator) (z : K) (b : Tag) :
    rows (g.lift a D) 0 z b = rows D 0 (g.E z) (g.back b) * bitSign (g.delta a b z) := by
  unfold rows layer
  rw [zero_add,zero_add,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [tags]
  split
  · rename_i hit
    have val : g.lift a D (low z) i = D (low (g.E z)) i + g.delta a b z := by
      simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,fst_low,snd_low,map_zero,
        map_add,Pi.add_apply,delta,LinearMap.add_apply,LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [hit]
      rw [add_assoc, add_assoc, add_comm (g.back b (g.S z))]
      simp
    rw [val]
    exact sign_add _ _
  · rw [zero_mul]

open scoped Classical in
theorem coeff_move (P : Prefix) (z : K) (b : Tag) :
    coeff (g.act a P) z b = coeff P (g.E z) (g.back b) * bitSign (g.delta a b z) := by
  have inj : Function.Injective (g.move a b) := by
    intro u v e
    have t : u.comp g.E.toLinearMap = v.comp g.E.toLinearMap := add_right_cancel e
    apply LinearMap.ext
    intro x
    simpa using DFunLike.congr_fun t (g.E.symm x)
  rw [coeff,act,sum_image inj.injOn,coeff,sum_mul]
  apply sum_congr rfl
  intro u _
  exact sign_add _ _

open scoped Classical in
theorem transport {D : Generator} {s : ℤ} {P : Prefix}
    (p : ∀ z, pinned s P z (rows D 0 z)) (z : K) :
    pinned s (g.act a P) z (rows (g.lift a D) 0 z) := by
  obtain ⟨adm,spec⟩ := p (g.E z)
  refine ⟨?_,?_⟩
  · by_cases zero : z = 0
    · subst z
      rw [map_zero,admissible,ite_eq_left rfl] at adm
      rw [admissible,ite_eq_left rfl]
      intro b
      rw [row_move,map_zero,map_zero,show bitSign 0 = 1 by rfl,mul_one,adm]
      exact g.size_eq s b
    have ne : g.E z ≠ 0 := (map_ne_zero_iff g.E g.E.injective).mpr zero
    rw [admissible,ite_eq_right ne] at adm
    rw [admissible,ite_eq_right zero]
    obtain ⟨c,hc,hv⟩ := adm
    let e := g.H.toEquiv.trans (Equiv.addRight (g.S z))
    refine ⟨fun t => c (e t) * bitSign (a (g.E z)),?_,?_⟩
    · intro t
      have v := hc (e t)
      have fix : model (low (g.E z) + high (e t)) = model (low z + high t) :=
        g.model_eq z t
      rw [fix] at v
      by_cases f : model (low z + high t) = 1 <;> simp only [f, ↓reduceIte] at v ⊢
      · simp [v]
      · rcases v with h|h <;> rw [h,bitSign] <;> split <;> decide
    · intro b
      rw [row_move,hv,← Equiv.sum_comp e (fun t => c t * bitSign (g.back b t)),sum_mul]
      apply sum_congr rfl
      intro t _
      have ev : g.back b (e t) + g.delta a b z = a (g.E z) + b t := by
        change g.back b (g.H t + g.S z) + (a (g.E z) + g.back b (g.S z)) = _
        have one : g.back b (g.H t) = b t := by simp [back]
        rw [map_add,one,add_add_add_comm,show g.back b (g.S z) + g.back b (g.S z) = 0
          from (by decide : ∀ x : F, x + x = 0) _,add_zero,add_comm]
      have eq : bitSign (g.back b (e t)) * bitSign (g.delta a b z) =
          bitSign (a (g.E z)) * bitSign (b t) := by
        change sign _ * sign _ = sign _ * sign _
        rw [← sign_add,← sign_add,ev]
      rw [mul_assoc,eq,← mul_assoc]
  · intro b sm
    rw [row_move,spec (g.back b) (g.keep _ sm),coeff_move]

open scoped Classical in
theorem preserve {D : Generator} {s : ℤ} {P : Prefix} (cand : Candidate s P)
    (p : ∀ z, pinned s P z (rows D 0 z)) (ha : a ∈ P 0) : Candidate s (g.act a P) := by
  have passed := g.transport a p
  refine ⟨?_,?_,?_,fun z => ⟨_,passed z⟩⟩
  · have zb : g.back 0 = 0 := by ext; simp [back]
    rw [act,zb]
    apply mem_image.mpr
    refine ⟨a,ha,?_⟩
    ext x
    simp only [move,delta,LinearMap.add_apply,LinearMap.comp_apply,zb,LinearMap.zero_apply,
      add_zero]
    exact (by decide : ∀ u : F, u+u=0) _
  · intro b h
    obtain ⟨m,w⟩ := passed 0
    rw [admissible,ite_eq_left rfl] at m
    have t := w b h
    rw [m] at t
    simpa [size,coeff,bitSign] using t.symm
  · intro b h u hu v hv j eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨k,hk⟩ := g.unit j
    apply cand.units _ (g.keep b h) _ hx _ hy k
    rw [← hk,← eq]
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,LinearMap.comp_apply,move,LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    rw [add_add_add_comm,show g.delta a b (g.E.symm z) + g.delta a b (g.E.symm z) = 0
      from (by decide : ∀ x : F, x + x = 0) _,add_zero]

end Sym

open scoped Classical in
/-- Refutation for each candidate minimizing the given rank under the allowed changes. -/
def Reduced (rank : Prefix → ℕ) (s : ℤ) : Prop :=
  ∀ P, Candidate s P → (∀ (g : Sym) (a : Point), a ∈ P 0 → rank P ≤ rank (g.act a P)) →
    Refutes (pinned s P)

open scoped Classical in
theorem noColumns_of_reduced (rank : Prefix → ℕ) (a : Reduced rank (-1))
    (b : Reduced rank 1) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨s,P,D,hs,c,m⟩ := get_prefix h
  let goal (n : ℕ) := ∃ (Q : Prefix) (U : Generator), rank Q = n ∧ Candidate s Q ∧
    ∀ z, pinned s Q z (rows U 0 z)
  have ex : ∃ n, goal n := ⟨_,P,D,rfl,c,m⟩
  obtain ⟨Q,U,e,d,w⟩ := Nat.find_spec ex
  have minimal (g : Sym) (u : Point) (hu : u ∈ Q 0) : rank Q ≤ rank (g.act u Q) := by
    rw [e]
    exact Nat.find_min' ex ⟨_,_,rfl,g.preserve u d w hu,g.transport u w⟩
  rcases hs with rfl|rfl
  · exact (b Q d minimal).sound U 0 w
  · exact (a Q d minimal).sound U 0 w

end LeanPool.BinaryThreeWeight.Unrestricted.Joint
