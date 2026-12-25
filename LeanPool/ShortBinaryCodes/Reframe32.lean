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

public import LeanPool.ShortBinaryCodes.Inject32
import Mathlib.Tactic.FinCases

/-! Transport rows and coordinate generators under permutations of each block. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

/-- Permute the two six-position blocks and the twenty-position block independently. -/
def move (e : Frame) (σ ρ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 20)) : Frame :=
  (Equiv.sumCongr σ (Equiv.sumCongr ρ τ)).trans e

variable {D : Space 32} {e : Frame} {p q : Fin 20 → Vec} {x y : Half} {w : Tail}

theorem Row.move' (h : Row D e x y w) (σ ρ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 20)) :
    Row D (move e σ ρ τ) (x ∘ σ) (y ∘ ρ) (w ∘ τ) := by
  obtain ⟨a,h₁,h₂,h₃⟩ := h
  exact ⟨a,fun i => h₁ (σ i),fun i => h₂ (ρ i),fun i => h₃ (τ i)⟩

open scoped Classical in
theorem Blocks.move' (h : Blocks D e) (σ ρ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 20)) :
    Blocks D (move e σ ρ τ) := by
  refine ⟨fun a => ?_,fun a => ?_,Row.move' (x:=0) (y:=0) (w:=full) h.2.2 σ ρ τ⟩
  · exact (Fintype.sum_equiv σ _ (fun i => a.val (left e i)) (fun _ => rfl)).trans (h.1 a)
  · exact (Fintype.sum_equiv ρ _ (fun i => a.val (right e i)) (fun _ => rfl)).trans (h.2.1 a)

theorem Row.adjust (h : Row D e x y w) (hb : Blocks D e) (b : Bit) :
    Row D e x y (fun j => w j + b) := by
  rcases bit b with rfl|rfl
  · simpa only [add_zero] using h
  · change Row D e x y (w + full)
    simpa only [add_zero] using h.add (show Row D e 0 0 full from hb.2.2)

theorem row_zero : Row D e 0 0 0 := ⟨0,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

open scoped Classical in
/-- Coordinate basis vector of length six. -/
def leg (i : Fin 6) : Half := fun k => if k = i then 1 else 0
/-- Sum of the indicated basis vector and the final basis vector. -/
def spoke (i : Fin 6) : Half := leg i + leg 5

open scoped Classical in
theorem spoke_star (i : Fin 5) : spoke i.castSucc = evenRow (unit i) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · change spoke i.castSucc 5 = evenRow (unit i) 5
    have h : (5 : Fin 6) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simp [even_last,unit,spoke,leg,h]
  · have h : j.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last j
    simp [even_first,unit,spoke,leg,h]

theorem spoke_five : spoke 5 = 0 := cancelFun _

theorem First.all (h : First D e p) (i : Fin 6) :
    Row D e (spoke i) 0 (fun j => pad (p j) i) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change Row D e (spoke 5) 0 (fun j => pad (p j) 5)
    rw [spoke_five,show (fun j => pad (p j) 5) = 0 by funext j; simp [pad]]
    exact row_zero
  · simpa only [spoke_star,show ∀ x, pad x k.castSucc = x k by intro x; simp [pad]] using h k

theorem Second.all (h : Second D e q) (i : Fin 6) :
    Row D e 0 (spoke i) (fun j => pad (q j) i) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change Row D e 0 (spoke 5) (fun j => pad (q j) 5)
    rw [spoke_five,show (fun j => pad (q j) 5) = 0 by funext j; simp [pad]]
    exact row_zero
  · simpa only [spoke_star,show ∀ x, pad x k.castSucc = x k by intro x; simp [pad]] using h k

theorem spoke_move (σ : Equiv.Perm (Fin 6)) (i : Fin 5) :
    (spoke (σ i.castSucc) + spoke (σ 5)) ∘ σ = evenRow (unit i) := by
  rw [← spoke_star]
  funext j
  simp only [spoke,Function.comp_apply,Pi.add_apply,leg,Equiv.apply_eq_iff_eq]
  exact (by decide : ∀ a b c : ZMod 2, a+c+(b+c) = a+b) _ _ _

theorem First.move' (hp : First D e p) (hb : Blocks D e)
    (σ ρ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 20)) (t : Vec) {p' : Fin 20 → Vec}
    (hm : ∀ j i, pad (p (τ j)) (σ i.castSucc) + pad (p (τ j)) (σ 5) + t i = p' j i) :
    First D (move e σ ρ τ) p' := by
  intro i
  have h := ((hp.all (σ i.castSucc)).add (hp.all (σ 5))).move' σ ρ τ
  rw [spoke_move,zero_add] at h
  have hw := h.adjust (hb.move' σ ρ τ) (t i)
  simp only [Function.comp_apply,Pi.add_apply,hm] at hw
  exact hw

theorem first_unchanged (hp : First D e p) (ρ : Equiv.Perm (Fin 6)) :
    First D (move e (Equiv.refl _) ρ (Equiv.refl _)) p :=
  fun i => (hp i).move' _ ρ _

end
end LeanPool.ShortBinaryCodes.General.Class32
