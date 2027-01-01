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

public import LeanPool.BinaryThreeWeight.SymRows
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases

/-! Six elementary shears, adjacent block swaps and simultaneous bit exchange. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint

/-- The six low bits of a number below 64, least significant bit first. -/
def digit (n : Fin 64) : K := fun j => if n.val.testBit j.val then 1 else 0

theorem digit_low (n : Fin 64) : low (digit n) = bits n.val := by
  funext i
  revert n i
  decide +kernel

theorem digit_bijective : Function.Bijective digit := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · have k (n : Fin 64) : number (low (digit n)) = n.val := by
      rw [digit_low]
      exact bits_number ⟨n.val,lt_trans n.isLt (by decide : 64 < 512)⟩
    intro a b h
    apply Fin.ext
    rw [← k a,h,k]
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin]
  decide

namespace Sym

/-- Composition applying `h` first and `g` second. -/
def after (g h : Sym) : Sym where
  E := h.E.trans g.E
  H := h.H.trans g.H
  S := g.H.toLinearMap.comp h.S + g.S.comp h.E.toLinearMap
  model_eq z t := by
    change model (low (g.E (h.E z)) + high (g.H (h.H t) +
      (g.H (h.S z) + g.S (h.E z)))) = _
    rw [← add_assoc,← map_add,g.model_eq,h.model_eq]
  size_eq s b := (g.size_eq s (h.back b)).trans (h.size_eq s b)
  keep b sm := g.keep (h.back b) (h.keep b sm)
  unit j := by
    obtain ⟨k,hk⟩ := h.unit j
    obtain ⟨l,hl⟩ := g.unit k
    exact ⟨l, (congrArg (fun p : Point => p.comp g.E.symm.toLinearMap) hk).trans hl⟩

/-- The linear map placing bit `r` into the high coordinate of its two-bit block. -/
def bitMove (r : Fin 6) : K →ₗ[F] B where
  toFun z i := if r.val / 2 = i.val then z r else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem shear_eq (r : Fin 6) (z : K) (t : B) :
    model (low z + high (t + bitMove r z)) = model (low z + high t) := by
  obtain ⟨n,rfl⟩ := digit_bijective.2 z
  have k : plane n (bitMove r (digit n)) = 0 := by
    revert n r
    decide +kernel
  rw [digit_low,model_planes,model_planes,map_add,k,add_zero]

/-- The symmetry adding one low bit to its corresponding high bit. -/
def shear (r : Fin 6) : Sym where
  E := LinearEquiv.refl _ _
  H := LinearEquiv.refl _ _
  S := bitMove r
  model_eq := shear_eq r
  size_eq _ _ := rfl
  keep _ h := h
  unit j := ⟨j,rfl⟩

/-- The linear equivalence that reads coordinate `p j` at output position `j`. -/
def coord {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun x j := x (p j)
  invFun y j := y (p.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The selected exchange of adjacent blocks or simultaneous swap within all three blocks. -/
def loPerm (a : Fin 3) : Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 2 4 * Equiv.swap 3 5,
    Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5] a

/-- The corresponding permutation of the three high coordinates. -/
def hiPerm (a : Fin 3) : Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1,Equiv.swap 1 2,Equiv.refl _] a

theorem perm_eq (a : Fin 3) (z : K) (t : B) :
    model (low (coord (loPerm a) z) + high (coord (hiPerm a) t)) = model (low z + high t) := by
  obtain ⟨n,rfl⟩ := digit_bijective.2 z
  obtain ⟨i,rfl⟩ := octet.surjective t
  revert a n i
  decide +kernel

theorem hi_size (a : Fin 3) (s : ℤ) (b : Tag) :
    size s (b.comp (coord (hiPerm a)).symm.toLinearMap) = size s b := by
  unfold size
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  have fixed : (coord (hiPerm a)).symm (e₁+e₂+e₃) = e₁+e₂+e₃ := by
    funext i
    revert i a
    decide +kernel
  have u : (coord (hiPerm a)).symm e₁ = ![e₂,e₁,e₁] a := by
    funext k
    revert k a
    decide +kernel
  have v : (coord (hiPerm a)).symm e₂ = ![e₁,e₃,e₂] a := by
    funext k
    revert k a
    decide +kernel
  have w : (coord (hiPerm a)).symm e₃ = ![e₃,e₂,e₃] a := by
    funext k
    revert k a
    decide +kernel
  rw [fixed,u,v,w]
  fin_cases a
  · change 6 - bitSign (b e₂) - bitSign (b e₁) - bitSign (b e₃) + _ = _
    omega
  · change 6 - bitSign (b e₁) - bitSign (b e₃) - bitSign (b e₂) + _ = _
    omega
  rfl

theorem hi_small (a : Fin 3) (b : Tag) (hb : small b) :
    small (b.comp (coord (hiPerm a)).symm.toLinearMap) := by
  have one (j : Fin 3) : small (LinearMap.proj j) := by
    fin_cases j
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  rcases hb with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact one ((hiPerm a).symm 0)
  · exact one ((hiPerm a).symm 1)
  · exact one ((hiPerm a).symm 2)

/-- The joint symmetry permuting the low and high coordinates without a shear. -/
def changeBlock (a : Fin 3) : Sym where
  E := coord (loPerm a)
  H := coord (hiPerm a)
  S := 0
  model_eq z t := by rw [LinearMap.zero_apply,add_zero,perm_eq]
  size_eq := hi_size a
  keep := hi_small a
  unit j := ⟨(loPerm a).symm j,rfl⟩

end Sym
end LeanPool.BinaryThreeWeight.Unrestricted.Joint
