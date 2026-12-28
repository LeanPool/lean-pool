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

public import LeanPool.ShortBinaryCodes.Masks32
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-! Reorder four row labels while preserving the normalized first block. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

variable {D : Space 32} {e : Frame} {q : Fin 20 → Vec}

theorem Second.moveQ (hq : Second D e q) (s : Equiv.Perm (Fin 5)) :
    ∃ ρ : Equiv.Perm (Fin 6), Second D (move e (Equiv.refl _) ρ (Equiv.refl _))
      (fun j i => q j (s i)) := by
  let emb : Fin 5 ↪ Fin 6 := ⟨Fin.castSucc,fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin 6 => i.val) h)⟩
  let ρ := s.viaFintypeEmbedding emb
  have h (i : Fin 5) : ρ i.castSucc = (s i).castSucc := s.viaFintypeEmbedding_apply_image emb i
  have h5 : ρ 5 = 5 := by
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨i,he⟩
    exact Fin.castSucc_ne_last i he
  refine ⟨ρ,fun i => ?_⟩
  have w := (hq (s i)).move' (Equiv.refl _) ρ (Equiv.refl _)
  have eq := spoke_move ρ i
  rw [h,h5,spoke_star,spoke_five,add_zero] at eq
  rw [eq] at w
  exact w

/-- Row labels at positions one to four are strictly increasing. -/
def Sorted (q : Fin 20 → Vec) : Prop :=
  labels q 1 < labels q 2 ∧ labels q 2 < labels q 3 ∧ labels q 3 < labels q 4

open scoped Classical in
theorem sort_four (v : Fin 4 → ℕ) (hi : Function.Injective v) :
    ∃ π : Equiv.Perm (Fin 4), StrictMono (v ∘ π) := by
  let s := univ.image v
  have hs : s.card = 4 := by simp [s,card_image_of_injective _ hi]
  let u := s.orderEmbOfFin hs
  have hex (i : Fin 4) : ∃ j : Fin 4, v j = u i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨j,hj⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j h
    exact u.injective ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  let π := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
  have ht : v ∘ π = u := funext hf
  exact ⟨π,by rw [ht]; exact u.strictMono⟩

theorem sort (hd : Good D) (hb : Blocks D e) (hp : First D e model) (hq : Second D e q)
    (hz : q 19 = 0) :
    ∃ (e' : Frame) (q' : Fin 20 → Vec), Blocks D e' ∧ First D e' model ∧
      Second D e' q' ∧ q' 19 = 0 ∧ labels q' 0 = labels q 0 ∧ Sorted q' := by
  let v : Fin 4 → ℕ := fun i => labels q i.succ
  let emb : Fin 4 ↪ Fin 5 := ⟨Fin.succ,Fin.succ_injective _⟩
  obtain ⟨π,ht⟩ := sort_four v ((distinct hd hb hp hq hz).comp (Fin.succ_injective _))
  let s := π.viaFintypeEmbedding emb
  have hs (i : Fin 4) : s i.succ = (π i).succ :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ emb i
  have h0 : s 0 = 0 := by
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨i,he⟩
    exact Fin.succ_ne_zero i he
  obtain ⟨ρ,hh⟩ := hq.moveQ s
  let q' := fun j i => q j (s i)
  have lab (i) : labels q' i = labels q (s i) := rfl
  have he (i : Fin 4) : labels q' i.succ = (v ∘ π) i := by rw [lab,hs]; rfl
  refine ⟨_,q',hb.move' _ ρ _,first_unchanged hp ρ,hh,funext fun i => congrFun hz (s i),
    (lab 0).trans (congrArg _ h0),?_⟩
  have lt (i j : Fin 4) (h : i < j) : labels q' i.succ < labels q' j.succ := by
    rw [he,he]; exact ht h
  exact ⟨lt 0 1 (by decide), lt 1 2 (by decide), lt 2 3 (by decide)⟩

/-- Make the chosen arm at the second six-set high-bit zero after any
change of the outside coordinates. -/
theorem second_reorient (hb : Blocks D e) (hq : Second D e q)
    (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 20)) :
    ∃ q', Second D (move e σ (Equiv.refl _) τ) q' ∧ q' 19 = 0 ∧
      ∀ j i, q' j i = q (τ j) i + q (τ 19) i := by
  refine ⟨fun j i => q (τ j) i + q (τ 19) i,fun i => ?_,funext fun _ => cancel _,fun _ _ => rfl⟩
  exact ((hq i).move' σ (Equiv.refl _) τ).adjust (hb.move' _ _ _) (q (τ 19) i)

end
end LeanPool.ShortBinaryCodes.General.Class32
