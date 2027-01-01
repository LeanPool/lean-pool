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

public import LeanPool.ShortBinaryCodes.Mass32Geometry

/-! Translate one distinguished codeword to zero in each ordered tuple.
The sum is over all ambient words, so the result includes the factor |D|. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mass32
open Finset
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
/-- Ambient binary words of weight j. -/
def words (j : ℕ) : Finset Vec32 := univ.filter fun y => wt y = j

open scoped Classical in
theorem mem_words {j : ℕ} {y : Vec32} : y ∈ words j ↔ wt y = j := by simp [words]

open scoped Classical in
/-- The indicator word of a set of coordinates. -/
private def word (T : Finset (Fin 32)) : Vec32 := fun i => if i ∈ T then 1 else 0

open scoped Classical in
private theorem supp_word (T : Finset (Fin 32)) : supp (word T) = T := by
  ext i
  by_cases h : i ∈ T <;> simp [supp,word,h]

private theorem word_supp (y : Vec32) : word (supp y) = y := by
  funext i
  rcases Class32.bit (y i) with e | e <;> simp [word,supp,e]

open scoped Classical in
theorem contained (j : ℕ) (A : Finset (Fin 32)) :
    ((words j).filter fun y => supp y ⊆ A).card = A.card.choose j := by
  rw [← card_powersetCard]
  refine card_bij' (fun y _ => supp y) (fun T _ => word T) ?_ ?_
    (fun y _ => word_supp y) (fun T _ => supp_word T)
  · intro y
    rw [mem_filter, mem_words, mem_powersetCard]
    exact fun h => ⟨h.2, h.1⟩
  · intro T
    rw [mem_powersetCard, mem_filter, mem_words]
    change _ → (supp (word T)).card = j ∧ supp (word T) ⊆ A
    rw [supp_word]
    exact fun h => ⟨h.2, h.1⟩

open scoped Classical in
theorem words_card (j : ℕ) : (words j).card = Nat.choose 32 j := by
  simpa only [subset_univ,filter_true,card_univ,Fintype.card_fin] using contained j univ

open scoped Classical in
theorem translate_size (D : Space 32) (x : D) (y : Vec32) (j : ℕ) :
    (near D (x.val + y) j).card = (near D y j).card := by
  let : Fintype D := Fintype.ofFinite _
  have e := Equiv.sum_comp (Equiv.addRight x)
    (fun z : D => if wt (z.val + y) = j then (1 : ℕ) else 0)
  have h (z : D) : ((Equiv.addRight x) z).val + y = z.val + (x.val + y) :=
    add_assoc _ _ _
  simp only [h,← card_filter] at e
  exact e

open scoped Classical in
/-- The first neighbour can be chosen arbitrarily and then translated to zero.
What remains is a count over all errors of the prescribed weight. -/
theorem rooted (D : Space 32) (j : ℕ) (f : ℕ → ℕ) :
    (∑ y : Vec32, (near D y j).card * f (near D y j).card) =
      Nat.card D * ∑ y ∈ words j, f (near D y j).card := by
  let : Fintype D := Fintype.ofFinite _
  have column (y : Vec32) : (near D y j).card * f (near D y j).card =
      ∑ x : D, if wt (x.val + y) = j then f (near D y j).card else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have row (x : D) :
      (∑ y : Vec32, if wt (x.val + y) = j then f (near D y j).card else 0) =
        ∑ y ∈ words j, f (near D y j).card := by
    have e := Equiv.sum_comp (Equiv.addLeft x.val)
      (fun y => if wt y = j then f (near D y j).card else 0)
    have h (y : Vec32) : (Equiv.addLeft x.val) y = x.val + y := rfl
    simp only [h,translate_size] at e
    rw [words,sum_filter]
    exact e
  simp only [column]
  rw [sum_comm]
  simp only [row,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]

open scoped Classical in
theorem first (D : Space 32) (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) :
    (∑ y : Vec32, (near D y j).card) = 2048 * Nat.choose 32 j := by
  simpa only [total_words D hk,mul_one,sum_const,nsmul_eq_mul,Nat.cast_id,words_card] using
    rooted D j (fun _ => 1)

open scoped Classical in
theorem small_layers (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) (hj : j < 6) :
    Nat.card {y : Vec32 // layer D y j} = Nat.choose 32 j * 2048 := by
  rw [layer_card,mul_comm,← first D hk]
  apply sum_congr rfl
  intro y _
  have one := unique_near hd y j hj
  have eq := near_distance hd y j (by omega)
  split <;> omega

end
end LeanPool.ShortBinaryCodes.General.Mass32
