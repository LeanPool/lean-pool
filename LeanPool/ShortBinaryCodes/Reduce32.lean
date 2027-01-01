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

public import LeanPool.ShortBinaryCodes.Sort32
public import LeanPool.ShortBinaryCodes.Proj32
public import LeanPool.ShortBinaryCodes.Anchor32
public import LeanPool.ShortBinaryCodes.Clique32
import Mathlib.Tactic.FinCases

/-! Reduce the projected array to five packed row labels with a chosen first row. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

open Clique32
/-- Five natural numbers encoding the rows of a binary array. -/
abbrev Bundle := ℕ × ℕ × ℕ × ℕ × ℕ
/-- Pack the five rows of the array in coordinate order. -/
def data (q : Fin 20 → Vec) : Bundle :=
  (labels q 0, labels q 1, labels q 2, labels q 3, labels q 4)
/-- Read off the twenty columns from the packed row labels. -/
def unroll (s : Bundle) : Fin 20 → Vec := fun j =>
  ![tail s.1 j,tail s.2.1 j,tail s.2.2.1 j,tail s.2.2.2.1 j,tail s.2.2.2.2 j]

theorem unroll_data (q : Fin 20 → Vec) : unroll (data q) = q := by
  funext j i
  fin_cases i <;> simp [unroll,data,labels,unpack]

variable {D : Space 32} {e : Frame} {q : Fin 20 → Vec}

theorem make_first (hd : Good D) (a : D) (ha : wt a.val = 12) :
    ∃ f : Frame, Blocks D f ∧ First D f model := by
  obtain ⟨e,hb⟩ := frame hd a ha
  obtain ⟨p,hp⟩ := (stars hd hb).1
  obtain ⟨σ,t,τ,eq⟩ := normalize p (injective_first hd hb hp)
    (rows2 hd hb hp) (rows4 hd hb hp)
  exact ⟨_,hb.move' σ (Equiv.refl _) τ, hp.move' hb _ _ _ _ eq⟩

open scoped Classical in
theorem make_anchor (hd : Good D) (hb : Blocks D e) (hp : First D e model) :
    ∃ (f : Frame) (q : Fin 20 → Vec), Blocks D f ∧ First D f model ∧
        Second D f q ∧ q 19 = 0 ∧ labels q 0 ∈ reps := by
  obtain ⟨q,hq,hz⟩ := (stars hd hb).2
  obtain ⟨σ,t,τ,b,z,hmem,hp',hz'⟩ :=
    anchor _ (mem_rows (valid_one hd hb hp hq hz 0))
  have ht : z < 2^19 := (by decide +kernel : ∀ n ∈ reps, n < 2^19) z hmem
  have hr (j : Fin 20) : q (τ j) 0 + b = tail z j := by
    have hy := hz' j
    change tail (labels q 0) (τ j) + b = tail z j at hy
    rw [labels,unpack] at hy
    exact hy
  have hn : q (τ 19) 0 = b := by
    apply (sumzero _ _).mp
    rw [hr]
    change (if z.testBit 19 then (1:Bit) else 0) = 0
    rw [high_zero ht le_rfl]
    rfl
  obtain ⟨q',hq',hu,heq⟩ := second_reorient hb hq σ τ
  refine ⟨_,q', hb.move' _ _ _, hp.move' hb σ _ τ t hp', hq',hu,?_⟩
  have hh : (fun j => q' j 0) = tail z := by
    funext j
    rw [heq,hn,hr]
  rw [labels,hh,pack_tail (by omega)]
  exact hmem

open scoped Classical in
theorem reduce (hd : Good D) (a : D) (ha : wt a.val = 12) :
    ∃ (s : Bundle) (f : Frame), s ∈ solutions ∧ Blocks D f ∧ First D f model ∧
      Second D f (unroll s) := by
  obtain ⟨e,hb,hp⟩ := make_first hd a ha
  obtain ⟨e',q,hb',hp',hq,hz,hm⟩ := make_anchor hd hb hp
  obtain ⟨f,r,hB,hP,hQ,hZ,he,h₁,h₂,h₃⟩ := sort hd hb' hp' hq hz
  have v := valid_one hd hB hP hQ hZ
  have u := valid_pair hd hB hP hQ hZ
  rw [← he] at hm
  refine ⟨data r,f,?_,hB,hP,by rw [unroll_data]; exact hQ⟩
  exact complete hm h₁ h₂ h₃ (total hd hB hP hQ hZ)
    (v 1) (v 2) (v 3) (v 4)
    (u 0 1 (by decide)) (u 0 2 (by decide)) (u 0 3 (by decide)) (u 0 4 (by decide))
    (u 1 2 (by decide)) (u 1 3 (by decide)) (u 1 4 (by decide))
    (u 2 3 (by decide)) (u 2 4 (by decide)) (u 3 4 (by decide))

end
end LeanPool.ShortBinaryCodes.General.Class32
