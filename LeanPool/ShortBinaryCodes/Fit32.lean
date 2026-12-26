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

public import LeanPool.ShortBinaryCodes.Reduce32
public import LeanPool.ShortBinaryCodes.Equiv32
public import LeanPool.ShortBinaryCodes.Sep32Defs
import Mathlib.Tactic.FinCases

/-! Align the generator rows with the indexed columns of a classified array. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

open Sep32

/-- The six positions of one head block. -/
abbrev Heads := Fin 6 → Fin 32
/-- The twenty positions of the tail block. -/
abbrev Ends := Fin 20 → Fin 32
/-- Eleven length-32 binary words. -/
abbrev Rows := Fin 11 → Word

/-- The inverse position table certifies a bijection without sorting the rows. -/
def IndexOK (P Q : Heads) (B : Ends) (I : Fin 32 → ℕ) : Prop :=
  (∀ i, I (P i) = i.val) ∧ (∀ i, I (Q i) = i.val + 6) ∧ (∀ j, I (B j) = j.val + 12)

open scoped Classical in
/-- A column relabelling, tested on just the eleven generator rows.
The constant c records the coefficient of the outside indicator. -/
def RowsOK (p q : Fin 20 → Vec) (r : Rows) (P Q : Heads) (B : Ends) (c : Fin 11 → Bit) : Prop :=
  ∀ k, (∑ i, r k (P i)) = 0 ∧ (∑ i, r k (Q i)) = 0 ∧
    ∀ j, r k (B j) = dot (fun i => r k (P i.castSucc)) (p j) +
      dot (fun i => r k (Q i.castSucc)) (q j) + c k

/--
A choice of head and tail positions, inverse indices and row offsets matching the model rows to
the given matrix.
-/
def Align (s : Bundle) (r : Rows) : Prop :=
  ∃ (P Q : Heads) (B : Ends) (I : Fin 32 → ℕ) (c : Fin 11 → Bit),
    IndexOK P Q B I ∧ RowsOK model (unroll s) r P Q B c

open scoped Classical in
theorem indexing {P Q : Heads} {B : Ends} {I : Fin 32 → ℕ} (h : IndexOK P Q B I) :
    ∃ f : Frame, left f = P ∧ right f = Q ∧ back f = B := by
  let g : Shape → Fin 32 := Sum.elim P (Sum.elim Q B)
  have hi : Function.Injective g := by
    rintro (i|i|i) (j|j|j) he <;>
      have hh := congrArg I he <;>
      simp only [g,Sum.elim_inl,Sum.elim_inr,h.1,h.2.1,h.2.2] at hh <;>
      (try simp only [Sum.inr.injEq,Sum.inl.injEq]) <;> omega
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi,by simp [Shape]⟩),rfl,rfl,rfl⟩

variable {D : Space 32} {e : Frame} {q : Fin 20 → Vec}

open scoped Classical in
theorem row_mem {u v : Half} {w : Tail} (h : Row D e u v w) (a : Word)
    (hl : a ∘ left e = u) (hr : a ∘ right e = v) (ht : a ∘ back e = w) : a ∈ D := by
  obtain ⟨b,l,r,t⟩ := h
  have he : a = b.val := join_eq
    (fun i => (congrFun hl i).trans (l i).symm)
    (fun i => (congrFun hr i).trans (r i).symm)
    (fun i => (congrFun ht i).trans (t i).symm)
  exact he.symm ▸ b.property

open scoped Classical in
theorem aligned_generators (hb : Blocks D e) (hp : First D e model) (hq : Second D e q)
    {r : Rows} {P Q : Heads} {B : Ends} {I : Fin 32 → ℕ} {c : Fin 11 → Bit}
    (hi : IndexOK P Q B I) (hs : RowsOK model q r P Q B c) :
    ∃ p : Equiv.Perm (Fin 32), ∀ k, pull p (r k) ∈ D := by
  obtain ⟨f,rfl,rfl,rfl⟩ := indexing hi
  let p := e.symm.trans f
  have pe (i) : p (e i) = f i := by simp [p]
  refine ⟨p,?_⟩
  intro k
  let u : Vec := fun i => r k (left f i.castSucc)
  let v : Vec := fun i => r k (right f i.castSucc)
  have h := (hp.row u).add (hq.row v)
  rw [add_zero,zero_add] at h
  refine row_mem (h.adjust hb (c k)) _ ?_ ?_ ?_
  · apply Eq.trans _ (half_ext (x:=r k ∘ left f) (hs k).1)
    funext i
    change r k (p (e (.inl i))) = r k (f (.inl i))
    rw [pe]
  · apply Eq.trans _ (half_ext (x:=r k ∘ right f) (hs k).2.1)
    funext i
    change r k (p (e (.inr (.inl i)))) = r k (f (.inr (.inl i)))
    rw [pe]
  · funext j
    change r k (p (e (.inr (.inr j)))) = _
    rw [pe]
    exact (hs k).2.2 j

theorem finish_align (hd : Good D) (hb : Blocks D e) (hp : First D e model)
    {s : Bundle} (hq : Second D e (unroll s)) {r : Rows} (ha : Align s r)
    (he : Module.finrank Bit (Submodule.span Bit (Set.range r)) = 11) :
    Equivalent D (Submodule.span Bit (Set.range r)) := by
  obtain ⟨P,Q,B,I,c,hi,hs⟩ := ha
  obtain ⟨p,h⟩ := aligned_generators hb hp hq hi hs
  let E := Submodule.span Bit (Set.range r)
  let E' := E.map (pull p).toLinearMap
  have he' : Equivalent E E' := ⟨p,mem_map_pull p E⟩
  have le : E' ≤ D := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact h k
  have ht : E' = D :=
    Submodule.eq_of_le_of_finrank_eq le (he'.finrank.symm.trans (he.trans hd.2.1.symm))
  exact ht ▸ he'.symm

end
end LeanPool.ShortBinaryCodes.General.Class32
