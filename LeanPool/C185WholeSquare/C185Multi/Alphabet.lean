/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Information

/-!
# Alphabet in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Square C185Screen
namespace C185Multi
variable {N : ℕ}
/-- A ternary letter on each edge of the observed square. -/
abbrev Field (N : ℕ) := Edge N → Fin 3
/-- The starting coordinates of a full 41-edge antidiagonal window. -/
abbrev Cut (N : ℕ) := Start N 41
/-- The middle edge of the 41-edge window, with twenty edges on either side. -/
def center (a : Cut N) := edge N 41 a 20
/-- Locate an edge by its buffer side and position within that side. -/
def letterAt (a : Cut N) (j : Bool × Fin 20) := edge N 41 a (C185Screen.idx j.1 j.2)
/-- Read the two twenty-edge buffer words flanking the center edge. -/
def buffer (a : Cut N) (w : Field N) : Wrd := fun b j => w (letterAt a (b,j))
private theorem edge_inj (a : Cut N) : Function.Injective (edge N 41 a) := by
  intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg (fun e : Edge N => e.1.val) h))
theorem buffer_inj (a : Cut N) : Function.Injective (letterAt a) := by
  rintro ⟨b,i⟩ ⟨d,j⟩ h
  have v := congrArg Fin.val (edge_inj a h)
  change offset b+i.val=offset d+j.val at v
  have bd : b = d := by
    cases b <;> cases d
    · rfl
    · change 0 + i.val = 21 + j.val at v
      omega
    · change 21 + i.val = 0 + j.val at v
      omega
    · rfl
  subst d
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel v))
theorem buffer_ne_center (a : Cut N) (j : Bool × Fin 20) : letterAt a j ≠ center a := by
  intro h
  have v := congrArg Fin.val (edge_inj a h)
  change offset j.1+j.2.val=20 at v
  rcases j with ⟨b,i⟩; cases b <;> simp [offset] at v <;> omega
private theorem in_window (a : Cut N) (e : Edge N) (h : e ∈ range (edge N 41 a)) :
    e=center a ∨ e ∈ range (letterAt a) := by
  obtain ⟨j,rfl⟩ := h
  by_cases l : j.val<20
  · right; refine ⟨⟨false,⟨j.val,l⟩⟩,congrArg _ (Fin.ext ?_)⟩
    simp [C185Screen.idx,offset]
  · by_cases m : j.val=20
    · left; exact congrArg _ (Fin.ext m)
    · right; refine ⟨⟨true,⟨j.val-21,by omega⟩⟩,congrArg _ (Fin.ext ?_)⟩
      change 21+(j.val-21)=j.val; omega
/-- The two buffer words and all the letters outside the window. -/
abbrev Obs (a : Cut N) := Wrd × (Outside a → Fin 3)
/-- Extract the buffer and exterior letters from a full field. -/
def pack (a : Cut N) (w : Field N) : Obs a := (buffer a w,fun i => w i.val)
/-- Replace the center letter of a window in the full field. -/
def write (a : Cut N) (w : Field N) (v : Fin 3) : Field N := Function.update w (center a) v
/-- Recover the field from the buffer, exterior, and supplied center letter. -/
@[no_expose] def assemble (a : Cut N) (u : Obs a) (v : Fin 3) (e : Edge N) : Fin 3 := by
  classical
  exact if h : e ∈ range (letterAt a) then u.1 h.choose.1 h.choose.2
    else if g : e=center a then v else u.2 ⟨e,fun he => (in_window a e he).elim g h⟩
theorem assemble_buffer (a : Cut N) (u : Obs a) (v : Fin 3) : buffer a (assemble a u v) = u.1 := by
  classical
  funext b j
  have h : letterAt a (b,j) ∈ range (letterAt a) := ⟨_,rfl⟩
  have eq := buffer_inj a h.choose_spec
  simp only [buffer,assemble,dite_eq_left h,eq]
theorem assemble_pack (a : Cut N) (w : Field N) (v : Fin 3) : assemble a (pack a w) v = write a
  w v := by
  classical
  funext e
  by_cases h : e ∈ range (letterAt a)
  · have hv := h.choose_spec
    have hne : e ≠ center a := hv ▸ buffer_ne_center a h.choose
    simp only [assemble,dite_eq_left h,pack,buffer,write,Function.update_of_ne hne]
    exact congrArg w hv
  · by_cases g : e=center a
    · rw [assemble,dite_eq_right h,dite_eq_left g,g]; simp [write]
    · simp [assemble,h,g,pack,write]
end C185Multi
