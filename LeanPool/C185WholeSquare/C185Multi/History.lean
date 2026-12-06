/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Multi.Alphabet

/-!
# History in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Square C185Screen
namespace C185Multi
variable {N : ℕ}
/-- Set the center letters of all listed windows to zero. -/
def hidden (L : List (Cut N)) (w : Field N) (e : Edge N) : Fin 3 :=
  if e ∈ L.map center then 0 else w e
/-- The full window avoids each center edge in the list of remaining repairs. -/
def Clear (a : Cut N) (L : List (Cut N)) : Prop := ∀ b ∈ L, center b ∉ range (edge N 41 a)
/-- Every window in the list avoids the center edges still to be repaired after it. -/
def Ordered : List (Cut N) → Prop
  | [] => True
  | a::L => Clear a L ∧ Ordered L
/-- Reconstruct the masked field from the current observation and the list of pending cuts. -/
def history (a : Cut N) (L : List (Cut N)) (u : Obs a) := hidden (a::L) (assemble a u 0)
private theorem visible (a : Cut N) (L : List (Cut N)) (h : Clear a L) (i : Bool × Fin 20) :
    letterAt a i ∉ (a::L).map center := by
  simp only [List.map_cons,List.mem_cons,List.mem_map,not_or]
  refine ⟨buffer_ne_center a i,?_⟩
  rintro ⟨b,hb,he⟩
  exact h b hb ⟨C185Screen.idx i.1 i.2,he.symm⟩
theorem history_buffer (a : Cut N) (L : List (Cut N)) (h : Clear a L) (u : Obs a) :
    buffer a (history a L u) = u.1 := by
  rw [← assemble_buffer a u 0]
  funext b j
  change (if letterAt a (b,j) ∈ (a::L).map center then _ else _) = _
  rw [ite_eq_right (visible a L h (b,j))]; rfl
theorem history_pack (a : Cut N) (L : List (Cut N)) (w : Field N) :
    history a L (pack a w) = hidden (a::L) w := by
  rw [history,assemble_pack]
  funext e
  by_cases g : e=center a
  · simp [hidden,g]
  · simp [hidden,write,Function.update_of_ne g]
theorem reveal_true (a : Cut N) (L : List (Cut N)) (h : Clear a L) (w : Field N) :
    write a (hidden (a::L) w) (w (center a)) = hidden L w := by
  have hn : center a ∉ L.map center := by
    simp only [List.mem_map]; rintro ⟨b,hb,e⟩
    exact h b hb ⟨20,e.symm⟩
  funext e
  by_cases g : e=center a
  · simp [g,hidden,hn,write]
  · simp [hidden,g,write]
end C185Multi
