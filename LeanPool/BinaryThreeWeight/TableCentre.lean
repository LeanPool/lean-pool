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

public import LeanPool.BinaryThreeWeight.EightRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Determine the rank-one rectangle pattern from the exact sum -28.
The exceptional small row and column give a unique choice of centre. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

open scoped Classical in
/-- Arguments outside `K` at which `t` takes the value one. -/
noncomputable def out (K : AddSubgroup X) (t : X → ℤ) :=
  univ.filter (fun u => u ∉ K ∧ t u = 1)

omit [Fintype Y] in
open scoped Classical in
theorem budget (K : AddSubgroup X) (n : Fintype.card X = 8) (t : X → ℤ)
    (pm : IsSign t) (total : (∑ x, t x * (if x ∈ K then -6 else 2)) = -28) :
    Fintype.card K = 4 ∧ ∃ a, a ∉ K ∧ ∀ u, t u = if u ∈ K ∨ u = a then 1 else -1 := by
  let E := univ.filter fun u => u ∈ K ∧ t u = -1
  let F := out K t
  have eq (x : X) :
      t x * (if x ∈ K then -6 else 2) = -2 - 4*(if x ∈ K then 1 else 0) +
        12*(if x ∈ K ∧ t x = -1 then 1 else 0) + 4*(if x ∉ K ∧ t x = 1 then 1 else 0) := by
    by_cases hx : x ∈ K <;> rcases pm x with h|h <;> simp [hx,h]
  simp_rw [eq] at total
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,n,nsmul_eq_mul,
    ← mul_sum,← mul_sum,← mul_sum,sum_boole,sum_boole,sum_boole,
    ← Fintype.card_subtype (fun x => x ∈ K)] at total
  change (8:ℕ) * (-2:ℤ) - 4*(Fintype.card K:ℤ) + 12*(E.card:ℤ) + 4*(F.card:ℤ) = -28 at total
  have sub : F ⊆ univ.filter (fun u => u ∉ K) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩
  have le := card_le_card sub
  have add := card_filter_add_card_filter_not (s:=univ) (fun u => u ∈ K)
  rw [card_univ,n,← Fintype.card_subtype (fun x => x ∈ K)] at add
  have d := K.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,n] at d
  have fin : ∀ i : Fin 9, i.val ∣ 8 → 3 ≤ i.val → i.val = 4 ∨ i.val = 8 := by decide
  have k : Fintype.card K = 4 ∨ Fintype.card K = 8 :=
    fin ⟨Fintype.card K,show Fintype.card K < 9 by omega⟩ d
      (show 3 ≤ Fintype.card K by omega)
  have sz : Fintype.card K = 4 := by omega
  have no : E = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨a,ha⟩ := card_eq_one.mp (show F.card = 1 by omega)
  have tag (x : X) : (x ∉ K ∧ t x = 1) ↔ x = a := by
    have r := show x ∈ F ↔ x ∈ ({a} : Finset X) by rw [ha]
    simpa [F,out] using r
  refine ⟨sz,a,((tag a).mpr rfl).1,fun u => ?_⟩
  by_cases mem : u ∈ K
  · rw [ite_eq_left (Or.inl mem)]
    exact (pm u).resolve_right (fun h => by
      have m : u ∈ E := mem_filter.mpr ⟨mem_univ _,mem,h⟩
      rw [no] at m; contradiction)
  split
  · rename_i yes
    exact ((tag u).mpr (yes.resolve_left mem)).2
  rename_i ne
  exact (pm u).resolve_left fun e => ne (.inr ((tag u).mp ⟨mem,e⟩))

variable {r : X → Y → ℤ} (T : Tableau r)
include T

open scoped Classical in
theorem Tableau.choose : ∃ x b, ∀ v, r x (b+v) = r x b * pole v := by
  have ex : ∃ x, (∑ y, r x y) < -2 := by
    by_contra! h
    have a := sum_le_sum (s := univ) fun x _ => h x
    rw [T.total,sum_const,card_univ,T.left,nsmul_eq_mul] at a
    norm_num at a
  obtain ⟨x,hx⟩ := ex
  exact ⟨x,puncture _ T.right (T.sign x) (by have := T.odd x; dsimp at this; omega)⟩

theorem Tableau.expand {B : X → Y → ℤ}
    (rect : ∀ x y u v, r (x + u) (y + v) * r (x + u) y * r x (y + v) * r x y = B u v)
    {x : X} {b : Y} (hb : ∀ v, r x (b + v) = r x b * pole v) (u : X) (v : Y) :
    r (x+u) (b+v) = r (x+u) b * (pole v * B u v) := by
  have e := rect x b u v
  rw [hb] at e
  rw [← e]
  rcases T.sign (x+u) b with h|h <;> rcases T.sign x b with j|j <;>
    rcases (show pole v = 1 ∨ pole v = -1 from by unfold pole; split <;> simp) with w|w <;>
    rw [h,j,w] <;> ring

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
