/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A cyclic tripartite graph attaining the exact bound

Label the vertices by three consecutive intervals A, B, C. All arcs run
from A to B, B to C, or C to A. The count below works for arbitrary part sizes,
including empty parts. It specializes to balanced intervals at the end.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

open scoped Classical in
/-- The three classes of the cyclic tripartition. -/
inductive TripartiteClass where
  | first
  | second
  | third

open scoped Classical in
/-- The next part in the cyclic orientation of the three classes. -/
@[simp] def successor : TripartiteClass → TripartiteClass
  | .first => .second
  | .second => .third
  | .third => .first

variable {N a b c : ℕ}

open scoped Classical in
/-- The class containing a vertex in the disjoint sum of the three parts. -/
@[simp] def part : Fin a ⊕ (Fin b ⊕ Fin c) → TripartiteClass
  | .inl _ => .first
  | .inr (.inl _) => .second
  | .inr (.inr _) => .third

open scoped Classical in
/-- The complete cyclic tripartite orientation on a given partition. -/
def cyclic (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (u v : Fin N) : Prop :=
  successor (part (e u)) = part (e v)

open scoped Classical in
theorem cyclic_oriented (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) : oriented (cyclic e) := by
  unfold oriented cyclic
  constructor
  · intro u
    cases part (e u) <;> simp [successor]
  · intro u v huv
    rw [← huv]
    cases part (e u) <;> simp [successor]

open scoped Classical in
/-- Every directed two-edge path has a closing arc, so its diagonal is present. -/
theorem cyclic_clean (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) : clean (cyclic e) := by
  rintro ⟨u, v, w, x, _, _, _, _, _, _, huv, hvw, _, _, _, hwu, _, _⟩
  apply hwu
  unfold cyclic at *
  rw [← hvw, ← huv]
  cases part (e u) <;> rfl

open scoped Classical in
private theorem sum_parts (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) (f : Fin N → ℤ) :
    (∑ x, f x) = (∑ x : Fin a, f (e.symm (.inl x))) +
      ((∑ y : Fin b, f (e.symm (.inr (.inl y)))) +
        (∑ z : Fin c, f (e.symm (.inr (.inr z))))) := by
  rw [← e.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]

open scoped Classical in
private theorem cyclic_arcs (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) :
    arcs (cyclic e) univ = (a : ℤ) * b + (b : ℤ) * c + (c : ℤ) * a := by
  simp only [arcs, deg, sum_parts e]
  simp [cyclic, Fdf.bit]
  ring

open scoped Classical in
private theorem cyclic_squares (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) :
    squares (cyclic e) univ =
      (a : ℤ) * (b : ℤ) ^ 2 + (b : ℤ) * (c : ℤ) ^ 2 + (c : ℤ) * (a : ℤ) ^ 2 := by
  simp only [squares, deg, sum_parts e]
  simp [cyclic, Fdf.bit]
  ring

open scoped Classical in
private theorem cyclic_adj_squares (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) :
    squares (adj (cyclic e)) univ =
      (a : ℤ) * ((b : ℤ) + c) ^ 2 + (b : ℤ) * ((a : ℤ) + c) ^ 2 +
        (c : ℤ) * ((a : ℤ) + b) ^ 2 := by
  simp only [squares, deg, sum_parts e]
  simp [cyclic, adj, Fdf.bit]
  ring

open scoped Classical in
private theorem cyclic_tri6 (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) :
    tri6 (adj (cyclic e)) univ = 6 * (a : ℤ) * b * c := by
  simp only [tri6, sum_parts e]
  simp [cyclic, adj, Fdf.bit]
  ring

open scoped Classical in
/-- Twice the FDF triple count of a cyclic blow-up of part sizes `a, b, c`. -/
def cyclicCount2 (a b c : ℕ) : ℤ :=
  2 * (a : ℤ) * b * c + (a : ℤ) * ((a : ℤ) - 1) * b +
    (b : ℤ) * ((b : ℤ) - 1) * c + (c : ℤ) * ((c : ℤ) - 1) * a

open scoped Classical in
theorem cyclicCount2_balanced (N : ℕ) :
    cyclicCount2 ((N + 2) / 3) ((N + 1) / 3) (N / 3) = (fdfExactBound2 N : ℤ) := by
  obtain ⟨n, rfl | rfl | rfl⟩ :
      ∃ n : ℕ, N = 3 * n ∨ N = 3 * n + 1 ∨ N = 3 * n + 2 := ⟨N / 3, by omega⟩
  · rw [cast_fdfExactBound2_mul3, show (3 * n + 2) / 3 = n by omega,
      show (3 * n + 1) / 3 = n by omega, show 3 * n / 3 = n by omega]
    unfold cyclicCount2; ring
  · rw [cast_fdfExactBound2_mul3_add1, show (3 * n + 1 + 2) / 3 = n + 1 by omega,
      show (3 * n + 1 + 1) / 3 = n by omega, show (3 * n + 1) / 3 = n by omega]
    unfold cyclicCount2; push_cast; ring
  · rw [cast_fdfExactBound2_mul3_add2, show (3 * n + 2 + 2) / 3 = n + 1 by omega,
      show (3 * n + 2 + 1) / 3 = n + 1 by omega, show (3 * n + 2) / 3 = n by omega]
    unfold cyclicCount2; push_cast; ring

open scoped Classical in
/-- The four contributions correspond to ABC, AAB, BBC, and CCA triples. -/
theorem cyclic_card (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) :
    2 * ((FDF N (cyclic e)).card : ℤ) =
      2 * (a : ℤ) * b * c + (a : ℤ) * ((a : ℤ) - 1) * b +
      (b : ℤ) * ((b : ℤ) - 1) * c + (c : ℤ) * ((c : ℤ) - 1) * a := by
  have h := globalSum3_eq univ (cyclic e) (cyclic_oriented e)
  rw [globalCount_eq, cyclic_adj_squares, cyclic_tri6, cyclic_squares, cyclic_arcs] at h
  unfold FDF
  apply mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
  rw [← mul_assoc, show (3 : ℤ) * 2 = 6 by norm_num, h]
  ring

open scoped Classical in
/-- The canonical equivalence between `Fin N` and three parts whose sizes differ by at most one.
-/
def balancedSplit (N : ℕ) :
    Fin N ≃ Fin ((N + 2) / 3) ⊕ (Fin ((N + 1) / 3) ⊕ Fin (N / 3)) :=
  let a := (N + 2) / 3
  let b := (N + 1) / 3
  let c := N / 3
  let h : N = a + (b + c) := by
    dsimp [a, b, c]
    omega
  ((finCongr h).trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv.symm)

open scoped Classical in
/-- The balanced cyclic tripartite construction on the canonical vertex set. -/
def balanced (N : ℕ) : Fin N → Fin N → Prop := cyclic (balancedSplit N)

open scoped Classical in
theorem balanced_oriented (N : ℕ) : oriented (balanced N) := cyclic_oriented (balancedSplit N)

open scoped Classical in
theorem balanced_clean (N : ℕ) : clean (balanced N) := cyclic_clean (balancedSplit N)

open scoped Classical in
theorem balancedSplit_card (N : ℕ) :
    2 * (FDF N (cyclic (balancedSplit N))).card = fdfExactBound2 N := by
  change 2 * (FDF N (balanced N)).card = fdfExactBound2 N
  exact_mod_cast (show 2 * ((FDF N (balanced N)).card : ℤ) = (fdfExactBound2 N : ℤ) by
    rw [balanced, cyclic_card]
    exact cyclicCount2_balanced N)

open scoped Classical in
theorem balanced_card (N : ℕ) : 2 * (FDF N (balanced N)).card = fdfExactBound2 N :=
  balancedSplit_card N

open scoped Classical in
theorem balanced_card_half (N : ℕ) : (FDF N (balanced N)).card = fdfExactBound N := by
  unfold fdfExactBound
  rw [← balanced_card]
  omega

open scoped Classical in
/-- Attainment proves that the doubled bound is even, including at zero. -/
theorem two_mul_fdfExactBound (N : ℕ) : 2 * fdfExactBound N = fdfExactBound2 N := by
  rw [← balanced_card_half, balanced_card]

open scoped Classical in
/-- For every vertex count the balanced graph realizes the proposed count. -/
theorem fdf_exact_sharp_all_N (N : ℕ) :
    ∃ Γ : Fin N → Fin N → Prop, oriented Γ ∧ clean Γ ∧
      2 * (FDF N Γ).card = fdfExactBound2 N :=
  ⟨balanced N, balanced_oriented N, balanced_clean N, balanced_card N⟩

open scoped Classical in
theorem fdfExactBound2_attained (N : ℕ) :
    ∃ Γ : Fin N → Fin N → Prop, oriented Γ ∧ clean Γ ∧
      2 * (FDF N Γ).card = fdfExactBound2 N :=
  fdf_exact_sharp_all_N N

end FonDerFlaassV2
