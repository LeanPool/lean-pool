/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The free coordinates in BFPS (3.12) split into independent diagonals.
An increment on each diagonal is the distance from a parent to its right child. -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The nonnegative increments of each diagonal, indexed by its terminal column. -/
abbrev RowTailIncrements (N : ℕ) := (i : Fin N) → Fin i.val → ℕ

open Classical in
/-- The sum of the first `s` increments of a diagonal. -/
def rowTailPrefix {k : ℕ} (d : Fin k → ℕ) (s : ℕ) : ℕ :=
  ∑ r ∈ Finset.range s, if h : r < k then d ⟨r, h⟩ else 0

open Classical in
@[simp] theorem rowTailPrefix_zero {k : ℕ} (d : Fin k → ℕ) : rowTailPrefix d 0 = 0 := by
  simp [rowTailPrefix]

open Classical in
theorem rowTailPrefix_succ {k s : ℕ} (d : Fin k → ℕ) (h : s < k) :
    rowTailPrefix d (s + 1) = rowTailPrefix d s + d ⟨s, h⟩ := by
  simp only [rowTailPrefix, Finset.sum_range_succ, dite_eq_left h]

open Classical in
theorem rowTailPrefix_full {k : ℕ} (d : Fin k → ℕ) :
    rowTailPrefix d k = ∑ r, d r := by
  exact (Fin.sum_univ_eq_sum_range (fun r => if h : r < k then d ⟨r, h⟩ else 0) k).symm.trans
    (Finset.sum_congr rfl fun r _ => dite_eq_left r.isLt)

open Classical in
/-- The terminal column of the diagonal through a coordinate. -/
def rowTailDiagonal {N : ℕ} (n : Fin N) (k : Fin (n.val + 1)) : Fin N :=
  ⟨N - 1 - n.val + k.val, by have := n.isLt; have := k.isLt; omega⟩

open Classical in
/-- Fill the triangle by accumulating the increments from the given left edge. -/
def rowTailArray {N : ℕ} (x : Fin N → ℤ) (d : RowTailIncrements N) : ParticleArray N :=
  fun n k =>
    let i := rowTailDiagonal n k
    x i.rev + (rowTailPrefix (d i) k.val : ℤ)

open Classical in
theorem rowTailArray_edge {N : ℕ} (x : Fin N → ℤ) (d : RowTailIncrements N) :
    arrayEdge (rowTailArray x d) = x := by
  funext n
  have he : (rowTailDiagonal n 0).rev = n := by
    apply Fin.ext
    have := n.isLt
    simp [rowTailDiagonal, Fin.val_rev]
    omega
  simp [arrayEdge, rowTailArray, he]

open Classical in
theorem rowTailArray_relaxed {N : ℕ} (x : Fin N → ℤ) (d : RowTailIncrements N) :
    arrayRelaxed (rowTailArray x d) := by
  intro n hn k
  have he : rowTailDiagonal (⟨n.val + 1, hn⟩ : Fin N) k.succ = rowTailDiagonal n k := by
    apply Fin.ext
    simp only [rowTailDiagonal, Fin.val_succ]
    omega
  have hk : k.val < (rowTailDiagonal n k).val := by
    change k.val < N - 1 - n.val + k.val
    omega
  dsimp only [rowTailArray]
  rw [he, Fin.val_succ, rowTailPrefix_succ _ hk]
  omega

open Classical in
theorem rowTailArray_top {N : ℕ} (x : Fin N → ℤ) (d : RowTailIncrements N) (i : Fin N) :
    arrayTop (rowTailArray x d) i = x i.rev + (∑ k, d i k : ℕ) := by
  have hi := i.isLt
  have he : rowTailDiagonal (⟨N - 1, by omega⟩ : Fin N)
      (⟨i.val, by omega⟩ : Fin (N - 1 + 1)) = i := by
    apply Fin.ext
    simp [rowTailDiagonal]
  change (fun r : Fin N => x r.rev + (rowTailPrefix (d r) i.val : ℤ))
      (rowTailDiagonal (⟨N - 1, by omega⟩ : Fin N) ⟨i.val, by change i.val < N - 1 + 1; omega⟩) = _
  simpa only [rowTailPrefix_full] using congrArg
    (fun r : Fin N => x r.rev + (rowTailPrefix (d r) i.val : ℤ)) he

open Classical in
/-- Recover the increments by subtracting adjacent entries of each diagonal. -/
def rowTailDifferences {N : ℕ} (A : ParticleArray N) : RowTailIncrements N :=
  fun i k =>
    have hi := i.isLt
    have hk := k.isLt
    let n : Fin N := ⟨i.rev.val + k.val, by simp only [Fin.val_rev]; omega⟩
    let hn : n.val + 1 < N := by change i.rev.val + k.val + 1 < N; rw [Fin.val_rev]; omega
    let j : Fin (n.val + 1) := ⟨k.val, by dsimp [n]; omega⟩
    (A ⟨n.val + 1, hn⟩ j.succ - A n j).toNat

open Classical in
private theorem rowTailArray_step {N : ℕ} (x : Fin N → ℤ) (d : RowTailIncrements N)
    (n : Fin N) (hn : n.val + 1 < N) (k : Fin (n.val + 1)) :
    rowTailArray x d ⟨n.val + 1, hn⟩ k.succ =
      rowTailArray x d n k + (d (rowTailDiagonal n k) ⟨k.val, by
        change k.val < N - 1 - n.val + k.val
        omega⟩ : ℤ) := by
  have he : rowTailDiagonal (⟨n.val + 1, hn⟩ : Fin N) k.succ = rowTailDiagonal n k := by
    apply Fin.ext
    simp only [rowTailDiagonal, Fin.val_succ]
    omega
  have hk : k.val < (rowTailDiagonal n k).val := by
    change k.val < N - 1 - n.val + k.val
    omega
  have hh := congrArg (fun r : Fin N => x r.rev + (rowTailPrefix (d r) (k.val + 1) : ℤ)) he
  rw [rowTailPrefix_succ _ hk, Int.natCast_add, ← add_assoc] at hh
  exact hh

open Classical in
theorem rowTailDifferences_array {N : ℕ} (x : Fin N → ℤ) (d : RowTailIncrements N) :
    rowTailDifferences (rowTailArray x d) = d := by
  funext i k
  have hi := i.isLt
  have hk := k.isLt
  let n : Fin N := ⟨i.rev.val + k.val, by simp only [Fin.val_rev]; omega⟩
  have hn : n.val + 1 < N := by change i.rev.val + k.val + 1 < N; rw [Fin.val_rev]; omega
  let j : Fin (n.val + 1) := ⟨k.val, by dsimp [n]; omega⟩
  have he : rowTailDiagonal n j = i := by
    apply Fin.ext
    simp only [rowTailDiagonal, n, j, Fin.val_rev]
    omega
  change (rowTailArray x d ⟨n.val + 1, hn⟩ j.succ - rowTailArray x d n j).toNat = d i k
  rw [rowTailArray_step, add_sub_cancel_left]
  simp only [Int.toNat_natCast]
  have hc (r q : Fin N) (hr : r = q) (u : Fin r.val) (v : Fin q.val)
      (hu : u.val = v.val) : d r u = d q v := by
    subst q
    rw [Fin.ext hu]
  exact hc _ _ he _ _ rfl

open Classical in
private theorem rowTailDifferences_at {N : ℕ} (A : ParticleArray N)
    (n : Fin N) (hn : n.val + 1 < N) (k : Fin (n.val + 1)) :
    rowTailDifferences A (rowTailDiagonal n k) ⟨k.val, by
        change k.val < N - 1 - n.val + k.val
        omega⟩ =
      (A ⟨n.val + 1, hn⟩ k.succ - A n k).toNat := by
  have hi := k.isLt
  have hn' := n.isLt
  have he : (rowTailDiagonal n k).rev.val + k.val = n.val := by
    simp only [rowTailDiagonal, Fin.val_rev]
    omega
  let n' : Fin N := ⟨(rowTailDiagonal n k).rev.val + k.val, he.symm ▸ hn'⟩
  have hh : n' = n := Fin.ext he
  -- Use an auxiliary congruence with an independent row index.
  have hc (m : Fin N) (hm : m.val + 1 < N) (j : Fin (m.val + 1))
      (em : m = n) (ej : j.val = k.val) :
      A ⟨m.val + 1, hm⟩ j.succ - A m j =
        A ⟨n.val + 1, hn⟩ k.succ - A n k := by
    subst m
    cases Fin.ext ej
    rfl
  unfold rowTailDifferences
  apply congrArg Int.toNat
  exact hc n' _ _ hh rfl

open Classical in
theorem rowTailArray_differences {N : ℕ} (A : ParticleArray N) (hA : arrayRelaxed A) :
    rowTailArray (arrayEdge A) (rowTailDifferences A) = A := by
  funext n k
  obtain ⟨s, hs⟩ := k
  induction s generalizing n with
  | zero =>
    exact congrFun (rowTailArray_edge (arrayEdge A) (rowTailDifferences A)) n
  | succ s ih =>
    let m : Fin N := ⟨n.val - 1, by have := n.isLt; omega⟩
    have hm : m.val + 1 < N := by have := n.isLt; dsimp [m]; omega
    let j : Fin (m.val + 1) := ⟨s, by dsimp [m]; omega⟩
    have he : (⟨m.val + 1, hm⟩ : Fin N) = n := by
      apply Fin.ext
      dsimp [m]
      omega
    have H : rowTailArray (arrayEdge A) (rowTailDifferences A) ⟨m.val + 1, hm⟩ j.succ =
        A ⟨m.val + 1, hm⟩ j.succ := by
      have hj : rowTailArray (arrayEdge A) (rowTailDifferences A) m j = A m j := ih m j.isLt
      rw [rowTailArray_step _ _ m hm j, rowTailDifferences_at _ m hm j, hj,
        Int.toNat_of_nonneg (sub_nonneg.mpr (hA m hm j))]
      omega
    have htransport (r : Fin N) (hr : r = ⟨m.val + 1, hm⟩) (hb : s + 1 < r.val + 1) :
        rowTailArray (arrayEdge A) (rowTailDifferences A) r ⟨s + 1, hb⟩ =
          A r ⟨s + 1, hb⟩ := by
      subst r
      exact H
    exact htransport n he.symm hs

open Classical in
/-- Arrays with the prescribed edge and relaxed inequalities are products of diagonals. -/
noncomputable def rowTailArrayEquiv {N : ℕ} (x : Fin N → ℤ) :
    RowTailIncrements N ≃ {A : ParticleArray N // arrayEdge A = x ∧ arrayRelaxed A} where
  toFun d := ⟨rowTailArray x d, rowTailArray_edge x d, rowTailArray_relaxed x d⟩
  invFun A := rowTailDifferences A.val
  left_inv := rowTailDifferences_array x
  right_inv A := by
    apply Subtype.ext
    change rowTailArray x (rowTailDifferences A.val) = A.val
    exact (congrArg (fun edge => rowTailArray edge (rowTailDifferences A.val))
      A.property.1.symm).trans
      (rowTailArray_differences A.val A.property.2)

end KPZDirectedLandscape.TASEP
