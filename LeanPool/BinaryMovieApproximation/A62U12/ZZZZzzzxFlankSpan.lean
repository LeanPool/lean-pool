/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzuPinnedOrigin

/-! Exact flank extent, with one more A than B on each side.
No unobserved guard outside the quoted S3 window is needed. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped NNReal
/-- Leftmost boundary index used to test the specified flanks. -/
def startIx (k : ℕ) : ℤ := -2*(k:ℤ)
/-- Rightmost boundary index used to test the specified flanks. -/
def stopIx (k : ℕ) : ℤ := 2*(k:ℤ)+3
/-- Total allowable extent of one flank from its long and short duration constraints. -/
def reach (k : ℕ) (v z : ℝ) := ((k:ℝ)+1)*v+(k:ℝ)*z
theorem tested_A {k u v z J s} (h : s ∈ specified k u v z J) (i : ℤ) (lo : -(k : ℤ) ≤ i) (hi :
    i ≤ (k : ℤ) + 1) :
    s (2*i)∈times u v := by
  have e := h (false,i) (Finset.mem_union_left _
    (Finset.mem_map.mpr ⟨i,Finset.mem_Icc.mpr ⟨lo,hi⟩,rfl⟩))
  simpa [uncenter,atIx,gateCells] using e
theorem tested_B {k u v z J s} (h : s ∈ specified k u v z J) (i : ℤ) (lo : -(k : ℤ) ≤ i) (hi :
    i ≤ (k : ℤ)) (ne : i ≠ 0) :
    s (2*i+1)∈times 0 z := by
  have mem : i∈insert 0 (flankB k) := by simp [flankB,lo,hi]
  have e := h (true,i) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,mem,rfl⟩))
  simpa [uncenter,atIx,gateCells,ne] using e
theorem tested_center {k u v z J s} (h : s ∈ specified k u v z J) : s 1∈J := by
  have mem : (0:ℤ)∈insert 0 (flankB k) := Finset.mem_insert_self ..
  have e := h (true,0) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨0,mem,rfl⟩))
  simpa [uncenter,atIx,gateCells] using e
theorem span_bound {k u v z J s} (h : s ∈ specified k u v z J) (r : ℕ) (le : r ≤ k) :
    edge s 1-edge s (startIx r)≤reach r v z ∧ edge s (stopIx r)-edge s 2≤reach r v z := by
  induction r with
  | zero =>
    have a := (tested_A h 0 (by omega) (by omega)).2
    have b := (tested_A h 1 (by omega) (by omega)).2
    have e := edge_next s 0;have f := edge_next s 2
    norm_num [reach,startIx,stopIx] at *;constructor <;> linarith
  | succ r ih =>
    obtain ⟨l,t⟩ := ih (by omega)
    let i : ℤ := -(r:ℤ)-1;let j : ℤ := (r:ℤ)+1
    have a := (tested_A h i (by dsimp [i];omega) (by dsimp [i];omega)).2
    have b := (tested_B h i (by dsimp [i];omega) (by dsimp [i];omega) (by dsimp [i];omega)).2
    have d := (tested_B h j (by dsimp [j];omega) (by dsimp [j];omega) (by dsimp [j];omega)).2
    have f := (tested_A h (j+1) (by dsimp [j];omega) (by dsimp [j];omega)).2
    have l0 : startIx (r+1)=2*i := by dsimp [startIx,i];ring
    have l1 : 2*i+1+1=startIx r := by dsimp [startIx,i];ring
    have r0 : stopIx r=2*j+1 := by dsimp [stopIx,j];ring
    have r1 : 2*j+1+1=2*(j+1) := by ring
    have r2 : stopIx (r+1)=2*(j+1)+1 := by dsimp [stopIx,j];ring
    have e1 := edge_next s (2*i);have e2 := edge_next s (2*i+1);rw [l1] at e2
    have e3 := edge_next s (2*j+1);rw [r1,←r0] at e3
    have e4 := edge_next s (2*(j+1));rw [←r2] at e4
    rw [l0];rw [←r0] at d;unfold reach at *;push_cast;constructor <;> nlinarith
theorem active_ix (k : ℕ) (i : Ix) (h : i ∈ selected (flankA k) (insert 0 (flankB k))) :
    startIx k≤atIx i ∧ atIx i+1≤stopIx k := by
  rcases Finset.mem_union.mp h with hl|hr
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hl
    rcases Finset.mem_Icc.mp hi with ⟨l, r⟩
    change startIx k ≤ atIx (false, i) ∧ atIx (false, i) + 1 ≤ stopIx k
    simp [atIx, startIx, stopIx]
    omega
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hr
    rcases Finset.mem_insert.mp hi with rfl|d
    · change startIx k ≤ atIx (true, 0) ∧ atIx (true, 0) + 1 ≤ stopIx k
      simp [atIx, startIx, stopIx]
      omega
    · obtain ⟨l, r⟩ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase d)
      change startIx k ≤ atIx (true, i) ∧ atIx (true, i) + 1 ≤ stopIx k
      simp [atIx, startIx, stopIx]
      omega
end A62U12.Ideal
