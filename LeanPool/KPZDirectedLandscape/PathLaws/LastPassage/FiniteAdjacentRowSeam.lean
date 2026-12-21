/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.LeftOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.RightOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.PrefixRows
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.AdjacentRowSuffix

/-! # Finite adjacent row seam -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- Interior coordinates of `PathLaws.Simplex.withEndpoints` recover the jump tuple. -/
theorem withEndpoints_eq_interior {k : ℕ} (x y : ℝ) (t : Fin k → ℝ)
    (i : Fin (k + 2)) (j : Fin k) (h : i.val = j.val + 1) :
    PathLaws.Simplex.withEndpoints k x y t i = t j := by
  -- Identify the interior index and evaluate the endpoint extension.
  have hi : i = j.castSucc.succ := Fin.ext h
  rw [hi]
  simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]

/-- Split `pathLength` at an adjacent-row seam, as in
`lastPassage_comp_adjacent_rows_provider`. -/
theorem pathLength_split_adjacent_rows {a b : ℕ} (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2)
    (t : jumpSimplex (a + b + 1) xy)
    (l : jumpSimplex a (xy.leftOfSeam z))
    (r : jumpSimplex b (xy.rightOfSeam z))
    (hl : ∀ i : Fin a, t.val ⟨i.val, by omega⟩ = l.val i)
    (hz : t.val ⟨a, by omega⟩ = z.val)
    (hr : ∀ i : Fin b, t.val ⟨a + 1 + i.val, by omega⟩ = r.val i) :
    pathLength f xy t =
      pathLength (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) l +
      pathLength (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) r := by
  -- Extended coordinates on each block retain the initial, seam and final times.
  have hleft (i : Fin (a + 2)) :
      PathLaws.Simplex.withEndpoints (a + b + 1) xy.val.1 xy.val.2 t.val
        ⟨i.val, by omega⟩ =
      PathLaws.Simplex.withEndpoints a xy.val.1 z.val l.val i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, Fin.mk_zero, PathLaws.Simplex.withEndpoints, Fin.cons_zero]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [withEndpoints_eq_interior _ _ _ _ ⟨a, by omega⟩ (by simp)]
        simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using hz
      · rw [withEndpoints_eq_interior _ _ _ _ ⟨j.val, by omega⟩ (by simp)]
        simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using hl j
  have hright (i : Fin (b + 2)) :
      PathLaws.Simplex.withEndpoints (a + b + 1) xy.val.1 xy.val.2 t.val
        ⟨a + 1 + i.val, by omega⟩ =
      PathLaws.Simplex.withEndpoints b z.val xy.val.2 r.val i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [withEndpoints_eq_interior _ _ _ _ ⟨a, by omega⟩ (by simp)]
      simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_zero] using hz
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · have hi : (⟨a + 1 + (Fin.last b).succ.val, by omega⟩ : Fin (a + b + 1 + 2)) =
            (Fin.last (a + b + 1)).succ := by ext; simp; omega
        rw [hi]
        simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
      · rw [withEndpoints_eq_interior _ _ _ _ ⟨a + 1 + j.val, by omega⟩ (by simp; omega)]
        simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using hr j
  -- The row sum splits into disjoint prefix and suffix blocks.
  let F (j : Fin ((a + 1) + (b + 1))) : ℝ :=
    f ⟨j.val, by omega⟩
      (PathLaws.Simplex.withEndpoints (a + b + 1) xy.val.1 xy.val.2 t.val
        ⟨j.val + 1, by omega⟩) -
    f ⟨j.val, by omega⟩
      (PathLaws.Simplex.withEndpoints (a + b + 1) xy.val.1 xy.val.2 t.val
        ⟨j.val, by omega⟩)
  have hs : pathLength f xy t = ∑ j, F j := by
    unfold pathLength
    rw [← Fin.sum_congr' F (show a + b + 1 + 1 = (a + 1) + (b + 1) by omega)]
    rfl
  rw [hs, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    dsimp [F, pathLength, prefixRows, TimeInterval.leftOfSeam]
    exact congrArg₂ (fun x y => f ⟨j.val, by omega⟩ x - f ⟨j.val, by omega⟩ y)
      (hleft j.succ) (hleft j.castSucc)
  · apply Finset.sum_congr rfl
    intro j _
    dsimp [F, pathLength, adjacentRowSuffix, TimeInterval.rightOfSeam]
    exact congrArg₂ (fun x y => f ⟨a + 1 + j.val, by omega⟩ x -
      f ⟨a + 1 + j.val, by omega⟩ y) (hright j.succ) (hright j.castSucc)

/-- Glue two `jumpSimplex` tuples with their common seam coordinate, as in
`lastPassage_comp_adjacent_rows_provider`. -/
theorem adjacent_rows_glue_mem {a b : ℕ} (xy : TimeInterval)
    (z : Set.Icc xy.val.1 xy.val.2)
    (l : jumpSimplex a (xy.leftOfSeam z))
    (r : jumpSimplex b (xy.rightOfSeam z)) :
    (fun i : Fin (a + b + 1) =>
      Fin.append l.val (Fin.cons z.val r.val) ⟨i.val, by omega⟩) ∈
        jumpSimplex (a + b + 1) xy := by
  -- The seam followed by the right tuple is bounded and monotone.
  let v : Fin (b + 1) → ℝ := Fin.cons z.val r.val
  have hvlo (i : Fin (b + 1)) : z.val ≤ v i := by
    refine Fin.cases (le_refl _) (fun j => r.property.1.1 j) i
  have hvhi (i : Fin (b + 1)) : v i ≤ xy.val.2 := by
    refine Fin.cases z.property.2 (fun j => r.property.1.2 j) i
  have hvm : Monotone v := by
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      exact hvlo j
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact False.elim (by simp at h)
      · intro h
        exact r.property.2 (by simpa using h)
  -- The appended tuple stays within the original interval.
  have hlo (i : Fin (a + (b + 1))) :
      xy.val.1 ≤ Fin.append l.val v i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact l.property.1.1 j
    · intro j
      simpa only [Fin.append_right] using z.property.1.trans (hvlo j)
  have hhi (i : Fin (a + (b + 1))) :
      Fin.append l.val v i ≤ xy.val.2 := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left] using (l.property.1.2 j).trans z.property.2
    · intro j
      simpa only [Fin.append_right] using hvhi j
  -- Monotonicity holds within each block and across the seam.
  have hm : Monotone (Fin.append l.val v) := by
    intro i j hij
    revert hij
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ j
      · intro j h
        simp only [Fin.append_left]
        exact l.property.2 (by simpa only [Fin.le_def, Fin.val_castAdd] using h)
      · intro j _
        simpa only [Fin.append_left, Fin.append_right] using
          (l.property.1.2 i).trans (hvlo j)
    · intro i
      refine Fin.addCases ?_ ?_ j
      · intro j h
        have hi := i.isLt
        have hj := j.isLt
        simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at h
        omega
      · intro j h
        simp only [Fin.append_right]
        exact hvm (by simpa only [Fin.le_def, Fin.val_natAdd, Nat.add_le_add_iff_left] using h)
  exact ⟨⟨fun i => hlo ⟨i.val, by omega⟩, fun i => hhi ⟨i.val, by omega⟩⟩,
    fun i j h => hm (show (⟨i.val, by omega⟩ : Fin (a + (b + 1))) ≤
      ⟨j.val, by omega⟩ from h)⟩

end PathLaws.DL

end
