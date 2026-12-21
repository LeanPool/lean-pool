/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing

/-! # Finite extremal ordered start rows -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

private theorem gap_row {N : ℕ} (f : RowProfiles N) (l r : Fin (N + 1))
    (hlr : l ≤ r) (i : Fin (r.val - l.val)) (z : ℝ) :
    gap (rowSlice f l r hlr) i z =
      gap f ⟨l.val + i.val, by have := i.isLt; have := r.isLt; omega⟩ z := by
  simp only [gap, rowSlice, Fin.val_succ, Fin.val_castSucc]
  apply congrArg₂ (· - ·)
  · apply congrArg (fun j => f j z)
    apply Fin.ext
    dsimp
    omega
  · apply congrArg (fun j => f j z)
    exact Fin.ext rfl

private theorem gap_partition_rows {N : ℕ} (f : RowProfiles N) (l q r : Fin (N + 1))
    (hlq : l ≤ q) (hqr : q ≤ r) {xy : TimeInterval} (γ : jumpSimplex (r.val - l.val) xy) :
    gapSum (rowSlice f l r (hlq.trans hqr)) γ =
      (∑ i : Fin (q.val - l.val),
        gap f ⟨l.val + i.val, by have := i.isLt; have := r.isLt; omega⟩
          (γ.val ⟨i.val, by have := i.isLt; omega⟩)) +
      ∑ i : Fin (r.val - q.val),
        gap f ⟨q.val + i.val, by have := i.isLt; have := r.isLt; omega⟩
          (γ.val ⟨q.val - l.val + i.val, by have := i.isLt; omega⟩) := by
  -- Split the gap sum at the absolute row q.
  unfold gapSum
  have h : r.val - l.val = (q.val - l.val) + (r.val - q.val) := by omega
  have hsplit {a b c : ℕ} (h : c = a + b) (g : Fin c → ℝ) :
      ∑ i, g i = (∑ i : Fin a, g ⟨i.val, by have := i.isLt; omega⟩) +
        ∑ i : Fin b, g ⟨a + i.val, by have := i.isLt; omega⟩ := by
    subst c
    exact Fin.sum_univ_add g
  rw [hsplit h]
  simp_rw [gap_row]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- The mixed-row comparison used in DOV L:sheet-lem after E:mono-mono follows
by adapting the sorting argument of L:mono-path. At a common starting time,
the path with the longer row interval and later endpoint has later jumps on
the shared edges. -/
theorem greatestOptimizer_ordered_start_rows {N : ℕ} (f : RowProfiles N)
    (l₁ l₂ r : Fin (N + 1)) (h₁₂ : l₁ ≤ l₂) (h₂r : l₂ ≤ r)
    (s y z : ℝ) (hsy : s ≤ y) (hyz : y ≤ z)
    (i : Fin (r.val - l₁.val)) (j : Fin (r.val - l₂.val))
    (hij : l₁.val + i.val = l₂.val + j.val) :
    (greatestOptimizer (rowSlice f l₂ r h₂r) ⟨(s, y), hsy⟩).val j ≤
      (greatestOptimizer (rowSlice f l₁ r (h₁₂.trans h₂r))
        ⟨(s, z), hsy.trans hyz⟩).val i := by
  let a : TimeInterval := ⟨(s, y), hsy⟩
  let b : TimeInterval := ⟨(s, z), hsy.trans hyz⟩
  let u := greatestOptimizer (rowSlice f l₂ r h₂r) a
  let v := greatestOptimizer (rowSlice f l₁ r (h₁₂.trans h₂r)) b
  -- Restrict the longer tuple to the common suffix, then sort with the short tuple.
  let suffix : jumpSimplex (r.val - l₂.val) b := ⟨fun j =>
    v.val ⟨l₂.val - l₁.val + j.val, by have := j.isLt; omega⟩, by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro j; exact v.property.1.1 _
      · intro j; exact v.property.1.2 _
      · intro j k hjk
        apply v.property.2
        change l₂.val - l₁.val + j.val ≤ l₂.val - l₁.val + k.val
        exact Nat.add_le_add_left hjk _⟩
  let m : jumpSimplex (r.val - l₂.val) a := ⟨_, min_mem a b (by rfl) u suffix⟩
  let sharedMax : jumpSimplex (r.val - l₂.val) b := ⟨_, max_mem a b hyz u suffix⟩
  let w : Fin (r.val - l₁.val) → ℝ := fun i =>
    if h : l₁.val + i.val < l₂.val then v.val i else
      max (v.val i) (u.val ⟨l₁.val + i.val - l₂.val, by have := i.isLt; omega⟩)
  have hwShared (i : Fin (r.val - l₁.val)) (hi : ¬ l₁.val + i.val < l₂.val) :
      w i = sharedMax.val ⟨l₁.val + i.val - l₂.val, by have := i.isLt; omega⟩ := by
    have hindex : (⟨l₂.val - l₁.val + (l₁.val + i.val - l₂.val),
        by have := i.isLt; omega⟩ : Fin (r.val - l₁.val)) = i :=
      Fin.ext (by dsimp; omega)
    dsimp [w, sharedMax, suffix]
    rw [dite_eq_right hi, hindex, max_comm]
  -- Keep the prefix and use maxima on the suffix; the boundary follows from v.
  have hw : w ∈ jumpSimplex (r.val - l₁.val) b := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases hi : l₁.val + i.val < l₂.val
      · simpa only [w, dite_eq_left hi] using v.property.1.1 i
      · rw [hwShared i hi]
        exact sharedMax.property.1.1 _
    · intro i
      by_cases hi : l₁.val + i.val < l₂.val
      · simpa only [w, dite_eq_left hi] using v.property.1.2 i
      · rw [hwShared i hi]
        exact sharedMax.property.1.2 _
    · intro i j hij
      by_cases hi : l₁.val + i.val < l₂.val <;> by_cases hj : l₁.val + j.val < l₂.val
      · simpa only [w, dite_eq_left hi, dite_eq_left hj] using v.property.2 hij
      · simpa only [w, dite_eq_left hi, dite_eq_right hj] using
          (v.property.2 hij).trans (le_max_left (v.val j)
            (u.val ⟨l₁.val + j.val - l₂.val, by have := j.isLt; omega⟩))
      · have : i.val ≤ j.val := hij
        omega
      · rw [hwShared i hi, hwShared j hj]
        apply sharedMax.property.2
        have : i.val ≤ j.val := hij
        change l₁.val + i.val - l₂.val ≤ l₁.val + j.val - l₂.val
        omega
  let M : jumpSimplex (r.val - l₁.val) b := ⟨w, hw⟩
  -- Sorting only permutes the gap terms on the shared absolute edges.
  have hg : gapSum (rowSlice f l₂ r h₂r) m +
      gapSum (rowSlice f l₁ r (h₁₂.trans h₂r)) M =
      gapSum (rowSlice f l₂ r h₂r) u +
      gapSum (rowSlice f l₁ r (h₁₂.trans h₂r)) v := by
    rw [gap_partition_rows f l₁ l₂ r h₁₂ h₂r M,
      gap_partition_rows f l₁ l₂ r h₁₂ h₂r v]
    have hp : (∑ k : Fin (l₂.val - l₁.val),
        gap f ⟨l₁.val + k.val, by have := k.isLt; have := r.isLt; omega⟩
          (M.val ⟨k.val, by have := k.isLt; omega⟩)) =
        ∑ k : Fin (l₂.val - l₁.val),
        gap f ⟨l₁.val + k.val, by have := k.isLt; have := r.isLt; omega⟩
          (v.val ⟨k.val, by have := k.isLt; omega⟩) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      dsimp [M, w]
      rw [dite_eq_left (by have := k.isLt; omega)]
    have hs : gapSum (rowSlice f l₂ r h₂r) m +
        (∑ k : Fin (r.val - l₂.val),
          gap f ⟨l₂.val + k.val, by have := k.isLt; have := r.isLt; omega⟩
            (M.val ⟨l₂.val - l₁.val + k.val, by have := k.isLt; omega⟩)) =
        gapSum (rowSlice f l₂ r h₂r) u +
        ∑ k : Fin (r.val - l₂.val),
          gap f ⟨l₂.val + k.val, by have := k.isLt; have := r.isLt; omega⟩
            (v.val ⟨l₂.val - l₁.val + k.val, by have := k.isLt; omega⟩) := by
      unfold gapSum
      simp_rw [gap_row]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hn : ¬ l₁.val + (l₂.val - l₁.val + k.val) < l₂.val := by omega
      have hk : (⟨l₁.val + (l₂.val - l₁.val + k.val) - l₂.val,
          by have := k.isLt; omega⟩ : Fin (r.val - l₂.val)) = k := by
        apply Fin.ext
        dsimp
        omega
      dsimp [m, suffix, M, w]
      rw [dite_eq_right hn, hk]
      rcases le_total (u.val k) (v.val ⟨l₂.val - l₁.val + k.val, by have := k.isLt; omega⟩) with h |
        h
      · rw [min_eq_left h, max_eq_left h]
      · rw [min_eq_right h, max_eq_right h, add_comm]
    linarith only [hp, hs]
  -- Fixed endpoints and attained maxima force both sorted tuples to optimize.
  have he : pathLength (rowSlice f l₂ r h₂r) a m +
      pathLength (rowSlice f l₁ r (h₁₂.trans h₂r)) b M =
      pathLength (rowSlice f l₂ r h₂r) a u +
      pathLength (rowSlice f l₁ r (h₁₂.trans h₂r)) b v := by
    rw [pathLength_rowSlice, pathLength_rowSlice, pathLength_rowSlice, pathLength_rowSlice]
    linarith only [hg]
  obtain ⟨x, hx, hmaxa⟩ := lastPassage_attained_ordinary (rowSlice f l₂ r h₂r) a
  obtain ⟨q, hq, hmaxb⟩ := lastPassage_attained_ordinary (rowSlice f l₁ r (h₁₂.trans h₂r)) b
  have hm := hmaxa m
  have hM := hmaxb M
  rw [hx] at hm
  rw [hq] at hM
  have hu := (extremalOptimizer_spec (rowSlice f l₂ r h₂r) a).2.1
  have hv := (extremalOptimizer_spec (rowSlice f l₁ r (h₁₂.trans h₂r)) b).2.1
  have hopt :
      pathLength (rowSlice f l₂ r h₂r) a m = lastPassage (rowSlice f l₂ r h₂r) a ∧
      pathLength (rowSlice f l₁ r (h₁₂.trans h₂r)) b M =
        lastPassage (rowSlice f l₁ r (h₁₂.trans h₂r)) b := by
    change pathLength (rowSlice f l₂ r h₂r) a u = _ at hu
    change pathLength (rowSlice f l₁ r (h₁₂.trans h₂r)) b v = _ at hv
    constructor <;> linarith only [he, hm, hM, hu, hv]
  -- Greatestness bounds the sorted longer tuple and hence the short coordinate.
  have hgreat := (extremalOptimizer_spec (rowSlice f l₁ r (h₁₂.trans h₂r)) b).2.2 M hopt.2 |>.2 i
  have hbranch : ¬ l₁.val + i.val < l₂.val := by have := j.isLt; omega
  have hindex : (⟨l₁.val + i.val - l₂.val, by have := i.isLt; omega⟩ : Fin (r.val - l₂.val)) = j
    := by
    apply Fin.ext
    dsimp
    omega
  change u.val j ≤ v.val i
  have hh : max (v.val i) (u.val j) ≤ v.val i := by
    simpa [M, w, hbranch, hindex, v] using hgreat
  exact (le_max_right _ _).trans hh

end PathLaws.DL

end
