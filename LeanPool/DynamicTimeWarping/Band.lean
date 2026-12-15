/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Srihari Maruthachalam
-/

/-
Adapted for Lean Pool from harimaruthachalam/dtw-lean at a2b27a4d28965858c655494963467ed94922ec1a.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

/- The upstream MIT license notice is reproduced in LeanPool/DynamicTimeWarping.lean. -/

module

public import LeanPool.DynamicTimeWarping.Recurrence
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

/-!
# M3: global constraints and the Sakoe–Chiba band

A *global constraint* is an admissible region `R : ℕ → ℕ → Prop` of cells. Constrained DTW
gives cells outside `R` the cost `⊤` in `WithTop ℝ` and runs the same DP:
`dtwRegion R c x y m n = table (restrict R (localCost c x y)) m n`. Because M1 is proved for
any cell cost, constrained DTW is automatically the least cost of a warping path, and
`DTW.pathCost_restrict` shows a path has finite cost exactly when it stays inside `R`.

The Sakoe–Chiba band of half-width `w` is `band w i j ↔ |i - j| ≤ w`, and
`dtwBand w = dtwRegion (band w)`.

## Main results
* `DTW.dtwRegion_le_of_path`, `DTW.exists_path_of_dtwRegion_ne_top`: constrained DTW is the
  minimum over warping paths inside `R` (when that set is nonempty).
* `DTW.dtw_le_dtwRegion`, `DTW.dtw_le_dtwBand`: a constraint can only increase DTW.
* `DTW.dtwRegion_anti`, `DTW.dtwBand_antitone`: larger region or wider band gives smaller DTW.
* `DTW.dtwBand_eq_dtw`: a band of width at least `max m n` changes nothing.
* `DTW.dtwBand_ne_top_iff`: banded DTW is finite iff `|m - n| ≤ w`.
-/

@[expose] public section

namespace DTW

/-! ### General facts about the table -/

section General

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]

/-- The table is monotone in the cell cost. -/
theorem table_mono {C C' : ℕ → ℕ → β} (h : ∀ i j, C i j ≤ C' i j) (i j : ℕ) :
    table C i j ≤ table C' i j := by
  fun_induction table C i j with
  | case1 => simpa [table] using h 0 0
  | case2 i ih => simpa only [table] using add_le_add ih (h _ _)
  | case3 j ih => simpa only [table] using add_le_add ih (h _ _)
  | case4 i j ih₁ ih₂ ih₃ =>
    simpa only [table] using add_le_add (min_le_min ih₁ (min_le_min ih₂ ih₃)) (h _ _)

omit [IsOrderedAddMonoid β] in
/-- `table C i j` only depends on the costs of cells in the rectangle `[0,i] × [0,j]`. -/
theorem table_congr {C C' : ℕ → ℕ → β} (i j : ℕ) :
    (∀ a ≤ i, ∀ b ≤ j, C a b = C' a b) → table C i j = table C' i j := by
  fun_induction table C i j with
  | case1 => intro h; simp [table, h 0 le_rfl 0 le_rfl]
  | case2 i ih =>
    intro h
    simp only [table]
    rw [ih fun a ha b hb => h a (by omega) b hb, h (i + 1) le_rfl 0 le_rfl]
  | case3 j ih =>
    intro h
    simp only [table]
    rw [ih fun a ha b hb => h a ha b (by omega), h 0 le_rfl (j + 1) le_rfl]
  | case4 i j ih₁ ih₂ ih₃ =>
    intro h
    simp only [table]
    rw [ih₁ fun a ha b hb => h a (by omega) b (by omega),
      ih₂ fun a ha b hb => h a (by omega) b hb, ih₃ fun a ha b hb => h a ha b (by omega),
      h (i + 1) le_rfl (j + 1) le_rfl]

end General

/-- Coercing a real cell cost into `WithTop ℝ` commutes with the table. -/
theorem table_coe (C : ℕ → ℕ → ℝ) (i j : ℕ) :
    table (fun a b => (C a b : WithTop ℝ)) i j = ((table C i j : ℝ) : WithTop ℝ) := by
  fun_induction table C i j with
  | case1 => simp [table]
  | case2 i ih => simp [table, ih]
  | case3 j ih => simp [table, ih]
  | case4 i j ih₁ ih₂ ih₃ => simp [table, ih₁, ih₂, ih₃]

/-! ### Constrained DTW -/

/-- Restrict a real cell cost to an admissible region `R`; cells outside cost `⊤`. -/
def restrict (R : ℕ → ℕ → Prop) [DecidableRel R] (C : ℕ → ℕ → ℝ) : ℕ → ℕ → WithTop ℝ :=
  fun i j => if R i j then (C i j : WithTop ℝ) else ⊤

/-- A path has finite restricted cost iff it stays inside `R`; the cost is then the
unrestricted one. -/
theorem pathCost_restrict (R : ℕ → ℕ → Prop) [DecidableRel R] (C : ℕ → ℕ → ℝ)
    (p : List (ℕ × ℕ)) :
    pathCost (restrict R C) p =
      if ∀ q ∈ p, R q.1 q.2 then ((pathCost C p : ℝ) : WithTop ℝ) else ⊤ := by
  induction p with
  | nil => simp
  | cons q p ih =>
    rw [pathCost_cons, ih, pathCost_cons]
    split_ifs with h₁ h₂ h₂ <;> simp_all [restrict]

variable {α : Type*} (R : ℕ → ℕ → Prop) [DecidableRel R] (c : α → α → ℝ) (x y : ℕ → α)

/-- DTW under the global constraint `R`; `⊤` means no admissible warping path exists. -/
noncomputable def dtwRegion (m n : ℕ) : WithTop ℝ :=
  table (restrict R (localCost c x y)) m n

/-- Constrained DTW is at most the cost of any warping path that stays inside `R`. -/
theorem dtwRegion_le_of_path {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p)
    (hR : ∀ q ∈ p, R q.1 q.2) :
    dtwRegion R c x y m n ≤ ((pathCost (localCost c x y) p : ℝ) : WithTop ℝ) := by
  have h := table_le_pathCost (restrict R (localCost c x y)) hp
  rw [pathCost_restrict] at h
  split_ifs at h
  exact h

/-- If constrained DTW is finite, it is attained by a warping path inside `R`. -/
theorem exists_path_of_dtwRegion_ne_top {m n : ℕ} (h : dtwRegion R c x y m n ≠ ⊤) :
    ∃ p, IsWarpingPath m n p ∧ (∀ q ∈ p, R q.1 q.2) ∧
      ((pathCost (localCost c x y) p : ℝ) : WithTop ℝ) = dtwRegion R c x y m n := by
  obtain ⟨p, hp, hc⟩ := exists_pathCost_eq_table (restrict R (localCost c x y)) m n
  rw [pathCost_restrict] at hc
  split_ifs at hc with hR
  · exact ⟨p, hp, hR, hc⟩
  · exact absurd hc.symm h

/-- **M3.** A global constraint can only increase DTW. -/
theorem dtw_le_dtwRegion (m n : ℕ) : ((dtw c x y m n : ℝ) : WithTop ℝ) ≤ dtwRegion R c x y m n := by
  rw [dtw, ← table_coe]
  refine table_mono (fun i j => ?_) m n
  simp only [restrict]
  split_ifs <;> simp

/-- **M3.** Enlarging the admissible region can only decrease constrained DTW. -/
theorem dtwRegion_anti (R' : ℕ → ℕ → Prop) [DecidableRel R'] (hRR' : ∀ i j, R i j → R' i j)
    (m n : ℕ) : dtwRegion R' c x y m n ≤ dtwRegion R c x y m n := by
  refine table_mono (fun i j => ?_) m n
  simp only [restrict]
  by_cases h : R i j
  · simp [h, hRR' i j h]
  · simp [h]

/-! ### The Sakoe–Chiba band -/

/-- The Sakoe–Chiba band of half-width `w`: `|i - j| ≤ w`. -/
def band (w i j : ℕ) : Prop := i ≤ j + w ∧ j ≤ i + w

instance (w : ℕ) : DecidableRel (band w) := fun i j => by unfold band; infer_instance

theorem band_mono {w w' : ℕ} (hw : w ≤ w') {i j : ℕ} (h : band w i j) : band w' i j :=
  ⟨h.1.trans (by omega), h.2.trans (by omega)⟩

/-- DTW restricted to the Sakoe–Chiba band of half-width `w`. -/
noncomputable def dtwBand (w : ℕ) (m n : ℕ) : WithTop ℝ :=
  dtwRegion (band w) c x y m n

/-- **M3.** Banded DTW is at least unconstrained DTW. -/
theorem dtw_le_dtwBand (w m n : ℕ) : ((dtw c x y m n : ℝ) : WithTop ℝ) ≤ dtwBand c x y w m n :=
  dtw_le_dtwRegion _ c x y m n

/-- **M3.** Banded DTW is antitone (non-increasing) in the band width. -/
theorem dtwBand_antitone (m n : ℕ) : Antitone fun w => dtwBand c x y w m n :=
  fun _ _ hw => dtwRegion_anti _ c x y _ (fun _ _ => band_mono hw) m n

/-- **M3.** A band at least as wide as both sequences does not change DTW. -/
theorem dtwBand_eq_dtw {w m n : ℕ} (hw : max m n ≤ w) :
    dtwBand c x y w m n = ((dtw c x y m n : ℝ) : WithTop ℝ) := by
  rw [dtwBand, dtwRegion, dtw, ← table_coe]
  refine table_congr m n fun a ha b hb => ?_
  have : band w a b := ⟨by omega, by omega⟩
  simp [restrict, this]

/-- If the end cell lies outside the band, banded DTW is `⊤`. -/
theorem dtwBand_eq_top_of_not_band {w m n : ℕ} (h : ¬ band w m n) : dtwBand c x y w m n = ⊤ := by
  have hC : restrict (band w) (localCost c x y) m n = ⊤ := by simp [restrict, h]
  rw [dtwBand, dtwRegion]
  rcases m with _ | m <;> rcases n with _ | n <;> simp only [table] <;> simp [hC]

/-- If the end cell lies inside the band, banded DTW is finite. -/
theorem dtwBand_ne_top_of_band {w : ℕ} : ∀ {m n : ℕ}, band w m n → dtwBand c x y w m n ≠ ⊤ := by
  intro m n
  simp only [dtwBand, dtwRegion]
  fun_induction table (restrict (band w) (localCost c x y)) m n with
  | case1 => intro h; simp [restrict, h]
  | case2 i ih =>
    intro h
    have h' : band w i 0 := ⟨by have := h.1; omega, by omega⟩
    simpa [table, restrict, h] using ih h'
  | case3 j ih =>
    intro h
    have h' : band w 0 j := ⟨by omega, by have := h.2; omega⟩
    simpa [table, restrict, h] using ih h'
  | case4 i j ih₁ _ _ =>
    intro h
    have h' : band w i j := ⟨by have := h.1; omega, by have := h.2; omega⟩
    simp only [restrict, h, ite_true]
    refine WithTop.add_ne_top.2 ⟨ne_top_of_le_ne_top (ih₁ h') (min_le_left _ _), by simp⟩

/-- **M3.** Banded DTW is finite iff the lengths differ by at most the band width. -/
theorem dtwBand_ne_top_iff {w m n : ℕ} : dtwBand c x y w m n ≠ ⊤ ↔ m ≤ n + w ∧ n ≤ m + w :=
  ⟨fun h => by_contra fun hb => h (dtwBand_eq_top_of_not_band c x y hb),
    dtwBand_ne_top_of_band c x y⟩

end DTW

end
