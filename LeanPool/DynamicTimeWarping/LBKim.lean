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

public import LeanPool.DynamicTimeWarping.Path
public import LeanPool.DynamicTimeWarping.Recurrence
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# M4: the LB_Kim lower bound

Keogh & Ratanamahatana (KAIS 2005, §3.2, p. 8) describe LB_Kim (Kim, Park & Chu, ICDE 2001) as
follows: "The features are the first and last elements of the sequence, together with the maximum
and minimum values. The maximum squared differences of corresponding features are reported as the
lower bound." Rakthanmanon et al. (KDD 2012, §4.1.2) use the O(1) simplification LB_KimFL, which
keeps only the first and last pairs.

We prove:

* `DTW.lbKimFL_le_dtw`: for any nonnegative local cost `c` and `(m,n) ≠ (0,0)`,
  `c(x₀,y₀) + c(xₘ,yₙ) ≤ dtw c x y m n`. Here the two cells are added, not maxed: they are
  distinct cells of every warping path.
* `DTW.lbKim_le_dtw`: for the cost `c a b = f |a - b|` with `f` monotone and nonnegative on
  `[0,∞)`, the maximum of `f` applied to the four feature differences is at most DTW. `f = id`
  gives `|a - b|`, and `f t = t²` gives the squared cost of the paper.

DTW in KAIS 2005 (Eq. 4) carries a square root; `√` is monotone, so the bounds transfer.
-/

@[expose] public section

namespace DTW

/-! ### Cells versus path cost -/

/-- A single cell of a path costs at most the whole path, when all costs are nonnegative. -/
theorem cell_le_pathCost {C : ℕ → ℕ → ℝ} (hC : ∀ i j, 0 ≤ C i j) {p : List (ℕ × ℕ)}
    {q : ℕ × ℕ} (hq : q ∈ p) : C q.1 q.2 ≤ pathCost C p :=
  List.single_le_sum (by simp only [List.mem_map]; rintro _ ⟨r, _, rfl⟩; exact hC _ _) _
    (List.mem_map_of_mem hq)

/-- For any warping path to `(m,n) ≠ (0,0)`, the first and last cells together cost at most the
path. -/
theorem first_add_last_le_pathCost {C : ℕ → ℕ → ℝ} (hC : ∀ i j, 0 ≤ C i j) {m n : ℕ}
    (hmn : (m, n) ≠ (0, 0)) {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) :
    C 0 0 + C m n ≤ pathCost C p := by
  obtain ⟨rest, rfl, hmem⟩ := hp.eq_cons hmn
  have : pathCost C ((0, 0) :: rest) = C 0 0 + pathCost C rest := by simp [pathCost]
  rw [this]
  gcongr
  exact cell_le_pathCost hC hmem (q := (m, n))

/-- Any per-path lower bound transfers to DTW, since DTW is attained by a path. -/
theorem le_dtw_of_forall_path {α : Type*} (c : α → α → ℝ) (x y : ℕ → α) (m n : ℕ) {b : ℝ}
    (h : ∀ p, IsWarpingPath m n p → b ≤ pathCost (localCost c x y) p) : b ≤ dtw c x y m n := by
  obtain ⟨p, hp, hc⟩ := exists_pathCost_eq_table (localCost c x y) m n
  rw [dtw, ← hc]
  exact h p hp

/-! ### LB_KimFL -/

/-- **M4 (LB_KimFL).** The first and last pairs give a lower bound, for any nonnegative cost. -/
theorem lbKimFL_le_dtw {α : Type*} (c : α → α → ℝ) (hc : ∀ a b, 0 ≤ c a b) (x y : ℕ → α)
    {m n : ℕ} (hmn : (m, n) ≠ (0, 0)) : c (x 0) (y 0) + c (x m) (y n) ≤ dtw c x y m n :=
  le_dtw_of_forall_path c x y m n fun _ hp =>
    first_add_last_le_pathCost (C := localCost c x y) (fun _ _ => hc _ _) hmn hp

/-! ### LB_Kim -/

/-- The maximum of `x 0, …, x m`. -/
noncomputable def seqMax (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, by simp⟩ x

/-- The minimum of `x 0, …, x m`. -/
noncomputable def seqMin (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).inf' ⟨0, by simp⟩ x

theorem le_seqMax (x : ℕ → ℝ) {m i : ℕ} (hi : i ≤ m) : x i ≤ seqMax x m :=
  Finset.le_sup' x (Finset.mem_range.2 (by omega))

theorem seqMin_le (x : ℕ → ℝ) {m i : ℕ} (hi : i ≤ m) : seqMin x m ≤ x i :=
  Finset.inf'_le x (Finset.mem_range.2 (by omega))

theorem exists_eq_seqMax (x : ℕ → ℝ) (m : ℕ) : ∃ i ≤ m, x i = seqMax x m := by
  obtain ⟨i, hi, h⟩ :=
    Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (m + 1)).Nonempty) x
  exact ⟨i, by simp at hi; omega, h.symm⟩

theorem exists_eq_seqMin (x : ℕ → ℝ) (m : ℕ) : ∃ i ≤ m, x i = seqMin x m := by
  obtain ⟨i, hi, h⟩ :=
    Finset.exists_mem_eq_inf' (⟨0, by simp⟩ : (Finset.range (m + 1)).Nonempty) x
  exact ⟨i, by simp at hi; omega, h.symm⟩

variable {x y : ℕ → ℝ} {m n : ℕ} {p : List (ℕ × ℕ)}

/-- Some cell of every warping path has `|seqMax x - seqMax y| ≤ |x i - y j|`. -/
theorem exists_cell_seqMax (hp : IsWarpingPath m n p) :
    ∃ q ∈ p, |seqMax x m - seqMax y n| ≤ |x q.1 - y q.2| := by
  rcases le_total (seqMax y n) (seqMax x m) with h | h
  · obtain ⟨i, hi, hxi⟩ := exists_eq_seqMax x m
    obtain ⟨j, hj⟩ := hp.exists_mem_row hi
    have hyj := le_seqMax y (hp.bounds hj).2
    refine ⟨(i, j), hj, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact le_abs.2 (Or.inl (by rw [hxi]; exact sub_le_sub_left hyj _))
  · obtain ⟨j, hj, hyj⟩ := exists_eq_seqMax y n
    obtain ⟨i, hi⟩ := hp.exists_mem_col hj
    have hxi := le_seqMax x (hp.bounds hi).1
    refine ⟨(i, j), hi, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    exact le_abs.2 (Or.inr (by rw [neg_sub, neg_sub, hyj]; exact sub_le_sub_left hxi _))

/-- Some cell of every warping path has `|seqMin x - seqMin y| ≤ |x i - y j|`. -/
theorem exists_cell_seqMin (hp : IsWarpingPath m n p) :
    ∃ q ∈ p, |seqMin x m - seqMin y n| ≤ |x q.1 - y q.2| := by
  rcases le_total (seqMin y n) (seqMin x m) with h | h
  · obtain ⟨j, hj, hyj⟩ := exists_eq_seqMin y n
    obtain ⟨i, hi⟩ := hp.exists_mem_col hj
    have hxi := seqMin_le x (hp.bounds hi).1
    refine ⟨(i, j), hi, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact le_abs.2 (Or.inl (by rw [hyj]; exact sub_le_sub_right hxi _))
  · obtain ⟨i, hi, hxi⟩ := exists_eq_seqMin x m
    obtain ⟨j, hj⟩ := hp.exists_mem_row hi
    have hyj := seqMin_le y (hp.bounds hj).2
    refine ⟨(i, j), hj, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    exact le_abs.2 (Or.inr (by rw [neg_sub, neg_sub, hxi]; exact sub_le_sub_right hyj _))

/-- The LB_Kim lower bound for the cost `f |a - b|`: the maximum of `f` applied to the
differences of the first elements, the last elements, the maxima and the minima. -/
noncomputable def lbKim (f : ℝ → ℝ) (x y : ℕ → ℝ) (m n : ℕ) : ℝ :=
  max (max (f |x 0 - y 0|) (f |x m - y n|))
    (max (f |seqMax x m - seqMax y n|) (f |seqMin x m - seqMin y n|))

/-- **M4 (LB_Kim).** For `c a b = f |a - b|` with `f` monotone and nonnegative on `[0,∞)`,
LB_Kim is a lower bound for DTW. -/
theorem lbKim_le_dtw (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (x y : ℕ → ℝ) (m n : ℕ) :
    lbKim f x y m n ≤ dtw (fun a b => f |a - b|) x y m n := by
  refine le_dtw_of_forall_path _ x y m n fun p hp => ?_
  have hC : ∀ i j, 0 ≤ localCost (fun a b => f |a - b|) x y i j :=
    fun _ _ => hf0 _ (abs_nonneg _)
  -- each feature is bounded by the cost of one cell of `p`
  have key : ∀ t, 0 ≤ t → (∃ q ∈ p, t ≤ |x q.1 - y q.2|) →
      f t ≤ pathCost (localCost (fun a b => f |a - b|) x y) p := by
    rintro t ht ⟨q, hq, htq⟩
    exact (hf ht (abs_nonneg _) htq).trans (cell_le_pathCost hC hq)
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact key _ (abs_nonneg _) ⟨(0, 0), hp.head_mem, le_rfl⟩
  · exact key _ (abs_nonneg _) ⟨(m, n), hp.last_mem, le_rfl⟩
  · exact key _ (abs_nonneg _) (exists_cell_seqMax hp)
  · exact key _ (abs_nonneg _) (exists_cell_seqMin hp)

/-- LB_Kim for the absolute-difference cost. -/
theorem lbKim_le_dtw_abs (x y : ℕ → ℝ) (m n : ℕ) :
    lbKim id x y m n ≤ dtw (fun a b => |a - b|) x y m n :=
  lbKim_le_dtw id monotoneOn_id (fun _ h => h) x y m n

/-- LB_Kim for the squared cost, as in Keogh & Ratanamahatana's description. -/
theorem lbKim_le_dtw_sq (x y : ℕ → ℝ) (m n : ℕ) :
    lbKim (· ^ 2) x y m n ≤ dtw (fun a b => |a - b| ^ 2) x y m n :=
  lbKim_le_dtw (· ^ 2) (fun _ ha _ _ hab => pow_le_pow_left₀ ha hab 2) (fun _ _ => sq_nonneg _)
    x y m n

end DTW

end
