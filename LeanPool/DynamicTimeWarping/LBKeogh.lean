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

public import LeanPool.DynamicTimeWarping.Band
public import LeanPool.DynamicTimeWarping.LBKim
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# M5: the LB_Keogh lower bound for banded DTW

Following Keogh & Ratanamahatana (KAIS 2005, §3.3.3, Eqs. (6)–(9) and Proposition 1): for two
sequences of the same length and a Sakoe–Chiba band of half-width `w`, build the envelope
`U j = max {x k : |k - j| ≤ w}`, `L j = min {x k : |k - j| ≤ w}` of `x`. Then

  `LB_Keogh(x, y) = ∑ⱼ f (dist(y j, [L j, U j])) ≤ DTW_w(x, y)`,

where `DTW_w` is DTW restricted to the band and the local cost is `f |a - b|` with `f` monotone
and nonnegative on `[0,∞)`. This is the band specialization of Maruthachalam (arXiv:2611.41065v1,
Theorem 8). Keogh and Ratanamahatana's Proposition 1 uses squared costs and an outer square root.

## Main results
* `DTW.IsWarpingPath.nodup`: a warping path visits no cell twice.
* `DTW.lbKeoghRegion_le_dtwRegion`: **for any global constraint `R`** (Sakoe–Chiba, Itakura, …)
  and sequences of possibly different lengths, the envelope-based LB_Keogh is a lower bound for
  `R`-constrained DTW. The envelope of column `j` is `{x k : k ≤ m, R k j}`.
* `DTW.lbKeogh_le_dtwBand`: the Sakoe–Chiba specialization of Maruthachalam, Theorem 8.
* `DTW.lbYi_le_dtw`: a one-sided variant motivated by the KAIS 2005 discussion of LB_Yi (§3.2).
  It counts deviations of `y` from the global range `[min x, max x]`, using the unconstrained
  region. Yi, Jagadish and Faloutsos (ICDE 1998, §4.2) use both sequences and cases based on
  how their ranges intersect.
* `DTW.lbKeogh_le_dtwBand_sq`: the squared-cost instance (KAIS 2005, Proposition 1, without the
  square root).
-/

@[expose] public section

namespace DTW

open Finset

/-! ### Warping paths have no repeated cells -/

theorem IsWarpingPath.nodup {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) : p.Nodup := by
  have hlt : p.IsChain fun a b => a.1 + a.2 < b.1 + b.2 :=
    hp.chain.imp fun r q h => by rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  have hpw : p.Pairwise fun a b => a.1 + a.2 < b.1 + b.2 :=
    List.isChain_iff_pairwise.1 hlt
  exact hpw.imp fun h heq => by subst heq; exact lt_irrefl _ h

/-- On a path without repeated cells, the cost is the sum over the set of its cells. -/
theorem sum_le_pathCost_of_subset {C : ℕ → ℕ → ℝ} (hC : ∀ i j, 0 ≤ C i j) {p : List (ℕ × ℕ)}
    (hp : p.Nodup) {S : Finset (ℕ × ℕ)} (hS : ∀ s ∈ S, s ∈ p) :
    ∑ s ∈ S, C s.1 s.2 ≤ pathCost C p := by
  have h : pathCost C p = ∑ s ∈ p.toFinset, C s.1 s.2 := by
    rw [pathCost, List.sum_toFinset _ hp]
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => List.mem_toFinset.2 (hS s hs))
    fun _ _ _ => hC _ _

/-! ### The envelope of an arbitrary global constraint -/

variable (R : ℕ → ℕ → Prop) [DecidableRel R]

/-- The rows `k ≤ m` that the constraint `R` allows in column `j`. -/
def windowR (m j : ℕ) : Finset ℕ := (range (m + 1)).filter fun k => R k j

theorem mem_windowR {m j k : ℕ} : k ∈ windowR R m j ↔ k ≤ m ∧ R k j := by
  simp [windowR, Nat.lt_succ_iff]

open Classical in
/-- Upper envelope `U j = max {x k : k ≤ m, R k j}` (KAIS 2005, Eq. (6), for a general `R`).
If no row is admissible the value is irrelevant: constrained DTW is then `⊤`. -/
noncomputable def upperR (x : ℕ → ℝ) (m j : ℕ) : ℝ :=
  if h : (windowR R m j).Nonempty then (windowR R m j).sup' h x else 0

open Classical in
/-- Lower envelope `L j = min {x k : k ≤ m, R k j}` (KAIS 2005, Eq. (7), for a general `R`). -/
noncomputable def lowerR (x : ℕ → ℝ) (m j : ℕ) : ℝ :=
  if h : (windowR R m j).Nonempty then (windowR R m j).inf' h x else 0

variable {R}

theorem le_upperR {m j k : ℕ} (x : ℕ → ℝ) (hk : k ∈ windowR R m j) : x k ≤ upperR R x m j := by
  unfold upperR
  split_ifs with h
  · exact le_sup' x hk
  · exact absurd ⟨k, hk⟩ h

theorem lowerR_le {m j k : ℕ} (x : ℕ → ℝ) (hk : k ∈ windowR R m j) : lowerR R x m j ≤ x k := by
  unfold lowerR
  split_ifs with h
  · exact inf'_le x hk
  · exact absurd ⟨k, hk⟩ h

/-- Distance from `a` to the interval `[L, U]`, written as in KAIS 2005, Eq. (9). -/
noncomputable def envDist (L U a : ℝ) : ℝ :=
  if U < a then a - U else if a < L then L - a else 0

theorem envDist_nonneg (L U a : ℝ) : 0 ≤ envDist L U a := by
  unfold envDist
  split_ifs with hUpper hLower
  · exact sub_nonneg.mpr hUpper.le
  · exact sub_nonneg.mpr hLower.le
  · exact le_rfl

/-- If `b ∈ [L, U]`, then `a` is at least as far from `b` as from the interval. -/
theorem envDist_le_abs {L U a b : ℝ} (hL : L ≤ b) (hU : b ≤ U) : envDist L U a ≤ |a - b| := by
  unfold envDist
  split_ifs with h₁ h₂
  · exact le_abs.2 (Or.inl (sub_le_sub_left hU a))
  · exact le_abs.2 (Or.inr (by rw [neg_sub]; exact sub_le_sub_right hL a))
  · exact abs_nonneg _

/-! ### LB_Keogh for an arbitrary global constraint -/

variable (R) in
/-- LB_Keogh for the constraint `R` and cost `f |a - b|`: envelope of `x` (last index `m`), summed
over `y` (last index `n`). -/
noncomputable def lbKeoghRegion (f : ℝ → ℝ) (x y : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), f (envDist (lowerR R x m j) (upperR R x m j) (y j))

/-- **M5, general form.** For any global constraint `R` and any cost `f |a - b|` with `f`
monotone and nonnegative on `[0,∞)`, LB_Keogh is a lower bound for `R`-constrained DTW. No
equal-length assumption is needed. -/
theorem lbKeoghRegion_le_dtwRegion (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (x y : ℕ → ℝ) (m n : ℕ) :
    ((lbKeoghRegion R f x y m n : ℝ) : WithTop ℝ) ≤
      dtwRegion R (fun a b => f |a - b|) x y m n := by
  set c : ℝ → ℝ → ℝ := fun a b => f |a - b|
  by_cases htop : dtwRegion R c x y m n = ⊤
  · rw [htop]; exact le_top
  obtain ⟨p, hp, hR, hcost⟩ := exists_path_of_dtwRegion_ne_top R c x y htop
  rw [← hcost, WithTop.coe_le_coe]
  have hC : ∀ i j, 0 ≤ localCost c x y i j := fun _ _ => hf0 _ (abs_nonneg _)
  -- choose, for every column `j`, a row `g j` with `(g j, j) ∈ p`
  have hcol : ∀ j, ∃ i, j ≤ n → (i, j) ∈ p := fun j => by
    by_cases hj : j ≤ n
    · obtain ⟨i, hi⟩ := hp.exists_mem_col hj
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose g hg using hcol
  -- each summand is bounded by the cost of the chosen cell
  have hterm : ∀ j ∈ range (n + 1),
      f (envDist (lowerR R x m j) (upperR R x m j) (y j)) ≤ localCost c x y (g j) j := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hmem := hg j hj'
    have hwin : g j ∈ windowR R m j := (mem_windowR R).2 ⟨(hp.bounds hmem).1, hR _ hmem⟩
    refine hf (envDist_nonneg _ _ _) (abs_nonneg _) ?_
    rw [abs_sub_comm]
    exact envDist_le_abs (lowerR_le x hwin) (le_upperR x hwin)
  calc lbKeoghRegion R f x y m n
      ≤ ∑ j ∈ range (n + 1), localCost c x y (g j) j := sum_le_sum hterm
    _ = ∑ s ∈ (range (n + 1)).image (fun j => (g j, j)), localCost c x y s.1 s.2 := by
        rw [sum_image]
        intro a _ b _ h
        exact (Prod.ext_iff.1 h).2
    _ ≤ pathCost (localCost c x y) p := by
        refine sum_le_pathCost_of_subset hC hp.nodup fun s hs => ?_
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
        exact hg j (Nat.lt_succ_iff.1 (mem_range.1 hj))

/-! ### The Sakoe–Chiba instance (KAIS 2005, Proposition 1) -/

/-- LB_Keogh for the Sakoe–Chiba band of half-width `w`, sequences with the same last index `n`:
the envelope is `U j = max {x k : k ≤ n, |k - j| ≤ w}` and `L j = min {…}`
(KAIS 2005, Eqs. (6)–(9)). -/
noncomputable def lbKeogh (f : ℝ → ℝ) (w : ℕ) (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  lbKeoghRegion (band w) f x y n n

/-- The Sakoe–Chiba specialization of Maruthachalam (arXiv:2611.41065v1, Theorem 8).
The local cost is `f |a - b|` with `f` monotone and nonnegative on `[0,∞)`. -/
theorem lbKeogh_le_dtwBand (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (w : ℕ) (x y : ℕ → ℝ) (n : ℕ) :
    ((lbKeogh f w x y n : ℝ) : WithTop ℝ) ≤ dtwBand (fun a b => f |a - b|) x y w n n :=
  lbKeoghRegion_le_dtwRegion f hf hf0 x y n n

/-- **M5.** LB_Keogh with the squared cost, as in KAIS 2005, Proposition 1 (without the square
root, which is monotone). -/
theorem lbKeogh_le_dtwBand_sq (w : ℕ) (x y : ℕ → ℝ) (n : ℕ) :
    ((lbKeogh (· ^ 2) w x y n : ℝ) : WithTop ℝ) ≤
      dtwBand (fun a b => |a - b| ^ 2) x y w n n :=
  lbKeogh_le_dtwBand (· ^ 2) (fun _ ha _ _ hab => pow_le_pow_left₀ ha hab 2)
    (fun _ _ => sq_nonneg _) w x y n

/-! ### One-sided LB_Yi variant from the unconstrained region -/

/-- With the trivial constraint, constrained DTW is ordinary DTW. -/
theorem dtwRegion_top {α : Type*} (c : α → α → ℝ) (x y : ℕ → α) (m n : ℕ) :
    dtwRegion (fun _ _ => True) c x y m n = ((dtw c x y m n : ℝ) : WithTop ℝ) := by
  rw [dtwRegion, dtw, ← table_coe]
  congr 1

theorem windowR_top (m j : ℕ) : windowR (fun _ _ => True) m j = range (m + 1) := by
  simp [windowR]

theorem upperR_top (x : ℕ → ℝ) (m j : ℕ) : upperR (fun _ _ => True) x m j = seqMax x m := by
  unfold upperR seqMax
  split_ifs with h
  · simp only [windowR_top]
  · exact absurd (by rw [windowR_top]; exact ⟨0, by simp⟩) h

theorem lowerR_top (x : ℕ → ℝ) (m j : ℕ) : lowerR (fun _ _ => True) x m j = seqMin x m := by
  unfold lowerR seqMin
  split_ifs with h
  · simp only [windowR_top]
  · exact absurd (by rw [windowR_top]; exact ⟨0, by simp⟩) h

/-- A one-sided LB_Yi variant motivated by Keogh and Ratanamahatana (§3.2). It sums `f` of the
distance of each point of `y` to `[min x, max x]`, the range of `x`. -/
noncomputable def lbYi (f : ℝ → ℝ) (x y : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), f (envDist (seqMin x m) (seqMax x m) (y j))

/-- The one-sided LB_Yi variant lower-bounds unconstrained DTW for local cost `f |a - b|`
with `f` monotone and nonnegative on `[0,∞)`. -/
theorem lbYi_le_dtw (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Ici 0)) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (x y : ℕ → ℝ) (m n : ℕ) : lbYi f x y m n ≤ dtw (fun a b => f |a - b|) x y m n := by
  have h := lbKeoghRegion_le_dtwRegion (R := fun _ _ => True) f hf hf0 x y m n
  rw [dtwRegion_top, WithTop.coe_le_coe] at h
  simpa [lbKeoghRegion, lbYi, upperR_top, lowerR_top] using h

end DTW

end
