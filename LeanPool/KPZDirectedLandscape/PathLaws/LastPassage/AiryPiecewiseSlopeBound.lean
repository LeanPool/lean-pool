/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySparseBoxGeometry
import Mathlib.Tactic

/-! # Airy piecewise slope bound -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL


private theorem extension_bounds {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) (i : Fin (k + 2)) :
    xy.val.1 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ∧
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ≤ xy.val.2 := by
  -- The extended nodes are the time endpoints or simplex coordinates.
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨le_rfl, xy.property⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last] using And.intro xy.property (le_refl xy.val.2)
    · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
        And.intro (γ.property.1.1 j) (γ.property.1.2 j)

private theorem extension_monotone {k : ℕ} {xy : TimeInterval}
    (γ : jumpSimplex k xy) :
    Monotone (Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val) := by
  -- Compare endpoints separately and use monotonicity of the jump coordinates.
  intro i j hij
  revert hij
  refine Fin.cases (fun _ => (extension_bounds γ j).1) (fun a => ?_) i
  refine Fin.lastCases (fun _ => ?_) (fun b => ?_) j
  · simpa only [Simplex.withEndpoints, Fin.cons_last, Fin.snoc_last] using
      (extension_bounds γ a.succ).2
  refine Fin.cases ?_ (fun c => ?_) b
  · intro h
    have : a.val + 1 ≤ 0 := h
    omega
  · refine Fin.lastCases ?_ (fun d => ?_) a
    · intro h
      have := c.isLt
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at h
      omega
    · intro h
      simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        ← Fin.succ_castSucc] using γ.property.2 (by simpa only [Fin.le_iff_val_le_val,
        Fin.val_succ, Fin.val_castSucc, Nat.add_le_add_iff_right] using h)

private theorem slope_sum_differences {m : ℕ} (g : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last m) - g 0 := by
  -- Telescope successive differences across the mesh.
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h := ih (fun i => g i.succ)
      simp only [Fin.succ_castSucc] at h
      rw [h]
      simp only [Fin.succ_zero_eq_one, Fin.succ_last, Fin.castSucc_zero]
      ring

private theorem airy_piecewise_slope_sum {k m : ℕ} (M : ℝ)
    (u : Fin (k + 1) → ℝ) (v : Fin k → Fin (m + 1) → ℝ)
    (w : Fin k → Fin m → ℝ)
    (h₀ : ∀ j, v j 0 = u j.castSucc) (h₁ : ∀ j, v j (Fin.last m) = u j.succ)
    (hbound : ∀ (j : Fin k) (i : Fin m), |w j i| ≤ M * (v j i.succ - v j i.castSucc)) :
    |∑ j, ∑ i, w j i| ≤ M * (u (Fin.last k) - u 0) := by
  -- Bound the double sum by absolute increments and telescope both indices.
  calc
    |∑ j, ∑ i, w j i| ≤ ∑ j, |∑ i, w j i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ i, |w j i| :=
      Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j, ∑ i, M * (v j i.succ - v j i.castSucc) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hbound j i))
    _ = M * (u (Fin.last k) - u 0) := by
      simp_rw [← Finset.mul_sum, slope_sum_differences, h₀, h₁]
      rw [slope_sum_differences u]

/-- DOV T:airy-lp, Step 2: a piecewise linear profile with uniformly bounded
cell slopes has bounded length on every actual jump tuple. -/
theorem pathLength_abs_le_of_piecewise_slope {k m : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (s : Fin (m + 1) → ℝ) (M : ℝ)
    (hs : StrictMono s) (hs₀ : s 0 = xy.val.1) (hs₁ : s (Fin.last m) = xy.val.2)
    (hlinear : ∀ (j : Fin (k + 1)) (i : Fin m) x y, x ∈ Set.Icc (s i.castSucc) (s i.succ) →
      y ∈ Set.Icc (s i.castSucc) (s i.succ) →
      f j y - f j x = ((f j (s i.succ) - f j (s i.castSucc)) /
        (s i.succ - s i.castSucc)) * (y - x))
    (hsl : ∀ (j : Fin (k + 1)) (i : Fin m), |(f j (s i.succ) - f j (s i.castSucc)) /
      (s i.succ - s i.castSucc)| ≤ M) (γ : jumpSimplex k xy) :
    |pathLength f xy γ| ≤ M * (xy.val.2 - xy.val.1) := by
  let u := Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val
  let v := fun (j : Fin (k + 1)) (i : Fin (m + 1)) =>
    min (u j.succ) (max (u j.castSucc) (s i))
  have hv₀ (j : Fin (k + 1)) : v j 0 = u j.castSucc := by
    dsimp [v]
    rw [hs₀, max_eq_left (extension_bounds γ j.castSucc).1,
      min_eq_right (extension_monotone γ (Fin.castSucc_le_succ j))]
  have hv₁ (j : Fin (k + 1)) : v j (Fin.last m) = u j.succ := by
    dsimp [v]
    rw [hs₁, max_eq_right (le_trans (extension_monotone γ (Fin.castSucc_le_succ j))
      (extension_bounds γ j.succ).2), min_eq_left (extension_bounds γ j.succ).2]
  -- Bound each positive clipped interval by its cell slope; zero length contributes zero.
  have hb (j : Fin (k + 1)) (i : Fin m) :
      |f j (v j i.succ) - f j (v j i.castSucc)| ≤
        M * (v j i.succ - v j i.castSucc) := by
    have hv : v j i.castSucc ≤ v j i.succ :=
      min_le_min le_rfl (max_le_max le_rfl (hs.monotone (Fin.castSucc_le_succ i)))
    rcases eq_or_lt_of_le hv with heq | hlt
    · rw [← heq, sub_self, abs_zero, sub_self, mul_zero]
    · have hc := clipped_interval_mem_cell
        (extension_monotone γ (Fin.castSucc_le_succ j))
        (hs.monotone (Fin.castSucc_le_succ i)) hlt
      rw [hlinear j i _ _ ⟨hc.1, hc.2.1⟩ ⟨hc.2.2.1, hc.2.2.2⟩, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hv)]
      exact mul_le_mul_of_nonneg_right (hsl j i) (sub_nonneg.mpr hv)
  -- The two telescoping sums recover the total time of the extended tuple.
  rw [pathLength_eq_sum_clipped f xy γ s hs₀ hs₁]
  have h := airy_piecewise_slope_sum M u v
    (fun j i => f j (v j i.succ) - f j (v j i.castSucc)) hv₀ hv₁ hb
  simpa only [v, u, Simplex.withEndpoints, Fin.cons_last, Fin.snoc_last, Fin.cons_zero] using h

/-- DOV T:airy-lp, Step 2: the attained last and backward first passage values
inherit the pathwise piecewise-slope bound. -/
theorem passage_abs_le_of_piecewise_slope {k m : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (s : Fin (m + 1) → ℝ) (M : ℝ)
    (hs : StrictMono s) (hs₀ : s 0 = xy.val.1) (hs₁ : s (Fin.last m) = xy.val.2)
    (hlinear : ∀ (j : Fin (k + 1)) (i : Fin m) x y, x ∈ Set.Icc (s i.castSucc) (s i.succ) →
      y ∈ Set.Icc (s i.castSucc) (s i.succ) →
      f j y - f j x = ((f j (s i.succ) - f j (s i.castSucc)) /
        (s i.succ - s i.castSucc)) * (y - x))
    (hsl : ∀ (j : Fin (k + 1)) (i : Fin m), |(f j (s i.succ) - f j (s i.castSucc)) /
      (s i.succ - s i.castSucc)| ≤ M) :
    |lastPassage f xy| ≤ M * (xy.val.2 - xy.val.1) ∧
      |backwardFirstPassage f xy| ≤ M * (xy.val.2 - xy.val.1) := by
  -- Apply the pathwise estimate at the respective maximizing and minimizing tuples.
  obtain ⟨t, ht, _⟩ := lastPassage_attained_ordinary f xy
  obtain ⟨u, hu, _⟩ := backwardFirstPassage_attained f xy
  constructor
  · rw [← ht]
    exact pathLength_abs_le_of_piecewise_slope f xy s M hs hs₀ hs₁ hlinear hsl t
  · rw [← hu]
    exact pathLength_abs_le_of_piecewise_slope f xy s M hs hs₀ hs₁ hlinear hsl u

/-- DOV T:airy-lp, Step 2: the slope of the difference interpolation on a
uniform unit mesh is bounded by the sum of the absolute node increments. -/
theorem difference_node_slope_bound (n : ℕ) (hn : 0 < n) (a₀ a₁ h₀ h₁ : ℝ) :
    |((a₁ - h₁) - (a₀ - h₀)) / (1 / (n : ℝ))| ≤
      (n : ℝ) * (|a₁ - a₀| + |h₁ - h₀|) := by
  -- Triangle inequality for the two increments and reciprocal mesh width.
  have hn' : (0 : ℝ) ≤ n := le_of_lt (Nat.cast_pos.mpr hn)
  have heq : (a₁ - h₁) - (a₀ - h₀) = (a₁ - a₀) - (h₁ - h₀) := by ring
  rw [heq, div_eq_mul_inv, one_div, inv_inv, abs_mul, abs_of_nonneg hn', mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) hn'

end PathLaws.DL
end
