/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Scale separation and distance from the ends for the marked windows. -/

public section

open Filter

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem good_radius_bounds {n L j : ℕ} {a b : ℝ} (hj : j ∈ radiiExps n L a b) :
    (n : ℝ) ^ (1 - b) ≤ (2 : ℝ) ^ j * L ∧ (2 : ℝ) ^ j * L ≤ (n : ℝ) ^ (1 - a) := by
  classical
  unfold radiiExps at hj
  exact (Finset.mem_filter.mp hj).2

theorem good_site_bounds {h : ℝ} {n L d m : ℕ} {o : Site} (ho : o ∈ siteSet h n L d m) :
    o.1 < m ∧ (n : ℝ) ^ (1 - h / 16) ≤ (o.1 * L : ℝ) ∧
      (o.1 * L : ℝ) < (m * L : ℝ) / 2 ∧ |(o.2 * d : ℝ)| ≤ (n : ℝ) ^ 3 / 2 := by
  classical
  have hh := Finset.mem_filter.mp (by simpa only [siteSet] using ho)
  exact ⟨Finset.mem_range.mp (Finset.mem_product.mp hh.1).1, hh.2⟩

theorem good_lag_and_repair_le_radius (μ : PtNorm 1) {g : ℝ} (hg : 0 < g)
    (hgrowth : ∀ t : ℝ, |t| ≤ 1 → ∀ l r : ℝ, 1 ≤ l → l ≤ r →
      g * (r / l) ^ (1 / 10 : ℝ) * scaleR μ l t ≤ scaleR μ r t)
    {h : ℝ} (hh : h < 1 / 10000) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 →
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h / 8) (h / 4),
        4 * lagWindow μ t B (k ^ 20) (k ^ 19) ≤ η * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t := by
  let a : ℝ := (1 / 20 - h / 4) / 10
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨K, hK⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le B ha (show 0 < η * g / 4 by positivity))
  refine ⟨max 1 K, fun k hk t ht j hj => ?_⟩
  let n : ℝ := (k : ℝ) ^ 20
  let L : ℝ := (k : ℝ) ^ 19
  let r : ℝ := (2 : ℝ) ^ j * L
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (le_max_left 1 K |>.trans hk)
  have hn : 0 < n := pow_pos (zero_lt_one.trans_le hk₁) _
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hrL : L ≤ r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) (zero_le_one.trans hL)
  have hLn : n ^ (19 / 20 : ℝ) = L := by
    dsimp [n, L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hk₁)]
    norm_num
  have hr := (good_radius_bounds hj).1
  simp only [Nat.cast_pow] at hr
  have hratio : n ^ (1 / 20 - h / 4) ≤ r / L := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hL)).mpr
    rw [← hLn, ← Real.rpow_add hn, show 1 / 20 - h / 4 + 19 / 20 = 1 - h / 4 by ring]
    exact hr
  have hratio' : n ^ a ≤ (r / L) ^ (1 / 10 : ℝ) := by
    rw [show a = (1 / 20 - h / 4) * (1 / 10) by dsimp [a]; ring,
      Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow (by positivity) hratio (by norm_num)
  have hpoly : Real.log n ^ B ≤ η * g / 4 * n ^ a := hK k (le_max_right 1 K |>.trans hk)
  have hR := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hL) t).1
  simp only [lagWindow, Nat.cast_pow]
  change 4 * (Real.log n ^ B * scaleR μ L t) ≤ η * scaleR μ r t
  calc
    _ ≤ 4 * ((η * g / 4 * n ^ a) * scaleR μ L t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly hR.le) (by norm_num)
    _ = η * (g * n ^ a * scaleR μ L t) := by ring
    _ ≤ η * (g * (r / L) ^ (1 / 10 : ℝ) * scaleR μ L t) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio' hg.le) hR.le) hη.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgrowth t ht L r hL hrL) hη.le

theorem good_window_margins {h : ℝ} (hh : 0 < h) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {d m : ℕ} {o : Site},
      o ∈ siteSet h (k ^ 20) (k ^ 19) d m →
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h / 8) (h / 4),
        3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h / 32) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) ∧
        3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h / 32) ≤ (((m - o.1) * k ^ 19 : ℕ) : ℝ)
          := by
  have hh' : 0 < h / 32 := by linarith
  obtain ⟨K, hK⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop hh').eventually_ge_atTop (3 : ℝ))
  refine ⟨max 1 K, fun k hk d m o ho j hj => ?_⟩
  let n : ℝ := (k : ℝ) ^ 20
  let L : ℝ := (k : ℝ) ^ 19
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (le_max_left 1 K |>.trans hk)
  have hn : 0 < n := pow_pos (zero_lt_one.trans_le hk₁) _
  obtain ⟨ho₁, hlo, hhi, _⟩ := good_site_bounds ho
  simp only [Nat.cast_pow] at hlo hhi
  have hr := (good_radius_bounds hj).2
  simp only [Nat.cast_pow] at hr
  have hpow : 3 ≤ n ^ (h / 32) := hK k (le_max_right 1 K |>.trans hk)
  have hfirst : 3 * ((2 : ℝ) ^ j * L) * n ^ (h / 32) ≤ (o.1 : ℝ) * L := calc
    _ ≤ 3 * n ^ (1 - h / 8) * n ^ (h / 32) := by gcongr
    _ = 3 * n ^ (1 - 3 * h / 32) := by rw [mul_assoc, ← Real.rpow_add hn]; congr 2; ring
    _ ≤ n ^ (h / 32) * n ^ (1 - 3 * h / 32) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = n ^ (1 - h / 16) := by rw [← Real.rpow_add hn]; congr 1; ring
    _ ≤ _ := hlo
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ho₁.le]
  exact ⟨hfirst, hfirst.trans (by
    change (o.1 : ℝ) * L ≤ ((m : ℝ) - o.1) * L
    rw [sub_mul]
    linarith only [hhi])⟩

end FPPCurvature
