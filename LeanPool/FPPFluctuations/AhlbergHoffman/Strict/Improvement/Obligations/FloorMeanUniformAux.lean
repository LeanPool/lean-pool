/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PlaneNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.Finite

/-!
# Uniform convergence of floor means (auxiliary file for `floorMean_uniform`)

Pure analysis, no probability. Let `G : ℤ² → ℝ` be `w`-Lipschitz for the `ℓ¹` distance on the
lattice and
suppose its floor means `k⁻¹ G ⌊k x⌋` converge to `μ x` at every `x` of the plane, `μ` a seminorm.
Then
`|G z - μ z| ≤ ε n` for all `n` large and all lattice points `z` with `|z|₁ ≤ C n`.

Proof: cover the closed ball of radius `C` by finitely many small balls (compactness). For `z` with
`|z|₁ ≤ C n`
put `x = z / n` and choose a centre `y` of the cover near `x`. Then `|G z - G ⌊n y⌋| ≤ w (n δ + 2)`
(Lipschitz
bound and `|z - ⌊n y⌋|₁ ≤ n |x - y|₁ + 2`), `|μ x - μ y| ≤ M δ` (seminorm bound), and `G ⌊n y⌋ / n`
is
within `ε / 3` of `μ y` for `n` large uniformly over the finitely many centres.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.FloorMeanUniformAux

open AhlbergHoffman AhlbergHoffman.Strict

/-! ### Norm comparisons on the plane -/

lemma planeL1_le_two_mul_norm (v : Plane) : planeL1 v ≤ 2 * ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have h1 : |v 1| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  unfold planeL1
  linarith

lemma norm_le_planeL1 (v : Plane) : ‖v‖ ≤ planeL1 v := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by unfold planeL1; positivity)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  unfold planeL1
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]

lemma toPlane_apply_zero (z : ℤ × ℤ) : toPlane z 0 = z.1 := by simp [toPlane]

lemma toPlane_apply_one (z : ℤ × ℤ) : toPlane z 1 = z.2 := by simp [toPlane]

/-- A seminorm on the plane is bounded by a constant times the `ℓ¹` length. -/
lemma seminorm_le_mul_planeL1 (μ : PlaneNorm) (v : Plane) :
    μ.val v ≤ (μ.val (toPlane (1, 0)) + μ.val (toPlane (0, 1))) * planeL1 v := by
  have hv : v = v 0 • toPlane (1, 0) + v 1 • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have h0 : 0 ≤ μ.val (toPlane (1, 0)) := apply_nonneg _ _
  have h1 : 0 ≤ μ.val (toPlane (0, 1)) := apply_nonneg _ _
  calc μ.val v = μ.val (v 0 • toPlane (1, 0) + v 1 • toPlane (0, 1)) := by rw [← hv]
    _ ≤ μ.val (v 0 • toPlane (1, 0)) + μ.val (v 1 • toPlane (0, 1)) := map_add_le_add _ _ _
    _ = |v 0| * μ.val (toPlane (1, 0)) + |v 1| * μ.val (toPlane (0, 1)) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (μ.val (toPlane (1, 0)) + μ.val (toPlane (0, 1))) * planeL1 v := by
        unfold planeL1
        nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

/-! ### Floors of dilated points -/

/-- If `z = n x` and `y` is any point, the floor of `n y` is within `n |x - y|₁ + 2` of `z` in `ℓ¹`.
-/
lemma latticeL1_sub_latticeFloor_le (n : ℝ) (hn : 0 ≤ n) (z : ℤ × ℤ) (x y : Plane)
    (hz : n • x = toPlane z) :
    latticeL1 (z - latticeFloor (n • y)) ≤ n * planeL1 (x - y) + 2 := by
  have key : ∀ (a b : ℝ) (m : ℤ), n * a = (m : ℝ) →
      |(m : ℝ) - (⌊n * b⌋ : ℤ)| ≤ n * |a - b| + 1 := by
    intro a b m ham
    have h1 : |n * b - (⌊n * b⌋ : ℤ)| ≤ 1 := by
      rw [abs_of_nonneg (Int.self_sub_floor (n * b) ▸ Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    calc |(m : ℝ) - (⌊n * b⌋ : ℤ)|
        = |(n * a - n * b) + (n * b - (⌊n * b⌋ : ℤ))| := by rw [← ham]; ring_nf
      _ ≤ |n * a - n * b| + |n * b - (⌊n * b⌋ : ℤ)| := abs_add_le _ _
      _ ≤ n * |a - b| + 1 := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hn]
          linarith
  have h0 := key (x 0) (y 0) z.1 (by
    have := congrArg (fun v : Plane => v 0) hz
    simpa [toPlane_apply_zero] using this)
  have h1 := key (x 1) (y 1) z.2 (by
    have := congrArg (fun v : Plane => v 1) hz
    simpa [toPlane_apply_one] using this)
  simp only [latticeL1, planeL1, toPlane_apply_zero, toPlane_apply_one, Prod.fst_sub, Prod.snd_sub,
    Int.cast_sub, latticeFloor, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  nlinarith [h0, h1]

/-! ### The abstract uniform convergence statement -/

theorem uniform_of_lipschitz_of_tendsto
    (G : ℤ × ℤ → ℝ) (μ : PlaneNorm) (w : ℝ) (hw : 0 ≤ w)
    (hlip : ∀ z z' : ℤ × ℤ, |G z - G z'| ≤ w * latticeL1 (z - z'))
    (htend : ∀ x : Plane, Tendsto (fun k : ℕ+ =>
        ((k : ℕ) : ℝ)⁻¹ * G (latticeFloor (((k : ℕ) : ℝ) • x))) atTop (𝓝 (μ.val x)))
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : ℤ × ℤ, latticeL1 z ≤ C * n →
      |G z - μ.val (toPlane z)| ≤ ε * n := by
  set M : ℝ := μ.val (toPlane (1, 0)) + μ.val (toPlane (0, 1)) with hM
  have hM0 : 0 ≤ M := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hD : 0 < w + M + 1 := by linarith
  set δ : ℝ := ε / (3 * (w + M + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ * (w + M) ≤ ε / 3 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨S, -, hSfin, hcover⟩ :=
    (isCompact_closedBall (0 : Plane) C).finite_cover_balls (e := δ / 2) (by positivity)
  have hev : ∀ᶠ k : ℕ+ in atTop, ∀ y ∈ S,
      |((k : ℕ) : ℝ)⁻¹ * G (latticeFloor (((k : ℕ) : ℝ) • y)) - μ.val y| < ε / 3 := by
    rw [Filter.eventually_all_finite hSfin]
    intro y _
    have := (htend y).eventually (Metric.ball_mem_nhds (μ.val y) (show 0 < ε / 3 by positivity))
    filter_upwards [this] with k hk
    simpa [Metric.mem_ball, Real.dist_eq] using hk
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (k₀ : ℕ) ⌈6 * w / ε⌉₊, fun n hn z hz => ?_⟩
  have hnk : (k₀ : ℕ) ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 0 < n := lt_of_lt_of_le k₀.pos hnk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnw : 6 * w / ε ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  -- the rescaled point and its cover centre
  set x : Plane := ((n : ℝ)⁻¹) • toPlane z with hx
  have hxz : (n : ℝ) • x = toPlane z := by
    rw [hx, smul_inv_smul₀ hnR.ne']
  have hxball : x ∈ Metric.closedBall (0 : Plane) C := by
    rw [mem_closedBall_zero_iff, hx, norm_smul, norm_inv, Real.norm_natCast]
    have : ‖toPlane z‖ ≤ latticeL1 z := norm_le_planeL1 _
    calc (n : ℝ)⁻¹ * ‖toPlane z‖ ≤ (n : ℝ)⁻¹ * (C * n) :=
          mul_le_mul_of_nonneg_left (this.trans hz) (by positivity)
      _ = C := by field_simp
  obtain ⟨y, hyS, hxy⟩ := by
    have := hcover hxball
    simpa only [Set.mem_iUnion, exists_prop] using this
  have hxy' : planeL1 (x - y) < δ := by
    have h1 : ‖x - y‖ < δ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxy
    have := planeL1_le_two_mul_norm (x - y)
    linarith
  -- the three estimates
  set f : ℤ × ℤ := latticeFloor ((n : ℝ) • y) with hf
  have hA : |G z - G f| ≤ w * (n * δ + 2) := by
    refine (hlip z f).trans (mul_le_mul_of_nonneg_left ?_ hw)
    have := latticeL1_sub_latticeFloor_le (n : ℝ) hnR.le z x y hxz
    nlinarith
  have hB : |G f - n * μ.val y| ≤ n * (ε / 3) := by
    have h := hk₀ ⟨n, hn1⟩ (by exact_mod_cast hnk) y hyS
    have h' : |(n : ℝ)⁻¹ * G f - μ.val y| < ε / 3 := h
    have : G f - n * μ.val y = n * ((n : ℝ)⁻¹ * G f - μ.val y) := by field_simp
    rw [this, abs_mul, abs_of_pos hnR]
    exact mul_le_mul_of_nonneg_left h'.le hnR.le
  have hCμ : |n * μ.val y - μ.val (toPlane z)| ≤ n * (M * δ) := by
    have e : μ.val (toPlane z) = n * μ.val x := by
      rw [← hxz, map_smul_eq_mul, Real.norm_natCast]
    have h1 : |μ.val y - μ.val x| ≤ μ.val (x - y) := by
      rw [abs_sub_comm]; exact abs_sub_map_le_sub _ _ _
    have h2 : μ.val (x - y) ≤ M * δ :=
      (seminorm_le_mul_planeL1 μ (x - y)).trans
        (mul_le_mul_of_nonneg_left hxy'.le hM0)
    have : n * μ.val y - μ.val (toPlane z) = n * (μ.val y - μ.val x) := by rw [e]; ring
    rw [this, abs_mul, abs_of_pos hnR]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hnR.le
  have hnε : 2 * w ≤ n * (ε / 3) := by
    have : 6 * w ≤ n * ε := by
      rwa [div_le_iff₀ hε] at hnw
    nlinarith
  calc |G z - μ.val (toPlane z)|
      = |(G z - G f) + (G f - n * μ.val y) + (n * μ.val y - μ.val (toPlane z))| := by ring_nf
    _ ≤ |G z - G f| + |G f - n * μ.val y| + |n * μ.val y - μ.val (toPlane z)| := abs_add_three _ _ _
    _ ≤ ε * n := by
        nlinarith [mul_le_mul_of_nonneg_left hδle hnR.le]

end AhlbergHoffman.Strict.Improvement.FloorMeanUniformAux
