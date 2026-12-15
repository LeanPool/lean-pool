/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CrookedWalks
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Continuous realizations of finite crooked walks

The real-valued Lipschitz extension theorem realizes an integer walk without
developing a separate piecewise-linear interpolation API. Clamping the extension
to the walk's height interval preserves its Lipschitz constant and all vertices.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set NNReal

namespace TopologyByExample.PseudoArcChains

/-- The distance between two values is bounded by the number of intervening steps. -/
theorem LatticeWalk.abs_sub_le (w : LatticeWalk) (i j : ℕ)
    (hi : i ≤ w.length) (hj : j ≤ w.length) :
    |w.value i - w.value j| ≤ |(i : ℤ) - j| := by
  have forward (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
      |w.value b - w.value a| ≤ (b : ℤ) - a := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hs := w.step b (by omega)
      have hprev := ih (by omega)
      calc
        |w.value (b + 1) - w.value a| ≤
            |w.value (b + 1) - w.value b| + |w.value b - w.value a| := _root_.abs_sub_le _ _ _
        _ ≤ (b + 1 : ℕ) - (a : ℤ) := by push_cast; omega
  rcases le_total i j with hij | hji
  · rw [abs_sub_comm (w.value i), abs_of_nonpos (show (i : ℤ) - j ≤ 0 by omega)]
    have h := forward i j hij hj
    omega
  · rw [abs_of_nonneg (show 0 ≤ (i : ℤ) - j by omega)]
    exact forward j i hji hi

/-- A finite lattice walk admits a real 1-Lipschitz extension through its vertices. -/
theorem LatticeWalk.exists_real_extension (w : LatticeWalk) :
    ∃ p : ℝ → ℝ, LipschitzWith 1 p ∧ ∀ i ≤ w.length, p i = w.value i := by
  let s : Set ℝ := {x | ∃ i ≤ w.length, x = i}
  let f : ℝ → ℝ := fun x ↦ (w.value ⌊x⌋₊ : ℝ)
  have hf : LipschitzOnWith 1 f s := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    simp only [f, Nat.floor_natCast, NNReal.coe_one, one_mul, Real.dist_eq]
    exact_mod_cast w.abs_sub_le i j hi hj
  obtain ⟨p, hp, he⟩ := hf.extend_real
  refine ⟨p, hp, ?_⟩
  intro i hi
  simpa [f] using (he ⟨i, hi, rfl⟩).symm

/-- The extension may be kept inside the same height interval as the crooked walk. -/
theorem CrookedWalk.exists_bounded_real_extension {n : ℕ} (w : CrookedWalk n) :
    ∃ p : ℝ → ℝ, LipschitzWith 1 p ∧ (∀ x, p x ∈ Icc (0 : ℝ) n) ∧
      ∀ i ≤ w.length, p i = w.value i := by
  obtain ⟨g, hg, he⟩ := w.toLatticeWalk.exists_real_extension
  refine ⟨fun x ↦ max 0 (min n (g x)), (hg.const_min n).const_max 0, ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩
  · intro i hi
    dsimp only
    rw [he i hi]
    have h := w.bounds i hi
    have h₀ : 0 ≤ (w.value i : ℝ) := by exact_mod_cast h.1
    have h₁ : (w.value i : ℝ) ≤ n := by exact_mod_cast h.2
    rw [min_eq_right h₁, max_eq_right h₀]

/-- A selected bounded real realization of the finite crooked walk. -/
def CrookedWalk.realization {n : ℕ} (w : CrookedWalk n) : ℝ → ℝ :=
  w.exists_bounded_real_extension.choose

/-- The chosen real realization is 1-Lipschitz. -/
theorem CrookedWalk.lipschitz_realization {n : ℕ} (w : CrookedWalk n) :
    LipschitzWith 1 w.realization := w.exists_bounded_real_extension.choose_spec.1

/-- The chosen real realization stays in the walk's height interval. -/
theorem CrookedWalk.realization_mem {n : ℕ} (w : CrookedWalk n) (x : ℝ) :
    w.realization x ∈ Icc (0 : ℝ) n := w.exists_bounded_real_extension.choose_spec.2.1 x

/-- The chosen real realization passes through every vertex of the walk. -/
theorem CrookedWalk.realization_vertex {n : ℕ} (w : CrookedWalk n) (i : ℕ)
    (hi : i ≤ w.length) : w.realization i = w.value i :=
  w.exists_bounded_real_extension.choose_spec.2.2 i hi

/-- A positive-height walk has positive length. -/
theorem CrookedWalk.length_pos {n : ℕ} (w : CrookedWalk n) (hn : 0 < n) : 0 < w.length := by
  by_contra! h
  have he : w.length = 0 := by omega
  have hs := w.start
  have hf := w.finish
  rw [he, hs] at hf
  omega

/-- Rescale both coordinates so the traversal starts at zero and ends at one. -/
def CrookedWalk.normalized {n : ℕ} (w : CrookedWalk n) : ℝ → ℝ :=
  fun t ↦ w.realization (w.length * t) / n

/-- The normalized traversal is continuous. -/
theorem CrookedWalk.continuous_normalized {n : ℕ} (w : CrookedWalk n) :
    Continuous w.normalized :=
  (w.lipschitz_realization.continuous.comp (continuous_const.mul continuous_id)).div_const n

/-- Normalization preserves the left endpoint. -/
@[simp] theorem CrookedWalk.normalized_zero {n : ℕ} (w : CrookedWalk n) : w.normalized 0 = 0 := by
  have h₀ : w.realization 0 = 0 := by
    simpa [w.start] using w.realization_vertex 0 (Nat.zero_le _)
  simp [normalized, h₀]

/-- Normalization preserves the right endpoint when the height is positive. -/
@[simp] theorem CrookedWalk.normalized_one {n : ℕ} (w : CrookedWalk n) (hn : 0 < n) :
    w.normalized 1 = 1 := by
  simp [normalized, w.realization_vertex w.length le_rfl, w.finish, Nat.ne_zero_of_lt hn]

/-- Every value of the normalized traversal lies in the unit interval. -/
theorem CrookedWalk.normalized_mem {n : ℕ} (w : CrookedWalk n) (hn : 0 < n) (t : ℝ) :
    w.normalized t ∈ Icc (0 : ℝ) 1 := by
  have h := w.realization_mem (w.length * t)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨div_nonneg h.1 hn'.le, (div_le_one hn').mpr h.2⟩

/-- Values at the normalized parameter vertices are the normalized integer heights. -/
theorem CrookedWalk.normalized_vertex {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    (i : ℕ) (hi : i ≤ w.length) : w.normalized (i / (w.length : ℝ)) = w.value i / (n : ℝ) := by
  have hL : (w.length : ℝ) ≠ 0 := by exact_mod_cast (w.length_pos hn).ne'
  simp [normalized, mul_div_cancel₀ _ hL, w.realization_vertex i hi]

/-- The normalized traversal has the expected global Lipschitz bound. -/
theorem CrookedWalk.lipschitz_normalized {n : ℕ} (w : CrookedWalk n) (hn : 0 < n) :
    LipschitzWith ⟨(w.length : ℝ) / n, by positivity⟩ w.normalized := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg := w.lipschitz_realization.dist_le_mul (w.length * x) (w.length * y)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hg
  change |w.realization (w.length * x) / n - w.realization (w.length * y) / n| ≤
    (w.length : ℝ) / n * |x - y|
  rw [div_sub_div_same, abs_div, abs_of_pos hn']
  calc
    |w.realization (w.length * x) - w.realization (w.length * y)| / n ≤
        |(w.length : ℝ) * x - w.length * y| / n := div_le_div_of_nonneg_right hg hn'.le
    _ = (w.length : ℝ) / n * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg w.length)]
      ring

/-- Near a vertex, the horizontal error is bounded by the unnormalized parameter error. -/
theorem CrookedWalk.normalized_vertex_bound {n : ℕ} (w : CrookedWalk n) (hn : 0 < n)
    (i : ℕ) (hi : i ≤ w.length) (t : ℝ) :
    |w.normalized t - (w.value i : ℝ) / n| ≤ |(w.length : ℝ) * t - i| / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := w.lipschitz_realization.dist_le_mul (w.length * t) i
  rw [w.realization_vertex i hi] at h
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  dsimp only [normalized]
  rw [div_sub_div_same, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right h hn'.le

end TopologyByExample.PseudoArcChains
