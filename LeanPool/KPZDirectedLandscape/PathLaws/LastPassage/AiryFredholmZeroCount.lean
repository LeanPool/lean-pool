/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmConvergence

/-! # Airy fredholm zero count -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace PathLaws

open Classical in
/-- If the positive-parameter count PGF equals a Fredholm series, its zero-count
atom equals the gap Fredholm series by `tendsto_fredholm_expansion`. This endpoint
step supplies the upper CDF in the Lean derivation of the Airy ergodicity input
cited in DOV P:uniq-sheet. -/
theorem fredholm_zero_count_of_pgf {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (A : Set X) (hA : MeasurableSet A)
    (K : X → X → ℝ) (hK : Measurable (fun xy : X × X => K xy.1 xy.2))
    (w : X → ℝ) (hwpos : ∀ x, 0 < w x) (hwm : Measurable w)
    (hw : Integrable (fun x => w x ^ 2) μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x y, |K x y| ≤ C * w x * w y)
    {k : ℕ} (p : (Fin k → ℕ) → ℝ) (hp : ∀ c, 0 ≤ p c) (hps : Summable p)
    (hpgf : ∀ z : ℝ, 0 < z → z ≤ 1 →
      (∑' c : Fin k → ℕ, p c * z ^ (∑ i, c i)) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ x : Fin m → X, (Matrix.of fun i j =>
            K (x i) (x j) * A.indicator (fun _ => 1 - z) (x j)).det
            ∂(Measure.pi (fun _ => μ))) :
    p (fun _ => 0) =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j =>
          if x i ∈ A ∧ x j ∈ A then K (x i) (x j) else 0).det
          ∂(Measure.pi (fun _ => μ)) := by
  classical
  let z : ℕ → ℝ := fun n => 1 / (n + 1)
  let Kn : ℕ → X → X → ℝ := fun n x y => K x y * A.indicator (fun _ => 1 - z n) y
  let L : X → X → ℝ := fun x y => K x y * A.indicator (fun _ => 1) y
  have hzpos (n : ℕ) : 0 < z n := by dsimp [z]; positivity
  have hzone (n : ℕ) : z n ≤ 1 := by
    dsimp [z]
    exact (div_le_one₀ (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hzt : Tendsto z atTop (𝓝 0) := by
    simpa [z] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  -- The one-sided masks are measurable and retain the original envelope.
  have hKn : ∀ n, Measurable (fun q : X × X => Kn n q.1 q.2) := by
    intro n
    exact hK.mul ((measurable_const.indicator hA).comp measurable_snd)
  have hL : Measurable (fun q : X × X => L q.1 q.2) :=
    hK.mul ((measurable_const.indicator hA).comp measurable_snd)
  have hbn : ∀ n x y, |Kn n x y| ≤ C * w x * w y := by
    intro n x y
    by_cases hy : y ∈ A
    · simp only [Kn, Set.indicator_of_mem hy, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hzone n))]
      calc
        |K x y| * (1 - z n) ≤ |K x y| * 1 := mul_le_mul_of_nonneg_left (by linarith [hzpos n])
          (abs_nonneg _)
        _ ≤ C * w x * w y := by simpa using hbound x y
    · have hnonneg : 0 ≤ C * w x * w y := mul_nonneg (mul_nonneg hC (hwpos x).le) (hwpos y).le
      simpa [Kn, Set.indicator_of_notMem hy] using hnonneg
  have hlim : ∀ x y, Tendsto (fun n => Kn n x y) atTop (𝓝 (L x y)) := by
    intro x y
    by_cases hy : y ∈ A
    · simpa [Kn, L, Set.indicator_of_mem hy] using
        ((tendsto_const_nhds (x := K x y)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hzt))
    · simp [Kn, L, Set.indicator_of_notMem hy]
  -- The limiting one-sided mask retains the envelope, so the series converges.
  have hf := (tendsto_fredholm_expansion μ Kn L hKn hL w hwpos hwm hw C hC
    (Eventually.of_forall hbn) hlim).2.2.2.2
  -- The count PGF converges to its zero atom by dominated convergence.
  have hc : Tendsto (fun n => ∑' c : Fin k → ℕ, p c * z n ^ (∑ i, c i)) atTop
      (𝓝 (p (fun _ => 0))) := by
    have hs : (∑' c : Fin k → ℕ, p c * (0 : ℝ) ^ (∑ i, c i)) = p (fun _ => 0) := by
      rw [tsum_eq_single (fun _ => 0)]
      · simp
      · intro c hc
        have hn : (∑ i, c i) ≠ 0 := by
          intro h
          apply hc
          funext i
          have hi : c i ≤ ∑ j, c j := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
          omega
        simp [hn]
    rw [← hs]
    apply tendsto_tsum_of_dominated_convergence hps
    · intro c
      exact tendsto_const_nhds.mul (hzt.pow _)
    · filter_upwards [] with n c
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp c), abs_of_nonneg (pow_nonneg (hzpos n).le
        _)]
      exact mul_le_of_le_one_right (hp c) (pow_le_one₀ (hzpos n).le (hzone n))
  -- At each positive parameter, the PGF equals the Fredholm series. Their
  -- common limit identifies the zero atom with the one-sided gap series.
  have heq : p (fun _ => 0) = ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => L (x i) (x j)).det
        ∂(Measure.pi (fun _ => μ)) := by
    apply tendsto_nhds_unique hc
    simpa only [Kn] using hf.congr' (Eventually.of_forall (fun n => (hpgf (z n) (hzpos n) (hzone
      n)).symm))
  -- An inactive coordinate gives a zero column in both determinants.
  rw [heq]
  congr 1
  funext m
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases ha : ∀ i, x i ∈ A
  · congr 1
    ext i j
    simp [L, ha]
  · push Not at ha
    obtain ⟨j, hj⟩ := ha
    rw [Matrix.det_eq_zero_of_column_eq_zero j, Matrix.det_eq_zero_of_column_eq_zero j]
    · intro i; simp [hj]
    · intro i; simp [L, hj]

end PathLaws
