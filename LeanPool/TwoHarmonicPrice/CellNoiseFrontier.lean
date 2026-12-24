/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellNoiseLimit

/-! # Both native moments and coefficient energy at strictly positive relative noise -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Matrix
open scoped Topology ContDiff

namespace C201.AppendixB.SmoothCell

/-- Averages the density-weighted mobility in the visible coordinate over the cell. -/
def visibleMean (L m ε : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  L⁻¹ * ∫ t in 0..L, ρ t * Cell.tiltedCellMobility (ρ t) m ε 0 0

/-- Averages the density-weighted quadratic current cost in the inverse mobility. -/
def coefficientEntropy (L m ε b : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  L⁻¹ *
    ∫ t in 0..L,
      ρ t *
        dotProduct (Cell.tiltedCellCurrent (ρ t) b)
          (((Cell.tiltedCellMobility (ρ t) m ε)⁻¹).mulVec (Cell.tiltedCellCurrent (ρ t) b))

theorem visibleMean_eq {L m ε : ℝ} {ρ : ℝ → ℝ} (hL : 0 < L) (hρ : ∀ t ∈ Icc 0 L, 0 < ρ t) :
    visibleMean L m ε ρ = m + ε := by
  unfold visibleMean
  have hp (t : ℝ) (ht : t ∈ uIcc 0 L) : ρ t * Cell.tiltedCellMobility (ρ t) m ε 0 0 = m + ε := by
    rw [uIcc_of_le hL.le] at ht
    have hs :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0)
        (Cell.tiltedCellMobility_density (ρ t) m ε (hρ t ht).ne')
    simpa using hs
  rw [intervalIntegral.integral_congr hp, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp

theorem coefficientEntropy_eq {L m ε b : ℝ} {ρ : ℝ → ℝ} (hL : 0 < L) (hm : 0 < m) (he : 0 < ε)
    (hρ : ∀ t ∈ Icc 0 L, 0 < ρ t) : coefficientEntropy L m ε b ρ = b ^ 2 / m := by
  unfold coefficientEntropy
  rw [intervalIntegral.integral_congr
      (fun t ht ↦
        Cell.tiltedCellCurrent_energy (b := b) (hρ t (by rwa [← uIcc_of_le hL.le])).ne' hm.ne'
          he.ne'),
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp

/-- Choose the same strictly positive noise for both actual BVPs, with
arbitrary smaller bound on its size and arbitrary response tolerance. -/
theorem exists_positive_noise_two_mode_approximation {L m b e : ℝ} (hL : 0 < L) (hm : 0 < m)
    (he : 0 < e) {ρ : ℝ → ℝ} (hρc : ContinuousOn ρ (Icc 0 L)) (hρ : ∀ t ∈ Icc 0 L, 0 < ρ t)
    {f₀ p₀ : ℕ → ℝ → ℂ}
    (hbase :
      ∀ n : ℕ,
        n = 1 ∨ n = 2 →
          CellEnergy.Solves m b ρ (fun t ↦ ρ t • Cell.phase n t) L (f₀ n) (p₀ n) ∧
            f₀ n L = Cell.phase n L * f₀ n 0 ∧ p₀ n L = Cell.phase n L * p₀ n 0) :
    ∃ ε : ℝ,
      ∃ f p : ℕ → ℝ → ℂ,
        0 < ε ∧
          ε ≤ e ∧
            ∀ n : ℕ,
              n = 1 ∨ n = 2 →
                CellEnergy.Solves m b (fun t ↦ ρ t + ε * (n : ℝ) ^ 2)
                    (fun t ↦ ρ t • Cell.phase n t) L (f n) (p n) ∧
                  f n L = Cell.phase n L * f n 0 ∧
                    p n L = Cell.phase n L * p n 0 ∧
                      ‖observable n L ρ (f n) - observable n L ρ (f₀ n)‖ < e := by
  let a := min e 1
  let ε : ℕ → ℝ := fun j ↦ a * (1 / ((j : ℝ) + 1))
  have ha0 : 0 < a := lt_min he zero_lt_one
  have hεp (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεb (j : ℕ) : ε j ≤ a := by
    have hp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hh : 1 / ((j : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    simpa only [mul_one, ε] using mul_le_mul_of_nonneg_left hh ha0.le
  have hεi (j : ℕ) : ε j ∈ Icc 0 1 := ⟨(hεp j).le, (hεb j).trans (min_le_right _ _)⟩
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_const_nhds (x := a)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := hbase 1 (Or.inl rfl)
  have h2 := hbase 2 (Or.inr rfl)
  obtain ⟨f₁, p₁, hp₁, ht₁⟩ :=
    noisy_mode_response_tendsto 1 hm hL hρc hρ h1.1 h1.2.1 h1.2.2 hεi hε0
  obtain ⟨f₂, p₂, hp₂, ht₂⟩ :=
    noisy_mode_response_tendsto 2 hm hL hρc hρ h2.1 h2.2.1 h2.2.2 hεi hε0
  have he₁ : ∀ᶠ j in atTop, ‖observable 1 L ρ (f₁ j) - observable 1 L ρ (f₀ 1)‖ < e :=
    (Metric.tendsto_nhds.mp ht₁ e he).mono (fun j hj ↦ by simpa [dist_eq_norm] using hj)
  have he₂ : ∀ᶠ j in atTop, ‖observable 2 L ρ (f₂ j) - observable 2 L ρ (f₀ 2)‖ < e :=
    (Metric.tendsto_nhds.mp ht₂ e he).mono (fun j hj ↦ by simpa [dist_eq_norm] using hj)
  obtain ⟨j, hj₁, hj₂⟩ := (he₁.and he₂).exists
  refine
    ⟨ε j, fun n ↦ if n = 1 then f₁ j else f₂ j, fun n ↦ if n = 1 then p₁ j else p₂ j, hεp j,
      (hεb j).trans (min_le_left _ _), ?_⟩
  intro n hn
  rcases hn with rfl | rfl
  · exact ⟨(hp₁ j).1, (hp₁ j).2.1, (hp₁ j).2.2, hj₁⟩
  · simp only [ite_eq_right (show (2 : ℕ) ≠ 1 by decide)]
    exact ⟨(hp₂ j).1, (hp₂ j).2.1, (hp₂ j).2.2, hj₂⟩

/-- Simultaneous native two-mode limits at strictly positive relative noise.
The normalization is by the actual visible mean mobility m′+ε. -/
theorem positive_noise_cell_frontier_diagonal {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) {m : ℕ → ℝ}
    (hm : ∀ k, 0 < m k) (hm0 : Tendsto m atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ → ℝ,
      ∃ ε : ℕ → ℝ,
        ∃ f p : ℕ → ℕ → ℝ → ℂ,
          (∀ k,
              ContDiff ℝ ∞ (ρ k) ∧
                Periodic (ρ k) L ∧
                  (∫ t in 0..L, ρ k t) = L ∧
                    0 < ε k ∧
                      ε k ≤ (m k) ^ 2 ∧
                        (∀ t,
                            0 < ρ k t ∧
                              (Cell.tiltedCellMobility (ρ k t) (m k) (ε k)).PosDef) ∧
                          visibleMean L (m k) (ε k) (ρ k) = m k + ε k) ∧
            Tendsto
                (fun k ↦
                  (coefficientEntropy L (m k) (ε k) (Cell.drift (m k) L u) (ρ k)) /
                    visibleMean L (m k) (ε k) (ρ k))
                atTop (𝓝 (frontierEnergy L u)) ∧
              ∀ n : ℕ,
                n = 1 ∨ n = 2 →
                  (∀ k,
                      CellEnergy.Solves (m k) (Cell.drift (m k) L u)
                          (fun t ↦ ρ k t + ε k * (n : ℝ) ^ 2) (fun t ↦ ρ k t • Cell.phase n t)
                          L (f k n) (p k n) ∧
                        f k n L = Cell.phase n L * f k n 0 ∧
                          p k n L = Cell.phase n L * p k n 0) ∧
                    Tendsto
                      (fun k ↦
                        (1 - (observable n L (ρ k) (f k n)).re) /
                          visibleMean L (m k) (ε k) (ρ k))
                      atTop (𝓝 (frontierMoment n L u)) := by
  obtain ⟨ρ, f₀, p₀, hρ, href⟩ := smooth_cells_frontier_diagonal hL hu hm hm0
  have hchoose (k : ℕ) :=
    exists_positive_noise_two_mode_approximation hL (hm k) (b := Cell.drift (m k) L u) (e :=
      (m k) ^ 2) (by have := hm k; positivity) (hρ k).1.continuous.continuousOn
      (fun t _ ↦ (hρ k).2.2.1 t) (fun n hn ↦ (href n hn).1 k)
  choose ε f p hεp hεb hfp using hchoose
  have hVisible (k : ℕ) : visibleMean L (m k) (ε k) (ρ k) = m k + ε k :=
    visibleMean_eq hL (fun t _ ↦ (hρ k).2.2.1 t)
  have hratio0 : Tendsto (fun k ↦ ε k / m k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ div_nonneg (hεp k).le (hm k).le) (fun k ↦ ?_) hm0
    exact (div_le_iff₀ (hm k)).mpr (by simpa only [pow_two] using hεb k)
  have hratio (k : ℕ) : m k / (m k + ε k) = (1 + ε k / m k)⁻¹ := by
    field_simp [(hm k).ne', (add_pos (hm k) (hεp k)).ne']
  have hratio1 : Tendsto (fun k ↦ m k / (m k + ε k)) atTop (𝓝 1) := by
    have ht : Tendsto (fun k ↦ 1 + ε k / m k) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hratio0
    simpa only [hratio, inv_one] using ht.inv₀ (by norm_num)
  refine
    ⟨ρ, ε, f, p, fun k ↦
      ⟨(hρ k).1, (hρ k).2.1, (hρ k).2.2.2.1, hεp k, hεb k, fun t ↦
        ⟨(hρ k).2.2.1 t, Cell.tiltedCellMobility_posDef ((hρ k).2.2.1 t) (hm k) (hεp k)⟩,
        hVisible k⟩,
      ?_, ?_⟩
  · have hE (k : ℕ) :
      coefficientEntropy L (m k) (ε k) (Cell.drift (m k) L u) (ρ k) /
          visibleMean L (m k) (ε k) (ρ k) =
        (m k / (m k + ε k)) * frontierEnergy L u := by
      rw [hVisible k, coefficientEntropy_eq hL (hm k) (hεp k) (fun t _ ↦ (hρ k).2.2.1 t), ←
        (hρ k).2.2.2.2]
      field_simp [(hm k).ne', (add_pos (hm k) (hεp k)).ne']
    simpa only [hE, one_mul] using hratio1.mul (tendsto_const_nhds (x := frontierEnergy L u))
  · intro n hn
    refine ⟨fun k ↦ ⟨(hfp k n hn).1, (hfp k n hn).2.1, (hfp k n hn).2.2.1⟩, ?_⟩
    let a := fun k ↦ observable n L (ρ k) (f k n)
    let a₀ := fun k ↦ observable n L (ρ k) (f₀ k n)
    have herr : Tendsto (fun k ↦ (a₀ k).re / m k - (a k).re / m k) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hm0
      rw [← sub_div, ← Complex.sub_re, norm_div, Real.norm_of_nonneg (hm k).le]
      apply (div_le_iff₀ (hm k)).mpr
      have hh : ‖a₀ k - a k‖ ≤ (m k) ^ 2 := by
        rw [norm_sub_rev]
        exact (hfp k n hn).2.2.2.le
      exact
        (by
          simpa only [Real.norm_eq_abs, pow_two] using
            (Complex.abs_re_le_norm (a₀ k - a k)).trans hh)
    have hd₀ := (href n hn).2
    have hd : Tendsto (fun k ↦ (1 - (a k).re) / m k) atTop (𝓝 (frontierMoment n L u)) := by
      have h := hd₀.add herr
      rw [add_zero] at h
      apply h.congr'
      filter_upwards with k
      change (1 - (a₀ k).re) / m k + ((a₀ k).re / m k - (a k).re / m k) = (1 - (a k).re) / m k
      ring
    have read (k : ℕ) :
      (1 - (a k).re) / visibleMean L (m k) (ε k) (ρ k) =
        (m k / (m k + ε k)) * ((1 - (a k).re) / m k) := by
      rw [hVisible k]
      field_simp [(hm k).ne', (add_pos (hm k) (hεp k)).ne']
    simpa only [a, read, one_mul] using hratio1.mul hd

end C201.AppendixB.SmoothCell
