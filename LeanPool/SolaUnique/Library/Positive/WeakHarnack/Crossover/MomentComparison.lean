/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogMeanOscillation
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.JohnNirenberg
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Common.Potential.Supersolution

/-!
# The crossover estimate for small moments

John–Nirenberg and the ball covering argument compare positive and
negative small moments on the common inner ball.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

open Set Filter Topology Metric
open scoped Convolution ENNReal

private theorem Z3_exponential_bound_on_cover {n : ℕ} (hn1 : 1 ≤ n)
    {M c₁ c₂ p₀ M' K₁ : ℝ} (hM' : 0 < M')
    (hM'def : M' = 2 * (n : ℝ) ^ n * M) (hK₁ : K₁ = (62 * (n : ℝ)) ^ n * M)
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ ≤ 1) (hp₀c : p₀ ≤ c₁ / M')
    (hJN : ∀ (z : Fin n → ℝ) (s : ℝ), 0 < s →
      ∀ f : (Fin n → ℝ) → ℝ,
        IntegrableOn f (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)) →
        (∀ (z' : Fin n → ℝ) (s' : ℝ), 0 < s' →
          (openBox (fun i => z' i - s') (fun i => z' i + s') : Set (Fin n → ℝ)) ⊆
            openBox (fun i => z i - s) (fun i => z i + s) →
          ⨍ y in (openBox (fun i => z' i - s') (fun i => z' i + s') : Set (Fin n → ℝ)),
            |f y - ⨍ w in (openBox (fun i => z' i - s') (fun i => z' i + s') :
              Set (Fin n → ℝ)), f w| ≤ 1) →
        IntegrableOn (fun y => Real.exp (c₁ * |f y - ⨍ w in (openBox (fun i => z i - s)
            (fun i => z i + s) : Set (Fin n → ℝ)), f w|))
          (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)) ∧
        ⨍ y in (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)),
          Real.exp (c₁ * |f y - ⨍ w in (openBox (fun i => z i - s) (fun i => z i + s) :
            Set (Fin n → ℝ)), f w|) ≤ c₂)
    {v : (Fin n → ℝ) → ℝ} {δ r c s : ℝ} {x : Fin n → ℝ}
    {zc : (Fin n → ℤ) → (Fin n → ℝ)} {J : Finset (Fin n → ℤ)}
    (hr : 0 < r) (hs : 0 < s) (hns : (n : ℝ) * s = r / 40)
    (hB : ∀ (z : Fin n → ℝ) (ρ : ℝ), 0 < ρ → len (z - x) + 5 / 4 * ρ < 2 * r →
      IntegrableOn (fun y => Real.log (v y + δ)) (euclidBall z ρ : Set (Fin n → ℝ)) ∧
      ⨍ y in (euclidBall z ρ : Set (Fin n → ℝ)),
        |Real.log (v y + δ) - ⨍ w in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v w + δ)|
          ≤ M)
    (hBs_int : IntegrableOn (fun y => Real.log (v y + δ))
      (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)))
    (hBs_osc : ⨍ y in (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)),
      |Real.log (v y + δ) - c| ≤ M)
    (hc : c = ⨍ y in (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)), Real.log (v y + δ))
    (hBsT : volume (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)) ≠ ⊤)
    (hQB : ∀ j ∈ J, ball (zc j) s ⊆ (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ))) :
    ∀ j ∈ J,
      IntegrableOn (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) (ball (zc j) s) ∧
      ∫ y in ball (zc j) s, Real.exp (p₀ * |Real.log (v y + δ) - c|) ≤
        Real.exp K₁ * c₂ * (2 * s) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsub : ∀ j ∈ J, ∀ (z' : Fin n → ℝ) (s' : ℝ), 0 < s' → ball z' s' ⊆ ball (zc j) s →
      ⨍ y in ball z' s', |Real.log (v y + δ) - ⨍ w in ball z' s', Real.log (v w + δ)| ≤ M' := by
    intro j hj z' s' hs' hsub
    have hs's : s' ≤ s := Z3_radius_le hn1 hs hs' hsub
    have hz' : len (z' - x) < 31 / 20 * r := hQB j hj (hsub (mem_ball_self hs'))
    have hadm : len (z' - x) + 5 / 4 * (n * s') < 2 * r := by
      have : (n : ℝ) * s' ≤ n * s := mul_le_mul_of_nonneg_left hs's hn0.le
      linarith
    obtain ⟨hint, hosc⟩ := hB z' (n * s') (by positivity) hadm
    have hbe : ball z' s' ⊆ (euclidBall z' (n * s') : Set (Fin n → ℝ)) := by
      have h := PLaplace.ball_subset_euclidBall hn1 z' (n * s')
      rwa [mul_div_cancel_left₀ _ hn0.ne'] at h
    have hball0 : volume (ball z' s') ≠ 0 := (measure_ball_pos volume z' hs').ne'
    have hballT : volume (ball z' s') ≠ ⊤ := measure_ball_lt_top.ne
    have hET : volume (euclidBall z' (n * s') : Set (Fin n → ℝ)) ≠ ⊤ :=
      (PLaplace.volume_euclidBall_lt_top z' (by positivity)).ne
    have h1 := Z3_osc_le_two (hint.mono_set hbe) hballT hball0
      (⨍ w in (euclidBall z' (n * s') : Set (Fin n → ℝ)), Real.log (v w + δ))
    have h2 := Z3_average_le_of_subset (g := fun y => |Real.log (v y + δ) -
        ⨍ w in (euclidBall z' (n * s') : Set (Fin n → ℝ)), Real.log (v w + δ)|) hbe
      (hint.sub (integrableOn_const hET)).abs (fun y => abs_nonneg _) hball0 hET
    have hratio : volume.real (euclidBall z' (n * s') : Set (Fin n → ℝ)) /
        volume.real (ball z' s') ≤ (n : ℝ) ^ n := by
      rw [Z3_real_volume_ball z' hs', div_le_iff₀ (by positivity)]
      calc _ ≤ (2 * (n * s')) ^ n := PLaplace.real_volume_euclidBall_le z' (by positivity)
        _ = (n : ℝ) ^ n * (2 * s') ^ n := by ring
    have hosc0 : 0 ≤ ⨍ y in (euclidBall z' (n * s') : Set (Fin n → ℝ)),
        |Real.log (v y + δ) - ⨍ w in (euclidBall z' (n * s') : Set (Fin n → ℝ)),
          Real.log (v w + δ)| := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun y => abs_nonneg _)
    have h3 := mul_le_mul hratio hosc hosc0 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ 2 * ((n : ℝ) ^ n * M) := by linarith
      _ = M' := by rw [hM'def]; ring
  -- exponential integrability on each cube
  intro j hj
  have hQint : IntegrableOn (fun y => Real.log (v y + δ)) (ball (zc j) s) :=
    hBs_int.mono_set (hQB j hj)
  have hQ0 : volume (ball (zc j) s) ≠ 0 := (measure_ball_pos volume _ hs).ne'
  have hQT : volume (ball (zc j) s) ≠ ⊤ := measure_ball_lt_top.ne
  have hJ' := hJN (zc j) s hs (fun y => Real.log (v y + δ) / M')
    (by
      rw [Z3_openBox_eq_ball _ hs]
      exact Integrable.div_const hQint M')
    (fun z' s' hs' hsub' => by
      rw [Z3_openBox_eq_ball _ hs', Z3_openBox_eq_ball _ hs] at hsub'
      rw [Z3_openBox_eq_ball _ hs', Z3_average_div]
      have e : ∀ y, |Real.log (v y + δ) / M' - (⨍ w in ball z' s', Real.log (v w + δ)) / M'| =
          |Real.log (v y + δ) - ⨍ w in ball z' s', Real.log (v w + δ)| / M' := fun y => by
        rw [← sub_div, abs_div, abs_of_pos hM']
      simp_rw [e]
      rw [Z3_average_div, div_le_one hM']
      exact hsub j hj z' s' hs' hsub')
  rw [Z3_openBox_eq_ball _ hs] at hJ'
  obtain ⟨hJi, hJa⟩ := hJ'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⨍ y in ball (zc j) s, Real.log (v y + δ) := ⟨_, rfl⟩
  have hac : |a - c| ≤ K₁ := by
    have hratio : volume.real (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)) /
        volume.real (ball (zc j) s) ≤ (62 * (n : ℝ)) ^ n := by
      rw [Z3_real_volume_ball _ hs, div_le_iff₀ (by positivity)]
      have e : 2 * (31 / 20 * r) = 62 * n * (2 * s) := by
        rw [show (62 : ℝ) * n * (2 * s) = 124 * (n * s) by ring, hns]
        ring
      calc _ ≤ (2 * (31 / 20 * r)) ^ n := PLaplace.real_volume_euclidBall_le x (by positivity)
        _ = (62 * (n : ℝ)) ^ n * (2 * s) ^ n := by rw [e, mul_pow]
    have h := Z3_mean_near_centre (M := M) (hQB j hj) hBs_int hQ0 hBsT hratio
      (by rw [← hc]; exact hBs_osc)
    rw [← hc, ← ha] at h
    simpa only [hK₁] using h
  have hpt : ∀ y, Real.exp (p₀ * |Real.log (v y + δ) - c|) ≤
      Real.exp K₁ * Real.exp (c₁ * |Real.log (v y + δ) / M' -
        ⨍ w in ball (zc j) s, Real.log (v w + δ) / M'|) := fun y => by
    rw [← Real.exp_add, Z3_average_div, ← ha]
    apply Real.exp_le_exp.2
    have e : |Real.log (v y + δ) / M' - a / M'| = |Real.log (v y + δ) - a| / M' := by
      rw [← sub_div, abs_div, abs_of_pos hM']
    rw [e]
    have t1 : |Real.log (v y + δ) - c| ≤ |Real.log (v y + δ) - a| + |a - c| :=
      abs_sub_le _ _ _
    have t2 : p₀ * |Real.log (v y + δ) - a| ≤ c₁ / M' * |Real.log (v y + δ) - a| :=
      mul_le_mul_of_nonneg_right hp₀c (abs_nonneg _)
    have t3 : p₀ * |a - c| ≤ 1 * K₁ := mul_le_mul hp₀1 hac (abs_nonneg _) zero_le_one
    have t4 : c₁ / M' * |Real.log (v y + δ) - a| = c₁ * (|Real.log (v y + δ) - a| / M') := by
      ring
    linarith [mul_le_mul_of_nonneg_left t1 hp₀0.le]
  have hint2 : IntegrableOn (fun y => Real.exp K₁ * Real.exp (c₁ * |Real.log (v y + δ) / M' -
      ⨍ w in ball (zc j) s, Real.log (v w + δ) / M'|)) (ball (zc j) s) :=
    Integrable.const_mul hJi _
  have hmeas : AEStronglyMeasurable (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|))
      (volume.restrict (ball (zc j) s)) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (p₀ * |t - c|)).comp_aestronglyMeasurable
      hQint.aestronglyMeasurable
  have hgi : IntegrableOn (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|))
      (ball (zc j) s) :=
    Integrable.mono' hint2 hmeas (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpt y)
  refine ⟨hgi, ?_⟩
  calc ∫ y in ball (zc j) s, Real.exp (p₀ * |Real.log (v y + δ) - c|)
      ≤ ∫ y in ball (zc j) s, Real.exp K₁ * Real.exp (c₁ * |Real.log (v y + δ) / M' -
          ⨍ w in ball (zc j) s, Real.log (v w + δ) / M'|) := integral_mono hgi hint2 hpt
    _ = Real.exp K₁ * ∫ y in ball (zc j) s, Real.exp (c₁ * |Real.log (v y + δ) / M' -
          ⨍ w in ball (zc j) s, Real.log (v w + δ) / M'|) := integral_const_mul _ _
    _ ≤ Real.exp K₁ * (volume.real (ball (zc j) s) * c₂) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← measure_smul_setAverage _ hQT, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hJa measureReal_nonneg
    _ = Real.exp K₁ * c₂ * (2 * s) ^ n := by
        rw [Z3_real_volume_ball _ hs]
        ring

private theorem Z3_crossover_of_exponential_cover {n : ℕ} (hn1 : 1 ≤ n)
    {p : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution (euclidBall x (2 * r)) p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y)
    {δ p₀ K₁ C₀ c₂ c s : ℝ} (hδ : 0 < δ) (hp₀0 : 0 < p₀) (hc₂ : 0 < c₂)
    (hC₀ : C₀ = ((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n * Real.exp K₁ * c₂ * (1 / 60) ^ n)
    (hs_def : s = r / (40 * (n : ℝ))) (hs : 0 < s)
    {zc : (Fin n → ℤ) → (Fin n → ℝ)} {J : Finset (Fin n → ℤ)}
    (hJcard : (J.card : ℝ) ≤ ((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n)
    (hexp : ∀ j ∈ J,
      IntegrableOn (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) (ball (zc j) s) ∧
      ∫ y in ball (zc j) s, Real.exp (p₀ * |Real.log (v y + δ) - c|) ≤
        Real.exp K₁ * c₂ * (2 * s) ^ n)
    (hBm : MeasurableSet (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)))
    (hgB : IntegrableOn (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|))
      (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)))
    (hind : ∀ j ∈ J, Integrable ((ball (zc j) s).indicator
      fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)))
    (hpt2 : ∀ y, (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)).indicator
      (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y ≤
      ∑ j ∈ J, (ball (zc j) s).indicator
        (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y) :
    IntegrableOn (fun y => (v y + δ) ^ p₀) (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) volume ∧
    IntegrableOn (fun y => (v y + δ) ^ (-p₀)) (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) volume ∧
    (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) *
      (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀)) ≤
      max 1 (C₀ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsum : ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
      Real.exp (p₀ * |Real.log (v y + δ) - c|) ≤
      J.card * (Real.exp K₁ * c₂ * (2 * s) ^ n) := by
    calc ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          Real.exp (p₀ * |Real.log (v y + δ) - c|)
        = ∫ y, (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)).indicator
            (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y :=
          (integral_indicator hBm).symm
      _ ≤ ∫ y, ∑ j ∈ J, (ball (zc j) s).indicator
            (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y :=
          integral_mono (hgB.integrable_indicator hBm) (integrable_finsetSum J hind) hpt2
      _ = ∑ j ∈ J, ∫ y, (ball (zc j) s).indicator
            (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y :=
          integral_finsetSum J hind
      _ = ∑ j ∈ J, ∫ y in ball (zc j) s, Real.exp (p₀ * |Real.log (v y + δ) - c|) :=
          Finset.sum_congr rfl fun j _ => integral_indicator measurableSet_ball
      _ ≤ ∑ _j ∈ J, Real.exp K₁ * c₂ * (2 * s) ^ n := Finset.sum_le_sum fun j hj => (hexp j hj).2
      _ = J.card * (Real.exp K₁ * c₂ * (2 * s) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBvol := PLaplace.real_volume_euclidBall_ge hn1 x (show 0 < 3 / 2 * r by positivity)
  have hBpos : 0 < (2 * (3 / 2 * r / n)) ^ n := by positivity
  have havg : ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
      Real.exp (p₀ * |Real.log (v y + δ) - c|) ≤ C₀ := by
    rw [setAverage_eq, smul_eq_mul]
    have hint0 : 0 ≤ ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
        Real.exp (p₀ * |Real.log (v y + δ) - c|) :=
      integral_nonneg fun y => (Real.exp_pos _).le
    have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hJcard (by positivity))
    calc _ ≤ ((2 * (3 / 2 * r / n)) ^ n)⁻¹ * (((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n *
          (Real.exp K₁ * c₂ * (2 * s) ^ n)) :=
          mul_le_mul (inv_anti₀ hBpos hBvol) hsum' hint0 (by positivity)
      _ = ((2 * (3 / 2 * r / n)) ^ n)⁻¹ * (((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n *
          (Real.exp K₁ * c₂ * ((1 / 60) ^ n * (2 * (3 / 2 * r / n)) ^ n))) := by
          have h2s : 2 * s = 1 / 60 * (2 * (3 / 2 * r / n)) := by
            have hnne := hn0.ne'
            rw [hs_def]
            field_simp
            ring
          rw [h2s, mul_pow (1 / 60 : ℝ) (2 * (3 / 2 * r / n)) n]
      _ = ((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n * Real.exp K₁ * c₂ * (1 / 60) ^ n *
          (((2 * (3 / 2 * r / n)) ^ n)⁻¹ * (2 * (3 / 2 * r / n)) ^ n) := by ring
      _ = C₀ := by rw [inv_mul_cancel₀ hBpos.ne', mul_one, hC₀]
  have hgavg_nn : 0 ≤ ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
      Real.exp (p₀ * |Real.log (v y + δ) - c|) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => (Real.exp_pos _).le)
  -- the powers `(v + δ)^(±p₀)`
  have hBcl : closure (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ⊆ euclidBall x (2 * r) :=
    (Z3_closure_euclidBall_subset x _).trans fun y hy => by
      have h : len (y - x) ≤ 3 / 2 * r := hy
      change len (y - x) < 2 * r
      linarith
  obtain ⟨hp1', ⟨hvL, -, -⟩, -⟩ := id hsup
  have hvB := (hvL _ (Z3_isCompact_closure_euclidBall x _) hBcl).aestronglyMeasurable
  have hv0B : ∀ᵐ y ∂(volume.restrict (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hBcl) hv0
  have hptp : ∀ y, 0 ≤ v y → (v y + δ) ^ p₀ ≤
      Real.exp (p₀ * c) * Real.exp (p₀ * |Real.log (v y + δ) - c|) := fun y hy0 => by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (v y + δ) - c)) hp₀0.le
    linarith
  have hptm : ∀ y, 0 ≤ v y → (v y + δ) ^ (-p₀) ≤
      Real.exp (-(p₀ * c)) * Real.exp (p₀ * |Real.log (v y + δ) - c|) := fun y hy0 => by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (v y + δ) - c)) hp₀0.le
    linarith
  have hint_p : IntegrableOn (fun y => (v y + δ) ^ p₀)
      (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
    Integrable.mono' (Integrable.const_mul hgB (Real.exp (p₀ * c)))
      ((hvB.aemeasurable.add_const δ).pow_const p₀).aestronglyMeasurable
      (by
        filter_upwards [hv0B] with y hy0
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact hptp y hy0)
  have hint_m : IntegrableOn (fun y => (v y + δ) ^ (-p₀))
      (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
    Integrable.mono' (Integrable.const_mul hgB (Real.exp (-(p₀ * c))))
      ((hvB.aemeasurable.add_const δ).pow_const (-p₀)).aestronglyMeasurable
      (by
        filter_upwards [hv0B] with y hy0
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact hptm y hy0)
  have hA1 : ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀ ≤
      Real.exp (p₀ * c) * ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
        Real.exp (p₀ * |Real.log (v y + δ) - c|) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    calc _ ≤ (volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
            Real.exp (p₀ * c) * Real.exp (p₀ * |Real.log (v y + δ) - c|) :=
          mul_le_mul_of_nonneg_left (integral_mono_ae hint_p (Integrable.const_mul hgB _)
            (by
              filter_upwards [hv0B] with y hy0
              exact hptp y hy0)) (inv_nonneg.2 measureReal_nonneg)
      _ = _ := by
          rw [integral_const_mul]
          ring
  have hA2 : ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) ≤
      Real.exp (-(p₀ * c)) * ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
        Real.exp (p₀ * |Real.log (v y + δ) - c|) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    calc _ ≤ (volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
            Real.exp (-(p₀ * c)) * Real.exp (p₀ * |Real.log (v y + δ) - c|) :=
          mul_le_mul_of_nonneg_left (integral_mono_ae hint_m (Integrable.const_mul hgB _)
            (by
              filter_upwards [hv0B] with y hy0
              exact hptm y hy0)) (inv_nonneg.2 measureReal_nonneg)
      _ = _ := by
          rw [integral_const_mul]
          ring
  have hA2nn : 0 ≤ ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg_of_ae (by
      filter_upwards [hv0B] with y hy0
      exact Real.rpow_nonneg (by linarith) _))
  refine ⟨hint_p, hint_m, ?_⟩
  have hprod : Real.exp (p₀ * c) * Real.exp (-(p₀ * c)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) *
        (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀))
      ≤ (Real.exp (p₀ * c) * ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          Real.exp (p₀ * |Real.log (v y + δ) - c|)) *
        (Real.exp (-(p₀ * c)) * ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          Real.exp (p₀ * |Real.log (v y + δ) - c|)) :=
        mul_le_mul hA1 hA2 hA2nn (mul_nonneg (Real.exp_pos _).le hgavg_nn)
    _ = (Real.exp (p₀ * c) * Real.exp (-(p₀ * c))) *
        ((⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          Real.exp (p₀ * |Real.log (v y + δ) - c|)) *
        ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
          Real.exp (p₀ * |Real.log (v y + δ) - c|)) := by ring
    _ ≤ 1 * (C₀ * C₀) := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self hgavg_nn havg) zero_le_one
    _ ≤ max 1 (C₀ ^ 2) := by
        rw [one_mul, ← sq]
        exact le_max_right _ _

/-- For the crossover estimate, the mean of `w = log (v + δ)` over
`B* = B(x, 31r/20)` is the common centre `c`; the cubes of side `r / (20 n)` centred on the grid
`x + (r / (40 n)) ℤⁿ` that meet `B(x, 3r/2)` cover it, lie in `B*`, and their means lie within
`K₁ = (62 n)ⁿ M` of `c` (`Z3_mean_near_centre`); John–Nirenberg on each cube for `w / M'` and the
sum over the cover bound `⨍_{B(x, 3r/2)} e^(p₀ |w - c|)`, and the centre cancels in the
product. -/
theorem Z3_crossover (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b v G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        ∀ δ : ℝ, 0 < δ →
          IntegrableOn (fun y => (v y + δ) ^ p₀)
              (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) volume ∧
          IntegrableOn (fun y => (v y + δ) ^ (-p₀))
              (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) volume ∧
          (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) *
              (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀)) ≤ C := by
  obtain ⟨hp2, hpn⟩ := hp
  have hn1 : 1 ≤ n := by
    have h : (1 : ℝ) < n := by linarith
    exact_mod_cast h.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨M, hM, hbmo⟩ := Z3_bmo n p κ ⟨hp2, hpn⟩ hκ
  obtain ⟨c₁, c₂, hc₁, hc₂, hJN⟩ := exists_johnNirenberg_cube n
  have hM' : 0 < 2 * (n : ℝ) ^ n * M := by positivity
  have hp₀0 : 0 < min 1 (c₁ / (2 * (n : ℝ) ^ n * M)) := lt_min one_pos (div_pos hc₁ hM')
  refine ⟨min 1 (c₁ / (2 * (n : ℝ) ^ n * M)),
    max 1 ((((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n * Real.exp ((62 * (n : ℝ)) ^ n * M) * c₂ *
      (1 / 60) ^ n) ^ 2), hp₀0, min_le_left _ _, le_max_left _ _, ?_⟩
  intro Q b ν hν hS x r hr hQ v G hsup hv0 δ hδ
  set p₀ := min 1 (c₁ / (2 * (n : ℝ) ^ n * M)) with hp₀
  set M' := 2 * (n : ℝ) ^ n * M with hM'def
  set K₁ := (62 * (n : ℝ)) ^ n * M with hK₁
  set C₀ := (((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n * Real.exp K₁ * c₂ * (1 / 60) ^ n) with hC₀
  have hp₀1 : p₀ ≤ 1 := min_le_left _ _
  have hp₀c : p₀ ≤ c₁ / M' := min_le_right _ _
  have hK₁0 : 0 ≤ K₁ := by positivity
  -- the double ball and the oscillation bound on admissible balls
  have hΩQ : (euclidBall x (2 * r) : Set (Fin n → ℝ)) ⊆ Q := fun y hy => hQ hy
  have hSΩ := PLaplace.structureOn_mono hS hΩQ
  have hB : ∀ (z : Fin n → ℝ) (ρ : ℝ), 0 < ρ → len (z - x) + 5 / 4 * ρ < 2 * r →
      IntegrableOn (fun y => Real.log (v y + δ)) (euclidBall z ρ : Set (Fin n → ℝ)) ∧
      ⨍ y in (euclidBall z ρ : Set (Fin n → ℝ)),
        |Real.log (v y + δ) - ⨍ w in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v w + δ)|
          ≤ M :=
    fun z ρ hρ hzρ => hbmo _ b ν hν hSΩ v G hsup hv0 δ hδ z ρ hρ fun y hy => by
      have h1 := PLaplace.len_sub_le y z x
      have h2 : len (y - z) ≤ 5 / 4 * ρ := hy
      change len (y - x) < 2 * r
      linarith
  -- the comparison ball `B* = B(x, 31r/20)` and the common centre `c`
  have hlen0 : len (x - x) = 0 := by simp [len, dot]
  obtain ⟨hBs_int, hBs_osc⟩ := hB x (31 / 20 * r) (by positivity) (by rw [hlen0]; linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⨍ y in (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)),
      Real.log (v y + δ) := ⟨_, rfl⟩
  rw [← hc] at hBs_osc
  have hBsT : volume (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)) ≠ ⊤ :=
    (PLaplace.volume_euclidBall_lt_top x (by positivity)).ne
  -- the cubes
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = r / (40 * n) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; positivity
  have hns : (n : ℝ) * s = r / 40 := by
    rw [hs_def]
    field_simp
  obtain ⟨zc, hzc⟩ : ∃ zc : (Fin n → ℤ) → (Fin n → ℝ), zc = fun j i => x i + s * j i :=
    ⟨_, rfl⟩
  have hzc_apply : ∀ j i, zc j i = x i + s * j i := fun j i => by rw [hzc]
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin n → ℤ), J = (Fintype.piFinset fun _ : Fin n =>
      Finset.Icc (-((60 * n + 1 : ℕ) : ℤ)) ((60 * n + 1 : ℕ) : ℤ)).filter
      (fun j => (ball (zc j) s ∩ (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))).Nonempty) :=
    ⟨_, rfl⟩
  have hJcard : (J.card : ℝ) ≤ ((2 * (60 * n + 1) + 1 : ℕ) : ℝ) ^ n := by
    have h1 : J.card ≤ (Fintype.piFinset fun _ : Fin n =>
        Finset.Icc (-((60 * n + 1 : ℕ) : ℤ)) ((60 * n + 1 : ℕ) : ℤ)).card := by
      rw [hJ]
      exact Finset.card_filter_le _ _
    have h2 : (Fintype.piFinset fun _ : Fin n =>
        Finset.Icc (-((60 * n + 1 : ℕ) : ℤ)) ((60 * n + 1 : ℕ) : ℤ)).card =
        (2 * (60 * n + 1) + 1) ^ n := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      have e : ((60 * n + 1 : ℕ) : ℤ) + 1 - -((60 * n + 1 : ℕ) : ℤ) =
          ((2 * (60 * n + 1) + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e, Int.toNat_natCast]
    exact_mod_cast h1.trans h2.le
  have hcover : ∀ y ∈ (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)),
      ∃ j ∈ J, y ∈ ball (zc j) s := by
    intro y hy
    have hy' : len (y - x) < 3 / 2 * r := hy
    have hmem : y ∈ ball (zc fun i => round ((y i - x i) / s)) s := by
      rw [mem_ball, dist_pi_lt_iff hs]
      intro i
      rw [Real.dist_eq, hzc_apply]
      have h1 := abs_sub_round ((y i - x i) / s)
      have h2 : s * ((y i - x i) / s) = y i - x i := by field_simp
      have e : y i - (x i + s * ((round ((y i - x i) / s) : ℤ) : ℝ)) =
          s * ((y i - x i) / s - round ((y i - x i) / s)) := by
        rw [mul_sub, h2]
        ring
      rw [e, abs_mul, abs_of_pos hs]
      nlinarith
    refine ⟨fun i => round ((y i - x i) / s), ?_, hmem⟩
    rw [hJ, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, y, hmem, hy⟩
    rw [Finset.mem_Icc]
    have h1 := abs_sub_round ((y i - x i) / s)
    have h2 : |(y i - x i) / s| < 60 * n := by
      rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs]
      have h3 := PLaplace.abs_apply_le_len (y - x) i
      rw [Pi.sub_apply] at h3
      have h60 : (60 * (n : ℝ)) * s = 3 / 2 * r := by
        rw [mul_assoc, hns]
        ring
      linarith
    rw [abs_le] at h1
    rw [abs_lt] at h2
    constructor
    · have h4 : (-((60 * n + 1 : ℕ) : ℝ)) ≤ ((round ((y i - x i) / s) : ℤ) : ℝ) := by
        push_cast
        linarith [h1.1, h1.2, h2.1, h2.2]
      exact_mod_cast h4
    · have h4 : ((round ((y i - x i) / s) : ℤ) : ℝ) ≤ ((60 * n + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1.1, h1.2, h2.1, h2.2]
      exact_mod_cast h4
  have hQB : ∀ j ∈ J, ball (zc j) s ⊆ (euclidBall x (31 / 20 * r) : Set (Fin n → ℝ)) := by
    intro j hj y hy
    rw [hJ, Finset.mem_filter] at hj
    obtain ⟨y₀, hy₀Q, hy₀B⟩ := hj.2
    rw [mem_ball, dist_eq_norm] at hy hy₀Q
    have h1 : ‖y - y₀‖ < 2 * s := by
      calc ‖y - y₀‖ = ‖(y - zc j) - (y₀ - zc j)‖ := by congr 1; abel
        _ ≤ ‖y - zc j‖ + ‖y₀ - zc j‖ := norm_sub_le _ _
        _ < s + s := add_lt_add hy hy₀Q
        _ = 2 * s := by ring
    have h2 : len (y - y₀) ≤ n * (2 * s) :=
      (PLaplace.len_le _).trans (mul_le_mul_of_nonneg_left h1.le hn0.le)
    have h3 := PLaplace.len_sub_le y y₀ x
    have h4 : len (y₀ - x) < 3 / 2 * r := hy₀B
    have h5 : (n : ℝ) * (2 * s) = r / 20 := by
      rw [mul_left_comm, hns]
      ring
    change len (y - x) < 31 / 20 * r
    linarith
  -- mean oscillation on the subcubes of a cube of the cover
  have hexp := Z3_exponential_bound_on_cover hn1 hM' hM'def hK₁ hp₀0 hp₀1 hp₀c
    hJN hr hs hns hB hBs_int hBs_osc hc hBsT hQB
  -- summing over the cover
  have hBm : MeasurableSet (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
    (euclidBall x _).isOpen.measurableSet
  have hU : IntegrableOn (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|))
      (⋃ j ∈ J, ball (zc j) s) :=
    integrableOn_finset_iUnion.2 fun j hj => (hexp j hj).1
  have hgB : IntegrableOn (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|))
      (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
    hU.mono_set fun y hy => by
      obtain ⟨j, hj, hyj⟩ := hcover y hy
      exact Set.mem_biUnion hj hyj
  have hind : ∀ j ∈ J, Integrable ((ball (zc j) s).indicator
      fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) := fun j hj =>
    (hexp j hj).1.integrable_indicator measurableSet_ball
  have hpt2 : ∀ y, (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)).indicator
      (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y ≤
      ∑ j ∈ J, (ball (zc j) s).indicator
        (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y := fun y => by
    by_cases hy : y ∈ (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))
    · obtain ⟨j, hj, hyj⟩ := hcover y hy
      rw [Set.indicator_of_mem hy]
      calc Real.exp (p₀ * |Real.log (v y + δ) - c|) = (ball (zc j) s).indicator
            (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y :=
            (Set.indicator_of_mem hyj
              (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|))).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => (ball (zc j) s).indicator
            (fun y => Real.exp (p₀ * |Real.log (v y + δ) - c|)) y)
            (fun j _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) hj
    · rw [Set.indicator_of_notMem hy]
      exact Finset.sum_nonneg fun j _ =>
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  exact Z3_crossover_of_exponential_cover hn1 hr hsup hv0 hδ hp₀0 hc₂ hC₀ hs_def hs
    hJcard hexp hBm hgB hind hpt2

end PLaplace.Positive

end
