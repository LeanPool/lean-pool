/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.WindowEstimate
public import LeanPool.SetsOfUniqueness.Oscillation

/-!
# The key estimate (K) (PROOF.md, 7.1)

If the partial sums of `S` are at most `M` on the closed set `F`, and `u • S` is supported in `F`,
then `|⟨u, S⟩| ≤ C M ∫ |u|` with an absolute constant `C`. The circle is divided into `m` windows
(2.6), the estimate for one window (Section 5) is used on each, where `u` is nearly constant (2.7),
and `m` tends to infinity. Removability (7.2) rests on this estimate.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The pairing is bounded: `|⟨f, S⟩| ≤ ‖f‖_A ‖S‖`. -/
theorem norm_pair_le (f : Wiener) (S : PF) : ‖pair f S‖ ≤ wnorm f * ‖S‖ :=
  (norm_apply_le _ 0).trans (norm_smul_le_wnorm f S)

/-- The pairing is additive over finite sums of functions. -/
theorem pair_sum {ι : Type*} (s : Finset ι) (f : ι → Wiener) (S : PF) :
    pair (∑ i ∈ s, f i) S = ∑ i ∈ s, pair (f i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pair, zero_smul Wiener S]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [pair, add_smul]; rfl

/-- The norm of the constant function `c` is at most `|c|`. -/
theorem wnorm_algebraMap (c : ℂ) : wnorm (algebraMap ℂ Wiener c) ≤ ‖c‖ := by
  obtain ⟨e, he, he', -⟩ := exists_character 0
  have h1 : algebraMap ℂ Wiener c = c • e := ev_ext fun x => by
    rw [ev_smul, he' x, AddCircle.fourier_zero, mul_one]; rfl
  rw [h1, wnorm_smul, he, mul_one]

/-- One window of (7.1): if `Φ` vanishes off `[x₀ - ρ, x₀ + ρ]`, `‖Φ • S‖ ≤ 2 C₁ B M ρ`, and `χ` is
the function of (2.7) for `u` near `x₀`, then `|⟨u Φ, S⟩| ≤ (|u(x₀)| + C₂ osc u ρ) 2 C₁ B M ρ`. -/
theorem one_term (C₁ C₂ B M ρ x₀ : ℝ) (S : PF) (u Φ χ : Wiener)
    (h1 : ∀ x : ℝ, x ∈ Ico (x₀ - ρ) (x₀ - ρ + 2 * Real.pi) → x ∉ Icc (x₀ - ρ) (x₀ - ρ + 2 * ρ) →
      ev Φ (x : 𝕋) = 0)
    (h2 : ‖Φ • S‖ ≤ C₁ * B * M * (2 * ρ))
    (h3 : ∀ x : ℝ, |x - x₀| ≤ ρ → ev χ (x : 𝕋) = 1)
    (h4 : wnorm (χ * (u - algebraMap ℂ Wiener (ev u (x₀ : 𝕋)))) ≤ C₂ * osc u ρ) :
    ‖pair (u * Φ) S‖ ≤ (‖ev u (x₀ : 𝕋)‖ + C₂ * osc u ρ) * (C₁ * B * M * (2 * ρ)) := by
  have e : u * Φ = (algebraMap ℂ Wiener (ev u (x₀ : 𝕋)) +
      χ * (u - algebraMap ℂ Wiener (ev u (x₀ : 𝕋)))) * Φ := by
    refine ev_ext fun x => ?_
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ico (x₀ - ρ) (x₀ - ρ + 2 * Real.pi), (y : 𝕋) = x := by
      have := AddCircle.coe_image_Ico_eq (2 * Real.pi) (x₀ - ρ)
      have h : x ∈ ((↑) : ℝ → 𝕋) '' Ico (x₀ - ρ) (x₀ - ρ + 2 * Real.pi) := by
        rw [this]; exact mem_univ x
      exact h
    by_cases hI : y ∈ Icc (x₀ - ρ) (x₀ - ρ + 2 * ρ)
    · have : ev χ (y : 𝕋) = 1 := h3 y (abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩)
      have e2 : ev (algebraMap ℂ Wiener (ev u (x₀ : 𝕋))) (y : 𝕋) = ev u (x₀ : 𝕋) := rfl
      rw [ev_mul, ev_mul, ev_add, ev_mul, ev_sub, this, e2]; ring
    · rw [ev_mul, ev_mul, h1 y hy hI, mul_zero, mul_zero]
  have e3 : pair (u * Φ) S = pair (algebraMap ℂ Wiener (ev u (x₀ : 𝕋)) +
      χ * (u - algebraMap ℂ Wiener (ev u (x₀ : 𝕋)))) (Φ • S) := by
    rw [pair_smul, ← e]
  rw [e3]
  refine (norm_pair_le _ _).trans ?_
  refine mul_le_mul ?_ h2 (norm_nonneg _) ?_
  · exact (wnorm_add_le _ _).trans (add_le_add (wnorm_algebraMap _) h4)
  · exact add_nonneg (norm_nonneg _) ((wnorm_nonneg _).trans h4)

/-- The function `x ↦ |u(x)|` is continuous on the real line. -/
theorem continuous_norm_ev (u : Wiener) : Continuous fun x : ℝ => ‖ev u (x : 𝕋)‖ :=
  ((continuous_ev u).comp (AddCircle.continuous_mk' (2 * Real.pi))).norm

/-- A value is controlled by an integral: `ρ |u(x₀)| ≤ ∫ |u| + 2 ρ osc u ρ`, with the integral over
`[x₀, x₀ + ρ]`. -/
theorem rho_bound (u : Wiener) (x₀ ρ : ℝ) (hρ : 0 ≤ ρ) :
    ρ * ‖ev u (x₀ : 𝕋)‖ ≤ (∫ x in x₀..(x₀ + ρ), ‖ev u (x : 𝕋)‖) + 2 * ρ * osc u ρ := by
  have h : ∫ _x in x₀..(x₀ + ρ), (‖ev u (x₀ : 𝕋)‖ - 2 * osc u ρ) ≤
      ∫ x in x₀..(x₀ + ρ), ‖ev u (x : 𝕋)‖ := by
    refine intervalIntegral.integral_mono_on (by linarith) (by simp)
      ((continuous_norm_ev u).intervalIntegrable _ _) fun x hx => ?_
    have h1 := norm_ev_sub_le u x₀ x ρ (abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have h2 := norm_sub_norm_le (ev u (x₀ : 𝕋)) (ev u (x : 𝕋))
    linarith
  rw [intervalIntegral.integral_const] at h
  simp only [add_sub_cancel_left, smul_eq_mul] at h
  linarith

/-- (7.1) for a fixed number `m ≥ 13` of windows: `|⟨u, S⟩| ≤ C M (∫ |u| + C osc u (2π / m))`. -/
theorem key_m : ∃ C : ℝ, 0 < C ∧ ∀ (S : PF) (F : Set 𝕋) (M : ℝ) (u : Wiener) (m : ℕ),
    IsClosed F → 0 < M → (∀ x ∈ F, ∀ N : ℕ, ‖partialSum S N x‖ ≤ M) → SuppIn (u • S) F →
    13 ≤ m → ‖pair u S‖ ≤ C * M * ((∫ x in (0 : ℝ)..(2 * Real.pi), ‖ev u (x : 𝕋)‖) +
      C * osc u (2 * Real.pi / m)) := by
  obtain ⟨C₁, hC₁, W⟩ := window_estimate
  obtain ⟨B, hB, P⟩ := exists_partition
  obtain ⟨C₂, hC₂, N⟩ := exists_near
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  refine ⟨max (C₁ * B * 2) ((C₂ + 2) * (2 * Real.pi)), by positivity, ?_⟩
  intro S F M u m hF hM hS hu hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm13 : (13 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨φ, hφ, hsum⟩ := P m hm
  set ρ : ℝ := 2 * Real.pi / m with hρdef
  have hρ : 0 < ρ := by positivity
  have hmρ : m * ρ = 2 * Real.pi := by rw [hρdef]; field_simp
  have hρ2 : ρ ≤ 1 / 2 := by rw [hρdef, div_le_iff₀ hm0]; linarith
  have hosc : 0 ≤ osc u ρ := tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (by positivity)
  choose Φ h1 h2 h3 using fun k : ℕ => W S F M (φ k) ((k - 1) * ρ) (2 * ρ) B hF hM hS
    (by positivity) (by linarith) (hφ k)
  choose χ _g1 g2 g3 using fun k : ℕ => N u (k * ρ) ρ hρ hρ2
  have hone : ∀ᶠ x in 𝓝ˢ F, ev (∑ k ∈ Finset.range m, Φ k) x = 1 := by
    have : ∀ᶠ x in 𝓝ˢ F, ∀ k ∈ Finset.range m,
        ev (Φ k) x = AddCircle.liftIco (2 * Real.pi) ((k - 1) * ρ) (φ k) x :=
      (Finset.eventually_all _).mpr fun k _ => h2 k
    filter_upwards [this] with x hx
    rw [ev_sum, Finset.sum_congr rfl hx, hsum x]
  have e1 : pair u S = ∑ k ∈ Finset.range m, pair (u * Φ k) S := by
    rw [← pair_sum, ← Finset.mul_sum, mul_comm]
    have := hu.smul_eq_self _ hone
    simp only [pair, mul_smul, this]
  have e2 : ∀ k ∈ Finset.range m, ‖pair (u * Φ k) S‖ ≤ C₁ * B * M * 2 *
      ((∫ x in (k * ρ)..((k + 1 : ℕ) * ρ), ‖ev u (x : 𝕋)‖) + (C₂ + 2) * osc u ρ * ρ) := by
    intro k _
    have t1 := one_term C₁ C₂ B M ρ (k * ρ) S u (Φ k) (χ k)
      (fun x hx hx' => h1 k x (by convert hx using 2 <;> ring) (by convert hx' using 3 <;> ring))
      (h3 k) (g2 k) (g3 k)
    have t2 := rho_bound u (k * ρ) ρ hρ.le
    have t3 : (k : ℝ) * ρ + ρ = ((k + 1 : ℕ) : ℝ) * ρ := by push_cast; ring
    rw [t3] at t2
    refine t1.trans ?_
    have t4 : 0 ≤ C₁ * B * M * 2 := by positivity
    calc (‖ev u ((k * ρ : ℝ) : 𝕋)‖ + C₂ * osc u ρ) * (C₁ * B * M * (2 * ρ))
        = C₁ * B * M * 2 * (ρ * ‖ev u ((k * ρ : ℝ) : 𝕋)‖ + C₂ * osc u ρ * ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) t4
  have e3 : ∑ k ∈ Finset.range m, (∫ x in (k * ρ)..((k + 1 : ℕ) * ρ), ‖ev u (x : 𝕋)‖) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖ev u (x : 𝕋)‖ := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * ρ)
      (n := m) (μ := volume) (f := fun x : ℝ => ‖ev u (x : 𝕋)‖)
      fun k _ => (continuous_norm_ev u).intervalIntegrable _ _
    rw [this, hmρ]; simp
  have hI : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), ‖ev u (x : 𝕋)‖ :=
    intervalIntegral.integral_nonneg (by positivity) fun x _ => norm_nonneg _
  calc ‖pair u S‖ ≤ ∑ k ∈ Finset.range m, ‖pair (u * Φ k) S‖ := by rw [e1]; exact norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m, C₁ * B * M * 2 *
      ((∫ x in (k * ρ)..((k + 1 : ℕ) * ρ), ‖ev u (x : 𝕋)‖) + (C₂ + 2) * osc u ρ * ρ) :=
        Finset.sum_le_sum e2
    _ = C₁ * B * 2 * M * ((∫ x in (0 : ℝ)..(2 * Real.pi), ‖ev u (x : 𝕋)‖) +
          (C₂ + 2) * (m * ρ) * osc u ρ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, e3, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; ring
    _ ≤ _ := by
        rw [hmρ]
        have l1 := le_max_left (C₁ * B * 2) ((C₂ + 2) * (2 * Real.pi))
        have l2 := le_max_right (C₁ * B * 2) ((C₂ + 2) * (2 * Real.pi))
        gcongr

/-- (K), the key estimate (7.1): if the partial sums of `S` are at most `M` on the closed set `F`,
and `u • S` is supported in `F`, then `|⟨u, S⟩| ≤ C M ∫ |u|`, with an absolute constant `C`. -/
theorem key_estimate : ∃ C : ℝ, 0 < C ∧ ∀ (S : PF) (F : Set 𝕋) (M : ℝ) (u : Wiener),
    IsClosed F → 0 ≤ M → (∀ x ∈ F, ∀ N : ℕ, ‖partialSum S N x‖ ≤ M) → SuppIn (u • S) F →
    ‖pair u S‖ ≤ C * M * ∫ x : 𝕋, ‖ev u x‖ := by
  obtain ⟨C, hC, K⟩ := key_m
  refine ⟨C, hC, fun S F M u hF hM hS hu => ?_⟩
  have hint : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖ev u (x : 𝕋)‖ = ∫ x : 𝕋, ‖ev u x‖ := by
    have := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 fun x : 𝕋 => ‖ev u x‖
    rwa [zero_add] at this
  have hosc : Tendsto (fun m : ℕ => osc u (2 * Real.pi / m)) atTop (𝓝 0) := by
    refine (tendsto_osc u).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact tendsto_const_div_atTop_nhds_zero_nat _
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have : (0 : ℝ) < m := by exact_mod_cast hm
      exact div_pos Real.two_pi_pos this
  have hM' : ∀ η : ℝ, 0 < η → ‖pair u S‖ ≤ C * (M + η) * ∫ x : 𝕋, ‖ev u x‖ := by
    intro η hη
    have lim : Tendsto (fun m : ℕ => C * (M + η) * ((∫ x : 𝕋, ‖ev u x‖) +
        C * osc u (2 * Real.pi / m))) atTop (𝓝 (C * (M + η) * ((∫ x : 𝕋, ‖ev u x‖) + C * 0))) :=
      ((hosc.const_mul C).const_add _).const_mul _
    rw [mul_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop 13] with m hm
    rw [← hint]
    exact K S F (M + η) u m hF (by linarith) (fun x hx N => (hS x hx N).trans (by linarith)) hu hm
  have lim : Tendsto (fun η : ℝ => C * (M + η) * ∫ x : 𝕋, ‖ev u x‖) (𝓝[>] 0)
      (𝓝 (C * (M + 0) * ∫ x : 𝕋, ‖ev u x‖)) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  rw [add_zero] at lim
  exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with η hη using hM' η hη)

end Uniq
