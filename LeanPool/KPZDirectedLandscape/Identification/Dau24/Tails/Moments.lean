/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.ALE
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Tails.Moment
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Tails.Package

/-! # DAU-TL: square-exponential moments of increments and oscillations

For a parabolic Airy line ensemble `P`:

* `ale_top_increment_sq_moment`: there is `γ > 0` with `E exp((γ/s) I²) < ∞` for every
  detrended top-line increment `I` of duration `s > 0` (the constant `γ` does not depend on `s`);
* `wallOsc T g = sup_{[0,T]} |g - g(0)|` and `ale_wallOsc_sq_moment`: for each `T` there is
  `γ > 0` with `E exp(γ (wallOsc T A₂)²) < ∞` (Dau24's `D`, dau 841–958). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.Dau24.Tails

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs
  KPZIdentification.Dau24.Interface

private theorem measurable_line (i : ℕ) (t : ℝ) : Measurable fun L : LineEnsemble => L i t :=
  (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)

/-- Square-exponential moment of the detrended top-line increments, uniform rate `γ / s`. -/
theorem ale_top_increment_sq_moment :
    ∃ γ : ℝ, 0 < γ ∧ ∀ P : ProbabilityMeasure LineEnsemble,
      IsParabolicAiryLineEnsembleLaw P → ∀ t s : ℝ, 0 < s →
      ∫⁻ L, ENNReal.ofReal (Real.exp (γ / s *
        ((L 0 t + t ^ 2) - (L 0 (t + s) + (t + s) ^ 2)) ^ 2)) ∂(P : Measure LineEnsemble) < ∞ := by
  obtain ⟨C, d, hC, hd, h⟩ := ale_top_increment_tail
  refine ⟨d / 2, by positivity, fun P hP t s hs => ?_⟩
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set I : LineEnsemble → ℝ := fun L => (L 0 t + t ^ 2) - (L 0 (t + s) + (t + s) ^ 2)
  have hI : Measurable I := ((measurable_line 0 t).add_const _).sub
    ((measurable_line 0 (t + s)).add_const _)
  have hmain := lintegral_exp_sq_lt_top (P := (P : Measure LineEnsemble))
    (M := fun L => |I L| / Real.sqrt s) (K := Real.exp C) (d := d)
    ((continuous_abs.measurable.comp hI).div_const _) (fun L => by positivity) hd (by
      intro m hm
      have h1 := h P hP t s m hs hm
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add, ← sub_eq_add_neg]
      refine le_trans (le_of_eq ?_) h1
      rw [measureReal_def]
      congr 2
      ext L
      exact lt_div_iff₀ hsq)
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun L => ?_)) hmain
  congr 2
  rw [div_pow, sq_abs, Real.sq_sqrt hs.le]
  ring

/-- The oscillation from the left end, `sup_{[0,T]} |g - g(0)|`, as a sup norm. -/
@[expose] noncomputable def wallOsc (T : ℝ) (g : C(ℝ, ℝ)) : ℝ :=
  ‖g.restrict (Icc 0 T) - ContinuousMap.const _ (g 0)‖

theorem wallOsc_nonneg (T : ℝ) (g : C(ℝ, ℝ)) : 0 ≤ wallOsc T g := norm_nonneg _

theorem continuous_wallOsc (T : ℝ) : Continuous (wallOsc T) := by
  unfold wallOsc
  exact ((ContinuousMap.continuous_restrict _).sub
    (ContinuousMap.continuous_const'.comp (continuous_eval_const 0))).norm

theorem abs_sub_le_wallOsc (T : ℝ) (g : C(ℝ, ℝ)) {u : ℝ} (hu : u ∈ Icc 0 T) :
    |g u - g 0| ≤ wallOsc T g :=
  (g.restrict (Icc 0 T) - ContinuousMap.const _ (g 0)).norm_coe_le_norm ⟨u, hu⟩

private theorem wallOsc_le {T : ℝ} {g : C(ℝ, ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ Icc 0 T, |g u - g 0| ≤ c) : wallOsc T g ≤ c :=
  (ContinuousMap.norm_le _ hc).2 fun u => h u.val u.property

/-- `√s √(log (2/s)) ≤ √2` for `s ≥ 0`. -/
private theorem sqrt_mul_sqrt_log_le {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt s * Real.sqrt (Real.log (2 / s)) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_mul hs]
  apply Real.sqrt_le_sqrt
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  · calc s * Real.log (2 / s) ≤ s * (2 / s) :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hs
      _ = 2 := by field_simp

/-- Chaining unit windows: a path whose detrended increments inside `[i, i + 1]` are at most
`m i` moves at most `∑_{i < n} m i` from `0` on `[0, n]`. -/
private theorem chain_unit_windows {f : ℝ → ℝ} {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (h : ∀ (i : ℕ) (t u : ℝ), t ∈ Icc (i : ℝ) (i + 1) → u ∈ Icc (i : ℝ) (i + 1) → t ≤ u →
      |f t - f u| ≤ m i) (n : ℕ) :
    ∀ u ∈ Icc (0 : ℝ) n, |f u - f 0| ≤ ∑ i ∈ Finset.range n, m i := by
  induction n with
  | zero =>
    intro u hu
    have : u = 0 := le_antisymm (by simpa using hu.2) hu.1
    simp [this]
  | succ n ih =>
    intro u hu
    rw [Finset.sum_range_succ]
    by_cases hun : u ≤ n
    · exact (ih u ⟨hu.1, hun⟩).trans (le_add_of_nonneg_right (hm n))
    · have hn : (n : ℝ) ≤ u := (not_le.1 hun).le
      have h1 := ih n ⟨n.cast_nonneg, le_rfl⟩
      have h2 := h n n u ⟨le_rfl, by linarith⟩ ⟨hn, by exact_mod_cast hu.2⟩ hn
      rw [abs_sub_comm] at h2
      calc |f u - f 0| ≤ |f u - f n| + |f n - f 0| := abs_sub_le _ _ _
        _ ≤ _ := by linarith

/-- **Gaussian moment of the oscillation `D` of the second line on a fixed window.** -/
theorem ale_wallOsc_sq_moment {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) (T : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧
      ∫⁻ L, ENNReal.ofReal (Real.exp (γ * wallOsc T (L 1) ^ 2))
        ∂(P : Measure LineEnsemble) < ∞ := by
  obtain ⟨C, d, hC, hd, hmod⟩ := ale_modulus
  choose M hMm hM0 hMmod hMtail using fun i : ℕ => hmod P hP 1 (i : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_ge (max T 1)
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  set W : LineEnsemble → ℝ := fun L => ∑ i ∈ Finset.range n, Real.sqrt 2 * M i L
  have hWm : Measurable W := Finset.measurable_fun_sum _ fun i _ => (hMm i).const_mul _
  have hW0 : ∀ L, 0 ≤ W L := fun L => Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.sqrt_nonneg _) (hM0 i L)
  -- Pathwise: `D ≤ W + n²`.
  have hDW : ∀ᵐ L ∂(P : Measure LineEnsemble), wallOsc T (L 1) ≤ W L + (n : ℝ) ^ 2 := by
    filter_upwards [ae_all_iff.2 hMmod] with L hL
    have hch := chain_unit_windows (f := fun t => L 1 t + t ^ 2)
      (m := fun i => Real.sqrt 2 * M i L) (fun i => mul_nonneg (Real.sqrt_nonneg _) (hM0 i L))
      (by
        intro i t u ht hu htu
        have h1 := hL i t (u - t) (sub_nonneg.2 htu) ht (by rwa [add_sub_cancel])
        rw [add_sub_cancel] at h1
        refine h1.trans ?_
        rw [mul_assoc, mul_comm (Real.sqrt 2)]
        exact mul_le_mul_of_nonneg_left (sqrt_mul_sqrt_log_le (sub_nonneg.2 htu)) (hM0 i L)) n
    refine wallOsc_le (add_nonneg (hW0 L) (sq_nonneg _)) fun u hu => ?_
    have hun : u ≤ n := hu.2.trans ((le_max_left _ _).trans hn)
    have h2 := hch u ⟨hu.1, hun⟩
    have h3 : u ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hu.1 hun 2
    have h4 := abs_le.1 h2
    change |L 1 u - L 1 0| ≤ (∑ i ∈ Finset.range n, Real.sqrt 2 * M i L) + (n : ℝ) ^ 2
    rw [abs_le]
    constructor <;> nlinarith [h4.1, h4.2, sq_nonneg u]
  -- Union bound for the tail of `W`.
  set d' := d / (2 * (n : ℝ) ^ 2)
  have hd' : 0 < d' := by positivity
  have hWtail : ∀ m : ℝ, 0 < m → (P : Measure LineEnsemble) {L | m < W L} ≤
      ENNReal.ofReal ((n * Real.exp (C * 2)) * Real.exp (-(d' * m ^ 2))) := by
    intro m hm
    set m' := m / (n * Real.sqrt 2)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hm' : 0 < m' := by positivity
    have hsub : {L | m < W L} ⊆ ⋃ i ∈ Finset.range n, {L | m' < M i L} := by
      intro L hL
      by_contra hcon
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hcon
      have h1 : W L ≤ ∑ _i ∈ Finset.range n, Real.sqrt 2 * m' :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcon i hi) hs2.le
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have h2 : (n : ℝ) * (Real.sqrt 2 * m') = m := by simp only [m']; field_simp
      exact absurd hL (not_lt.2 (h1.trans h2.le))
    have hone : ∀ i, (P : Measure LineEnsemble) {L | m' < M i L} ≤
        ENNReal.ofReal (Real.exp (C * 2) * Real.exp (-(d' * m ^ 2))) := by
      intro i
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      refine (hMtail i m' hm').trans (le_of_eq ?_)
      rw [← Real.exp_add]
      congr 1
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [m', d', div_pow, mul_pow, hsq, Nat.cast_one]
      field_simp
      ring
    calc (P : Measure LineEnsemble) {L | m < W L}
        ≤ ∑ i ∈ Finset.range n, (P : Measure LineEnsemble) {L | m' < M i L} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (Real.exp (C * 2) * Real.exp (-(d' * m ^ 2))) :=
          Finset.sum_le_sum fun i _ => hone i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc,
            ENNReal.ofReal_mul hn0.le, ENNReal.ofReal_natCast]
  have hmom := lintegral_exp_sq_lt_top hWm hW0 hd' hWtail
  -- `(W + n²)² ≤ 2 W² + 2 n⁴`.
  refine ⟨d' / 4, by positivity, ?_⟩
  have hbound : ∀ᵐ L ∂(P : Measure LineEnsemble),
      ENNReal.ofReal (Real.exp (d' / 4 * wallOsc T (L 1) ^ 2)) ≤
        ENNReal.ofReal (Real.exp (d' / 2 * ((n : ℝ) ^ 2) ^ 2)) *
          ENNReal.ofReal (Real.exp (d' / 2 * W L ^ 2)) := by
    filter_upwards [hDW] with L hL
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have h1 := pow_le_pow_left₀ (wallOsc_nonneg T (L 1)) hL 2
    nlinarith [sq_nonneg (W L - (n : ℝ) ^ 2), mul_le_mul_of_nonneg_left h1 hd'.le,
      mul_nonneg hd'.le (sq_nonneg (W L - (n : ℝ) ^ 2))]
  refine (lintegral_mono_ae hbound).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmom

end KPZIdentification.Dau24.Tails

end
