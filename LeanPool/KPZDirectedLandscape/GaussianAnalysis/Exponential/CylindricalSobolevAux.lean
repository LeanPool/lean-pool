/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.Mixture
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Cylindrical sobolev aux -/

@[expose] public section

/-!
# Cylindrical Gaussian duality

Finite-dimensional chain-rule and scalar-section ingredients for Z,
`lem:Gaussian-IBP`. The Sobolev domain and the cylindrical gradient are
imported from their approved definition module.
-/

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.GaussianSobolev

/-- Compact smooth cutoffs with uniformly bounded differentials and an expanding
plateau; the smooth truncations used in Z, pinned ZH-E6 §7.5. -/
theorem finite_coordinate_cutoffs (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ c : ℕ → (Fin m → ℝ) → ℝ,
      (∀ n, ContDiff ℝ ∞ (c n) ∧ HasCompactSupport (c n) ∧
        (∀ x, 0 ≤ c n x ∧ c n x ≤ 1) ∧ ∀ x, ‖fderiv ℝ (c n) x‖ ≤ B) ∧
      ∀ x, ∀ᶠ n in atTop, c n x = 1 ∧ fderiv ℝ (c n) x = 0 := by
  let b : ContDiffBump (0 : Fin m → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨A, hA⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  let B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  let r (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hr (n : ℕ) : 0 < r n ∧ r n ≤ 1 := by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact ⟨inv_pos.mpr (zero_lt_one.trans_le hn), (inv_le_one₀ (zero_lt_one.trans_le hn)).mpr hn⟩
  let c (n : ℕ) (x : Fin m → ℝ) := b (r n • x)
  have hscale (n : ℕ) (x : Fin m → ℝ) : HasFDerivAt (fun x : Fin m → ℝ => r n • x)
      (r n • ContinuousLinearMap.id ℝ (Fin m → ℝ)) x :=
    (hasFDerivAt_id x).const_smul (r n)
  have hd (n : ℕ) (x : Fin m → ℝ) :
      fderiv ℝ (c n) x = (fderiv ℝ b (r n • x)).comp
        (r n • ContinuousLinearMap.id ℝ (Fin m → ℝ)) :=
    ((hb.differentiable (by simp) _).hasFDerivAt.comp x (hscale n x)).fderiv
  refine ⟨B, hB, c, ?_, ?_⟩
  · intro n
    refine ⟨hb.comp (contDiff_const.fun_smul contDiff_id),
      b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r n) (hr n).1.ne'),
      fun _ => ⟨b.nonneg, b.le_one⟩, ?_⟩
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro v
    rw [hd]
    change ‖fderiv ℝ b (r n • x) (r n • v)‖ ≤ B * ‖v‖
    calc
      ‖fderiv ℝ b (r n • x) (r n • v)‖ ≤ ‖fderiv ℝ b (r n • x)‖ * ‖r n • v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖v‖ := mul_le_mul ((hA _).trans (le_max_left _ _))
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr n).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hr n).2)
        (norm_nonneg _) hB
  · intro x
    have ht : Tendsto (fun n => r n • x) atTop (𝓝 0) := by
      simpa only [r, zero_smul, one_div, Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : Fin m → ℝ) zero_lt_one)] with n hn
    have heq : c n =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (b.eventuallyEq_one_of_mem_ball hn).comp_tendsto
        ((hscale n x).continuousAt)
    exact ⟨heq.self_of_nhds, by simp only [heq.fderiv_eq, fderiv_const_apply]⟩

/-- Dominated convergence in the squared seminorm; Z, pinned ZH-E6 §7.5,
passage through smooth approximations. -/
theorem tendsto_eLpNorm_two_of_dominated {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (f : ℕ → Ω → E) (G : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (f n) P) (hG : MemLp G 2 P)
    (hb : ∀ n, ∀ᵐ s ∂P, ‖f n s‖ ≤ ‖G s‖)
    (hz : ∀ᵐ s ∂P, Tendsto (fun n => f n s) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 P) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫⁻ s, ‖f n s‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    have hpoint : ∀ᵐ s ∂P, Tendsto (fun n => ‖f n s‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
      filter_upwards [hz] with s hs
      simpa only [eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        hs.eNorm.ennrpow_const (2 : ℝ)
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence'
      (f := fun _ => 0)
      (fun s => ‖G s‖ₑ ^ (2 : ℝ))
      (fun n => (hm n).eNorm.pow_const 2)
      (fun n => (hb n).mono fun s hs =>
        ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr hs) (by norm_num))
      (by simpa only [ENNReal.toReal_ofNat] using
        (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hG.eLpNorm_lt_top).ne)
      hpoint
  have hroot := ht.ennrpow_const (1 / 2 : ℝ)
  simpa only [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top (hm _),
    ENNReal.toReal_ofNat, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    using hroot

/-- Cutoff errors that eventually vanish at each sample converge in `L²` under
an `L²` majorant; Z, pinned ZH-E6 §7.5, smooth truncations. -/
theorem tendsto_eLpNorm_two_of_eventually_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (f : ℕ → Ω → E) (G : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (f n) P) (hG : MemLp G 2 P)
    (hb : ∀ n, ∀ᵐ s ∂P, ‖f n s‖ ≤ ‖G s‖)
    (hz : ∀ᵐ s ∂P, ∀ᶠ n in atTop, f n s = 0) :
    Tendsto (fun n => eLpNorm (f n) 2 P) atTop (𝓝 0) :=
  tendsto_eLpNorm_two_of_dominated f G hm hG hb
    (hz.mono fun _ hs => tendsto_const_nhds.congr' (hs.mono fun _ hn => hn.symm))

/-- An `L²` error bounded by a fixed multiple of an error tending to zero also
tends to zero; Z, pinned ZH-E6 §7.5, bounded-gradient composition. -/
theorem tendsto_eLpNorm_two_of_le_mul {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω}
    (u : ℕ → Ω → E) (v : ℕ → Ω → F) (K : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (u n) P)
    (hb : ∀ n, ∀ᵐ s ∂P, ‖u n s‖ ≤ K * ‖v n s‖)
    (hv : Tendsto (fun n => eLpNorm (v n) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) 2 P) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ENNReal.ofReal K * eLpNorm (v n) 2 P) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hv
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    (fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm n) (hb n) 2)

/-- Uniformly bounded scalar coefficients preserve `L²` convergence when the
coefficients also converge almost everywhere; Z, pinned ZH-E6 §7.5. -/
theorem tendsto_eLpNorm_two_smul {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    (a : ℕ → Ω → ℝ) (b : Ω → ℝ) (f : ℕ → Ω → H) (g : Ω → H) (M : ℝ)
    (ha : ∀ n, AEStronglyMeasurable (a n) P) (hb : AEStronglyMeasurable b P)
    (hf : ∀ n, MemLp (f n) 2 P) (hg : MemLp g 2 P)
    (hM : ∀ n, ∀ᵐ s ∂P, ‖a n s‖ ≤ M ∧ ‖b s‖ ≤ M)
    (hc : ∀ᵐ s ∂P, Tendsto (fun n => a n s) atTop (𝓝 (b s)))
    (hfg : Tendsto (fun n => eLpNorm (fun s => f n s - g s) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun s => a n s • f n s - b s • g s) 2 P) atTop (𝓝 0) := by
  let u (n : ℕ) (s : Ω) := a n s • (f n s - g s)
  let v (n : ℕ) (s : Ω) := (a n s - b s) • g s
  have hum (n : ℕ) : AEStronglyMeasurable (u n) P := (ha n).smul
    ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable)
  have hvm (n : ℕ) : AEStronglyMeasurable (v n) P := ((ha n).sub hb).smul hg.aestronglyMeasurable
  have hu : Tendsto (fun n => eLpNorm (u n) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_le_mul _ _ M hum _ hfg
    intro n
    filter_upwards [hM n] with s hs
    rw [show u n s = a n s • (f n s - g s) from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right hs.1 (norm_nonneg _)
  have hv : Tendsto (fun n => eLpNorm (v n) 2 P) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => (2 * M) * ‖g s‖) hvm (hg.norm.const_mul _)
    · intro n
      filter_upwards [hM n] with s hs
      calc
        ‖v n s‖ ≤ (‖a n s‖ + ‖b s‖) * ‖g s‖ := by
          change ‖(a n s - b s) • g s‖ ≤ _
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (2 * M) * ‖g s‖ := by gcongr; linarith only [hs.1, hs.2]
        _ ≤ ‖(2 * M) * ‖g s‖‖ := le_abs_self _
    · filter_upwards [hc] with s hs
      simpa only [v, sub_self, zero_smul] using
        (hs.sub (tendsto_const_nhds (x := b s))).smul_const (g s)
  have heq (n : ℕ) : (fun s => a n s • f n s - b s • g s) = fun s => u n s + v n s := by
    funext s
    simp only [u, v, smul_sub, sub_smul]
    abel
  simp only [heq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hu.add hv) (fun _ => zero_le)
  intro n
  exact eLpNorm_add_le (by norm_num)

/-- A smooth finite-coordinate function with square-integrable value and
gradient belongs to the cylindrical graph closure; Z, pinned ZH-E6 §7.5. -/
theorem has_derivative_smooth_coordinates {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : ∀ h, Measurable (W h)) {m : ℕ} (a : Fin m → H)
    (q : (Fin m → ℝ) → ℝ) (hq : ContDiff ℝ ∞ q)
    (hf : MemLp (fun s => q (fun i => W (a i) s)) 2 P)
    (hD : MemLp (fun s => ∑ i, (fderiv ℝ q (fun j => W (a j) s) (Pi.single i 1)) • a i) 2 P) :
    hasMalliavinDerivative P W (fun s => q (fun i => W (a i) s))
      (fun s => ∑ i, (fderiv ℝ q (fun j => W (a j) s) (Pi.single i 1)) • a i) := by
  classical
  let X (s : Ω) := fun i => W (a i) s
  let D (s : Ω) := ∑ i, (fderiv ℝ q (X s) (Pi.single i 1)) • a i
  have hX : Measurable X := measurable_pi_iff.mpr fun i => hW (a i)
  obtain ⟨B, hB, c, hc, hev⟩ := finite_coordinate_cutoffs m
  let C (n : ℕ) : Cylinder H := ⟨m, a, fun x => c n x * q x,
    (hc n).1.mul hq, (hc n).2.1.mul_right⟩
  let E (n : ℕ) (s : Ω) := ∑ i, (fderiv ℝ (c n) (X s) (Pi.single i 1)) • a i
  let K := B * ∑ i, ‖a i‖
  have hK : 0 ≤ K := mul_nonneg hB (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hval (n : ℕ) (s : Ω) : (C n).value W s = c n (X s) * q (X s) := rfl
  have hgrad (n : ℕ) (s : Ω) :
      (C n).gradient W s = c n (X s) • D s + q (X s) • E n s := by
    simp only [Cylinder.gradient, C, fderiv_fun_mul
      ((hc n).1.differentiable (by simp) (X s)) (hq.differentiable (by simp) (X s)),
      add_apply, smul_apply,
      smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum, X, D, E]
  have hE (n : ℕ) (s : Ω) : ‖E n s‖ ≤ K := by
    calc
      ‖E n s‖ ≤ ∑ i, ‖(fderiv ℝ (c n) (X s) (Pi.single i 1)) • a i‖ := norm_sum_le _ _
      _ ≤ ∑ i, B * ‖a i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          ‖fderiv ℝ (c n) (X s) (Pi.single i 1)‖ ≤
              ‖fderiv ℝ (c n) (X s)‖ * ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ B := by simpa only [Pi.norm_single, norm_one, mul_one] using (hc n).2.2.2 (X s)
      _ = K := (Finset.mul_sum _ _ _).symm
  have hvb (n : ℕ) (s : Ω) : ‖(C n).value W s‖ ≤ ‖q (X s)‖ := by
    rw [hval, norm_mul, Real.norm_eq_abs (c n (X s)), abs_of_nonneg ((hc n).2.2.1 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hc n).2.2.1 _).2
  have hdb (n : ℕ) (s : Ω) : ‖(C n).gradient W s‖ ≤ ‖D s‖ + K * ‖q (X s)‖ := by
    rw [hgrad]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs (c n (X s)), abs_of_nonneg ((hc n).2.2.1 _).1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ((hc n).2.2.1 _).2)
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hE n s) (norm_nonneg (q (X s))))
  have hm (n : ℕ) : MemLp ((C n).value W) 2 P ∧ MemLp ((C n).gradient W) 2 P := by
    have hvm : AEStronglyMeasurable ((C n).value W) P := (((hc n).1.continuous.measurable.comp
      hX).mul
      (hq.continuous.measurable.comp hX)).aestronglyMeasurable
    have hdm : AEStronglyMeasurable ((C n).gradient W) P := by
      apply Finset.aestronglyMeasurable_fun_sum
      intro i _
      have hmcoef : AEStronglyMeasurable (fun s => fderiv ℝ (C n).test (X s) (Pi.single i 1)) P :=
        ((((C n).smooth.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
          hX).aestronglyMeasurable
      exact hmcoef.smul_const (a i)
    exact ⟨hf.norm.mono' hvm (Eventually.of_forall (hvb n)),
      (hD.norm.add (hf.norm.const_mul K)).mono' hdm (Eventually.of_forall (hdb n))⟩
  have he (s : Ω) : ∀ᶠ n in atTop,
      (C n).value W s = q (X s) ∧ (C n).gradient W s = D s := by
    filter_upwards [hev (X s)] with n hn
    refine ⟨by rw [hval, hn.1, one_mul], ?_⟩
    rw [hgrad, hn.1, one_smul]
    simp only [E, hn.2, zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]
  refine ⟨hf, hD, C, hm, ?_, ?_⟩
  · apply tendsto_eLpNorm_two_of_eventually_zero _ (fun s => 2 * ‖q (X s)‖)
      (fun n => (hm n).1.aestronglyMeasurable.sub hf.aestronglyMeasurable) (hf.norm.const_mul 2)
    · intro n
      apply Eventually.of_forall
      intro s
      calc
        ‖(C n).value W s - q (X s)‖ ≤ ‖(C n).value W s‖ + ‖q (X s)‖ := norm_sub_le _ _
        _ ≤ ‖q (X s)‖ + ‖q (X s)‖ := add_le_add (hvb n s) le_rfl
        _ = ‖2 * ‖q (X s)‖‖ := by
          rw [Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))]
          ring
    · exact Eventually.of_forall fun s => (he s).mono fun n hn => sub_eq_zero.mpr hn.1
  · apply tendsto_eLpNorm_two_of_eventually_zero _ (fun s => 2 * ‖D s‖ + K * ‖q (X s)‖)
      (fun n => (hm n).2.aestronglyMeasurable.sub hD.aestronglyMeasurable)
      ((hD.norm.const_mul 2).add (hf.norm.const_mul K))
    · intro n
      apply Eventually.of_forall
      intro s
      calc
        ‖(C n).gradient W s - D s‖ ≤ ‖(C n).gradient W s‖ + ‖D s‖ := norm_sub_le _ _
        _ ≤ (‖D s‖ + K * ‖q (X s)‖) + ‖D s‖ := add_le_add (hdb n s) le_rfl
        _ = ‖2 * ‖D s‖ + K * ‖q (X s)‖‖ := by
          rw [Real.norm_of_nonneg (show 0 ≤ 2 * ‖D s‖ + K * ‖q (X s)‖ from by positivity)]
          ring
    · exact Eventually.of_forall fun s => (he s).mono fun n hn => sub_eq_zero.mpr hn.2

/-- The differential on a finite coordinate space is the sum of its coordinate
partials; the cylindrical chain rule used in Z, `lem:Gaussian-IBP`. -/
theorem fderiv_eq_sum_partials {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (x v : Fin m → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * fderiv ℝ f x (Pi.single i 1) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i
    · subst j
      simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]
    · simp only [Pi.single_eq_of_ne h, Pi.smul_apply, smul_eq_mul, mul_zero]
  rw [hs, map_smul, smul_eq_mul]

/-- Reindexing smooth cylindrical functions by an arbitrary finite index set;
Z, pinned ZH-E6 §7.5. The gradient is specified by its ordinary directional
differentials, so this applies to finite collections of cylinder charts. -/
theorem has_derivative_finite_chart {H Ω ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : ∀ h, Measurable (W h))
    (a : ι → H) (q : (ι → ℝ) → ℝ) (hq : ContDiff ℝ ∞ q) (D : Ω → H)
    (hf : MemLp (fun s => q (fun i => W (a i) s)) 2 P) (hD : MemLp D 2 P)
    (hd : ∀ s h, inner ℝ (D s) h =
      fderiv ℝ q (fun i => W (a i) s) (fun i => inner ℝ (a i) h)) :
    hasMalliavinDerivative P W (fun s => q (fun i => W (a i) s)) D := by
  classical
  let e := (Fintype.equivFin ι).symm
  let R : (Fin (Fintype.card ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm i)
  let X (s : Ω) := fun k => W (a (e k)) s
  let q' := q ∘ R
  have hR (s : Ω) : R (X s) = fun i => W (a i) s := by
    ext i
    simp only [R, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, X,
      e.apply_symm_apply]
  have hq' : ContDiff ℝ ∞ q' := hq.comp R.contDiff
  have hgrad : (fun s => ∑ k,
      (fderiv ℝ q' (X s) (Pi.single k 1)) • a (e k)) = D := by
    funext s
    apply ext_inner_right ℝ
    intro h
    rw [hd]
    calc
      inner ℝ (∑ k, (fderiv ℝ q' (X s) (Pi.single k 1)) • a (e k)) h =
          fderiv ℝ q' (X s) (fun k => inner ℝ (a (e k)) h) := by
        rw [fderiv_eq_sum_partials]
        simp only [sum_inner, inner_smul_left, conj_trivial, mul_comm]
      _ = fderiv ℝ q (fun i => W (a i) s) (fun i => inner ℝ (a i) h) := by
        rw [show fderiv ℝ q' (X s) = (fderiv ℝ q (R (X s))).comp R from
          ((hq.differentiable (by simp) _).hasFDerivAt.comp (X s) R.hasFDerivAt).fderiv]
        rw [hR]
        change fderiv ℝ q (fun i => W (a i) s)
          (R (fun k => inner ℝ (a (e k)) h)) = _
        apply congrArg (fderiv ℝ q (fun i => W (a i) s))
        ext i
        simp only [R, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
          e.apply_symm_apply]
  have hf' : MemLp (fun s => q' (X s)) 2 P := by
    simpa only [q', Function.comp_def, hR] using hf
  have hD' : MemLp (fun s => ∑ k,
      (fderiv ℝ q' (X s) (Pi.single k 1)) • a (e k)) 2 P := by rw [hgrad]; exact hD
  have ht := has_derivative_smooth_coordinates P W hW (fun k => a (e k)) q' hq' hf' hD'
  change hasMalliavinDerivative P W (fun s => q' (X s))
    (fun s => ∑ k, (fderiv ℝ q' (X s) (Pi.single k 1)) • a (e k)) at ht
  rw [hgrad] at ht
  simpa only [q', Function.comp_def, hR] using ht

/-- Smooth composition on a finite collection of cylindrical charts, before
passing to graph limits; Z, pinned ZH-E6 §7.5, chain rule before (17). -/
theorem has_derivative_smooth_cylinders {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : ∀ h, Measurable (W h)) {m : ℕ} (C : Fin m → Cylinder H)
    (g : (Fin m → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g)
    (hf : MemLp (fun s => g (fun j => (C j).value W s)) 2 P)
    (hD : MemLp (fun s => ∑ j, (fderiv ℝ g (fun i => (C i).value W s)
      (Pi.single j 1)) • (C j).gradient W s) 2 P) :
    hasMalliavinDerivative P W (fun s => g (fun j => (C j).value W s))
      (fun s => ∑ j, (fderiv ℝ g (fun i => (C i).value W s)
        (Pi.single j 1)) • (C j).gradient W s) := by
  classical
  let a (i : (j : Fin m) × Fin (C j).dimension) := (C i.1).directions i.2
  let q (x : ((j : Fin m) × Fin (C j).dimension) → ℝ) :=
    g (fun j => (C j).test (fun i => x ⟨j, i⟩))
  have hq : ContDiff ℝ ∞ q := hg.comp (contDiff_pi.mpr fun j =>
    (C j).smooth.comp (contDiff_pi.mpr fun i =>
      (show ContDiff ℝ ∞ (fun x : ((j : Fin m) × Fin (C j).dimension) → ℝ => x ⟨j, i⟩) from
        contDiff_pi.mp contDiff_id _)))
  apply has_derivative_finite_chart P W hW a q hq _ hf hD
  intro s h
  let X := fun i => W (a i) s
  let v := fun i => inner ℝ (a i) h
  have hline : HasDerivAt (fun t : ℝ => fun i => X i + t * v i) v 0 :=
    hasDerivAt_pi.mpr fun i => by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (X i)
  have htotal := (hq.differentiable (by simp) (fun i => X i + 0 * v i)).hasFDerivAt.comp_hasDerivAt
    0 hline
  simp only [zero_mul, add_zero] at htotal
  have hparts (j : Fin m) : HasDerivAt
      (fun t : ℝ => (C j).test (fun i => X ⟨j, i⟩ + t * v ⟨j, i⟩))
      (inner ℝ ((C j).gradient W s) h) 0 := by
    have hl : HasDerivAt (fun t : ℝ => fun i => X ⟨j, i⟩ + t * v ⟨j, i⟩)
        (fun i => v ⟨j, i⟩) 0 := hasDerivAt_pi.mpr fun i => by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (v ⟨j, i⟩)).const_add (X ⟨j, i⟩)
    convert ((C j).smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hl using 1
    · rfl
    · rw [fderiv_eq_sum_partials]
      simp only [Cylinder.gradient, sum_inner, inner_smul_left, conj_trivial, mul_comm, X, v, a,
        zero_mul, add_zero]
  have houter := (hg.differentiable (by simp)
    (fun j => (C j).test (fun i => X ⟨j, i⟩ + 0 * v ⟨j, i⟩))).hasFDerivAt.comp_hasDerivAt
    0 (hasDerivAt_pi.mpr hparts)
  simp only [zero_mul, add_zero] at houter
  have heq := houter.unique htotal
  rw [fderiv_eq_sum_partials] at heq
  simpa only [sum_inner, inner_smul_left, conj_trivial, mul_comm, X, v, q, a, Cylinder.value] using
    heq

/-- Differentiation along an affine finite-coordinate line; Z,
`lem:Gaussian-IBP`, applied to the scalar coordinate and its residual. -/
theorem hasDerivAt_affine_coordinates {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (r v : Fin m → ℝ) (b : ℝ) :
    HasDerivAt (fun a => f (fun i => r i + a * v i))
      (∑ i, v i * fderiv ℝ f (fun j => r j + b * v j) (Pi.single i 1)) b := by
  have hline : HasDerivAt (fun a => fun i => r i + a * v i) v b :=
    hasDerivAt_pi.mpr fun i => by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id b).mul_const (v i)).const_add (r i)
  rw [← fderiv_eq_sum_partials]
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b hline

/-- Coordinate derivatives remain smooth compact cylinders; Z, pinned ZH-E6
§7.5, the test functions in the closability argument. -/
noncomputable def Cylinder.coordinateDerivative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (C : Cylinder H) (i : Fin C.dimension) : Cylinder H where
  dimension := C.dimension
  directions := C.directions
  test := fun x => fderiv ℝ C.test x (Pi.single i 1)
  smooth := (C.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := C.compact.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)

/-- Cylindrical core values and gradients are essentially bounded; Z,
`lem:Gaussian-IBP`, the compact test class in the closability argument. -/
theorem Cylinder.memLp_top {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω)
    (W : H → Ω → ℝ) (hW : ∀ h, Measurable (W h)) (C : Cylinder H) :
    MemLp (C.value W) ∞ P ∧ MemLp (C.gradient W) ∞ P := by
  classical
  let X (s : Ω) := fun i => W (C.directions i) s
  have hX : Measurable X := measurable_pi_iff.mpr fun i => hW (C.directions i)
  let g (x : Fin C.dimension → ℝ) := ∑ i, (fderiv ℝ C.test x (Pi.single i 1)) • C.directions i
  have hgc : Continuous g := continuous_finsetSum _ fun i _ =>
    ((C.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const
  have hgs : HasCompactSupport g := by
    apply HasCompactSupport.intro C.compact
    intro x hx
    have hz : fderiv ℝ C.test x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp only [g, hz, zero_apply, zero_smul, Finset.sum_const_zero]
  obtain ⟨A, hA⟩ := C.smooth.continuous.bounded_above_of_compact_support C.compact
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hgs
  exact ⟨memLp_top_of_bound (C.smooth.continuous.measurable.comp hX).aestronglyMeasurable
      A (Eventually.of_forall fun s => hA (X s)),
    memLp_top_of_bound (hgc.stronglyMeasurable.comp_measurable hX).aestronglyMeasurable
      B (Eventually.of_forall fun s => hB (X s))⟩

/-- Gaussian duality on the cylindrical core, obtained from scalar Gaussian
duality after separating one direction; Z, `lem:Gaussian-IBP`. -/
theorem Cylinder.gaussian_ibp {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (C : Cylinder H)
    (hC : MemLp (C.value W) 2 P) (hDC : MemLp (C.gradient W) 2 P) (h : H) :
    Integrable (fun s => C.value W s * W h s) P ∧
      Integrable (fun s => inner ℝ (C.gradient W s) h) P ∧
      (∫ s, C.value W s * W h s ∂P) = ∫ s, inner ℝ (C.gradient W s) h ∂P := by
  classical
  have := hW.2.1.isProbabilityMeasure
  have hprod : Integrable (fun s => C.value W s * W h s) P :=
    hC.integrable_mul (hW.2.1.hasGaussianLaw_eval h).memLp_two
  have hinner : Integrable (fun s => inner ℝ (C.gradient W s) h) P :=
    (hDC.inner_const h).integrable (by norm_num)
  refine ⟨hprod, hinner, ?_⟩
  by_cases hh : h = 0
  · subst h
    have hz := (hW.integral_zero_direction_provider P W (C.value W)).2.2
    simpa only [mul_comm, inner_zero_right, integral_zero] using hz
  -- Separate the unit Gaussian direction from all orthogonal coordinates.
  let g : {g : H // g ≠ 0} := ⟨h, hh⟩
  let e := unitDirection g
  let U : Ω → Unit := fun _ => ()
  let q : ℝ × ((H → ℝ) × Unit) → ℝ := fun z =>
    C.test (fun i => z.2.1 (C.directions i) + z.1 * inner ℝ (C.directions i) e)
  have hq : Measurable q := C.smooth.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply (C.directions i)).comp (measurable_fst.comp measurable_snd)).add
        (measurable_fst.mul_const _))
  have hC1 : HasAEC1ScalarSections (P.map (gaussianResidualWithAux W g U)) q := by
    apply Eventually.of_forall
    intro r
    change ContDiff ℝ 1 (fun x => C.test
      (fun i => r.1 (C.directions i) + x * inner ℝ (C.directions i) e))
    exact C.smooth.of_le (by simp) |>.comp
      (contDiff_pi.mpr fun i => by
        simpa only [id_eq] using
          (contDiff_const.add (contDiff_id.mul contDiff_const) : ContDiff ℝ 1
            (fun x : ℝ => r.1 (C.directions i) + x * inner ℝ (C.directions i) e)))
  have hrec := (hW.direction_decomposition_provider P W g).2.2.2.2
  have hcoords : ∀ᵐ s ∂P, ∀ i : Fin C.dimension,
      W (C.directions i) s =
        orthogonalResidual W g s (C.directions i) + W e s * inner ℝ (C.directions i) e :=
    ae_all_iff.mpr fun i => hrec (C.directions i)
  have hQ : C.value W =ᵐ[P] fun s =>
      q (W e s, gaussianResidualWithAux W g U s) := by
    filter_upwards [hcoords] with s hs
    exact congrArg C.test (funext hs)
  -- The scalar chain rule identifies the directional derivative with the gradient pairing.
  have hderiv : gaussianDirectionalDerivative W g U q =ᵐ[P]
      fun s => inner ℝ (C.gradient W s) h := by
    filter_upwards [hcoords] with s hs
    have hsd := scalarSectionDerivative_eq_of_hasDerivAt_provider q (W e s)
      (gaussianResidualWithAux W g U s)
      _ (hasDerivAt_affine_coordinates C.test C.smooth
        (fun i => orthogonalResidual W g s (C.directions i))
        (fun i => inner ℝ (C.directions i) e) (W e s))
    change ‖h‖ * scalarSectionDerivative q _ = _
    rw [hsd]
    have heq : (fun i => orthogonalResidual W g s (C.directions i) +
        W e s * inner ℝ (C.directions i) e) = fun i => W (C.directions i) s :=
      (funext hs).symm
    rw [heq]
    simp only [Cylinder.gradient, sum_inner, inner_smul_left, conj_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hhrep : ‖h‖ • e = h := NormedSpace.norm_smul_normalize h
    have hc : inner ℝ (C.directions i) h = ‖h‖ * inner ℝ (C.directions i) e := by
      calc
        inner ℝ (C.directions i) h = inner ℝ (C.directions i) (‖h‖ • e) :=
          congrArg (inner ℝ (C.directions i)) hhrep.symm
        _ = ‖h‖ * inner ℝ (C.directions i) e := inner_smul_right _ _ _
    rw [hc]
    ring
  have hWU : ProbabilityTheory.IndepFun (fun s h => W h s) U P :=
    ProbabilityTheory.indepFun_const_right _ _
  have hi := hW.integral_directional_derivative_provider P W g U measurable_const hWU
    (C.value W) q hq hC1 hQ
    (hprod.congr (Eventually.of_forall fun s => mul_comm _ _)) (hinner.congr hderiv.symm)
  calc
    (∫ s, C.value W s * W h s ∂P) = ∫ s, W h s * C.value W s ∂P := by
      simp only [mul_comm]
    _ = ∫ s, gaussianDirectionalDerivative W g U q s ∂P := hi.2.2
    _ = ∫ s, inner ℝ (C.gradient W s) h ∂P := integral_congr_ae hderiv

/-- Finite sums preserve convergence to zero in `L²`; Z, pinned ZH-E6 §7.5. -/
theorem tendsto_eLpNorm_two_sum {Ω H ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [Fintype ι] {P : Measure Ω} (u : ι → ℕ → Ω → H)
    (hu : ∀ i, Tendsto (fun n => eLpNorm (u i n) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun s => ∑ i, u i n s) 2 P) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hu i)
  simp only [Finset.sum_const_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro n
  simpa only [← Finset.sum_apply] using
    (eLpNorm_sum_le (f := fun i => u i n) (s := Finset.univ) (μ := P) (p := 2) (by norm_num))

/-- Coordinatewise `L²` convergence gives convergence of a finite vector;
Z, pinned ZH-E6 §7.5, finite-dimensional composition. -/
theorem tendsto_eLpNorm_two_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (u : ι → ℕ → Ω → ℝ)
    (hm : ∀ i n, AEStronglyMeasurable (u i n) P)
    (hu : ∀ i, Tendsto (fun n => eLpNorm (u i n) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun s i => u i n s) 2 P) atTop (𝓝 0) := by
  classical
  have heq (i : ι) (n : ℕ) : eLpNorm (fun s => (Pi.single i (u i n s) : ι → ℝ)) 2 P = eLpNorm (u i
    n) 2 P :=
    eLpNorm_congr_norm_ae
      ((Isometry.single (E := fun _ : ι => ℝ) i).continuous.comp_aestronglyMeasurable (hm i n))
      (hm i n) (Eventually.of_forall fun s => Pi.norm_single (G := fun _ : ι => ℝ) (i := i) (u i n
        s))
  have ht := tendsto_eLpNorm_two_sum (H := ι → ℝ) (P := P) (fun i n s => Pi.single i (u i n s)) (fun
    i => by
    simpa only [heq] using hu i)
  simpa only [Finset.univ_sum_single] using ht

end GaussianAnalysis.GaussianSobolev
