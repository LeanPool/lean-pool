/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Order.Interval.Set.Nat
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockFactorial
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualMixedFactorialCorrelation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryIntervalFactorialTransport

/-! # DV airy actual ray factorial moments -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace PathLaws.DL

private theorem integral_count_pushforward {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (C : α → ℕ) (hC : Measurable C)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hs : Summable (fun k => f k * μ.real {w | C w = k})) :
    Integrable (fun w => f (C w)) μ ∧
      (∫ w, f (C w) ∂μ) = ∑' k, f k * μ.real {w | C w = k} := by
  let ν := μ.map C
  have hν (k : ℕ) : ν.real {k} = μ.real {w | C w = k} := by
    simp only [ν, measureReal_def, Measure.map_apply hC (measurableSet_singleton k)]
    rfl
  have hfin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ C
  have hi : Integrable f ν := by
    rw [← Measure.sum_smul_dirac ν]
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    simpa only [← measureReal_def, hν, Real.norm_eq_abs, abs_of_nonneg (hf _),
      mul_comm] using hs
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable hC.aemeasurable).mp hi, ?_⟩
  rw [← integral_map hC.aemeasurable hi.aestronglyMeasurable, integral_countable hi]
  simp only [hν, smul_eq_mul, mul_comm]

private theorem ray_atom_le_of_exp_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (C : α → ℕ) (hC : Measurable C)
    (B : ℝ) (hi : Integrable (fun w => Real.exp (C w : ℝ)) μ)
    (hB : (∫ w, Real.exp (C w : ℝ) ∂μ) ≤ B) (k : ℕ) :
    μ.real {w | C w = k} ≤ B * Real.exp (-(k : ℝ)) := by
  let E : Set α := {w | C w = k}
  have hE : MeasurableSet E := hC (measurableSet_singleton k)
  -- The indicator keeps exactly the contribution from the k-th fiber.
  have hb : (∫ w, E.indicator (fun _ => Real.exp (k : ℝ)) w ∂μ) ≤ B := by
    refine (integral_mono ((integrable_const _).indicator hE) hi ?_).trans hB
    intro w
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      change C w = k at hw
      change Real.exp (k : ℝ) ≤ Real.exp (C w : ℝ)
      rw [hw]
    · rw [indicator_of_notMem hw]
      exact (Real.exp_pos _).le
  rw [integral_indicator_const _ hE, smul_eq_mul] at hb
  have hb' := (le_div_iff₀ (Real.exp_pos (k : ℝ))).mpr hb
  simpa only [div_eq_mul_inv, Real.exp_neg] using hb'

/-- At the actual ranked clock of DV Definition 2.3, the strict upper-ray
factorial moment is the physical Airy determinant of Eq. (3).
The count atoms come from `detrended_ordered_clock_count_pgf` and the
finite-size determinant limit is `tendsto_finiteClockCount_all_factorial_moments`. -/
theorem detrended_ordered_clock_ray_factorial_moments (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    (a : ℝ) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let D (p : Fin m → X) := (Matrix.of fun i j =>
      physicalAirySpectralKernel 0 (p i).2 (p j).2 * (if a < (p j).2 then 1 else 0)).det
    Integrable D (Measure.pi fun _ => μ) ∧
      Integrable (fun v : ℕ → ℝ => ({i | a < v i}.ncard.descFactorial m : ℝ)) (P : Measure (ℕ → ℝ))
        ∧
      (∫ v : ℕ → ℝ, ({i | a < v i}.ncard.descFactorial m : ℝ) ∂(P : Measure (ℕ → ℝ))) =
        ∫ p, D p ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ D
  let C (n : ℕ) (w : Fin n → NonnegativePath) :=
    finiteClockCount s (r := 1) (fun _ => a) n w 0
  let Clim (v : ℕ → ℝ) := {i | a < v i}.ncard
  let p (n k : ℕ) := (brownianMelonLaw n : Measure _).real {w | C n w = k}
  let q (k : ℕ) := (P : Measure _).real {v | Clim v = k}
  let f (k : ℕ) := (k.descFactorial m : ℝ)
  have hClim : Measurable Clim :=
    measurable_ncard.comp (measurable_set_iff.mpr fun i =>
      measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i)))
  have hf (k : ℕ) : 0 ≤ f k := Nat.cast_nonneg _
  -- A singleton family in the joint count law gives the scalar atom limits.
  have hatom (k : ℕ) : Tendsto (fun n => p n k) atTop (𝓝 (q k)) := by
    have h := (detrended_ordered_clock_count_pgf s P hP (r := 1) (fun _ => a)).2.2.1
      (fun _ => k)
    have he (n : ℕ) : {w | finiteClockCount s (r := 1) (fun _ => a) n w = fun _ => k} =
        {w | C n w = k} := by
      ext w
      constructor
      · intro hw
        exact congrFun hw 0
      · intro hw
        funext i
        fin_cases i
        exact hw
    simp only [he] at h
    simpa only [p, q, Clim, funext_iff, Nat.one_mul, Fin.forall_fin_one] using h
  obtain ⟨B, hB⟩ := finite_actual_clock_exp_moment_eventually_bounded s a 1 zero_le_one
  have hb : ∀ᶠ n in atTop, ∀ k, p n k ≤ B * Real.exp (-(k : ℝ)) := by
    filter_upwards [hB] with n hn
    simp only [one_mul] at hn
    exact ray_atom_le_of_exp_moment _ (C n) (measurable_finite_actual_clock_ray_count s a n)
      B hn.1 hn.2
  have hq (k : ℕ) : q k ≤ B * Real.exp (-(k : ℝ)) :=
    le_of_tendsto (hatom k) (hb.mono fun _ hn => hn k)
  have hB₀ : 0 ≤ B := by
    have h : 0 ≤ q 0 := measureReal_nonneg
    simpa only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one] using h.trans (hq 0)
  -- Polynomial growth of the falling factorial preserves summability of the tail.
  let g (k : ℕ) := f k * (B * Real.exp (-(k : ℝ)))
  have hg : Summable g := by
    apply ((Real.summable_pow_mul_exp_neg_nat_mul m zero_lt_one).mul_left B).of_nonneg_of_le
      (fun k => mul_nonneg (hf k) (mul_nonneg hB₀ (Real.exp_pos _).le))
    intro k
    have hk : f k ≤ (k : ℝ) ^ m := by
      dsimp [f]
      exact_mod_cast Nat.descFactorial_le_pow k m
    rw [neg_one_mul]
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_right hk
      (mul_nonneg hB₀ (Real.exp_pos _).le)
  have hbound {u : ℕ → ℝ} (hu : ∀ k, u k ≤ B * Real.exp (-(k : ℝ))) (k : ℕ) :
      f k * u k ≤ g k := mul_le_mul_of_nonneg_left (hu k) (hf k)
  have hnonneg (n k : ℕ) : 0 ≤ f k * p n k := mul_nonneg (hf k) measureReal_nonneg
  have hqnonneg (k : ℕ) : 0 ≤ f k * q k := mul_nonneg (hf k) measureReal_nonneg
  have hlimit := integral_count_pushforward (P : Measure _) Clim hClim f hf
    (hg.of_nonneg_of_le hqnonneg (hbound hq))
  have hseries : ∀ᶠ n in atTop,
      (∫ w, f (C n w) ∂(brownianMelonLaw n : Measure _)) = ∑' k, f k * p n k := by
    filter_upwards [hb] with n hn
    exact (integral_count_pushforward _ (C n) (measurable_finite_actual_clock_ray_count s a n)
      f hf (hg.of_nonneg_of_le (hnonneg n) (hbound hn))).2
  -- Apply dominated convergence to the atom series with counting measure.
  have hdc : Tendsto (fun n => ∫ k, f k * p n k ∂Measure.count) atTop
      (𝓝 (∫ k, f k * q k ∂Measure.count)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun _ => AEStronglyMeasurable.of_discrete
    · exact hb.mono fun n hn => ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg n k)]
        exact hbound hn k
    · apply integrable_count_iff.mpr
      have hg₀ (k : ℕ) : 0 ≤ g k :=
        mul_nonneg (hf k) (mul_nonneg hB₀ (Real.exp_pos _).le)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hg₀ _)] using hg
    · exact ae_of_all _ fun k => tendsto_const_nhds.mul (hatom k)
  have hcount (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (hs : Summable u) :
      (∫ k, u k ∂Measure.count) = ∑' k, u k := by
    have hi : Integrable u Measure.count := integrable_count_iff.mpr
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hu _)] using hs)
    rw [integral_countable hi]
    simp only [count_real_singleton, one_smul]
  have hconv : Tendsto (fun n => ∫ w, f (C n w) ∂(brownianMelonLaw n : Measure _))
      atTop (𝓝 (∫ v, f (Clim v) ∂(P : Measure _))) := by
    rw [hlimit.2, ← hcount _ hqnonneg (hg.of_nonneg_of_le hqnonneg (hbound hq))]
    apply hdc.congr'
    filter_upwards [hb, hseries] with n hn hs
    rw [hs, hcount _ (hnonneg n) (hg.of_nonneg_of_le (hnonneg n) (hbound hn))]
  -- Both convergence theorems concern the same finite-clock factorial expectation.
  have hdet := tendsto_finiteClockCount_all_factorial_moments s a m
  exact ⟨hdet.1, hlimit.1, tendsto_nhds_unique hconv hdet.2.2⟩

private theorem ray_ranks_eq_prefix (v : ℕ → ℝ) (hv : Antitone v)
    (hd : Tendsto v atTop atBot) (a : ℝ) :
    {i | a < v i} = Iio ({i | a < v i}.ncard) := by
  obtain ⟨i, hi⟩ := tendsto_atTop_atBot.mp hd a
  have h : ∃ i, v i ≤ a := ⟨i, hi i le_rfl⟩
  have he : {i | a < v i} = Iio (Nat.find h) := by
    ext j
    exact ⟨fun hj => lt_of_not_ge fun hj' =>
      (not_le_of_gt hj) ((hv hj').trans (Nat.find_spec h)),
      fun hj => lt_of_not_ge fun hja => (not_le_of_gt hj) (Nat.find_min' h hja)⟩
  rw [he, ncard_Iio_nat]

private theorem rank_sum_eq_ray_prefix {m : ℕ} (a : ℝ) (v : ℕ → ℝ)
    (hv : Antitone v) (hd : Tendsto v atTop atBot)
    (f : (Fin m → ℝ) → ℝ≥0∞) (hs : ∀ x, (¬ ∀ i, a < x i) → f x = 0) :
    (∑' z : Fin m → ℕ, if Function.Injective z then f (fun i => v (z i)) else 0) =
      ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard, f (fun i => v (e i)) := by
  classical
  let n := {i | a < v i}.ncard
  let S : Set (Fin m → ℕ) := {z | Function.Injective z ∧ ∀ i, z i < n}
  let g (z : Fin m → ℕ) := if Function.Injective z then f (fun i => v (z i)) else 0
  have hS : Function.support g ⊆ S := by
    intro z hz
    have hinj : Function.Injective z := by
      by_contra hn
      exact hz (ite_eq_right hn)
    refine ⟨hinj, ?_⟩
    by_contra hn
    apply hz
    rw [show g z = f (fun i => v (z i)) from ite_eq_left hinj]
    apply hs
    intro hz'
    apply hn
    intro i
    exact (ray_ranks_eq_prefix v hv hd a).subset (hz' i)
  let E : S ≃ (Fin m ↪ Finset.range n) :=
    { toFun := fun z => ⟨fun i => ⟨z.val i, Finset.mem_range.mpr (z.property.2 i)⟩,
        fun i j h => z.property.1 (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h),
        fun i => Finset.mem_range.mp (e i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' z, g z) = _
  rw [← tsum_subtype_eq_of_support_subset hS, ← E.symm.tsum_eq, tsum_fintype]
  exact Finset.sum_congr rfl fun e _ => ite_eq_left (E.symm e).property.1

private theorem lintegral_clock_cube_volume {m : ℕ} (a : ℝ)
    (F : (Fin m → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hcut : ∀ x, (¬ ∀ i, a < x i) → F x = 0) :
    (∫⁻ v : Fin m → Fin 1 × ℝ, F (fun i => (v i).2)
      ∂(Measure.pi fun _ => Measure.count.prod (volume.restrict (Ioi a)))) =
      ∫⁻ x, F x ∂(Measure.pi fun _ => (volume : Measure ℝ)) := by
  let μ := (volume : Measure ℝ).restrict (Ioi a)
  have hp : MeasurePreserving (Prod.snd : Fin 1 × ℝ → ℝ) (Measure.count.prod μ) μ := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_snd_prod]
    simp
  have hy := measurePreserving_pi (fun _ : Fin m => Measure.count.prod μ)
    (fun _ => μ) (fun _ => hp)
  rw [← lintegral_map hF hy.measurable, hy.map_eq]
  have hm := MeasurableSet.univ_pi (fun _ : Fin m => measurableSet_Ioi (a := a))
  dsimp only [μ]
  rw [← Measure.restrict_pi_pi (fun _ : Fin m => (volume : Measure ℝ)) (fun _ => Ioi a),
    ← lintegral_indicator hm]
  apply lintegral_congr
  intro x
  by_cases hx : ∀ i, a < x i
  · exact indicator_of_mem (mem_univ_pi.mpr hx) _
  · rw [indicator_of_notMem (show x ∉ univ.pi (fun _ => Ioi a) from fun h => hx (mem_univ_pi.mp h)),
    hcut x hx]

/-- Exhausting by the cubes in detrended_ordered_clock_mixed_measurable_cube
gives the equal-time factorial formula for arbitrary nonnegative tests. -/
theorem detrended_ordered_clock_mixed_measurable (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
    (horder : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), StrictAnti v ∧ Tendsto v atTop atBot)
    (m : ℕ) (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v : ℕ → ℝ, (∑' z : Fin m → ℕ, if Function.Injective z then
      f (fun i => v (z i)) else 0) ∂(P : Measure _)) =
      ∫⁻ x, f x * ENNReal.ofReal
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i) (x j)).det
        ∂(Measure.pi fun _ => (volume : Measure ℝ)) := by
  classical
  let Q (n : ℕ) : Set (Fin m → ℝ) := univ.pi fun _ => Ioc (-(n : ℝ)) n
  let g (n : ℕ) := (Q n).indicator f
  let K (x : Fin m → ℝ) := ENNReal.ofReal
    (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i) (x j)).det
  let T (u : (Fin m → ℝ) → ℝ≥0∞) (v : ℕ → ℝ) :=
    ∑' z : Fin m → ℕ, if Function.Injective z then u (fun i => v (z i)) else 0
  have hK : Measurable K := by
    apply ENNReal.measurable_ofReal.comp
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
      (Finset.measurable_prod _ fun i _ => measurable_physicalAiry_entry measurable_const
        (measurable_pi_apply (σ i)) (measurable_pi_apply i))
  have hg (n : ℕ) : Measurable (g n) :=
    hf.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
  have hgmono : Monotone g := by
    intro n k h x
    refine indicator_le_indicator_of_subset ?_ (fun _ => zero_le) x
    intro y hy
    exact mem_univ_pi.mpr fun i => ⟨(neg_le_neg (Nat.cast_le.mpr h)).trans_lt
      ((mem_univ_pi.mp hy i).1), (mem_univ_pi.mp hy i).2.trans (Nat.cast_le.mpr h)⟩
  have hT (u : (Fin m → ℝ) → ℝ≥0∞) (hu : Measurable u) : Measurable (T u) := by
    apply Measurable.tsum
    intro z
    by_cases hz : Function.Injective z
    · simpa only [ite_eq_left hz, Function.comp_def] using hu.comp (Measurable.of_eval fun i
      => measurable_pi_apply (z i))
    · simp only [ite_eq_right hz, measurable_const]
  have hTm : Monotone T := by
    intro u w huw v
    apply tsum_le_tsum
    intro z
    by_cases hz : Function.Injective z
    · simpa only [ite_eq_left hz] using huw (fun i => v (z i))
    · simp only [ite_eq_right hz, le_refl]
  -- Identify the expectation on each bounded cube before taking the limit.
  have hc (n : ℕ) : (∫⁻ v, T (g n) v ∂(P : Measure _)) =
      ∫⁻ x, g n x * K x ∂(Measure.pi fun _ => (volume : Measure ℝ)) := by
    have hs (x : Fin m → ℝ) (hx : ¬ ∀ i, x i ∈ Ioc (-(n : ℝ)) n) : g n x = 0 := by
      apply indicator_of_notMem
      intro h
      apply hx
      exact mem_univ_pi.mp h
    have ht (x : Fin m → ℝ) (hx : ¬∀ i, -(n : ℝ) < x i) : g n x = 0 :=
      hs x (fun h => hx fun i => (h i).1)
    have hEq := detrended_ordered_clock_mixed_measurable_cube s P hP (-(n : ℝ)) n
      (by linarith [show (0 : ℝ) ≤ n by positivity]) m (g n) (hg n) hs
    have he : (∫⁻ v, T (g n) v ∂(P : Measure _)) =
        ∫⁻ v : ℕ → ℝ, (∑ e : Fin m ↪ Finset.range {j | -(n : ℝ) < v j}.ncard,
          g n (fun i => v (e i))) ∂(P : Measure _) :=
      lintegral_congr_ae (horder.mono fun v hv =>
        rank_sum_eq_ray_prefix _ v hv.1.antitone hv.2 (g n) ht)
    have hvol := lintegral_clock_cube_volume (-(n : ℝ)) (fun x => g n x * K x)
      ((hg n).mul hK) (fun x hx => by rw [ht x hx, zero_mul])
    exact he.trans (hEq.trans hvol)
  have hsup (x : Fin m → ℝ) : (⨆ n, g n x) = f x := by
    apply le_antisymm (iSup_le fun n => indicator_le_self' (fun _ _ => zero_le) _)
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ i, |x i|)
    have hx : x ∈ Q n := mem_univ_pi.mpr fun i => by
      have hi := (Finset.single_le_sum (fun j _ => abs_nonneg (x j))
        (Finset.mem_univ i)).trans_lt hn
      exact ⟨(abs_lt.mp hi).1, (abs_lt.mp hi).2.le⟩
    exact le_iSup_of_le n (ge_of_eq (indicator_of_mem hx _))
  have hsupT (v) : (⨆ n, T (g n) v) = T f v := by
    apply le_antisymm (iSup_le fun n => hTm (fun x => le_iSup (fun k => g k x) n |>.trans_eq (hsup
      x)) v)
    dsimp only [T]
    rw [tsum_eq_iSup_sum (f := fun z : Fin m → ℕ =>
      if Function.Injective z then f (fun i => v (z i)) else 0)]
    apply iSup_le
    intro S
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ z ∈ S, ∑ i, |v (z i)|)
    refine le_iSup_of_le n ((Finset.sum_congr rfl fun z hz => ?_).le.trans (sum_le_tsum S))
    have hx : (fun i => v (z i)) ∈ Q n := mem_univ_pi.mpr fun i => by
      have hi := ((Finset.single_le_sum (fun j _ => abs_nonneg (v (z j))) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun j _ => abs_nonneg (v (w j)))
          hz)).trans_lt hn
      exact ⟨(abs_lt.mp hi).1, (abs_lt.mp hi).2.le⟩
    rw [show g n (fun i => v (z i)) = f (fun i => v (z i)) from indicator_of_mem hx _]
  have hleft : (∫⁻ v, T f v ∂(P : Measure _)) =
      ⨆ n, ∫⁻ v, T (g n) v ∂(P : Measure _) :=
    (lintegral_congr fun v => (hsupT v).symm).trans
      (lintegral_iSup (fun n => hT (g n) (hg n)) (hTm.comp hgmono))
  have hright : (∫⁻ x, f x * K x ∂(Measure.pi fun _ => (volume : Measure ℝ))) =
      ⨆ n, ∫⁻ x, g n x * K x ∂(Measure.pi fun _ => (volume : Measure ℝ)) := by
    refine (lintegral_congr fun x => ?_).trans (lintegral_iSup
      (f := fun n x => g n x * K x) (fun n => (hg n).mul hK)
      (fun n k h x => mul_le_mul_of_nonneg_right (hgmono h x) zero_le))
    rw [← ENNReal.iSup_mul, hsup]
  exact hleft.trans ((iSup_congr hc).trans hright.symm)

private theorem measurePreserving_pair_coordinates (n : ℕ) :
    MeasurePreserving (fun (p : Fin n → ℝ × ℝ) (i : Fin 2 × Fin n) =>
      if i.1 = 0 then (p i.2).1 else (p i.2).2)
      (Measure.pi fun _ => (volume : Measure ℝ).prod volume)
      (Measure.pi fun _ => (volume : Measure ℝ)) := by
  let q (p : Fin n → ℝ × ℝ) (i : Fin 2 × Fin n) :=
    if i.1 = 0 then (p i.2).1 else (p i.2).2
  have hq : Measurable q := Measurable.of_eval fun i => by
    dsimp only [q]
    split
    · exact (measurable_pi_apply i.2).fst
    · exact (measurable_pi_apply i.2).snd
  refine ⟨hq, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hq (MeasurableSet.univ_pi hS)]
  have he : q ⁻¹' univ.pi S = univ.pi (fun j => S (0, j) ×ˢ S (1, j)) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · exact fun h j => ⟨h (0, j), h (1, j)⟩
    · intro h i
      rcases i with ⟨r,j⟩
      fin_cases r
      · simpa [q] using (h j).1
      · simpa [q] using (h j).2
  rw [he, Measure.pi_pi, Fintype.prod_prod_type_right]
  simp only [Measure.prod_prod, Fin.prod_univ_two]

private theorem singleton_sumDistinctPoints_eq_rank_tsum (s : ℝ) (m : ℕ)
    (L : PathLaws.LastPassage.AiryIntervalSource s) (f : (Fin m → ℝ) → ℝ≥0∞) :
    PathLaws.LastPassage.AiryLinePointObservables.sumDistinctPoints ({s} : Finset ℝ) m L.val
      (fun x => f (fun i => (x i).2)) =
      ∑' z : Fin m → ℕ, if Function.Injective z then f (fun i => L.val (z i) s) else 0 := by
  classical
  let t : ({s} : Finset ℝ) := ⟨s, by simp⟩
  have ht (u : ({s} : Finset ℝ)) : u = t := Subtype.ext (Finset.mem_singleton.mp u.property)
  let E : (Fin m → ({s} : Finset ℝ) × ℕ) ≃ (Fin m → ℕ) :=
    ⟨fun z i => (z i).2, fun z i => (t, z i),
      fun z => funext fun i => Prod.ext (ht (z i).1).symm rfl, fun _ => rfl⟩
  unfold PathLaws.LastPassage.AiryLinePointObservables.sumDistinctPoints
  rw [← E.symm.tsum_eq]
  apply tsum_congr
  intro z
  have he : Function.Injective (fun i => (t, z i)) ↔ Function.Injective z :=
    ⟨fun h _ _ hij => h (Prod.ext rfl hij), fun h _ _ hij => h (congrArg Prod.snd hij)⟩
  change (if Function.Injective (fun i => (t, z i)) then
    f (fun i => L.val (z i) s) else 0) = _
  by_cases hz : Function.Injective z
  · rw [ite_eq_left (he.mpr hz), ite_eq_left hz]
  · rw [ite_eq_right (mt he.mp hz), ite_eq_right hz]

private theorem measurableSet_ranked_clock_good :
    MeasurableSet {v : ℕ → ℝ | StrictAnti v ∧ Tendsto v atTop atBot} := by
  have hanti : MeasurableSet {v : ℕ → ℝ | StrictAnti v} := by
    simp only [StrictAnti, Set.ofPred_forall, imp_iff_not_or, Set.ofPred_or]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.union ?_
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
    by_cases h : i < j <;> simp [h]
  have hbot : MeasurableSet {v : ℕ → ℝ | Tendsto v atTop atBot} := by
    have he (v : ℕ → ℝ) : Tendsto v atTop atBot ↔
        ∀ k : ℕ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → v j ≤ -(k : ℝ) := by
      rw [tendsto_atTop_atBot]
      refine ⟨fun h k => h _, fun h x => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (-x)
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun j hj => (hN j hj).trans (by linarith)⟩
    simp only [he, Set.ofPred_forall, Set.ofPred_exists, imp_iff_not_or, Set.ofPred_or]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun j => MeasurableSet.union ?_
        (measurableSet_le (measurable_pi_apply j) measurable_const)
    by_cases h : N ≤ j <;> simp [h]
  exact hanti.inter hbot

/-- The source formula for hasDeterminantalFactorialCorrelation_interval follows
from detrended_ordered_clock_mixed_measurable after evaluating the ensemble
at the given clock and grouping the coordinates into pairs. -/
theorem detrended_ordered_clock_interval_source (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
    (μ : Measure (PathLaws.LastPassage.AiryIntervalSource s))
    (hμ : μ.map (fun L j => L.val j s) = (P : Measure (ℕ → ℝ)))
    (n : ℕ) (f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ L, PathLaws.LastPassage.AiryLinePointObservables.sumDistinctPoints
      ({s} : Finset ℝ) (2 * n) L.val (fun x => f (fun i => (x (finProdFinEquiv i)).2)) ∂μ) =
      ∫⁻ p : Fin n → ℝ × ℝ,
        f (fun i => if i.1 = 0 then (p i.2).1 else (p i.2).2) *
        ENNReal.ofReal ((pairedKernelMatrix (fun j => (p j).1) (fun j => (p j).2)
          (physicalAirySpectralKernel 0)).det)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ).prod volume) := by
  classical
  let v (L : PathLaws.LastPassage.AiryIntervalSource s) (j : ℕ) := L.val j s
  have hv : Measurable v := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply j).comp measurable_subtypeVal)
  have hord : ∀ᵐ x ∂(P : Measure (ℕ → ℝ)), StrictAnti x ∧ Tendsto x atTop atBot := by
    rw [← hμ]
    exact (ae_map_iff hv.aemeasurable measurableSet_ranked_clock_good).mpr
      (ae_of_all _ fun L => L.property)
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Fin n => ℝ) finProdFinEquiv.symm
  let g (x : Fin (2 * n) → ℝ) := f (E x)
  have hg : Measurable g := hf.comp E.measurable
  have hE (x : Fin (2 * n) → ℝ) (i : Fin 2 × Fin n) :
      E x i = x (finProdFinEquiv i) := by
    simpa only [Equiv.symm_apply_apply] using MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin 2 × Fin n => ℝ) finProdFinEquiv.symm x (finProdFinEquiv i)
  let T (x : ℕ → ℝ) := ∑' z : Fin (2 * n) → ℕ, if Function.Injective z then
    g (fun i => x (z i)) else 0
  have hT : Measurable T := by
    apply Measurable.tsum
    intro z
    by_cases hz : Function.Injective z
    · simpa only [ite_eq_left hz, Function.comp_def] using
        hg.comp (Measurable.of_eval fun i => measurable_pi_apply (z i))
    · simp only [ite_eq_right hz, measurable_const]
  -- Singleton-time labels are precisely the ranks of the evaluated clock.
  have heq : (∫⁻ L, PathLaws.LastPassage.AiryLinePointObservables.sumDistinctPoints
      ({s} : Finset ℝ) (2 * n) L.val (fun x => f (fun i => (x (finProdFinEquiv i)).2)) ∂μ) =
      ∫⁻ x, T x ∂(P : Measure (ℕ → ℝ)) := by
    rw [← hμ, lintegral_map hT hv]
    apply lintegral_congr
    intro L
    dsimp only [T, g, v]
    simp_rw [show ∀ x, E x = fun i => x (finProdFinEquiv i) from fun x => funext (hE x)]
    exact singleton_sumDistinctPoints_eq_rank_tsum s (2 * n) L
      (fun x => f (fun i => x (finProdFinEquiv i)))
  rw [heq]
  refine (detrended_ordered_clock_mixed_measurable s P hP hord (2 * n) g hg).trans ?_
  -- Simultaneously reindex determinant rows and columns in the paired coordinates.
  let d (x : Fin 2 × Fin n → ℝ) :=
    ENNReal.ofReal (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i) (x j)).det
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
      (Finset.measurable_prod _ fun i _ => measurable_physicalAiry_entry measurable_const
        (measurable_pi_apply (σ i)) (measurable_pi_apply i))
  let F (x : Fin 2 × Fin n → ℝ) := f x * d x
  have hF : Measurable F := hf.mul hd
  have hp := measurePreserving_pair_coordinates n
  have hπ : MeasurePreserving E (Measure.pi fun _ => (volume : Measure ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin 2 × Fin n => (volume : Measure ℝ))
      finProdFinEquiv.symm
  calc
    _ = ∫⁻ x : Fin (2 * n) → ℝ, F (E x) ∂(Measure.pi fun _ => (volume : Measure ℝ)) := by
      apply lintegral_congr
      intro x
      dsimp only [F, g, d]
      rw [show (Matrix.of fun i j => physicalAirySpectralKernel 0 (E x i) (E x j)).det =
          (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i) (x j)).det by
        simp_rw [hE]
        exact Matrix.det_submatrix_equiv_self finProdFinEquiv
          (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i) (x j))]
    _ = ∫⁻ x, F x ∂(Measure.pi fun _ => (volume : Measure ℝ)) := by
      rw [← lintegral_map hF hπ.measurable, hπ.map_eq]
    _ = _ := by
      rw [← hp.map_eq, lintegral_map hF hp.measurable]
      rfl

/-- The law obtained by intervalConfiguration at the actual detrended clock
has the correlation in hasDeterminantalFactorialCorrelation_interval, with
the one-time restriction of the kernel in Dauvergne–Virág Eq. (3). -/
theorem detrended_ordered_clock_interval_factorial_correlation (s a b : ℝ) (hab : a ≤ b)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
    (μ : Measure (PathLaws.LastPassage.AiryIntervalSource s))
    (hμ : μ.map (fun L j => L.val j s) = (P : Measure (ℕ → ℝ))) :
    HasDeterminantalFactorialCorrelation
      (μ.map (PathLaws.LastPassage.intervalConfiguration s a b hab))
      (physicalAirySpectralKernel 0) := by
  apply PathLaws.LastPassage.hasDeterminantalFactorialCorrelation_interval s a b hab μ
  · intro n
    let y (p : Fin n → ℝ × ℝ) (i : Fin 2 × Fin n) :=
      if i.1 = 0 then (p i.2).1 else (p i.2).2
    have hy : Measurable y := (measurePreserving_pair_coordinates n).measurable
    constructor
    · apply Measurable.aemeasurable
      simp only [pairedKernelMatrix, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
        (Finset.measurable_prod _ fun i _ => measurable_physicalAiry_entry measurable_const
          ((measurable_pi_apply (σ i)).comp hy) ((measurable_pi_apply i).comp hy))
    · apply ae_of_all
      intro p
      let M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
        pairedKernelMatrix (fun j => (p j).1) (fun j => (p j).2) (physicalAirySpectralKernel 0)
      change 0 ≤ M.det
      rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv.symm M]
      simpa only [M, y, pairedKernelMatrix, Matrix.submatrix, physicalAirySpectralKernel,
        physicalAiryProfile, lt_self_iff_false, ite_false, zero_mul, Real.exp_zero,
        one_mul, Matrix.of, Function.comp_apply] using
        (physical_airy_one_time_gram (y p ∘ finProdFinEquiv.symm)).2.2.2
  · exact detrended_ordered_clock_interval_source s P hP μ hμ

/-- The actual singleton law of existsUnique_detrended_ordered_clock_law
induces the interval configuration in Dauvergne–Virág Proposition 5.4.
The ensemble lift is used only to read the ranks at the specified clock. -/
theorem exists_detrended_ordered_clock_interval_configuration (s a b : ℝ) (hab : a ≤ b) :
    ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (μ : Measure (PathLaws.LastPassage.AiryIntervalSource s)),
      (∀ᵐ v ∂(P : Measure (ℕ → ℝ)), StrictAnti v ∧ Tendsto v atTop atBot) ∧
      (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2)))) ∧
      μ.map (fun L j => L.val j s) = (P : Measure (ℕ → ℝ)) ∧
      HasDeterminantalFactorialCorrelation
        (μ.map (PathLaws.LastPassage.intervalConfiguration s a b hab))
        (physicalAirySpectralKernel 0) := by
  obtain ⟨P, ⟨hord, hP⟩, _⟩ := existsUnique_detrended_ordered_clock_law s
  let G : Set (ℕ → ℝ) := {v | StrictAnti v ∧ Tendsto v atTop atBot}
  let Q := (P : Measure (ℕ → ℝ)).comap (Subtype.val : G → ℕ → ℝ)
  let lift (v : G) : PathLaws.LastPassage.AiryIntervalSource s :=
    ⟨fun j => ContinuousMap.const ℝ (v.val j), v.property⟩
  have hlift : Measurable lift := by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun j =>
      (ContinuousMap.continuous_const' (X := ℝ)).measurable.comp
        ((measurable_pi_apply j).comp measurable_subtypeVal)
  let read (L : PathLaws.LastPassage.AiryIntervalSource s) (j : ℕ) := L.val j s
  have hread : Measurable read := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply j).comp measurable_subtypeVal)
  -- Restrict to the full-measure good sequences before lifting the ranks.
  let μ := Q.map lift
  have hμ : μ.map read = (P : Measure (ℕ → ℝ)) := by
    change (Q.map lift).map read = _
    rw [Measure.map_map hread hlift]
    change Q.map Subtype.val = _
    rw [map_comap_subtypeVal measurableSet_ranked_clock_good]
    exact Measure.restrict_eq_self_of_ae_mem (s := G) hord
  exact ⟨P, μ, hord, hP, hμ,
    detrended_ordered_clock_interval_factorial_correlation s a b hab P hP μ hμ⟩

end PathLaws.DL
