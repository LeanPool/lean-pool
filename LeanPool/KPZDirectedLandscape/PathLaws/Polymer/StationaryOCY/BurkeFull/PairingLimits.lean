/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.QuenchedStrips

/-! # Pairing limits -/

@[expose] public section

/-!
# Replacing covariance primitives by half-signs

Z, `eq:sign-kernel-convergence`. The primitives agree outside the
rescaled covariance support and at zero. Boundedness controls the error
on the remaining strip.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF.Pairing

private theorem primitive_half_mass {f : ℝ → ℝ}
    (he : Function.Even f) (hi : Integrable f) (hm : (∫ z, f z) = 1)
    {R : ℝ} (hR : 0 ≤ R) (hs : tsupport f ⊆ Icc (-R) R)
    (u : ℝ) (hu : R < u) : Integrable f ∧ (∫ z in 0..u, f z) = 1 / 2 := by
  refine ⟨hi, ?_⟩
  -- Reflection puts half the total mass on the positive half-line.
  have habs : (fun z => f |z|) = f := by
    funext z
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, he]
  have hhalf : (∫ z in Ioi 0, f z) = 1 / 2 := by
    have hh := integral_comp_abs (f := f)
    rw [habs, hm] at hh
    linarith only [hh]
  -- Truncation beyond the support loses no positive-half-line mass.
  rw [intervalIntegral.integral_of_le (hR.trans hu.le), ← hhalf,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : 0 < z
  · by_cases hzu : z ≤ u
    · rw [indicator_of_mem (show z ∈ Ioc 0 u from ⟨hz, hzu⟩),
        indicator_of_mem (show z ∈ Ioi 0 from hz)]
    · have hzero : f z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact (not_le.mpr (hu.trans (lt_of_not_ge hzu))) (hs hmem).2
      rw [indicator_of_notMem (show z ∉ Ioc 0 u from fun h => hzu h.2),
        indicator_of_mem (show z ∈ Ioi 0 from hz), hzero]
  · rw [indicator_of_notMem (show z ∉ Ioc 0 u from fun h => hz h.1),
      indicator_of_notMem (show z ∉ Ioi 0 from hz)]

/-- The covariance primitive equals the half-sign outside its support;
Z, `eq:sign-kernel-convergence`. -/
theorem primitive_eq_sign_outside (φ : RealMollifier) (ε : Scale) (r : ℝ)
    (hr : 2 * φ.radius * ε.val < |r|) :
    (primitiveε φ ε).val r = primitive0.val r := by
  obtain ⟨_, hce, _, hct, hci, hcm, _⟩ :=
    φ.covariance_properties_provider ⟨ε.val, ε.property.1⟩
  have hR : 0 ≤ 2 * φ.radius * ε.val :=
    mul_nonneg (mul_nonneg (by norm_num) φ.radius_pos.le) ε.property.1.le
  have hp (u : ℝ) (hu : 2 * φ.radius * ε.val < u) :
      (primitiveε φ ε).val u = 1 / 2 :=
    (primitive_half_mass hce hci hcm hR hct u hu).2
  change (primitiveε φ ε).val r = (1 / 2 : ℝ) * Real.sign r
  rcases lt_trichotomy r 0 with hn | hz | hpos
  · have hodd := (φ.covariancePrimitive_properties_provider
      ⟨ε.val, ε.property.1⟩).2.2.1 r
    have hh := hp (-r) (by simpa only [abs_of_neg hn] using hr)
    change (primitiveε φ ε).val (-r) = -(primitiveε φ ε).val r at hodd
    rw [hh] at hodd
    rw [Real.sign_of_neg hn]
    linarith only [hodd]
  · subst r
    rw [abs_zero] at hr
    exact False.elim ((not_lt_of_ge hR) hr)
  · rw [Real.sign_of_pos hpos, mul_one]
    exact hp r (by simpa only [abs_of_pos hpos] using hr)

/-- An identically zero coordinate difference contributes no approximation
error; Z, `eq:sign-kernel-convergence`. -/
theorem primitive_zero (φ : RealMollifier) (ε : Scale) :
    (primitiveε φ ε).val 0 = 0 ∧ primitive0.val 0 = 0 := by
  constructor
  · exact intervalIntegral.integral_same
  · change (1 / 2 : ℝ) * Real.sign 0 = 0
    norm_num

/-- Replacing a bounded primitive by its half-sign costs only the probability
of the covariance-support strip; Z, `eq:sign-kernel-convergence`. -/
theorem primitive_integral_strip_error {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (φ : RealMollifier) (ε : Scale) (R : E → ℝ) (hR : Measurable R) :
    Integrable (fun z => (primitiveε φ ε).val (R z)) μ ∧
    Integrable (fun z => primitive0.val (R z)) μ ∧
    |(∫ z, (primitiveε φ ε).val (R z) ∂μ) -
      ∫ z, primitive0.val (R z) ∂μ| ≤
        (μ {z | |R z| ≤ 2 * φ.radius * ε.val}).toReal := by
  let s := {z : E | |R z| ≤ 2 * φ.radius * ε.val}
  have hs : MeasurableSet s := measurableSet_le hR.norm measurable_const
  have hf : Integrable (fun z => (primitiveε φ ε).val (R z)) μ := Integrable.of_bound
    ((primitiveε φ ε).property.1.comp hR).aestronglyMeasurable (1 / 2)
    (Eventually.of_forall fun z => (primitiveε φ ε).property.2 (R z))
  have hg : Integrable (fun z => primitive0.val (R z)) μ :=
    Integrable.of_bound (primitive0.property.1.comp hR).aestronglyMeasurable
    (1 / 2) (Eventually.of_forall fun z => primitive0.property.2 (R z))
  have hi : Integrable (s.indicator (fun _ : E => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  refine ⟨hf, hg, ?_⟩
  have hb : ∀ z, ‖(primitiveε φ ε).val (R z) - primitive0.val (R z)‖ ≤
      s.indicator (fun _ : E => (1 : ℝ)) z := by
    intro z
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      exact (abs_sub _ _).trans (by linarith only
        [(primitiveε φ ε).property.2 (R z), primitive0.property.2 (R z)])
    · rw [indicator_of_notMem hz,
        primitive_eq_sign_outside φ ε (R z) (lt_of_not_ge hz), sub_self, abs_zero]
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le hi (Eventually.of_forall hb)
  rw [integral_indicator_const _ hs] at hh
  simpa only [smul_eq_mul, mul_one, measureReal_def] using hh

/-- Each nonconstant coordinate pairing has a uniform primitive-to-sign error
bound under a polynomial envelope; Z, `eq:sign-kernel-convergence`. -/
theorem uniform_primitive_error_bound (β : PositiveReal) {n : ℕ}
    (φ : RealMollifier) (k l : Fin (n + 1))
    (i : Fin (n - k.val + 1)) (j : Fin (n - l.val + 1))
    (hij : 0 < i.val ∨ 0 < j.val)
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Model β n,
      (∀ r t, |M.val r t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x y, |x| ≤ R → |y| ≤ R → ∀ (a : ℝ) (ε : Scale),
        Integrable (fun z => (primitiveε φ ε).val (a + jump z.1 i - jump z.2 j))
          ((Q M x k).prod (Q M y l)) ∧
        Integrable (fun z => primitive0.val (a + jump z.1 i - jump z.2 j))
          ((Q M x k).prod (Q M y l)) ∧
        |(∫ z, (primitiveε φ ε).val (a + jump z.1 i - jump z.2 j)
            ∂(Q M x k).prod (Q M y l)) -
          ∫ z, primitive0.val (a + jump z.1 i - jump z.2 j)
            ∂(Q M x k).prod (Q M y l)| ≤
          C * (2 * φ.radius * ε.val) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := uniform_product_Q_strip_bound β k l i j hij A R hA hR
  refine ⟨C, hC, fun M hb x y hx hy a ε => ?_⟩
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have : IsProbabilityMeasure (Q M y l) := (Q_probability M y l).2
  have hm : Measurable
      (fun z : JumpTimes (n - k.val) × JumpTimes (n - l.val) =>
        a + jump z.1 i - jump z.2 j) :=
    (measurable_const.add ((measurable_jump i).comp measurable_fst)).sub
      ((measurable_jump j).comp measurable_snd)
  obtain ⟨hf, hg, herr⟩ :=
    primitive_integral_strip_error ((Q M x k).prod (Q M y l)) φ ε _ hm
  refine ⟨hf, hg, herr.trans ?_⟩
  exact hc M hb x y hx hy a (2 * φ.radius * ε.val)
    (mul_nonneg (mul_nonneg (by norm_num) φ.radius_pos.le) ε.property.1.le)

/-- The scale carrier tends to zero along the approved smoothing filter;
Z, `eq:mollification`. -/
theorem smoothing_scale_tendsto_zero :
    Tendsto (fun ε : Scale => ε.val) smoothingLimit (𝓝 (0 : ℝ)) :=
  (show Tendsto (fun ε : Scale => ε.val) smoothingLimit (𝓝[>] (0 : ℝ)) from
    Filter.tendsto_comap).mono_right nhdsWithin_le_nhds

/-- Nonconstant-coordinate primitive pairings converge uniformly over any
family of bounded starts; Z, `eq:sign-kernel-convergence`. -/
theorem primitive_uniform_limit {β : PositiveReal} {n : ℕ}
    (M : Model β n) (φ : RealMollifier) (k l : Fin (n + 1))
    (i : Fin (n - k.val + 1)) (j : Fin (n - l.val + 1))
    (hij : 0 < i.val ∨ 0 < j.val)
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (hb : ∀ r t, |M.val r t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (s : Set ℝ) (x y a : ℝ → ℝ)
    (hx : ∀ u ∈ s, |x u| ≤ R) (hy : ∀ u ∈ s, |y u| ≤ R) :
    (∀ (ε : Scale) u, u ∈ s →
      Integrable (fun z => (primitiveε φ ε).val (a u + jump z.1 i - jump z.2 j))
        ((Q M (x u) k).prod (Q M (y u) l)) ∧
      Integrable (fun z => primitive0.val (a u + jump z.1 i - jump z.2 j))
        ((Q M (x u) k).prod (Q M (y u) l))) ∧
    TendstoUniformlyOn
      (fun ε u => ∫ z,
        (primitiveε φ ε).val (a u + jump z.1 i - jump z.2 j)
          ∂(Q M (x u) k).prod (Q M (y u) l))
      (fun u => ∫ z,
        primitive0.val (a u + jump z.1 i - jump z.2 j)
          ∂(Q M (x u) k).prod (Q M (y u) l)) smoothingLimit s := by
  obtain ⟨C, _, hc⟩ := uniform_primitive_error_bound β φ k l i j hij A R hA hR
  refine ⟨fun ε u hu => ?_, ?_⟩
  · have hh := hc M hb (x u) (y u) (hx u hu) (hy u hu) (a u) ε
    exact ⟨hh.1, hh.2.1⟩
  · have ht : Tendsto (fun ε : Scale => C * (2 * φ.radius * ε.val) ^ (1 / 2 : ℝ))
      smoothingLimit (𝓝 0) := by
      have hh := ((smoothing_scale_tendsto_zero.const_mul (2 * φ.radius)).rpow_const
        (Or.inr (by norm_num : 0 ≤ (1 / 2 : ℝ)))).const_mul C
      simpa only [mul_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hh
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with ε hε u hu
    rw [Real.dist_eq, abs_sub_comm]
    exact (hc M hb (x u) (y u) (hx u hu) (hy u hu) (a u) ε).2.2.trans_lt hε

/-- Compact-uniform density convergence controls covariance kernels even
when their bounded primitive varies with the approximation;
Z, `eq:quenched-TV-convergence`, `eq:sign-kernel-convergence`. -/
theorem kernel_measure_change_bound {β : PositiveReal} {n : ℕ}
    (M : ℕ → Model β n) (M₀ : Model β n)
    (hconv : Tendsto (fun r => (M r).val) atTop (𝓝 M₀.val))
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ r i t, |(M r).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |M₀.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (S T : TopologicalSpace.Compacts ℝ) (k : Fin (n + 1)) (ψ : ℕ → Primitive) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ r x, x ∈ S → ∀ y, y ∈ T →
      |K (M r) (ψ r) k x y - K M₀ (ψ r) k x y| ≤ e r := by
  let hAn := zero_le_one.trans hA
  let d r γ := densityOn (M r) A hAn (hb r) T k γ - densityOn M₀ A hAn hb₀ T k γ
  let d' r γ := densityOn (M r) A hAn (hb r) S 0 γ - densityOn M₀ A hAn hb₀ S 0 γ
  let p := fun (W : Model β n) (x : ℝ) (i : Fin (n + 1)) (γ : JumpTimes (n - i.val)) =>
    normalization β (n - i.val) * weight β W.val x i γ / Z W x i
  let C : ℝ := 2 * (n - k.val : ℕ) + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hd := compact_uniform_density_convergence M M₀ hconv A hA hb hb₀ T k
  have hd' := compact_uniform_density_convergence M M₀ hconv A hA hb hb₀ S 0
  have ht : Tendsto (fun r => ∫ γ, ‖d r γ‖ ∂reference β (n - k.val))
      atTop (𝓝 0) := hd.2
  have ht' : Tendsto (fun r => ∫ γ, ‖d' r γ‖ ∂reference β n)
      atTop (𝓝 0) := hd'.2
  refine ⟨fun r => C * ((∫ γ, ‖d r γ‖ ∂reference β (n - k.val)) +
      ∫ γ, ‖d' r γ‖ ∂reference β n), ?_, ?_⟩
  · have ht'' := (ht.add ht').const_mul C
    rw [zero_add, mul_zero] at ht''
    exact ht''
  · intro r x hx y hy
    rw [(kernel_spec (M r) (ψ r) k x y).2, (kernel_spec M₀ (ψ r) k x y).2,
      (integral_Q_prod (M r) (M r) y x k 0 _ (kernel_spec (M r) (ψ r) k x y).1).2,
      (integral_Q_prod M₀ M₀ y x k 0 _ (kernel_spec M₀ (ψ r) k x y).1).2]
    have ht := StationaryOneLevel.bounded_pairing_tv_provider
      (reference β (n - k.val)) (reference β n)
      (p M₀ y k) (p (M r) y k) (p M₀ x 0) (p (M r) x 0)
      (Q_is_probability_density M₀ y k) (Q_is_probability_density (M r) y k)
      (Q_is_probability_density M₀ x 0) (Q_is_probability_density (M r) x 0)
      (pairingIntegrand (ψ r).val k x y) (pairing_measurable (ψ r) k x y)
      C (pairing_bound (ψ r) k x y)
    apply ht.2.2.2.2.trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact add_le_add
      (integral_density_error_le_profile_error (M r) M₀ A hAn (hb r) hb₀ T k ⟨y, hy⟩).2.2
      (integral_density_error_le_profile_error (M r) M₀ A hAn (hb r) hb₀ S 0 ⟨x, hx⟩).2.2

private theorem coordinate_limit {β : PositiveReal} {n : ℕ}
    (M : Model β n) (φ : RealMollifier) (k : Fin (n + 1))
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (hb : ∀ r t, |M.val r t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (s : Set ℝ) (x y : ℝ → ℝ)
    (hx : ∀ u ∈ s, |x u| ≤ R) (hy : ∀ u ∈ s, |y u| ≤ R)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ u ∈ s, x u = y u ∨ δ ≤ |y u - x u|)
    (i : Fin (n - k.val + 1)) (j : Fin (n + 1)) :
    (∀ (ε : Scale) u,
      Integrable (fun z => (primitiveε φ ε).val (y u + jump z.1 i - x u - jump z.2 j))
        ((Q M (y u) k).prod (Q M (x u) 0)) ∧
      Integrable (fun z => primitive0.val (y u + jump z.1 i - x u - jump z.2 j))
        ((Q M (y u) k).prod (Q M (x u) 0))) ∧
    TendstoUniformlyOn
      (fun ε u => ∫ z, (primitiveε φ ε).val (y u + jump z.1 i - x u - jump z.2 j)
        ∂(Q M (y u) k).prod (Q M (x u) 0))
      (fun u => ∫ z, primitive0.val (y u + jump z.1 i - x u - jump z.2 j)
        ∂(Q M (y u) k).prod (Q M (x u) 0)) smoothingLimit s := by
  refine ⟨fun ε u => ⟨coordinate_integrable M (primitiveε φ ε) k (x u) (y u) i j,
    coordinate_integrable M primitive0 k (x u) (y u) i j⟩, ?_⟩
  by_cases hij : 0 < i.val ∨ 0 < j.val
  · have ht := (primitive_uniform_limit M φ k 0 i j hij A R hA hR hb s y x
      (fun u => y u - x u) hy hx).2
    have he (ψ : Primitive) (u : ℝ) :
        (∫ z : JumpTimes (n - k.val) × JumpTimes n,
          ψ.val (y u - x u + jump z.1 i - jump z.2 j)
          ∂(Q M (y u) k).prod (Q M (x u) 0)) =
        ∫ z : JumpTimes (n - k.val) × JumpTimes n,
          ψ.val (y u + jump z.1 i - x u - jump z.2 j)
          ∂(Q M (y u) k).prod (Q M (x u) 0) := by
      apply integral_congr_ae
      filter_upwards with z
      exact congrArg ψ.val (show y u - x u + jump z.1 i - jump z.2 j =
        y u + jump z.1 i - x u - jump z.2 j by ring)
    exact (ht.congr (Eventually.of_forall fun ε _ _ => he (primitiveε φ ε) _)).congr_right
      fun _ _ => he primitive0 _
  · have hi : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst i
    subst j
    have ht := smoothing_scale_tendsto_zero.const_mul (2 * φ.radius)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    filter_upwards [ht.eventually (gt_mem_nhds (by simpa only [mul_zero] using hδ))]
      with ε hε u hu
    have : IsProbabilityMeasure (Q M (y u) k) := (Q_probability M (y u) k).2
    have : @IsProbabilityMeasure (JumpTimes n) _ (Q M (x u) 0) :=
      (Q_probability M (x u) 0).2
    have : @IsProbabilityMeasure (JumpTimes (n - k.val) × JumpTimes n) _
        ((Q M (y u) k).prod (Q M (x u) 0)) :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
        (Q_probability M (y u) k).2 (Q_probability M (x u) 0).2
    have he : (primitiveε φ ε).val (y u - x u) = primitive0.val (y u - x u) := by
      rcases hgap u hu with he | he
      · rw [he, sub_self, (primitive_zero φ ε).1, (primitive_zero φ ε).2]
      · exact primitive_eq_sign_outside φ ε _ (hε.trans_le he)
    change dist (∫ z : JumpTimes (n - k.val) × JumpTimes n,
        primitive0.val (y u + jump z.1 0 - x u - jump z.2 0)
        ∂(Q M (y u) k).prod (Q M (x u) 0))
      (∫ z : JumpTimes (n - k.val) × JumpTimes n,
        (primitiveε φ ε).val (y u + jump z.1 0 - x u - jump z.2 0)
        ∂(Q M (y u) k).prod (Q M (x u) 0)) < η
    simpa only [jump_zero, add_zero, sub_zero, integral_const, probReal_univ, one_smul,
      he, dist_self] using hη

private theorem anchor_limit {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (φ : RealMollifier) (k : Fin (n.val + 1))
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (hb : ∀ r t, |M.val r t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (s : Set ℝ) (x y : ℝ → ℝ)
    (hx : ∀ u ∈ s, |x u| ≤ R) (hy : ∀ u ∈ s, |y u| ≤ R) :
    (∀ (ε : Scale) u,
      Integrable (fun z : JumpTimes (n.val - k.val) × JumpTimes n.val =>
        (primitiveε φ ε).val (x u + jump z.2 (Fin.last n.val)))
        ((Q M (y u) k).prod (Q M (x u) 0)) ∧
      Integrable (fun z : JumpTimes (n.val - k.val) × JumpTimes n.val =>
        primitive0.val (x u + jump z.2 (Fin.last n.val)))
        ((Q M (y u) k).prod (Q M (x u) 0))) ∧
    TendstoUniformlyOn
      (fun ε u => ∫ z : JumpTimes (n.val - k.val) × JumpTimes n.val,
        (primitiveε φ ε).val (x u + jump z.2 (Fin.last n.val))
        ∂(Q M (y u) k).prod (Q M (x u) 0))
      (fun u => ∫ z : JumpTimes (n.val - k.val) × JumpTimes n.val,
        primitive0.val (x u + jump z.2 (Fin.last n.val))
        ∂(Q M (y u) k).prod (Q M (x u) 0)) smoothingLimit s := by
  refine ⟨fun ε u => ⟨(kernel_expansion M (primitiveε φ ε) k (x u) (y u)).2.1,
    (kernel_expansion M primitive0 k (x u) (y u)).2.1⟩, ?_⟩
  -- Oddness turns the anchored term into a nonconstant coordinate difference.
  have ht := (primitive_uniform_limit M φ k 0 0 (Fin.last n.val)
    (Or.inr n.pos) A R hA hR hb s y x (fun u => -x u) hy hx).2.neg
  have he (ψ : Primitive) (ho : Function.Odd ψ.val) (u : ℝ) :
      -(∫ z : JumpTimes (n.val - k.val) × JumpTimes n.val,
        ψ.val (-x u + jump z.1 0 - jump z.2 (Fin.last n.val))
        ∂(Q M (y u) k).prod (Q M (x u) 0)) =
      ∫ z : JumpTimes (n.val - k.val) × JumpTimes n.val,
        ψ.val (x u + jump z.2 (Fin.last n.val))
        ∂(Q M (y u) k).prod (Q M (x u) 0) := by
    let μ : Measure (JumpTimes (n.val - k.val) × JumpTimes n.val) :=
      (Q M (y u) k).prod (Q M (x u) 0)
    change -(∫ z : JumpTimes (n.val - k.val) × JumpTimes n.val,
      ψ.val (-x u + jump z.1 0 - jump z.2 (Fin.last n.val)) ∂μ) =
      ∫ z, ψ.val (x u + jump z.2 (Fin.last n.val)) ∂μ
    calc
      _ = ∫ z : JumpTimes (n.val - k.val) × JumpTimes n.val,
          -(ψ.val (-x u + jump z.1 0 - jump z.2 (Fin.last n.val))) ∂μ :=
        (integral_neg _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [jump_zero, add_zero,
          show -x u - jump z.2 (Fin.last n.val) = -(x u + jump z.2 (Fin.last n.val)) by ring,
          ho, neg_neg]
  have hε (ε : Scale) : Function.Odd (primitiveε φ ε).val :=
    (φ.covariancePrimitive_properties_provider ⟨ε.val, ε.property.1⟩).2.2.1
  have hzero : Function.Odd primitive0.val := by
    intro r
    change (1 / 2 : ℝ) * Real.sign (-r) = -((1 / 2 : ℝ) * Real.sign r)
    rw [Real.sign_neg, mul_neg]
  exact (ht.congr (Eventually.of_forall fun ε _ _ => he _ (hε ε) _)).congr_right
    fun _ _ => he _ hzero _

/-- The complete covariance sum converges under a fixed quenched law,
including deterministic coordinate pairs and the anchor;
Z, `eq:sign-kernel-convergence`. -/
theorem fixed_kernel_limit {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (φ : RealMollifier) (k : Fin (n.val + 1))
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (hb : ∀ r t, |M.val r t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (s : Set ℝ) (x y : ℝ → ℝ)
    (hx : ∀ u ∈ s, |x u| ≤ R) (hy : ∀ u ∈ s, |y u| ≤ R)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ u ∈ s, x u = y u ∨ δ ≤ |y u - x u|) :
    TendstoUniformlyOn
      (fun ε u => K M (primitiveε φ ε) k (x u) (y u))
      (fun u => K0 M k (x u) (y u)) smoothingLimit s := by
  let E := fun (ψ : Primitive) (u : ℝ)
      (i : Fin (n.val - k.val + 1)) (j : Fin (n.val + 1)) =>
    ∫ z, ψ.val (y u + jump z.1 i - x u - jump z.2 j)
      ∂(Q M (y u) k).prod (Q M (x u) 0)
  let b := fun ψ u (j : Fin (n.val - k.val)) =>
    E ψ u j.succ ⟨k.val + j.val + 1, by omega⟩ -
    E ψ u j.castSucc ⟨k.val + j.val + 1, by omega⟩ -
    E ψ u j.succ ⟨k.val + j.val, by omega⟩ +
    E ψ u j.castSucc ⟨k.val + j.val, by omega⟩
  have hc (i) (j) := (coordinate_limit M φ k A R hA hR hb s x y hx hy δ hδ hgap i j).2
  have hb' (j : Fin (n.val - k.val)) :
      TendstoUniformlyOn (fun ε u => b (primitiveε φ ε) u j)
        (fun u => b primitive0 u j) smoothingLimit s :=
    (((hc j.succ _).sub (hc j.castSucc _)).sub (hc j.succ _)).add (hc j.castSucc _)
  have hs (t : Finset (Fin (n.val - k.val))) :
      TendstoUniformlyOn (fun ε u => ∑ j ∈ t, b (primitiveε φ ε) u j)
        (fun u => ∑ j ∈ t, b primitive0 u j) smoothingLimit s := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (tendsto_const_nhds : Tendsto (fun _ : Scale => (0 : ℝ))
        smoothingLimit (𝓝 0)).tendstoUniformlyOn_const s
    | @insert j t hj ht =>
      simp only [Finset.sum_insert hj]
      exact (hb' j).add ht
  have ht := ((hs Finset.univ).add (hc (Fin.last _) (Fin.last _))).add
    (anchor_limit M φ k A R hA hR hb s x y hx hy).2
  have he (ψ : Primitive) (u : ℝ) : K M ψ k (x u) (y u) =
      (∑ j, b ψ u j) + E ψ u (Fin.last _) (Fin.last _) +
      ∫ z : JumpTimes (n.val - k.val) × JumpTimes n.val,
        ψ.val (x u + jump z.2 (Fin.last n.val))
        ∂(Q M (y u) k).prod (Q M (x u) 0) :=
    (kernel_expansion M ψ k (x u) (y u)).2.2
  exact (ht.congr (Eventually.of_forall fun ε u _ => (he (primitiveε φ ε) u).symm)).congr_right
    fun u _ => (he primitive0 u).symm

/-- The smoothing filter admits sequential tests of uniform convergence;
Z, `eq:mollification`. -/
theorem smoothing_countably_generated : smoothingLimit.IsCountablyGenerated := by
  unfold smoothingLimit
  infer_instance

/-- The full mollified kernel converges uniformly along bounded spatial
families, on or uniformly away from the spatial diagonal;
Z, `lem:covariance-kernel-limit`, `eq:quenched-TV-convergence`. -/
theorem kernel_uniform_limit {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (k : Fin (n.val + 1))
    (s : Set ℝ) (x y : ℝ → ℝ) (S T : TopologicalSpace.Compacts ℝ)
    (hx : ∀ u ∈ s, x u ∈ S) (hy : ∀ u ∈ s, y u ∈ T)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ u ∈ s, x u = y u ∨ δ ≤ |y u - x u|) :
    TendstoUniformlyOn (fun ε u => Kε M φ ε k (x u) (y u))
      (fun u => K0 M.val k (x u) (y u)) smoothingLimit s := by
  have : smoothingLimit.IsCountablyGenerated := smoothing_countably_generated
  let B := (polynomialBrownianEnvelope
    ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hb := polynomial_bound M
  obtain ⟨D, hD, hd⟩ := mollified_models_polynomial_bound (β := β)
    M.val.val B hB hb φ.toFun (mollifier_domain φ)
  let A := D + B
  have hA : 1 ≤ A := hD.trans (le_add_of_nonneg_right hB)
  have hb₀ (i) (t) : |M.val.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)) :=
    (hb i t).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (zero_le_one.trans hD)) (by positivity))
  have hbε (ε : Scale) (i) (t) :
      |(smoothedModel M φ ε).val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)) :=
    ((hd ⟨ε.val, ε.property.1.le⟩ ε.property.2).1 i t).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
  obtain ⟨R, hR, hST⟩ := (S.isCompact.union T.isCompact).isBounded.subset_closedBall_lt
    0 (0 : ℝ)
  have hxr (u) (hu : u ∈ s) : |x u| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hST (Or.inl (hx u hu))
  have hyr (u) (hu : u ∈ s) : |y u| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hST (Or.inr (hy u hu))
  have hf := fixed_kernel_limit M.val φ k A R hA hR.le hb₀ s x y hxr hyr δ hδ hgap
  -- The accepted compact-density result treats arbitrary sequences of scales.
  apply tendstoUniformlyOn_iff_seq_tendstoUniformlyOn.mpr
  intro ε hε
  have hv : Tendsto (fun r => (⟨(ε r).val, (ε r).property.1.le⟩ : ℝ≥0))
      atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    exact smoothing_scale_tendsto_zero.comp hε
  have henv : Tendsto (fun r => (smoothedModel M φ (ε r)).val) atTop (𝓝 M.val.val) :=
    (tendsto_mollifiedEnvironment M.val.val M.property.1 φ.toFun
      (mollifier_domain φ)).comp hv
  obtain ⟨e, he, hbound⟩ := kernel_measure_change_bound (fun r => smoothedModel M φ (ε r))
    M.val henv A hA (fun r => hbε (ε r)) hb₀ S T k (fun r => primitiveε φ (ε r))
  have ht := hf.seq_tendstoUniformlyOn ε hε
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  filter_upwards [he.eventually (gt_mem_nhds hhalf),
    Metric.tendstoUniformlyOn_iff.mp ht (η / 2) hhalf] with r hr hfixed u hu
  rw [Real.dist_eq, abs_sub_comm]
  have hfixed' : |K M.val (primitiveε φ (ε r)) k (x u) (y u) -
      K0 M.val k (x u) (y u)| < η / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hfixed u hu
  calc
    _ ≤ |Kε M φ (ε r) k (x u) (y u) -
          K M.val (primitiveε φ (ε r)) k (x u) (y u)| +
        |K M.val (primitiveε φ (ε r)) k (x u) (y u) - K0 M.val k (x u) (y u)| :=
      abs_sub_le _ _ _
    _ ≤ e r + |K M.val (primitiveε φ (ε r)) k (x u) (y u) -
        K0 M.val k (x u) (y u)| :=
      add_le_add (hbound r (x u) (hx u hu) (y u) (hy u hu)) le_rfl
    _ < η := by linarith only [hr, hfixed']

end PathLaws.StationaryOCY.BF.Pairing
