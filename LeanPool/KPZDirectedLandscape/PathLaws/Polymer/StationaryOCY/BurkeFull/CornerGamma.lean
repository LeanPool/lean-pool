/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerNoise
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.FirstJumpDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ScalarLawsAux

/-! # Corner gamma -/

@[expose] public section

/-!
# The full corner Gamma identity

Z, `eq:global-Gamma-Stein`. The diagonal and noise contractions are combined
before removing mollification. Compact support controls the weighted terms,
and an additional horizontal cutoff treats the empty mesh.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Gamma

private theorem measurable_F_at {β : PositiveReal} {n : ℕ}
    (u : ℝ) (k : Fin (n + 1)) :
    Measurable (fun M : Model β n => F M u k) :=
  (measurable_Z_F k).2.comp (measurable_id.prodMk measurable_const)

private theorem measurable_G_at {β : PositiveReal} {n : ℕ}
    (u : ℝ) (k : Fin n) :
    Measurable (fun M : Model β n => G M u k) := by
  exact ((measurable_Z_F k.succ).1.comp
    (measurable_id.prodMk measurable_const)).div
      ((measurable_Z_F k.castSucc).1.comp
        (measurable_id.prodMk measurable_const))

private theorem measurable_horizontal {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) (k : Fin (n.val + 1)) (s : horizontalInterval x k) :
    Measurable (fun M : Model β n.val => horizontal M x k s) := by
  unfold horizontal horizontalAlong
  split_ifs
  · exact (measurable_F_at _ _).sub (measurable_F_at _ _)
  · exact (measurable_F_at _ _).sub (measurable_F_at _ _)
  · exact (measurable_F_at _ _).sub (measurable_F_at _ _)

/-- Every finite collection of upper and corner variables is measurable;
Z, `eq:corner-vertices`. -/
theorem measurable_corner {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1))
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (ℓ : Fin q → Fin n.val) (a : Fin (m + 1) → ℝ) :
    Measurable (fun M : Model β n.val => C M x k s t ℓ a) := by
  have hU : Measurable (fun M : Model β n.val => U M x k s t ℓ) := by
    apply Measurable.of_eval
    intro j
    refine Fin.addCases (fun r => ?_) (fun r => ?_) j
    · simp only [U, Fin.append_left]
      exact measurable_sub.comp
        ((measurable_horizontal x (k r) (t r)).prodMk
          (measurable_horizontal x (k r) (s r)))
    · simpa only [U, Fin.append_right] using
        (measurable_G_at (β := β) (x.val (ℓ r)) (ℓ r))
  have hX : Measurable (fun M : Model β n.val => X M a) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_F_at (a j.succ) 0).sub (measurable_F_at (a j.castSucc) 0)
  exact (hU.prodMk hX).prodMk (measurable_G_at (x.val 0) 0)

/-- Compact support bounds the whole Gamma Stein integrand, so its
integrability requires no positive moment of the partition function;
Z, `eq:combined-contraction`, `eq:global-Gamma-Stein`. -/
theorem integrable_corner_gamma {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1))
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (ℓ : Fin q → Fin n.val) (a : Fin (m + 1) → ℝ)
    (f : FullCornerTest p q m) :
    Integrable (fun M =>
      G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) *
          f.val (C M x k s t ℓ a)) P := by
  -- Both weighted terms have compact support on the test-coordinate space.
  have hv : Continuous (verticalPartial f) :=
    (f.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hvs : HasCompactSupport (verticalPartial f) :=
    f.property.2.1.fderiv_apply ℝ ((0, 0), 1)
  let g := fun z : (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ) =>
    z.2 * verticalPartial f z + (β.val⁻¹ - z.2 / β.val ^ 2) * f.val z
  have hg : Continuous g :=
    (continuous_snd.mul hv).add
      ((continuous_const.sub (continuous_snd.div_const _)).mul f.property.1.continuous)
  have hgs : HasCompactSupport g := hvs.mul_left.add f.property.2.1.mul_left
  obtain ⟨D, hD⟩ := hgs.exists_bound_of_continuous hg
  exact (integrable_const D).mono'
    (hg.measurable.comp (measurable_corner x k s t ℓ a)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun M => hD (C M x k s t ℓ a))

end PathLaws.StationaryOCY.BF.Gamma

namespace PathLaws.StationaryOCY.BF

open Filter CornerGaussian Gamma

private theorem corner_gamma_empty_of_one {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (x : DownRightPath n) {p q : ℕ} (k : Fin p → Fin (n.val + 1))
    (s t : (r : Fin p) → horizontalInterval x (k r)) (ℓ : Fin q → Fin n.val)
    (a : Fin 1 → ℝ) (f : FullCornerTest p q 0)
    (hone : ∀ (b : Fin 2 → ℝ), StrictMono b → b 0 = x.val 0 → ∀ F : FullCornerTest p q 1,
      Integrable (fun M => G M (x.val 0) 0 * verticalPartial F (C M x k s t ℓ b) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * F.val (C M x k s t ℓ b)) P ∧
      (∫ M, G M (x.val 0) 0 * verticalPartial F (C M x k s t ℓ b) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * F.val (C M x k s t ℓ b) ∂P) = 0) :
    Integrable (fun M => G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
      (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * f.val (C M x k s t ℓ a)) P ∧
    (∫ M, G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
      (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * f.val (C M x k s t ℓ a) ∂P) = 0 := by
  -- Introduce one horizontal increment and remove its compact cutoff.
  obtain ⟨χ, hχ, hsχ, _, hbχ, hχone⟩ := exists_compact_c1_cutoff
    (isCompact_closedBall (0 : ℝ) 1) isOpen_univ (subset_univ _)
  let χn := fun n : ℕ => fun z : ℝ => χ ((1 / ((n : ℝ) + 1)) * z)
  have hχn n : ContDiff ℝ 1 (χn n) := hχ.comp (contDiff_const.mul contDiff_id)
  have hsχn n : HasCompactSupport (χn n) := hsχ.comp_homeomorph
    (Homeomorph.mulLeft₀ (1 / ((n : ℝ) + 1)) (by positivity))
  let fn := fun n => liftEmpty f (χn n) (hχn n) (hsχn n)
  let b : Fin 2 → ℝ := ![x.val 0, x.val 0 + 1]
  have hb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr (fun i => by fin_cases i; simp [b])
  have hn n := hone b hb rfl (fn n)
  let g := fun M : Model β n.val => G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
    (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * f.val (C M x k s t ℓ a)
  have hi : Integrable g P := integrable_corner_gamma P x k s t ℓ a f
  have he N (M : Model β n.val) :
      G M (x.val 0) 0 * verticalPartial (fn N) (C M x k s t ℓ b) +
      (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * (fn N).val (C M x k s t ℓ b) =
      g M * χn N (X M b 0) := by
    rw [liftEmpty_vertical]
    have hzero : X M a = 0 := Subsingleton.elim _ _
    simp only [fn, liftEmpty, C, hzero, g]
    ring
  have hlim M : Tendsto (fun n => g M * χn n (X M b 0)) atTop (𝓝 (g M)) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
      (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    have hz := hχ.continuous.continuousAt.tendsto.comp (ht.mul_const (X M b 0))
    have hzero : χ 0 = 1 := hχone 0 (by simp)
    simpa only [χn, Function.comp_def, zero_mul, hzero, mul_one] using hz.const_mul (g M)
  have ht := tendsto_integral_filter_of_dominated_convergence (fun M => ‖g M‖)
    (Eventually.of_forall fun n => ((hn n).1.congr (Eventually.of_forall (he
      n))).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun M => by
      rw [norm_mul, Real.norm_eq_abs (χn n _), abs_of_nonneg (hbχ _).1]
      exact (mul_le_mul_of_nonneg_left (hbχ _).2 (norm_nonneg _)).trans_eq (mul_one _))
    hi.norm (Eventually.of_forall hlim)
  have hz n : (∫ M, g M * χn n (X M b 0) ∂P) = 0 :=
    (integral_congr_ae (Eventually.of_forall (he n))).symm.trans (hn n).2
  exact ⟨hi, tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hz n).symm))⟩

private theorem neBot_smoothingLimit : NeBot smoothingLimit := by
  unfold smoothingLimit
  apply (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr hr1
  exact ⟨⟨r, hr, hr1.le⟩, rfl⟩

/-- Integrals of a finite family whose pointwise sum is a combination of `V` and `H`. -/
private theorem sum_integral_eq_combination {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ν : Measure Ω} {T : ι → Ω → ℝ} {V H : Ω → ℝ} (hT : ∀ j, Integrable (T j) ν)
    (hV : Integrable V ν) (hH : Integrable H ν) {c d : ℝ}
    (h : ∀ M, ∑ j, T j M = c * V M + d * H M) :
    ∑ j, ∫ M, T j M ∂ν = c * (∫ M, V M ∂ν) + d * ∫ M, H M ∂ν := by
  rw [← integral_finsetSum _ (fun j _ => hT j), integral_congr_ae (Eventually.of_forall h),
    integral_add (hV.const_mul _) (hH.const_mul _), integral_const_mul, integral_const_mul]

/-- The two contractions add up to the integrated Gamma Stein identity. -/
private theorem integral_gamma_combination {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {V A r : Ω → ℝ} (hV : Integrable V ν) (hA : Integrable A ν)
    (hR : Integrable (fun M => r M * A M) ν) {b h : ℝ} (hb : b ≠ 0)
    (hc : -(b / 2) * (∫ M, V M ∂ν) + (1 / 2) * h + (-(b / 2) * (∫ M, V M ∂ν) - (1 / 2) * h) =
      ∫ M, (1 - r M / b) * A M ∂ν) :
    ∫ M, V M + (b⁻¹ * A M - r M * A M / b ^ 2) ∂ν = 0 := by
  have hvalue : (∫ M, (1 - r M / b) * A M ∂ν) =
      (∫ M, A M ∂ν) - (∫ M, r M * A M ∂ν) / b := by
    simp_rw [sub_mul, one_mul, div_mul_eq_mul_div]
    rw [integral_sub hA (hR.div_const _), integral_div]
  rw [hvalue] at hc
  have hcancel : (∫ M, V M ∂ν) +
      (b⁻¹ * (∫ M, A M ∂ν) - (∫ M, r M * A M ∂ν) / b ^ 2) = 0 := by
    field_simp at hc ⊢
    nlinarith only [hc]
  have hsub : (∫ M, b⁻¹ * A M - r M * A M / b ^ 2 ∂ν) =
      b⁻¹ * (∫ M, A M ∂ν) - (∫ M, r M * A M ∂ν) / b ^ 2 := by
    rw [integral_sub (hA.const_mul b⁻¹) (hR.div_const (b ^ 2)), integral_const_mul, integral_div]
  exact (integral_add hV ((hA.const_mul b⁻¹).sub (hR.div_const (b ^ 2)))).trans
    ((congrArg (fun u => (∫ M, V M ∂ν) + u) hsub).trans hcancel)

/-- The full corner Gamma identity follows by adding the diagonal and noise
contractions before removing mollification; Z, `eq:corner-diagonal-identity`
through `eq:first-jump-derivative`, and the empty-mesh cutoff in
`eq:global-Gamma-Stein`. Dependencies are produced by IDENTITY and REMOVE. -/
theorem corner_gamma_stein_of_deps (hidentity : ∀ {β : PositiveReal} {n : ℕ+} (P : Measure
    (PolyModel β n.val)) [IsProbabilityMeasure P] (_hB : ∀ i, IsTwoSidedBrownianReal (fun M =>
    M.val.val i) P) (_hind : iIndepFun (fun i M => M.val.val i) P) (φ : RealMollifier) {m : ℕ}
    (_hm : 0 < m) (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1)) (f : BoundedGradientTest m), (∀ x,
    Integrable (fun M => f.val (Fvec M y k) * F M.val x 0) P) ∧ Continuous (fun x => ∫ M, f.val
    (Fvec M y k) * F M.val x 0 ∂P) ∧ (∀ x, (∀ j, k j = 0 → x ≠ y j) → (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      HasDerivAt (fun u => ∫ M, f.val (Fvec M y k) * F M.val u 0 ∂P) (∑ j, ∫ M,
          testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P) x) ∧
    (∀ x, (∀ ε : Scale, Integrable (fun M =>
        f.val (Fvecε M φ ε y k) * deriv (fun u => Fε M φ ε u 0) x) P) ∧
      (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      Filter.Tendsto (fun ε => ∫ M, f.val (Fvecε M φ ε y k) * deriv (fun u => Fε M φ ε u 0) x ∂P)
        smoothingLimit (𝓝 (∑ j, ∫ M, testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P))))
    (hnoise : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m) (x : ℝ),
    Integrable (fun M => noiseε M φ ε 0 x * f.val (Fvecε M φ ε y k)) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvecε M φ ε y k) * (if k j = 0 then Jε M φ ε x (y j) else 0)) P) ∧
    (∫ M, noiseε M φ ε 0 x * f.val (Fvecε M φ ε y k) ∂P) = ∑ j, ∫ M, testPartial f j (Fvecε M φ ε
      y k) * (if k j = 0 then Jε M φ ε x (y j) else 0) ∂P) :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0) (f : FullCornerTest p q m),
    Integrable (fun M =>
      G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * f.val (C M x k s t ℓ a)) P ∧
    (∫ M, G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * f.val (C M x k s t ℓ a) ∂P) = 0 := by
  intro β n P hP hB hind x p q m k hk s t _hst ℓ _hℓ hℓ0 a ha ha0 f
  -- Work on the common pinned polynomial event and retain the original law.
  obtain ⟨ν, hn, hmap, hBν, hindν⟩ := polynomial_law P hB hind
  let : IsProbabilityMeasure ν := hn
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  have : NeBot smoothingLimit := neBot_smoothingLimit
  obtain ⟨φ, _⟩ := exists_realMollifier_provider 1 (by norm_num)
  have hpos {r : ℕ} (a : Fin (r + 2) → ℝ) (ha : StrictMono a) (ha0 : a 0 = x.val 0) (f :
      FullCornerTest p q (r + 1)) : Integrable (fun M => G M (x.val 0) 0 * verticalPartial f (C M
      x k s t ℓ a) + (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * f.val (C M x k s t ℓ a)) P ∧ (∫ M,
      G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) + (β.val⁻¹ - G M (x.val 0) 0 / β.val ^
      2) * f.val (C M x k s t ℓ a) ∂P) = 0 := by
    let v := vertexList x k hk s t ℓ a
    let y := fun j => (v j).1
    let level := fun j => (v j).2
    let test := vertexTest f β.val
    let z := fun ε (M : PolyModel β n.val) => Fvecε M φ ε y level
    let z₀ := fun M : PolyModel β n.val => Fvec M y level
    let qε := fun ε (M : PolyModel β n.val) => expCorner β.val (rawMap p q (r + 1) (z ε M))
    let q₀ := fun M : PolyModel β n.val => expCorner β.val (rawMap p q (r + 1) (z₀ M))
    have heval M : q₀ M = C M.val x k s t ℓ a := vertex_eval M x k hk s t ℓ a
    have hz₀ : Measurable z₀ := Measurable.of_eval fun j =>
      (measurable_Z_F (level j)).2.comp (measurable_subtypeVal.prodMk measurable_const)
    have hQ ε : Measurable (qε ε) := (continuous_exp_corner β.val).measurable.comp
      ((rawMap p q (r + 1)).continuous.measurable.comp (measurable_smoothed_vector φ ε y level))
    have hq₀ : Measurable q₀ := (continuous_exp_corner β.val).measurable.comp
      ((rawMap p q (r + 1)).continuous.measurable.comp hz₀)
    have hzlim M : Tendsto (fun ε => z ε M) smoothingLimit (𝓝 (z₀ M)) :=
      tendsto_pi_nhds.mpr fun j => free_energy_tendsto M φ (y j) (level j)
    have hQlim M : Tendsto (fun ε => qε ε M) smoothingLimit (𝓝 (q₀ M)) := ((continuous_exp_corner
      β.val).tendsto _).comp (((rawMap p q (r + 1)).continuous.tendsto _).comp (hzlim M))
    let A := fun M => f.val (q₀ M)
    let R := fun M => (q₀ M).2 * f.val (q₀ M)
    let V := fun M => (q₀ M).2 * verticalPartial f (q₀ M)
    let H := fun M => horizontalPartial f 0 (q₀ M)
    have hcV : Continuous (fun w : CornerSpace p q (r + 1) => w.2 * verticalPartial f w) :=
      continuous_snd.mul ((f.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    have hcH : Continuous (horizontalPartial f 0) :=
      (f.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hA : Integrable A ν := (compact_expectation_limit ν qε q₀ hQ hq₀ hQlim
      f.val f.property.1.continuous f.property.2.1).2.1
    have hR : Integrable R ν := (compact_expectation_limit ν qε q₀ hQ hq₀ hQlim (fun w => w.2 *
      f.val w) (continuous_snd.mul f.property.1.continuous) f.property.2.1.mul_left).2.1
    have hV : Integrable V ν := (compact_expectation_limit ν qε q₀ hQ hq₀ hQlim _ hcV
      (f.property.2.1.fderiv_apply ℝ ((0, 0), 1)).mul_left).2.1
    have hH : Integrable H ν := (compact_expectation_limit ν qε q₀ hQ hq₀ hQlim _ hcH
      (f.property.2.1.fderiv_apply ℝ ((0, Pi.single 0 1), 0))).2.1
    -- The diagonal free-energy contraction keeps both even half weights.
    have hident := hidentity ν hBν hindν φ (by dsimp only [VertexCount]; omega) y level test
    have hd := hident.2.2.2 (x.val 0)
    let S := fun M : PolyModel β n.val =>
      ((PathLaws.StationaryOCY.Q M.val (x.val 0) 0) {γ | -x.val 0 < jump γ (Fin.last n.val)}).toReal
    have hdpoint M : (∑ j, testPartial test j (z₀ M) * κ M.val (level j) (x.val 0) (y j)) =
        -(β.val / 2) * V M + (1 / 2) * H M := by
      have hcoef j : κ M.val (level j) (x.val 0) (y j) = cornerCoefficients p q r (S M - 1) (S M -
        1 / 2) (S M) j := diagonal_coefficients M.val x k hk s t ℓ hℓ0 a ha ha0 j
      simp_rw [hcoef]
      rw [coefficient_contraction]
      dsimp only [V, H, q₀]
      ring
    have hdvalue : (∑ j, ∫ M, testPartial test j (z₀ M) * κ M.val (level j) (x.val 0) (y j) ∂ν) =
        -(β.val / 2) * (∫ M, V M ∂ν) + (1 / 2) * ∫ M, H M ∂ν :=
      sum_integral_eq_combination hd.2.1 hV hH hdpoint
    have hdiag := hd.2.2
    rw [hdvalue] at hdiag
    -- Use the same pullback in the level-zero noise identity.
    let K := fun ε (M : PolyModel β n.val) j =>
      if level j = 0 then Jε M φ ε (x.val 0) (y j) else 0
    let W := cornerCoefficients p q r 0 (1 / 2) 0
    have hno ε := hnoise ν hBν hindν φ ε
      (by dsimp only [VertexCount]; omega) y level test (x.val 0)
    obtain ⟨hpc, D, hD, hpb⟩ := partial_regular_bound test
    have hentry j : Integrable (fun M => testPartial test j (z₀ M) * W j) ν ∧
        Tendsto (fun ε => ∫ M, testPartial test j (z ε M) * K ε M j ∂ν)
          smoothingLimit (𝓝 (∫ M, testPartial test j (z₀ M) * W j ∂ν)) := by
      have hm₀ := ((hpc j).measurable.comp hz₀).mul_const (W j)
      have hi₀ : Integrable (fun M => testPartial test j (z₀ M) * W j) ν := (integrable_const (D *
        |W j|)).mono' hm₀.aestronglyMeasurable (Eventually.of_forall fun M => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hpb j _) (abs_nonneg _))
      have hbε ε M : ‖testPartial test j (z ε M) * K ε M j‖ ≤ D := by
        have hK : |K ε M j| ≤ 1 := by
          dsimp only [K]
          split_ifs
          · exact noise_kernel_bound M φ ε _ _
          · norm_num
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hpb j _) hK (abs_nonneg _) hD).trans_eq (mul_one D)
      have ht M : Tendsto (fun ε => testPartial test j (z ε M) * K ε M j) smoothingLimit (𝓝
        (testPartial test j (z₀ M) * W j)) := ((hpc j).continuousAt.tendsto.comp (hzlim M)).mul
        (vertex_noise_limit M φ x k hk s t ℓ hℓ0 a ha ha0 j)
      exact ⟨hi₀, tendsto_integral_filter_of_dominated_convergence (fun _ => D)
        (Eventually.of_forall fun ε => ((hno ε).2.1 j).aestronglyMeasurable) (Eventually.of_forall
        fun ε => Eventually.of_forall (hbε ε)) (integrable_const D) (Eventually.of_forall ht)⟩
    have hnpoint M : (∑ j, testPartial test j (z₀ M) * W j) =
        -(β.val / 2) * V M - (1 / 2) * H M := by
      rw [coefficient_contraction]
      dsimp only [V, H, q₀]
      ring
    have hnvalue : (∑ j, ∫ M, testPartial test j (z₀ M) * W j ∂ν) =
        -(β.val / 2) * (∫ M, V M ∂ν) - (1 / 2) * ∫ M, H M ∂ν := by
      rw [← integral_finsetSum _ (fun j _ => (hentry j).1)]
      simp_rw [hnpoint]
      rw [integral_sub (hV.const_mul _) (hH.const_mul _), integral_const_mul, integral_const_mul]
    have hwhite := (tendsto_finsetSum Finset.univ (fun j _ => (hentry j).2)).congr'
      (Eventually.of_forall fun ε => (hno ε).2.2.symm)
    rw [hnvalue] at hwhite
    -- Add the contractions before identifying the first-jump ratio factor.
    have hratio ε M : (qε ε M).2 = G (smoothedModel M φ ε) (x.val 0) 0 := by
      simp only [qε, z, Fvecε, Fε, y, level, v, vertexList, expCorner, rawMap, edgeMap,
        ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.proj_apply,
        Fin.append_left, Fin.append_right, plusVertex, minusVertex, Fin.snoc_last]
      exact (vertical_ratio_provider (smoothedModel M φ ε) _ 0).2.1.symm
    have hfactor ε : (∫ M, test.val (z ε M) * deriv (fun u => Fε M φ ε u 0) (x.val 0) ∂ν) +
        (∫ M, noiseε M φ ε 0 (x.val 0) * test.val (z ε M) ∂ν) =
        ∫ M, (1 - (qε ε M).2 / β.val) * f.val (qε ε M) ∂ν := by
      rw [← integral_add (hd.1 ε) (hno ε).1]
      apply integral_congr_ae (Eventually.of_forall fun M => ?_)
      have he := first_jump_derivative_pos M φ ε (x.val 0)
      rw [← hratio ε M] at he
      change f.val (qε ε M) * deriv (fun u => Fε M φ ε u 0) (x.val 0) +
        noiseε M φ ε 0 (x.val 0) * f.val (qε ε M) = _
      calc
        _ = f.val (qε ε M) * (deriv (fun u => Fε M φ ε u 0) (x.val 0) +
          noiseε M φ ε 0 (x.val 0)) := by ring
        _ = _ := by rw [he]; ring
    have hfactorlim := (compact_expectation_limit ν qε q₀ hQ hq₀ hQlim (fun w => (1 - w.2 / β.val)
      * f.val w) ((continuous_const.sub (continuous_snd.div_const _)).mul f.property.1.continuous)
      f.property.2.1.mul_left).2.2
    have hcombined := tendsto_nhds_unique
      ((hdiag.add hwhite).congr' (Eventually.of_forall hfactor)) hfactorlim
    have hiP := integrable_corner_gamma P x k s t ℓ a f
    have heform M : G M.val (x.val 0) 0 * verticalPartial f (C M.val x k s t ℓ a) +
        (β.val⁻¹ - G M.val (x.val 0) 0 / β.val ^ 2) * f.val (C M.val x k s t ℓ a) =
        V M + (β.val⁻¹ * A M - R M / β.val ^ 2) := by
      dsimp only [V, A, R]
      rw [heval]
      dsimp only [C]
      ring
    have heν : (∫ M, G M.val (x.val 0) 0 * verticalPartial f (C M.val x k s t ℓ a) +
        (β.val⁻¹ - G M.val (x.val 0) 0 / β.val ^ 2) * f.val (C M.val x k s t ℓ a) ∂ν) = 0 :=
      (integral_congr_ae (Eventually.of_forall heform)).trans
        (integral_gamma_combination (r := fun M => (q₀ M).2) hV hA hR β.property.ne' hcombined)
    -- Return to the given model carrier after completing the bounded limit.
    have hiMap := hmap.symm ▸ hiP
    have hemap := integral_map (μ := ν) measurable_subtypeVal.aemeasurable
      hiMap.aestronglyMeasurable
    rw [hmap] at hemap
    exact ⟨hiP, hemap.trans heν⟩
  cases m with
  | succ r => exact hpos a ha ha0 f
  | zero => exact corner_gamma_empty_of_one P x k s t ℓ a f (fun b hb hb0 F =>
      hpos b hb hb0 F)

end PathLaws.StationaryOCY.BF
