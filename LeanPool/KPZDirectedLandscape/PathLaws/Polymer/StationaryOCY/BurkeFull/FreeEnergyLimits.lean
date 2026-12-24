/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.LHopital

/-! # Free energy limits -/

@[expose] public section

/-!
# Expectation limits for the multilevel free-energy identity

Z, `thm:multilevel-identity`, using R, `LPcvg_eps` and `LP_logZRL`.
The polynomial envelope controls the linear growth of the test on the
actual positive partition domain.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF.Identity

/-- The bounded positive smoothing scales have a nontrivial limit;
Z, `eq:mollification`. -/
theorem smoothing_neBot : NeBot smoothingLimit := by
  unfold smoothingLimit
  apply (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h
      => h.le
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hs
  exact ⟨⟨r, hr, hs⟩, rfl⟩

/-- Forgetting the guards sends positive smoothing scales to zero;
Z, `eq:mollification`. -/
theorem smoothing_scale : Tendsto (fun ε : Scale => (⟨ε.val, ε.property.1.le⟩ : ℝ≥0))
    smoothingLimit (𝓝 0) := by
  have ht : Tendsto (fun ε : Scale => ε.val) smoothingLimit (𝓝 (0 : ℝ)) :=
    (tendsto_comap : Tendsto Subtype.val smoothingLimit (𝓝[>] (0 : ℝ))).mono_right
      nhdsWithin_le_nhds
  have he (ε : Scale) : Real.toNNReal ε.val = ⟨ε.val, ε.property.1.le⟩ :=
    Real.toNNReal_of_nonneg ε.property.1.le
  simpa only [Function.comp_def, Real.toNNReal_zero, he] using!
    (continuous_real_toNNReal.tendsto 0).comp ht

/-- The positive log-partition converges for every pinned polynomial model;
R, `LPcvg_eps`, as used in Z, `thm:multilevel-identity`. -/
theorem energy_tendsto {β : PositiveReal} {n : ℕ} (M : PolyModel β n)
    (φ : RealMollifier) (x : ℝ) (k : Fin (n + 1)) :
    Tendsto (fun ε => Fε M φ ε x k) smoothingLimit (𝓝 (F M.val x k)) := by
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro ε hε
  let K : Compacts ℝ := ⟨{x}, isCompact_singleton⟩
  obtain ⟨D, hD, hbε, hb₀, _, hF, _, _⟩ := compact_uniform_mollifier_limits
    M.val M.property.1 _ ENNReal.toReal_nonneg (polynomial_bound M)
    φ.toFun (mollifier_domain φ)
    (fun r => ⟨(ε r).val, (ε r).property.1.le⟩)
    (smoothing_scale.comp hε) (fun r => (ε r).property.2) K k
  have hev : Continuous (fun z : C(K, ℝ) => z ⟨x, mem_singleton x⟩) := by fun_prop
  exact (hev.tendsto _).comp hF

/-- The marked vector is measurable before and after smoothing;
Z, `thm:multilevel-identity`. -/
theorem measurable_vectors {β : PositiveReal} {n m : ℕ}
    (φ : RealMollifier) (ε : Scale) (y : Fin m → ℝ) (k : Fin m → Fin (n + 1)) :
    Measurable (fun M : PolyModel β n => Fvec M y k) ∧
      Measurable (fun M : PolyModel β n => Fvecε M φ ε y k) := by
  constructor
  · apply Measurable.of_eval
    intro j
    exact (measurable_Z_F (k j)).2.comp
      (measurable_subtype_coe.prodMk measurable_const)
  · apply Measurable.of_eval
    intro j
    have hc := (continuous_H_joint (k j)).comp
      (show Continuous (fun z : PolyModel β n × JumpTimes (n - (k j).val) =>
        ((mollifiedEnvironment z.1.val.val φ.toFun (mollifier_domain φ)
          ⟨ε.val, ε.property.1.le⟩, y j), z.2)) from
        (((continuous_mollifiedEnvironment_input φ.toFun (mollifier_domain φ)
          ⟨ε.val, ε.property.1.le⟩).comp
            (continuous_subtype_val.comp continuous_subtype_val)).comp continuous_fst
              |>.prodMk continuous_const).prodMk continuous_snd)
    have hw := (Real.continuous_exp.comp (hc.const_mul β.val)).stronglyMeasurable
    exact ((hw.integral_prod_right').measurable.const_mul _).log.const_mul _

/-- Bounded gradients give bounded continuous coordinate derivatives;
Z, `thm:multilevel-identity`. -/
theorem partial_regular {m : ℕ} (f : BoundedGradientTest m) :
    (∀ j, Continuous (testPartial f j)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j u, |testPartial f j u| ≤ C := by
  obtain ⟨C, hC⟩ := f.property.2
  refine ⟨fun _ => (f.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const,
    max C 0, le_max_right _ _, fun j u => ?_⟩
  have hn := (fderiv ℝ f.val u).le_opNorm (Pi.single j 1)
  simp only [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hn
  exact hn.trans ((hC u).trans (le_max_left _ _))

/-- A square-integrable common envelope controls the original and every
bounded-scale mollified free energy at a fixed mark; R, `LP_logZRL`. -/
theorem energy_majorant {β : PositiveReal} {n : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (x : ℝ) (k : Fin (n + 1)) :
    ∃ g : PolyModel β n → ℝ, MemLp g 2 P ∧
      ∀ M, |F M.val x k| ≤ g M ∧ ∀ ε, |Fε M φ ε x k| ≤ g M := by
  let E (M : PolyModel β n) := (polynomialBrownianEnvelope
    ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  obtain ⟨_, hmom⟩ := polynomial_brownian_envelope_moments_provider
    ⟨3 / 4, by norm_num, by norm_num⟩ P (fun i M => M.val.val i) hB
  have hE : AEStronglyMeasurable E P := by
    simpa only [Real.rpow_one] using (hmom 1 (by norm_num)).aestronglyMeasurable
  have hE4 : MemLp (fun M => E M ^ 4) 2 P := by
    apply (memLp_two_iff_integrable_sq (hE.pow 4)).mpr
    change Integrable (fun M => (E M ^ 4) ^ 2) P
    simpa only [← pow_mul, Real.rpow_natCast, E, Nat.reduceMul] using hmom (8 : ℕ) (Nat.cast_nonneg
      _)
  obtain ⟨C, hC, hb⟩ := mollification_polynomial_bound (n := n) φ.toFun (mollifier_domain φ)
  obtain ⟨D, hD, hlog⟩ := uniform_log_Z_bound β k |x| (abs_nonneg x)
  let g (M : PolyModel β n) := β.val⁻¹ * D * (1 + (1 + C)^4 * E M^4)
  have hg : MemLp g 2 P := by
    exact ((memLp_const (1 : ℝ)).add (hE4.const_mul ((1 + C)^4))).const_mul (β.val⁻¹ * D)
  refine ⟨g, hg, fun M => ?_⟩
  have hE1 : 1 ≤ E M :=
    (polynomialBrownianEnvelope_bound_provider _ M.val.val M.property.2.ne).1
  let A := (1 + C) * E M
  have hA : 1 ≤ A := hE1.trans
    (le_mul_of_one_le_left (zero_le_one.trans hE1) (by linarith only [hC]))
  have hb₀ i t : |M.val.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)) :=
    (polynomial_bound M i t).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hE1) (by linarith only [hC])) (by positivity))
  have hbf (N : Model β n) (hN : ∀ i t, |N.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) :
      |F N x k| ≤ g M := by
    change |β.val⁻¹ * Real.log (Z N x k)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr β.property)]
    simpa only [g, A, mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (hlog N A hA hN x le_rfl) (inv_nonneg.mpr β.property.le)
  refine ⟨hbf M.val hb₀, fun ε => hbf (smoothedModel M φ ε) (fun i t => ?_)⟩
  have hh := (hb M.val.val (E M) ENNReal.toReal_nonneg (polynomial_bound M)
    ⟨ε.val, ε.property.1.le⟩ ε.property.2 i t).2
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ENNReal.toReal_nonneg)
    (by positivity))

/-- Linear test growth and the common square-integrable envelopes pass
expected free-energy products to the limit; Z, `thm:multilevel-identity`. -/
theorem product_tendsto {β : PositiveReal} {n m : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (y : Fin m → ℝ) (k : Fin m → Fin (n + 1))
    (f : BoundedGradientTest m) (x : ℝ) :
    (∀ ε, Integrable (fun M => f.val (Fvecε M φ ε y k) * Fε M φ ε x 0) P) ∧
    Integrable (fun M => f.val (Fvec M y k) * F M.val x 0) P ∧
    Tendsto (fun ε => ∫ M, f.val (Fvecε M φ ε y k) * Fε M φ ε x 0 ∂P)
      smoothingLimit (𝓝 (∫ M, f.val (Fvec M y k) * F M.val x 0 ∂P)) := by
  classical
  have : NeBot smoothingLimit := smoothing_neBot
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  choose g hg hgb using fun j : Fin m => energy_majorant P hB φ (y j) (k j)
  obtain ⟨gx, hgx, hgxb⟩ := energy_majorant P hB φ x 0
  let S (M : PolyModel β n) := ∑ j, |g j M|
  have hS : MemLp S 2 P := by
    apply memLp_finsetSum
    intro j _
    simpa only [Real.norm_eq_abs] using (hg j).norm
  obtain ⟨C, hC⟩ := f.property.2
  let B : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hLip : LipschitzWith B f.val := lipschitzWith_of_nnNorm_fderiv_le
    (f.property.1.differentiable one_ne_zero) (fun u => by
      exact_mod_cast (hC u).trans (le_max_left C 0))
  let H (M : PolyModel β n) := |f.val 0| + (B : ℝ) * S M
  have hconst : MemLp (fun _ : PolyModel β n => |f.val 0|) 2 P := memLp_const _
  have hH : MemLp H 2 P := hconst.add (hS.const_mul (B : ℝ))
  have hHpos (M : PolyModel β n) : 0 ≤ H M :=
    add_nonneg (abs_nonneg _) (mul_nonneg B.coe_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hgrowth (v : Fin m → ℝ) : |f.val v| ≤ |f.val 0| + (B : ℝ) * ‖v‖ := by
    have hd := hLip.dist_le_mul v 0
    simp only [Real.dist_eq, dist_zero_right] at hd
    have ha := abs_add_le (f.val v - f.val 0) (f.val 0)
    rw [sub_add_cancel] at ha
    linarith only [hd, ha]
  have hdom (M : PolyModel β n) (v : Fin m → ℝ) (z : ℝ)
      (hv : ∀ j, |v j| ≤ g j M) (hz : |z| ≤ gx M) :
      ‖f.val v * z‖ ≤ H M * |gx M| := by
    have hnorm : ‖v‖ ≤ S M := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact ((hv j).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun r _ => abs_nonneg (g r M)) (Finset.mem_univ j))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hgrowth v).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hnorm B.coe_nonneg))) (hz.trans (le_abs_self _))
      (abs_nonneg _) (hHpos M)
  have hmajorant : Integrable (fun M => H M * |gx M|) P :=
    hH.integrable_mul (by simpa only [Real.norm_eq_abs] using hgx.norm)
  have hm (ε : Scale) : AEStronglyMeasurable
      (fun M => f.val (Fvecε M φ ε y k) * Fε M φ ε x 0) P := by
    have hv := (measurable_vectors (β := β) φ ε y k).2
    have hx := (measurable_vectors (β := β) (n := n) φ ε (fun _ : Fin 1 => x) (fun _ => 0)).2
    exact ((f.property.1.continuous.measurable.comp hv).mul ((measurable_pi_apply (0 : Fin 1)).comp
      hx)).aestronglyMeasurable
  have ht : ∀ᵐ M ∂P, Tendsto (fun ε => f.val (Fvecε M φ ε y k) * Fε M φ ε x 0)
      smoothingLimit (𝓝 (f.val (Fvec M y k) * F M.val x 0)) :=
    Eventually.of_forall fun M =>
      (f.property.1.continuous.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun j => energy_tendsto M φ (y j) (k j))).mul
          (energy_tendsto M φ x 0)
  have hm₀ := aestronglyMeasurable_of_tendsto_ae smoothingLimit hm ht
  have hbε (ε : Scale) : ∀ᵐ M ∂P,
      ‖f.val (Fvecε M φ ε y k) * Fε M φ ε x 0‖ ≤ H M * |gx M| :=
    Eventually.of_forall fun M => hdom M _ _ (fun j => (hgb j M).2 ε) ((hgxb M).2 ε)
  refine ⟨fun ε => hmajorant.mono' (hm ε) (hbε ε),
    hmajorant.mono' hm₀ (Eventually.of_forall fun M =>
      hdom M _ _ (fun j => (hgb j M).1) ((hgxb M).1)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
    (Eventually.of_forall hbε) hmajorant ht

/-- The bounded coordinate derivatives converge in mean;
Z, the first factor in `eq:uniform-derivative-limit`. -/
theorem partial_error {β : PositiveReal} {n m : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (φ : RealMollifier) (y : Fin m → ℝ) (k : Fin m → Fin (n + 1))
    (f : BoundedGradientTest m) (j : Fin m) :
    (∀ ε, Integrable (fun M => |testPartial f j (Fvecε M φ ε y k) -
      testPartial f j (Fvec M y k)|) P) ∧
    Tendsto (fun ε => ∫ M, |testPartial f j (Fvecε M φ ε y k) -
      testPartial f j (Fvec M y k)| ∂P) smoothingLimit (𝓝 0) := by
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  obtain ⟨hc, C, hC, hb⟩ := partial_regular f
  have hm (ε : Scale) : AEStronglyMeasurable (fun M : PolyModel β n =>
      |testPartial f j (Fvecε M φ ε y k) - testPartial f j (Fvec M y k)|) P := by
    have hv := measurable_vectors (β := β) φ ε y k
    exact (((hc j).measurable.comp hv.2).sub ((hc j).measurable.comp
      hv.1)).norm.aestronglyMeasurable
  have hbound (ε : Scale) (M : PolyModel β n) :
      ‖|testPartial f j (Fvecε M φ ε y k) - testPartial f j (Fvec M y k)|‖ ≤ 2 * C := by
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (hb j _) (hb j _)).trans_eq (by ring))
  have ht : ∀ᵐ M ∂P, Tendsto (fun ε =>
      |testPartial f j (Fvecε M φ ε y k) - testPartial f j (Fvec M y k)|)
      smoothingLimit (𝓝 0) := Eventually.of_forall fun M => by
    have hv : Tendsto (fun ε => Fvecε M φ ε y k) smoothingLimit (𝓝 (Fvec M y k)) :=
      tendsto_pi_nhds.mpr fun r => energy_tendsto M φ (y r) (k r)
    simpa only [Function.comp_def, sub_self, abs_zero] using
      (((hc j).continuousAt.tendsto.comp hv).sub_const (testPartial f j (Fvec M y k))).abs
  refine ⟨fun ε => (integrable_const (2 * C)).mono' (hm ε)
    (Eventually.of_forall (hbound ε)), ?_⟩
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * C) (Eventually.of_forall hm)
    (Eventually.of_forall fun ε => Eventually.of_forall (hbound ε)) (integrable_const _) ht

/-- Every mollified covariance kernel has the same deterministic bound;
Z, `eq:covariance-kernel`. -/
theorem mollified_kernel_bound {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n + 1)) (x y : ℝ) : |Kε M φ ε k x y| ≤ 2 * (n : ℝ) + 1 := by
  let N := smoothedModel M φ ε
  have : IsProbabilityMeasure (Q N y k) := (Q_probability N y k).2
  have : IsProbabilityMeasure (Q N x 0) := (Q_probability N x 0).2
  have hb := norm_integral_le_of_norm_le_const
    (f := pairingIntegrand (primitiveε φ ε).val k x y)
    (μ := (Q N y k).prod (Q N x 0)) (C := 2 * (n - k.val : ℕ) + 1)
    (Eventually.of_forall fun z =>
      (pairing_bound (primitiveε φ ε) k x y z : ‖pairingIntegrand (primitiveε φ ε).val k x y z‖
        ≤ _))
  have hh : |Kε M φ ε k x y| ≤ 2 * (n - k.val : ℕ) + 1 := by
    simpa only [Kε, K, N, probReal_univ, mul_one, Real.norm_eq_abs] using! hb
  have hsub : ((n - k.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k.val
  linarith only [hh, hsub]

/-- Dominated convergence passes bounded kernel products through expectation;
Z, `eq:multilevel-diagonal`. -/
theorem weighted_kernel_limit {β : PositiveReal} {n m : ℕ}
    (P : Measure (PolyModel β n)) [IsProbabilityMeasure P]
    (φ : RealMollifier) (y : Fin m → ℝ) (k : Fin m → Fin (n + 1))
    (f : BoundedGradientTest m) (j : Fin m)
    (K : Scale → PolyModel β n → ℝ) (L : PolyModel β n → ℝ)
    (hi : ∀ ε, Integrable (fun M => testPartial f j (Fvecε M φ ε y k) * K ε M) P)
    (B : ℝ) (hb : ∀ ε M, |K ε M| ≤ B)
    (ht : ∀ M, Tendsto (fun ε => K ε M) smoothingLimit (𝓝 (L M))) :
    Integrable (fun M => testPartial f j (Fvec M y k) * L M) P ∧
    Tendsto (fun ε => ∫ M, testPartial f j (Fvecε M φ ε y k) * K ε M ∂P)
      smoothingLimit (𝓝 (∫ M, testPartial f j (Fvec M y k) * L M ∂P)) := by
  have : NeBot smoothingLimit := smoothing_neBot
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  obtain ⟨hc, C, hC, hbound⟩ := partial_regular f
  have hm (ε : Scale) := (hi ε).aestronglyMeasurable
  have hlim : ∀ᵐ M ∂P, Tendsto
      (fun ε => testPartial f j (Fvecε M φ ε y k) * K ε M) smoothingLimit
      (𝓝 (testPartial f j (Fvec M y k) * L M)) := Eventually.of_forall fun M =>
    ((hc j).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun r => energy_tendsto M φ (y r) (k r))).mul (ht M)
  have hdom (ε : Scale) (M : PolyModel β n) :
      ‖testPartial f j (Fvecε M φ ε y k) * K ε M‖ ≤ C * B := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbound j _) (hb ε M) (abs_nonneg _) hC
  have hm₀ := aestronglyMeasurable_of_tendsto_ae smoothingLimit hm hlim
  refine ⟨(integrable_const (C * B)).mono' hm₀ (hlim.mono fun M hM =>
    le_of_tendsto hM.norm (Eventually.of_forall fun ε => hdom ε M)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
    (Eventually.of_forall fun ε => Eventually.of_forall (hdom ε)) (integrable_const _) hlim

/-- Adding and subtracting the mixed product gives uniform convergence of
expected kernel products; Z, `eq:uniform-derivative-limit`. -/
theorem uniform_weighted_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v : Scale → Ω → ℝ) (w : Ω → ℝ)
    (K : Scale → ℝ → Ω → ℝ) (L : ℝ → Ω → ℝ) (E : Scale → Ω → ℝ)
    (I : Set ℝ) (B C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ ε x, Integrable (fun M => v ε M * K ε x M) P)
    (hl : ∀ x, Integrable (fun M => w M * L x M) P)
    (hv : ∀ ε, Integrable (fun M => |v ε M - w M|) P)
    (he : ∀ ε, Integrable (E ε) P)
    (hb : ∀ ε x M, |K ε x M| ≤ B)
    (hw : ∀ M, |w M| ≤ C)
    (herr : ∀ ε x, x ∈ I → ∀ M, |K ε x M - L x M| ≤ E ε M)
    (htv : Tendsto (fun ε => ∫ M, |v ε M - w M| ∂P) smoothingLimit (𝓝 0))
    (hte : Tendsto (fun ε => ∫ M, E ε M ∂P) smoothingLimit (𝓝 0)) :
    TendstoUniformlyOn (fun ε x => ∫ M, v ε M * K ε x M ∂P)
      (fun x => ∫ M, w M * L x M ∂P) smoothingLimit I := by
  have ht : Tendsto (fun ε => B * (∫ M, |v ε M - w M| ∂P) + C * ∫ M, E ε M ∂P)
      smoothingLimit (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (htv.const_mul B).add (hte.const_mul C)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with ε hε
  intro x hx
  have hd (M : Ω) : |v ε M * K ε x M - w M * L x M| ≤
      B * |v ε M - w M| + C * E ε M := by
    calc
      _ = |(v ε M - w M) * K ε x M + w M * (K ε x M - L x M)| := by congr 1; ring
      _ ≤ |v ε M - w M| * |K ε x M| + |w M| * |K ε x M - L x M| := by
        simpa only [abs_mul] using abs_add_le ((v ε M - w M) * K ε x M)
          (w M * (K ε x M - L x M))
      _ ≤ B * |v ε M - w M| + C * E ε M := by
        rw [mul_comm B]
        exact add_le_add (mul_le_mul_of_nonneg_left (hb ε x M) (abs_nonneg _))
          (mul_le_mul (hw M) (herr ε x hx M) (abs_nonneg _) hC)
  rw [Real.dist_eq, abs_sub_comm, ← integral_sub (hi ε x) (hl x)]
  calc
    _ ≤ ∫ M, |v ε M * K ε x M - w M * L x M| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun M => v ε M * K ε x M - w M * L x M)
    _ ≤ ∫ M, B * |v ε M - w M| + C * E ε M ∂P :=
      integral_mono ((hi ε x).sub (hl x)).norm
        (((hv ε).const_mul B).add ((he ε).const_mul C)) hd
    _ = B * (∫ M, |v ε M - w M| ∂P) + C * ∫ M, E ε M ∂P := by
      rw [integral_add ((hv ε).const_mul B) ((he ε).const_mul C), integral_const_mul,
        integral_const_mul]
    _ < δ := hε

end PathLaws.StationaryOCY.BF.Identity
