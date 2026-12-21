/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.UnitDirection
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.OrthogonalResidual
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.GaussianResidualWithAux
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.ScalarSectionDerivative
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.GaussianDirectionalDerivative
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.IsGaussianCutoff
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.HasAEC1ScalarSections

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.Defs
import LeanPool.KPZDirectedLandscape.GaussianAnalysis.IntegrationByParts.Real
import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Probability.IndependenceJoin
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Directional Gaussian integration by parts

Scalar Gaussian integration by parts and its directional form in [BI-5.1],
with applications in [BI-5.2], [BI-3.2] and [BI-3.3].

The residual is indexed by the original Hilbert space: its coordinate at
`h` is the Gaussian evaluation at the projection of `h` onto `e`-perp.
Thus the residual has the product sigma-algebra on `H → ℝ`; no simultaneous
samplewise linearity or jointly measurable evaluation on that product is
asserted. The scalar-section hypotheses are explicit. [BI-5.2] constructs
those sections using measurable basis-series representatives.
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

section Scalar

variable {R : Type*}

/-- The difference-quotient convention in [BI-5.1] is jointly measurable
for every jointly measurable scalar representative. -/
theorem measurable_scalarSectionDerivative_provider [MeasurableSpace R]
    (q : ℝ × R → ℝ) (hq : Measurable q) :
    Measurable (scalarSectionDerivative q) := by
  classical
  -- Each forward difference quotient is jointly measurable.
  let f (n : ℕ) (z : ℝ × R) :=
    (q (z.1 + ((n : ℝ) + 1)⁻¹, z.2) - q z) / ((n : ℝ) + 1)⁻¹
  have hf (n : ℕ) : Measurable (f n) :=
    ((hq.comp ((measurable_fst.add_const _).prodMk measurable_snd)).sub hq).div_const _
  -- The convergence set is measurable; on it the chosen value is the limit.
  let C := {z : ℝ × R | ∃ l : ℝ, Tendsto (fun n => f n z) atTop (𝓝 l)}
  have hC : MeasurableSet C := measurableSet_exists_tendsto hf
  apply measurable_of_restrict_of_restrict_compl hC
  · apply measurable_of_tendsto_metrizable (fun n =>
      (hf n).comp measurable_subtype_coe)
    apply tendsto_pi_nhds.mpr
    intro z
    have hz : ∃ l : ℝ, Tendsto (fun n => f n z.val) atTop (𝓝 l) := z.property
    change Tendsto (fun n => f n z.val) atTop (𝓝 (scalarSectionDerivative q z.val))
    unfold scalarSectionDerivative
    rw [dite_eq_left hz]
    exact Classical.choose_spec hz
  · -- Outside the convergence set the convention is identically zero.
    have hzero : (fun z : {z // z ∉ C} => scalarSectionDerivative q z.val) =
        fun _ => (0 : ℝ) := by
      funext z
      exact dite_eq_right z.property
    change Measurable (fun z : {z // z ∉ C} => scalarSectionDerivative q z.val)
    rw [hzero]
    exact measurable_const

/-- At a differentiability point, the measurable derivative convention
in [BI-5.1] gives the actual scalar derivative, including on `C¹` sections. -/
theorem scalarSectionDerivative_eq_of_hasDerivAt_provider
    (q : ℝ × R → ℝ) (b : ℝ) (r : R) (d : ℝ)
    (hd : HasDerivAt (fun x => q (x, r)) d b) :
    scalarSectionDerivative q (b, r) = d := by
  -- The positive forward steps tend to zero without ever reaching it.
  have hstep : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall (fun n => ?_)⟩
    · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact inv_pos.mpr (by positivity)
  have hlim : Tendsto
      (fun n : ℕ => (q (b + ((n : ℝ) + 1)⁻¹, r) - q (b, r)) /
        ((n : ℝ) + 1)⁻¹) atTop (𝓝 d) := by
    simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hd.tendsto_slope_zero_right.comp hstep
  -- Uniqueness identifies the chosen limit with the ordinary derivative.
  unfold scalarSectionDerivative
  rw [dite_eq_left ⟨d, hlim⟩]
  exact tendsto_nhds_unique (Classical.choose_spec (show ∃ l : ℝ, Tendsto
    (fun n : ℕ => (q (b + ((n : ℝ) + 1)⁻¹, r) - q (b, r)) /
      ((n : ℝ) + 1)⁻¹) atTop (𝓝 l) from ⟨d, hlim⟩)) hlim

open scoped ContDiff in
/-- Smooth cutoffs for the proof of [BI-5.1]. One constant bounds every
scaled derivative; the cutoff derivative vanishes off the annulus. -/
theorem exists_smooth_gaussian_cutoffs_provider :
    ∃ C : ℝ, 0 < C ∧ ∃ χ : ℕ → ℝ → ℝ, ∀ n : ℕ, 1 ≤ n →
      IsGaussianCutoff C n (χ n) := by
  -- Rescale one fixed smooth bump and its bounded derivative.
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨D, hD⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv le_rfl)
  let C := max D 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let χ (n : ℕ) (x : ℝ) := f (x / (n : ℝ))
  refine ⟨C, hC, χ, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsmooth : ContDiff ℝ ∞ (χ n) := hf.comp (contDiff_id.div_const _)
  have hrange (x : ℝ) : 0 ≤ χ n x ∧ χ n x ≤ 1 := ⟨f.nonneg, f.le_one⟩
  have hplateau (x : ℝ) (hx : |x| ≤ (n : ℝ)) : χ n x = 1 := by
    apply f.one_of_mem_closedBall
    change dist (x / (n : ℝ)) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos]
    exact (div_le_one hnpos).mpr hx
  have hvanish (x : ℝ) (hx : 2 * (n : ℝ) ≤ |x|) : χ n x = 0 := by
    apply f.zero_of_le_dist
    change 2 ≤ dist (x / (n : ℝ)) 0
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos]
    exact (le_div_iff₀ hnpos).mpr hx
  refine ⟨hsmooth, hrange, hplateau, hvanish, ?_, ?_⟩
  · intro x
    have hd : deriv (χ n) x = deriv f (x / (n : ℝ)) / (n : ℝ) := by
      simpa only [χ, Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using
        ((hf.differentiable (by norm_num) _).hasDerivAt.comp x
          ((hasDerivAt_id x).div_const (n : ℝ))).deriv
    rw [hd, abs_div, abs_of_pos hnpos]
    apply div_le_div_of_nonneg_right _ hnpos.le
    exact (show |deriv f (x / (n : ℝ))| ≤ D from
      by simpa only [Real.norm_eq_abs] using hD (x / (n : ℝ))).trans (le_max_left D 1)
  · intro x hx
    rcases hx with hx | hx
    · apply IsLocalMax.deriv_eq_zero
      exact Filter.Eventually.of_forall (fun y => (hrange y).2.trans_eq (hplateau x hx).symm)
    · apply IsLocalMin.deriv_eq_zero
      exact Filter.Eventually.of_forall (fun y => (hvanish x hx).trans_le (hrange y).1)

/-- Scalar Gaussian integration by parts with the cutoff derivative
retained, as required in the proof of [BI-5.1]. Compact support supplies
all three integrability conclusions without global bounds on `q`. -/
theorem integral_cutoff_deriv_gaussianReal_standard_provider
    (q χ : ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hχ : ContDiff ℝ 1 χ)
    (hχsupport : HasCompactSupport χ) :
    Integrable (fun x => x * (χ x * q x)) (gaussianReal 0 1) ∧
    Integrable (fun x => χ x * deriv q x) (gaussianReal 0 1) ∧
    Integrable (fun x => deriv χ x * q x) (gaussianReal 0 1) ∧
    (∫ x, x * (χ x * q x) ∂gaussianReal 0 1) =
      (∫ x, χ x * deriv q x ∂gaussianReal 0 1) +
      ∫ x, deriv χ x * q x ∂gaussianReal 0 1 := by
  -- The cutoff makes the section and its continuous derivative bounded.
  have hs : HasCompactSupport (fun x => χ x * q x) := hχsupport.mul_right
  have hc := hχ.mul hq
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨D, hD⟩ := hs.deriv.exists_bound_of_continuous (hc.continuous_deriv le_rfl)
  have hbounded : ∃ B : ℝ, ∀ x, ‖χ x * q x‖ ≤ B ∧
      ‖deriv (fun y => χ y * q y) x‖ ≤ B :=
    ⟨max C D, fun x => ⟨(hC x).trans (le_max_left _ _),
      (hD x).trans (le_max_right _ _)⟩⟩
  have hIBP := integral_deriv_gaussianReal_standard (fun x => χ x * q x) hc hbounded
  -- Each product-rule summand separately has compact support.
  have hi : Integrable (fun x => χ x * deriv q x) (gaussianReal 0 1) :=
    (hχ.continuous.mul (hq.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hχsupport.mul_right
  have hj : Integrable (fun x => deriv χ x * q x) (gaussianReal 0 1) :=
    ((hχ.continuous_deriv le_rfl).mul hq.continuous).integrable_of_hasCompactSupport
      hχsupport.deriv.mul_right
  have hproduct : deriv (fun x => χ x * q x) =
      fun x => χ x * deriv q x + deriv χ x * q x := by
    funext x
    rw [deriv_fun_mul (hχ.differentiable one_ne_zero x) (hq.differentiable one_ne_zero x)]
    exact add_comm _ _
  refine ⟨hIBP.2.1, hi, hj, ?_⟩
  rw [← hIBP.2.2, hproduct, integral_add hi hj]

/-- The integrable scalar Gaussian identity in [BI-5.1]. Only the
Gaussian-coordinate product and derivative must be integrable. -/
theorem integral_deriv_gaussianReal_standard_of_integrable_provider
    (q : ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (hprod : Integrable (fun x => x * q x) (gaussianReal 0 1))
    (hderiv : Integrable (deriv q) (gaussianReal 0 1)) :
    Integrable (fun x => x * q x) (gaussianReal 0 1) ∧
    Integrable (deriv q) (gaussianReal 0 1) ∧
    (∫ x, x * q x ∂gaussianReal 0 1) =
      ∫ x, deriv q x ∂gaussianReal 0 1 := by
  refine ⟨hprod, hderiv, ?_⟩
  obtain ⟨C, hC, χ, hχ⟩ := exists_smooth_gaussian_cutoffs_provider
  let c (n : ℕ) := χ (n + 1)
  have hc (n : ℕ) := hχ (n + 1) (by omega)
  have hn (n : ℕ) : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have ht : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  -- Each cutoff has compact support, so the product-rule identity applies.
  have hs (n : ℕ) : HasCompactSupport (c n) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -(2 * ((n + 1 : ℕ) : ℝ)))
      (b := 2 * ((n + 1 : ℕ) : ℝ)))
    intro x hx
    apply (hc n).2.2.2.1 x
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact le_trans (by linarith only [hx]) (neg_le_abs x)
    · exact le_trans hx.le (le_abs_self x)
  have hi (n : ℕ) := integral_cutoff_deriv_gaussianReal_standard_provider q (c n) hq
    ((hc n).1.of_le (by norm_num)) (hs n)
  -- At each fixed scalar value the cutoff is eventually on its plateau.
  have hev (x : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, c n x = 1 := by
    filter_upwards [ht.eventually (Filter.eventually_ge_atTop |x|)] with n hx
    exact (hc n).2.2.1 x hx
  -- The two principal terms are dominated by the assumed integrable functions.
  have hlimL : Filter.Tendsto
      (fun n => ∫ x, x * (c n x * q x) ∂gaussianReal 0 1) Filter.atTop
      (nhds (∫ x, x * q x ∂gaussianReal 0 1)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖x * q x‖)
      (fun n => (hi n).1.aestronglyMeasurable) hprod.norm
    · intro n
      exact Filter.Eventually.of_forall (fun x => by
        rw [show x * (c n x * q x) = c n x * (x * q x) by ring, norm_mul]
        have hb : ‖c n x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg ((hc n).2.1 x).1]
          exact ((hc n).2.1 x).2
        exact mul_le_of_le_one_left (norm_nonneg _) hb)
    · apply Filter.Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hev x] with n hn
      rw [hn, one_mul]
  have hlimD : Filter.Tendsto
      (fun n => ∫ x, c n x * deriv q x ∂gaussianReal 0 1) Filter.atTop
      (nhds (∫ x, deriv q x ∂gaussianReal 0 1)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖deriv q x‖)
      (fun n => (hi n).2.1.aestronglyMeasurable) hderiv.norm
    · intro n
      exact Filter.Eventually.of_forall (fun x => by
        rw [norm_mul, Real.norm_eq_abs (c n x), abs_of_nonneg ((hc n).2.1 x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) ((hc n).2.1 x).2)
    · apply Filter.Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hev x] with n hn
      rw [hn, one_mul]
  -- On the derivative support, |q|/(n+1) ≤ |x q|/(n+1)², as in [BI-5.1].
  have hbound (n : ℕ) (x : ℝ) : ‖deriv (c n) x * q x‖ ≤
      C / (((n + 1 : ℕ) : ℝ) ^ 2) * ‖x * q x‖ := by
    let a : ℝ := ((n + 1 : ℕ) : ℝ)
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one (hn n)
    by_cases hx : |x| ≤ a
    · rw [(hc n).2.2.2.2.2 x (Or.inl hx), zero_mul, norm_zero]
      exact mul_nonneg (div_nonneg hC.le (sq_nonneg _)) (norm_nonneg _)
    · have hax : a ≤ |x| := (lt_of_not_ge hx).le
      calc
        ‖deriv (c n) x * q x‖ = |deriv (c n) x| * ‖q x‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ (C / a) * ‖q x‖ :=
          mul_le_mul_of_nonneg_right ((hc n).2.2.2.2.1 x) (norm_nonneg _)
        _ = (C / a ^ 2) * (a * ‖q x‖) := by field_simp [ha.ne']
        _ ≤ (C / a ^ 2) * (|x| * ‖q x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hax (norm_nonneg _))
            (div_nonneg hC.le (sq_nonneg _))
        _ = _ := by simp only [a, norm_mul, Real.norm_eq_abs]
  have herror (n : ℕ) : ‖∫ x, deriv (c n) x * q x ∂gaussianReal 0 1‖ ≤
      C / (((n + 1 : ℕ) : ℝ) ^ 2) * (∫ x, ‖x * q x‖ ∂gaussianReal 0 1) := by
    calc
      _ ≤ ∫ x, ‖deriv (c n) x * q x‖ ∂gaussianReal 0 1 :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, C / (((n + 1 : ℕ) : ℝ) ^ 2) * ‖x * q x‖ ∂gaussianReal 0 1 :=
        integral_mono (hi n).2.2.1.norm (hprod.norm.const_mul _) (hbound n)
      _ = _ := integral_const_mul _ _
  -- The explicit inverse-square error bound tends to zero.
  have hlimE : Filter.Tendsto
      (fun n => ∫ x, deriv (c n) x * q x ∂gaussianReal 0 1) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm herror
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
        ht)).mul_const
        (∫ x, ‖x * q x‖ ∂gaussianReal 0 1))
  -- Pass to the limit in the identity, including the cutoff derivative term.
  have hlimR := hlimD.add hlimE
  rw [add_zero] at hlimR
  exact tendsto_nhds_unique hlimL
    (hlimR.congr (fun n => (hi n).2.2.2.symm))

/-- Fubini form of [BI-5.1] on a scalar Gaussian coordinate and an arbitrary
independent residual probability space. The `C¹` event is an event in
the residual alone, so each good section is `C¹` at every scalar value. -/
theorem integral_scalarSectionDerivative_gaussian_prod_provider
    [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
    (q : ℝ × R → ℝ) (hq : Measurable q)
    (hC1 : HasAEC1ScalarSections μ q)
    (hprod : Integrable (fun z : ℝ × R => z.1 * q z)
      ((gaussianReal 0 1).prod μ))
    (hderiv : Integrable (scalarSectionDerivative q) ((gaussianReal 0 1).prod μ)) :
    Integrable (fun z : ℝ × R => z.1 * q z) ((gaussianReal 0 1).prod μ) ∧
    Integrable (scalarSectionDerivative q) ((gaussianReal 0 1).prod μ) ∧
    (∫ z, z.1 * q z ∂(gaussianReal 0 1).prod μ) =
      ∫ z, scalarSectionDerivative q z ∂(gaussianReal 0 1).prod μ := by
  refine ⟨hprod, hderiv, ?_⟩
  -- Product Fubini gives integrable scalar sections on a residual-only event.
  have hm := measurable_scalarSectionDerivative_provider q hq
  have hdi := ((integrable_prod_iff' hm.aestronglyMeasurable).mp hderiv).1
  rw [integral_prod_symm _ hprod, integral_prod_symm _ hderiv]
  apply integral_congr_ae
  filter_upwards [hC1, hprod.prod_left_ae, hdi] with r hCr hpr hdr
  -- On each good section the measurable derivative is the ordinary derivative.
  have heq : (fun b => scalarSectionDerivative q (b, r)) = deriv (fun b => q (b, r)) := by
    funext b
    exact scalarSectionDerivative_eq_of_hasDerivAt_provider q b r _
      (hCr.differentiable one_ne_zero b).hasDerivAt
  rw [heq] at hdr ⊢
  exact (integral_deriv_gaussianReal_standard_of_integrable_provider
    (fun b => q (b, r)) hCr hpr hdr).2.2

end Scalar

/-- Independent auxiliary randomness can be adjoined to the second of two
independent coordinates, as required in [BI-5.1]. -/
theorem indepFun_prodMk_right {Ω X Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → X) (y : Ω → Y) (u : Ω → A)
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u)
    (hxy : IndepFun x y P) (hxyu : IndepFun (fun ω => (x ω, y ω)) u P) :
    IndepFun x (fun ω => (y ω, u ω)) P := by
  -- Adjoin the independent auxiliary sigma-algebra to the second coordinate.
  have hU : Indep (MeasurableSpace.comap u inferInstance)
      (MeasurableSpace.comap y inferInstance ⊔ MeasurableSpace.comap x inferInstance) P := by
    have h := hxyu.symm
    rw [IndepFun_iff_Indep, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk, sup_comm] at h
    exact h
  have h := ProbabilityTheory.indep_sup_of_indep_sup_of_indep P hu.comap_le hy.comap_le hx.comap_le
    hU hxy.symm
  simp only [IndepFun_iff_Indep, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk]
  rw [sup_comm]
  exact h.symm

section Isonormal

variable {H Ω A : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- The scalar-coordinate/orthogonal-residual decomposition of [BI-5.1].
The scalar is standard Gaussian and independent of the measurable
residual process. Decomposition is almost sure for each fixed test,
without asserting a common event for every Hilbert test. -/
theorem IsIsonormalProcess.direction_decomposition_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) :
    ‖unitDirection g‖ = 1 ∧
    HasLaw (W (unitDirection g)) (gaussianReal 0 1) P ∧
    Measurable (orthogonalResidual W g) ∧
    IndepFun (W (unitDirection g)) (orthogonalResidual W g) P ∧
    (∀ h : H, W h =ᵐ[P] fun ω =>
      orthogonalResidual W g ω h +
        W (unitDirection g) ω * inner ℝ h (unitDirection g)) := by
  have := hW.2.1.isProbabilityMeasure
  -- Normalize the direction and identify its standard Gaussian law.
  have he : ‖unitDirection g‖ = 1 := NormedSpace.norm_normalize g.property
  have hlaw : HasLaw (W (unitDirection g)) (gaussianReal 0 1) P := by
    refine ⟨(hW.1 _).aemeasurable, ?_⟩
    rw [(hW.2.1.hasGaussianLaw_eval _).map_eq_gaussianReal,
      variance_of_integral_eq_zero (hW.1 _).aemeasurable (hW.2.2.1 _).2,
      (hW.2.2.1 _).2]
    have hvar : (∫ ω, W (unitDirection g) ω ^ 2 ∂P) = 1 := by
      simpa only [sq, real_inner_self_eq_norm_mul_norm, he, one_mul] using
        (hW.2.2.2.2 (unitDirection g) (unitDirection g)).2
    rw [hvar, Real.toNNReal_one]
  let v (h : H) := h - inner ℝ h (unitDirection g) • unitDirection g
  have hm : Measurable (orthogonalResidual W g) :=
    measurable_pi_iff.mpr (fun h => hW.1 (v h))
  -- The scalar and all projected coordinates are jointly Gaussian and uncorrelated.
  have hG : IsGaussianProcess
      (Sum.elim (fun _ : Unit => W (unitDirection g)) (fun h => W (v h))) P := by
    convert hW.2.1.comp_right (Sum.elim (fun _ : Unit => unitDirection g) v) using 1
    ext i ω
    cases i <;> rfl
  have hc (_ : Unit) (h : H) : covariance (W (unitDirection g)) (W (v h)) P = 0 := by
    rw [covariance_eq_sub (hW.2.1.hasGaussianLaw_eval _).memLp_two
      (hW.2.1.hasGaussianLaw_eval _).memLp_two]
    change (∫ ω, W (unitDirection g) ω * W (v h) ω ∂P) -
      (∫ ω, W (unitDirection g) ω ∂P) * (∫ ω, W (v h) ω ∂P) = 0
    rw [(hW.2.2.2.2 _ _).2, (hW.2.2.1 _).2, (hW.2.2.1 _).2]
    simp only [v, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_mul_norm, he, mul_one, mul_zero, sub_zero]
    rw [real_inner_comm]
    exact sub_self _
  have hi := hG.indepFun_of_covariance_eq_zero
    (fun _ => (hW.1 _).aemeasurable) (fun h => (hW.1 (v h)).aemeasurable) hc
  have hind : IndepFun (W (unitDirection g)) (orthogonalResidual W g) P :=
    hi.comp (measurable_pi_apply ()) measurable_id
  refine ⟨he, hlaw, hm, hind, ?_⟩
  -- Almost-sure linearity reconstructs each fixed test from its two projections.
  intro h
  have hsum : v h + inner ℝ h (unitDirection g) • unitDirection g = h := sub_add_cancel _ _
  filter_upwards [hW.2.2.2.1 1 (inner ℝ h (unitDirection g)) (v h) (unitDirection g)]
    with ω hω
  change W h ω = W (v h) ω + W (unitDirection g) ω * inner ℝ h (unitDirection g)
  simpa only [one_smul, hsum, one_mul, mul_comm (inner ℝ h (unitDirection g))] using hω

/-- Auxiliary randomness independent of the entire isonormal process
can be adjoined to the orthogonal residual in [BI-5.1]. Independence of
each auxiliary coordinate separately is not used as a substitute. -/
theorem IsIsonormalProcess.direction_indep_residual_aux_provider
    [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (hU : Measurable U)
    (hWU : IndepFun (fun ω h => W h ω) U P) :
    Measurable (gaussianResidualWithAux W g U) ∧
    IndepFun (W (unitDirection g)) (gaussianResidualWithAux W g U) P := by
  have := hW.2.1.isProbabilityMeasure
  obtain ⟨_, _, hm, hi, _⟩ := hW.direction_decomposition_provider P W g
  have hpair : IndepFun
      (fun ω => (W (unitDirection g) ω, orthogonalResidual W g ω)) U P := by
    have ht : Measurable (fun w : H → ℝ =>
        (w (unitDirection g), fun h => w (h - inner ℝ h (unitDirection g) • unitDirection g))) :=
      (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr (fun _ => measurable_pi_apply _))
    exact hWU.comp ht measurable_id
  exact ⟨hm.prodMk hU,
    indepFun_prodMk_right P _ _ _ (hW.1 _) hm hU hi hpair⟩

/-- Product law of the scalar coordinate and the full residual in
[BI-5.1], including independent auxiliary randomness. This identifies
precisely the residual measure in the scalar-section hypotheses. -/
theorem IsIsonormalProcess.map_direction_residual_aux_provider
    [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (hU : Measurable U)
    (hWU : IndepFun (fun ω h => W h ω) U P) :
    P.map (fun ω => (W (unitDirection g) ω, gaussianResidualWithAux W g U ω)) =
      (gaussianReal 0 1).prod (P.map (gaussianResidualWithAux W g U)) := by
  have := hW.2.1.isProbabilityMeasure
  obtain ⟨hm, hi⟩ := hW.direction_indep_residual_aux_provider P W g U hU hWU
  have hlaw := (hW.direction_decomposition_provider P W g).2.1
  rw [hi.map_prod_eq_prod_map_map (hW.1 _).aemeasurable hm.aemeasurable, hlaw.map_eq]

/-- Directional Gaussian integration by parts of [BI-5.1], with independent
auxiliary randomness and an explicit jointly measurable representative.
[BI-5.2] supplies the common residual `C¹` set and the two integrability
hypotheses before the frozen-path applications in [BI-3.2] and [BI-3.3]. -/
theorem IsIsonormalProcess.integral_directional_derivative_provider
    [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (hU : Measurable U)
    (hWU : IndepFun (fun ω h => W h ω) U P)
    (Q : Ω → ℝ) (q : ℝ × ((H → ℝ) × A) → ℝ) (hq : Measurable q)
    (hC1 : HasAEC1ScalarSections (P.map (gaussianResidualWithAux W g U)) q)
    (hQ : Q =ᵐ[P] fun ω => q
      (W (unitDirection g) ω, gaussianResidualWithAux W g U ω))
    (hprod : Integrable (fun ω => W g.val ω * Q ω) P)
    (hderiv : Integrable (gaussianDirectionalDerivative W g U q) P) :
    Integrable (fun ω => W g.val ω * Q ω) P ∧
    Integrable (gaussianDirectionalDerivative W g U q) P ∧
    (∫ ω, W g.val ω * Q ω ∂P) =
      ∫ ω, gaussianDirectionalDerivative W g U q ω ∂P := by
  have := hW.2.1.isProbabilityMeasure
  refine ⟨hprod, hderiv, ?_⟩
  let Z (ω : Ω) := (W (unitDirection g) ω, gaussianResidualWithAux W g U ω)
  have hm := (hW.direction_indep_residual_aux_provider P W g U hU hWU).1
  have hZ : Measurable Z := (hW.1 _).prodMk hm
  have hmap : P.map Z =
      (gaussianReal 0 1).prod (P.map (gaussianResidualWithAux W g U)) :=
    hW.map_direction_residual_aux_provider P W g U hU hWU
  -- Almost-sure linearity identifies the original direction with the scaled scalar.
  have hnorm : ‖g.val‖ ≠ 0 := norm_ne_zero_iff.mpr g.property
  have hlin : W g.val =ᵐ[P] fun ω => ‖g.val‖ * W (unitDirection g) ω := by
    filter_upwards [hW.2.2.2.1 ‖g.val‖ 0 (unitDirection g) 0] with ω hω
    simpa only [unitDirection, NormedSpace.norm_smul_normalize, zero_smul, add_zero,
      zero_mul] using hω
  have heq : (fun ω => W g.val ω * Q ω) =ᵐ[P]
      fun ω => ‖g.val‖ * ((Z ω).1 * q (Z ω)) := by
    filter_upwards [hlin, hQ] with ω hlinω hQω
    change W g.val ω * Q ω = ‖g.val‖ * (W (unitDirection g) ω * q (Z ω))
    rw [hlinω, hQω, mul_assoc]
  -- Divide the two integrability assumptions by the nonzero norm.
  have hpr : Integrable (fun ω => (Z ω).1 * q (Z ω)) P :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hnorm) _).mp (hprod.congr heq)
  have hdi : Integrable (fun ω => scalarSectionDerivative q (Z ω)) P :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hnorm) _).mp hderiv
  have hpm : Measurable (fun z : ℝ × ((H → ℝ) × A) => z.1 * q z) :=
    measurable_fst.mul hq
  have hdm := measurable_scalarSectionDerivative_provider q hq
  have hprmap : Integrable (fun z : ℝ × ((H → ℝ) × A) => z.1 * q z) (P.map Z) :=
    (integrable_map_measure hpm.aestronglyMeasurable hZ.aemeasurable).mpr hpr
  have hdimap : Integrable (scalarSectionDerivative q) (P.map Z) :=
    (integrable_map_measure hdm.aestronglyMeasurable hZ.aemeasurable).mpr hdi
  rw [hmap] at hprmap hdimap
  -- Apply scalar-section Fubini on the independent coordinate and full residual.
  have hscalar := (integral_scalarSectionDerivative_gaussian_prod_provider
    (P.map (gaussianResidualWithAux W g U)) q hq hC1 hprmap hdimap).2.2
  have hscalarP : (∫ ω, (Z ω).1 * q (Z ω) ∂P) =
      ∫ ω, scalarSectionDerivative q (Z ω) ∂P := by
    rw [← hmap] at hscalar
    rw [integral_map hZ.aemeasurable hpm.aestronglyMeasurable,
      integral_map hZ.aemeasurable hdm.aestronglyMeasurable] at hscalar
    exact hscalar
  -- Restore the norm to recover the approved directional derivative.
  calc
    (∫ ω, W g.val ω * Q ω ∂P) =
        ∫ ω, ‖g.val‖ * ((Z ω).1 * q (Z ω)) ∂P := integral_congr_ae heq
    _ = ‖g.val‖ * (∫ ω, (Z ω).1 * q (Z ω) ∂P) := integral_const_mul _ _
    _ = ‖g.val‖ * (∫ ω, scalarSectionDerivative q (Z ω) ∂P) := congrArg _ hscalarP
    _ = ∫ ω, gaussianDirectionalDerivative W g U q ω ∂P :=
      (integral_const_mul _ _).symm

/-- The zero-direction case of [BI-5.1] needs no scalar representative:
both the Gaussian-coordinate product and the directional derivative
(defined here as zero) vanish almost surely. -/
theorem IsIsonormalProcess.integral_zero_direction_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (Q : Ω → ℝ) :
    (fun ω => W 0 ω * Q ω) =ᵐ[P] (fun _ => (0 : ℝ)) ∧
    Integrable (fun ω => W 0 ω * Q ω) P ∧
    (∫ ω, W 0 ω * Q ω ∂P) = 0 := by
  -- Almost-sure linearity forces the zero coordinate to vanish.
  have hzero : W 0 =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hW.2.2.2.1 0 0 0 0] with ω hω
    simpa only [zero_smul, add_zero, zero_mul] using hω
  have hprod : (fun ω => W 0 ω * Q ω) =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hzero] with ω hω
    rw [hω, zero_mul]
  exact ⟨hprod, (integrable_zero _ _ _).congr hprod.symm,
    (integral_congr_ae hprod).trans (integral_zero _ _ )⟩

end Isonormal

end GaussianAnalysis

end
