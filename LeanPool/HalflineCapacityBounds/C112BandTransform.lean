/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! The bounded-band transform and adjoint in C112 Appendix B.1. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace C112

noncomputable section

/-- The Hilbert product for the two time-band transform components. -/
abbrev BandTimePair := WithLp 2 (BandTimeL2 × BandTimeL2)

private theorem bandLp_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (f : Lp ℂ 2 μ) : Integrable f μ :=
  (Lp.memLp f).integrable (by norm_num)

private theorem bandLp_norm_integral_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ * (μ univ ^ ((2 : ℝ)⁻¹)).toReal := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable f)
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ))
  · convert h using 2; norm_num

private def kernelIntegral (μ : Measure ℝ) (k : ℝ × ℝ → ℂ) (f : Lp ℂ 2 μ) :
    ℝ → ℂ := fun t ↦ ∫ u, k (t, u) * f u ∂μ

private theorem kernelIntegrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    (f : Lp ℂ 2 μ) (t : ℝ) : Integrable (fun u ↦ k (t, u) * f u) μ :=
  (bandLp_integrable f).bdd_mul (hk.comp (measurable_const.prodMk
    measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ hC (t, u))

private theorem kernelIntegral_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k : ℝ × ℝ → ℂ} {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    (f : Lp ℂ 2 μ) (t : ℝ) :
    ‖kernelIntegral μ k f t‖ ≤ C * ∫ u, ‖f u‖ ∂μ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((bandLp_integrable f).norm.const_mul C)
    (ae_of_all _ fun u ↦ by rw [norm_mul]; gcongr; exact hC (t, u))

private theorem kernelIntegral_memLp (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    (f : Lp ℂ 2 μ) : MemLp (kernelIntegral μ k f) 2 ν := by
  have hm : Measurable (fun x : ℝ × ℝ ↦ k x * f x.2) :=
    hk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact MemLp.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (C * ∫ u, ‖f u‖ ∂μ) (ae_of_all _ fun t ↦ kernelIntegral_bound hC f t)

private def kernelLp (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (kernelIntegral_memLp μ ν hk hC f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (kernelIntegral_memLp μ ν hk hC (f + g)),
      Lp.coeFn_add ((kernelIntegral_memLp μ ν hk hC f).toLp _)
        ((kernelIntegral_memLp μ ν hk hC g).toLp _),
      MemLp.coeFn_toLp (kernelIntegral_memLp μ ν hk hC f),
      MemLp.coeFn_toLp (kernelIntegral_memLp μ ν hk hC g)] with t ht hs hf hg
    change _ = (_ : ℂ) + (_ : ℂ) at hs
    rw [ht, hs, hf, hg]
    unfold kernelIntegral
    rw [← integral_add (kernelIntegrable hk hC f t) (kernelIntegrable hk hC g t)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with u hu
    change (f + g) u = f u + g u at hu
    rw [hu, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (kernelIntegral_memLp μ ν hk hC (c • f)),
      Lp.coeFn_smul c ((kernelIntegral_memLp μ ν hk hC f).toLp _),
      MemLp.coeFn_toLp (kernelIntegral_memLp μ ν hk hC f)] with t ht hs hf
    change _ = c * _ at hs
    rw [RingHom.id_apply, ht, hs, hf]
    unfold kernelIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with u hu
    change (c • f) u = c * f u at hu
    rw [hu]
    ring

private def kernelMap (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν := by
  let one : Lp ℂ 2 ν := (memLp_const (μ := ν) (p := 2) (1 : ℂ)).toLp _
  refine (kernelLp μ ν hk hC).mkContinuous
    (C * (μ univ ^ ((2 : ℝ)⁻¹)).toReal * ‖one‖) fun f ↦ ?_
  have h0 : 0 ≤ C := (norm_nonneg (k (0, 0))).trans (hC (0, 0))
  have hb : ‖kernelLp μ ν hk hC f‖ ≤ (C * ∫ u, ‖f u‖ ∂μ) * ‖one‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MemLp.coeFn_toLp (kernelIntegral_memLp μ ν hk hC f),
      MemLp.coeFn_toLp (memLp_const (μ := ν) (p := 2) (1 : ℂ))] with t ht ho
    change ‖((kernelIntegral_memLp μ ν hk hC f).toLp _) t‖ ≤ _ * ‖one t‖
    change one t = 1 at ho
    rw [ht, ho, norm_one, mul_one]
    exact kernelIntegral_bound hC f t
  refine hb.trans ?_
  calc
    (C * ∫ u, ‖f u‖ ∂μ) * ‖one‖ ≤ (C * (‖f‖ * (μ univ ^ ((2 : ℝ)⁻¹)).toReal)) * ‖one‖ := by
      gcongr
      exact bandLp_norm_integral_le f
    _ = _ := by ring

private theorem kernelMap_ae (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    (f : Lp ℂ 2 μ) :
    ⇑(kernelMap μ ν hk hC f) =ᵐ[ν] kernelIntegral μ k f :=
  MemLp.coeFn_toLp (kernelIntegral_memLp μ ν hk hC f)

private def kernelFlip (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := conj (k x.swap)

private theorem kernelFlip_measurable {k : ℝ × ℝ → ℂ} (hk : Measurable k) :
    Measurable (kernelFlip k) :=
  (Complex.continuous_conj.measurable.comp hk).comp measurable_swap

private theorem kernelFlip_bound {k : ℝ × ℝ → ℂ} {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C) :
    ∀ x, ‖kernelFlip k x‖ ≤ C := by
  intro x
  change ‖conj (k x.swap)‖ ≤ C
  rw [Complex.norm_conj]
  exact hC _

private theorem kernelMap_inner (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⟪kernelMap μ ν hk hC f, g⟫_ℂ =
      ⟪f, kernelMap ν μ (kernelFlip_measurable hk) (kernelFlip_bound hC) g⟫_ℂ := by
  have hf : Integrable (fun u ↦ conj (f u)) μ :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp (bandLp_integrable f)
  have hi : Integrable (fun z : ℝ × ℝ ↦ conj (k z) * (conj (f z.2) * g z.1)) (ν.prod μ) := by
    have hp : Integrable (fun z : ℝ × ℝ ↦ conj (f z.2) * g z.1) (ν.prod μ) :=
      ((bandLp_integrable g).mul_prod hf).congr (ae_of_all _ fun z ↦ mul_comm _ _)
    exact hp.bdd_mul (Complex.continuous_conj.measurable.comp hk).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Complex.norm_conj]; exact hC z)
  rw [L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply']
  calc
    (∫ t, conj (kernelMap μ ν hk hC f t) * g t ∂ν) =
        ∫ t, ∫ u, conj (k (t, u)) * (conj (f u) * g t) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [kernelMap_ae μ ν hk hC f] with t ht
      rw [ht, kernelIntegral, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun u ↦ by simp only [map_mul, mul_assoc]
    _ = ∫ u, ∫ t, conj (k (t, u)) * (conj (f u) * g t) ∂ν ∂μ :=
      integral_integral_swap hi
    _ = ∫ u, conj (f u) * kernelMap ν μ (kernelFlip_measurable hk) (kernelFlip_bound hC) g u ∂μ
      := by
      apply integral_congr_ae
      filter_upwards [kernelMap_ae ν μ (kernelFlip_measurable hk) (kernelFlip_bound hC) g] with u hu
      rw [hu, kernelIntegral, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ by unfold kernelFlip; simp only [Prod.swap_prod_mk]; ring

/-- The unit-modulus phase in the two rows of (B.1). -/
@[expose] def bandPhase (t u : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ) ^ 2)

private theorem bandPhase_measurable : Measurable (fun x : ℝ × ℝ ↦ bandPhase x.1 x.2) := by
  unfold bandPhase
  fun_prop

private theorem bandPhase_norm (t u : ℝ) : ‖bandPhase t u‖ = 1 := by
  unfold bandPhase
  rw [show - Complex.I * (t : ℂ) * (u : ℂ) ^ 2 = Complex.I * ((-t * u ^ 2 : ℝ) : ℂ) by
    push_cast
    ring]
  exact Complex.norm_exp_I_mul_ofReal _

private theorem conj_bandPhase (t u : ℝ) :
    conj (bandPhase t u) = Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2) := by
  simp [bandPhase, ← Complex.exp_conj, Complex.conj_I]

private def bandWeight (a b u : ℝ) : ℝ := (Ioo a b).indicator id u

private theorem bandWeight_measurable (a b : ℝ) : Measurable (bandWeight a b) :=
  measurable_id.indicator measurableSet_Ioo

private theorem bandWeight_eq {a b u : ℝ} (hu : u ∈ Ioo a b) : bandWeight a b u = u :=
  Set.indicator_of_mem hu id

private theorem bandWeight_bound (a b u : ℝ) : |bandWeight a b u| ≤ max |a| |b| := by
  by_cases hu : u ∈ Ioo a b
  · rw [bandWeight_eq hu]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hu.1.le),
      hu.2.le.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  · rw [bandWeight, Set.indicator_of_notMem hu, abs_zero]
    exact (abs_nonneg a).trans (le_max_left _ _)

private def bandWeightedPhase (a b : ℝ) (x : ℝ × ℝ) : ℂ :=
  (bandWeight a b x.2 : ℂ) * bandPhase x.1 x.2

private theorem bandWeightedPhase_measurable (a b : ℝ) :
    Measurable (bandWeightedPhase a b) :=
  (Complex.continuous_ofReal.measurable.comp ((bandWeight_measurable a b).comp measurable_snd)).mul
    bandPhase_measurable

private theorem bandWeightedPhase_bound (a b : ℝ) (x : ℝ × ℝ) :
    ‖bandWeightedPhase a b x‖ ≤ max |a| |b| := by
  rw [bandWeightedPhase, norm_mul, bandPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact bandWeight_bound a b x.2

private def bandFirst (a b : ℝ) : BandL2 a b →L[ℂ] BandTimeL2 :=
  kernelMap (BandMeasure a b) (BandMeasure (-1) 1) bandPhase_measurable
    (fun x ↦ (bandPhase_norm x.1 x.2).le)

private def bandSecond (a b : ℝ) : BandL2 a b →L[ℂ] BandTimeL2 :=
  kernelMap (BandMeasure a b) (BandMeasure (-1) 1) (bandWeightedPhase_measurable a b)
    (bandWeightedPhase_bound a b)

/-- The actual two-component transform on the complex Hilbert spaces in (B.1). -/
def bandTransform (a b : ℝ) : BandL2 a b →L[ℂ] BandTimePair :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ BandTimeL2 BandTimeL2).symm.toContinuousLinearMap.comp
    ((bandFirst a b).prod (bandSecond a b))

/-- The unweighted component in (B.1). -/
theorem bandTransform_fst_ae (a b : ℝ) (f : BandL2 a b) :
    ⇑(bandTransform a b f).fst =ᵐ[BandMeasure (-1) 1]
      fun t ↦ ∫ u in Ioo a b, bandPhase t u * f u :=
  kernelMap_ae _ _ bandPhase_measurable (fun x ↦ (bandPhase_norm x.1 x.2).le) f

/-- The momentum-weighted component in (B.1). -/
theorem bandTransform_snd_ae (a b : ℝ) (f : BandL2 a b) :
    ⇑(bandTransform a b f).snd =ᵐ[BandMeasure (-1) 1]
      fun t ↦ ∫ u in Ioo a b, (u : ℂ) * bandPhase t u * f u := by
  have h : ⇑(bandTransform a b f).snd =ᵐ[BandMeasure (-1) 1]
      kernelIntegral (BandMeasure a b) (bandWeightedPhase a b) f :=
    kernelMap_ae _ _ (bandWeightedPhase_measurable a b) (bandWeightedPhase_bound a b) f
  filter_upwards [h] with t ht
  rw [ht, kernelIntegral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo a b) measurableSet_Ioo]
    with u hu
  simp only [bandWeightedPhase, bandWeight_eq hu]

/-- The adjoint of the actual transform in (B.1) is the sum of the two positive-phase
integrals in (B.3), with the momentum weight on the second term. -/
theorem bandTransform_adjoint_ae (a b : ℝ) (g : BandTimePair) :
    ⇑((bandTransform a b).adjoint g) =ᵐ[BandMeasure a b]
      fun u ↦ (∫ t in Ioo (-1 : ℝ) 1, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2) * g.fst t) +
        (u : ℂ) * (∫ t in Ioo (-1 : ℝ) 1, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2) *
          g.snd t) := by
  let F := kernelMap (BandMeasure (-1) 1) (BandMeasure a b)
    (kernelFlip_measurable bandPhase_measurable)
    (kernelFlip_bound (fun x ↦ (bandPhase_norm x.1 x.2).le))
  let G := kernelMap (BandMeasure (-1) 1) (BandMeasure a b)
    (kernelFlip_measurable (bandWeightedPhase_measurable a b))
    (kernelFlip_bound (bandWeightedPhase_bound a b))
  have hEq : (bandTransform a b).adjoint g = F g.fst + G g.snd := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·)
      (kernelMap_inner _ _ bandPhase_measurable _ f g.fst)
      (kernelMap_inner _ _ (bandWeightedPhase_measurable a b) _ f g.snd)
  rw [hEq]
  have hF : ⇑(F g.fst) =ᵐ[BandMeasure a b] kernelIntegral (BandMeasure (-1) 1)
    (kernelFlip (fun x ↦ bandPhase x.1 x.2)) g.fst :=
    kernelMap_ae _ _ _ _ g.fst
  have hG : ⇑(G g.snd) =ᵐ[BandMeasure a b] kernelIntegral (BandMeasure (-1) 1)
    (kernelFlip (bandWeightedPhase a b)) g.snd :=
    kernelMap_ae _ _ _ _ g.snd
  filter_upwards [Lp.coeFn_add (F g.fst) (G g.snd), hF, hG,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo a b) measurableSet_Ioo]
    with u hu huF huG huIoo
  change _ = F g.fst u + G g.snd u at hu
  rw [hu, huF, huG, kernelIntegral, kernelIntegral, ← integral_const_mul]
  congr 1
  · simp only [kernelFlip, Prod.swap_prod_mk, conj_bandPhase]
  · apply integral_congr_ae
    exact ae_of_all _ fun t ↦ by
      simp only [kernelFlip, Prod.swap_prod_mk, bandWeightedPhase, bandWeight_eq huIoo,
        map_mul, Complex.conj_ofReal, conj_bandPhase, mul_assoc]

/-- The self-adjoint exchange of the two time-band channels in (B.1). -/
@[expose] def bandExchange : BandTimePair →L[ℂ] BandTimePair :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ BandTimeL2 BandTimeL2).symm.toContinuousLinearMap.comp
    ((WithLp.sndL 2 ℂ BandTimeL2 BandTimeL2).prod (WithLp.fstL 2 ℂ BandTimeL2 BandTimeL2))

@[simp]
theorem bandExchange_fst (g : BandTimePair) : (bandExchange g).fst = g.snd := rfl

@[simp]
theorem bandExchange_snd (g : BandTimePair) : (bandExchange g).snd = g.fst := rfl

/-- Exchange is self-adjoint for the Hilbert product inner product. -/
theorem bandExchange_adjoint : bandExchange.adjoint = bandExchange := by
  ext g
  apply ext_inner_left ℂ
  intro h
  simp only [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  exact add_comm _ _

/-- The continuous operator in (B.2), with its normalization and sign. -/
@[expose] def bandBackflow (a b : ℝ) : BandL2 a b →L[ℂ] BandL2 a b :=
  (-(2 * (Real.pi : ℂ))⁻¹) • (bandTransform a b).adjoint.comp (bandExchange.comp (bandTransform
    a b))

/-- The divided-difference kernel of (6), including its diagonal value. -/
@[expose] def bandBackflowKernel (u v : ℝ) : ℝ :=
  if u = v then - 2 * u / Real.pi else - Real.sin (u ^ 2 - v ^ 2) / (Real.pi * (u - v))

private theorem bandTimePhaseIntegral (d : ℝ) :
    (∫ t in Ioo (-1 : ℝ) 1, Complex.exp ((d : ℂ) * Complex.I * (t : ℂ))) =
      if d = 0 then 2 else 2 * (Real.sin d : ℂ) / (d : ℂ) := by
  by_cases hd : d = 0
  · norm_num [hd, integral_const, Measure.real_def, Real.volume_Ioo]
  · rw [ite_eq_right hd, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    rw [integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) Complex.I_ne_zero)]
    have he : Complex.exp ((d : ℂ) * Complex.I * (1 : ℝ)) -
        Complex.exp ((d : ℂ) * Complex.I * (-1 : ℝ)) = 2 * Complex.sin (d : ℂ) * Complex.I := by
      push_cast
      rw [mul_one, show (d : ℂ) * Complex.I * (-1) = (-(d : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg]
      ring
    rw [he, Complex.ofReal_sin]
    field_simp

private theorem bandBackflowKernel_phase {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (bandBackflowKernel u v : ℂ) =
      (-(2 * (Real.pi : ℂ))⁻¹) *
        ((v : ℂ) + (u : ℂ)) *
          ∫ t in Ioo (-1 : ℝ) 1, conj (bandPhase t u) * bandPhase t v := by
  have h : (∫ t in Ioo (-1 : ℝ) 1, conj (bandPhase t u) * bandPhase t v) =
      ∫ t in Ioo (-1 : ℝ) 1, Complex.exp (((u ^ 2 - v ^ 2 : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
    apply integral_congr_ae
    exact ae_of_all _ fun t ↦ by
      dsimp only
      rw [conj_bandPhase, bandPhase, ← Complex.exp_add]
      push_cast
      congr 1
      ring
  rw [h, bandTimePhaseIntegral]
  by_cases huv : u = v
  · subst v
    simp [bandBackflowKernel]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  · have hdiff : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hsum : u + v ≠ 0 := ne_of_gt (add_pos hu hv)
    have hsquare : u ^ 2 - v ^ 2 ≠ 0 := by
      rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring]
      exact mul_ne_zero hdiff hsum
    simp only [bandBackflowKernel, ite_eq_right huv, ite_eq_right hsquare, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiff' : (u : ℂ) - (v : ℂ) ≠ 0 := by exact_mod_cast hdiff
    have hsum' : (u : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast hsum
    rw [show (u : ℂ) ^ 2 - (v : ℂ) ^ 2 = ((u : ℂ) - (v : ℂ)) * ((u : ℂ) + (v : ℂ)) by ring]
    field_simp
    ring

private theorem kernelMap_integral_mul (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    (f : Lp ℂ 2 μ) {p : ℝ → ℂ} (hp : Measurable p) (hp1 : ∀ t, ‖p t‖ = 1) :
    (∫ t, p t * kernelMap μ ν hk hC f t ∂ν) =
      ∫ v, (∫ t, p t * k (t, v) ∂ν) * f v ∂μ := by
  have hi : Integrable (fun x : ℝ × ℝ ↦ p x.1 * k x * f x.2) (ν.prod μ) := by
    refine ((bandLp_integrable f).comp_snd ν).bdd_mul (c := C)
      ((hp.comp measurable_fst).mul hk).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, hp1, one_mul]
    exact hC x
  calc
    _ = ∫ t, ∫ v, p t * k (t, v) * f v ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [kernelMap_ae μ ν hk hC f] with t ht
      rw [ht, kernelIntegral, ← integral_const_mul]
      simp_rw [mul_assoc]
    _ = ∫ v, ∫ t, p t * k (t, v) * f v ∂ν ∂μ := integral_integral_swap hi
    _ = _ := by simp_rw [integral_mul_const]

/-- Equation (B.2) represents the bounded-band integral operator with the literal
ordinary backflow kernel (6). The integral is on the restricted Lebesgue measure. -/
theorem bandBackflow_ae {a b : ℝ} (ha : 0 ≤ a) (f : BandL2 a b) :
    ⇑(bandBackflow a b f) =ᵐ[BandMeasure a b]
      fun u ↦ ∫ v in Ioo a b, (bandBackflowKernel u v : ℂ) * f v := by
  let μ := BandMeasure a b
  let ν := BandMeasure (-1) 1
  let g := bandExchange (bandTransform a b f)
  have hgf : g.fst = bandSecond a b f := rfl
  have hgs : g.snd = bandFirst a b f := rfl
  filter_upwards [Lp.coeFn_smul (-(2 * (Real.pi : ℂ))⁻¹) ((bandTransform a b).adjoint g),
    bandTransform_adjoint_ae a b g,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo a b) measurableSet_Ioo]
    with u hu hgu huIoo
  let p : ℝ → ℂ := fun t ↦ conj (bandPhase t u)
  have hp : Measurable p :=
    Complex.continuous_conj.measurable.comp
      (bandPhase_measurable.comp (measurable_id.prodMk measurable_const))
  have hp1 (t : ℝ) : ‖p t‖ = 1 := by
    dsimp [p]
    rw [Complex.norm_conj, bandPhase_norm]
  have h₂ : (∫ t, p t * g.fst t ∂ν) =
      ∫ v, (∫ t, p t * bandWeightedPhase a b (t, v) ∂ν) * f v ∂μ := by
    rw [hgf]
    exact kernelMap_integral_mul _ _ (bandWeightedPhase_measurable a b)
      (bandWeightedPhase_bound a b) f hp hp1
  have h₁ : (∫ t, p t * g.snd t ∂ν) =
      ∫ v, (∫ t, p t * bandPhase t v ∂ν) * f v ∂μ := by
    rw [hgs]
    exact kernelMap_integral_mul _ _ bandPhase_measurable
      (fun x ↦ (bandPhase_norm x.1 x.2).le) f hp hp1
  have effect (k : ℝ × ℝ → ℂ) (hk : Measurable k) {C : ℝ}
      (hC : ∀ x, ‖k x‖ ≤ C) :
      Integrable (fun v ↦ (∫ t, p t * k (t, v) ∂ν) * f v) μ := by
    have hm : AEStronglyMeasurable (fun v ↦ ∫ t, p t * k (t, v) ∂ν) μ :=
      ((hp.comp measurable_fst).mul hk).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply (bandLp_integrable f).bdd_mul (c := C * ν.real univ) hm
    refine ae_of_all _ fun v ↦ norm_integral_le_of_norm_le_const ?_
    refine ae_of_all _ fun t ↦ ?_
    rw [norm_mul, hp1, one_mul]
    exact hC (t, v)
  have hgu' : ((bandTransform a b).adjoint g) u =
      (∫ t, p t * g.fst t ∂ν) + (u : ℂ) * (∫ t, p t * g.snd t ∂ν) := by
    simpa only [p, conj_bandPhase] using hgu
  change ((-(2 * (Real.pi : ℂ))⁻¹) • (bandTransform a b).adjoint g) u =
    ∫ v, (bandBackflowKernel u v : ℂ) * f v ∂μ
  change _ = (-(2 * (Real.pi : ℂ))⁻¹) * ((bandTransform a b).adjoint g) u at hu
  rw [hu, hgu', h₂, h₁, ← integral_const_mul (u : ℂ),
    ← integral_add (effect _ (bandWeightedPhase_measurable a b) (bandWeightedPhase_bound a b))
      ((effect _ bandPhase_measurable (fun x ↦ (bandPhase_norm x.1 x.2).le)).const_mul (u : ℂ)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo a b) measurableSet_Ioo]
    with v hvIoo
  have hweight : (∫ t, p t * bandWeightedPhase a b (t, v) ∂ν) =
      (v : ℂ) * ∫ t, p t * bandPhase t v ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun t ↦ by simp only [bandWeightedPhase, bandWeight_eq hvIoo]; ring
  simp only [hweight, bandBackflowKernel_phase (ha.trans_lt huIoo.1) (ha.trans_lt hvIoo.1)]
  ring

/-- The bounded-band operator is self-adjoint on complex momentum space. -/
theorem bandBackflow_isSelfAdjoint (a b : ℝ) : IsSelfAdjoint (bandBackflow a b) := by
  have hc : IsSelfAdjoint (-(2 * (Real.pi : ℂ))⁻¹) := by
    change conj (-(2 * (Real.pi : ℂ))⁻¹) = _
    rw [map_neg, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  have hJ : IsSelfAdjoint bandExchange := bandExchange_adjoint
  simpa only [ContinuousLinearMap.comp_assoc, bandBackflow] using
    hc.smul (hJ.adjoint_conj (bandTransform a b))

private theorem bandLp_integrable_norm_sq {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    Integrable (fun u ↦ ‖f u‖ ^ 2) μ := by
  have h := (Lp.memLp f).integrable_norm_rpow (by norm_num) (by simp)
  simpa [Real.rpow_natCast] using h

private theorem bandLp_norm_sq_eq {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  simp only [inner_self_eq_norm_sq_to_K]
  apply integral_congr_ae
  exact ae_of_all _ fun u ↦ by
    change (((‖f u‖ : ℂ) ^ 2) : ℂ).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem kernelMap_sum_norm_sq_le {ι : Type*}
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e) (s : Finset ι) :
    ∑ i ∈ s, ‖kernelMap μ ν hk hC (e i)‖ ^ 2 ≤ C ^ 2 * μ.real univ * ν.real univ := by
  have rowMem (t : ℝ) : MemLp (fun u ↦ conj (k (t, u))) 2 μ := by
    apply MemLp.of_bound
      (Complex.continuous_conj.measurable.comp (hk.comp (measurable_const.prodMk
        measurable_id))).aestronglyMeasurable
      C
    exact ae_of_all _ fun u ↦ by
      simpa only [Function.comp_apply, id_eq, Complex.norm_conj] using hC (t, u)
  let row (t : ℝ) : Lp ℂ 2 μ := (rowMem t).toLp _
  have rowNorm (t : ℝ) : ‖row t‖ ^ 2 ≤ C ^ 2 * μ.real univ := by
    rw [bandLp_norm_sq_eq, ← show (∫ _ : ℝ, C ^ 2 ∂μ) = C ^ 2 * μ.real univ by
      simp [integral_const, mul_comm]]
    apply integral_mono_ae (bandLp_integrable_norm_sq _) (integrable_const _)
    filter_upwards [MemLp.coeFn_toLp (rowMem t)] with u hu
    change row t u = conj (k (t, u)) at hu
    rw [hu, Complex.norm_conj]
    gcongr
    exact hC (t, u)
  have rowInner (t : ℝ) (i : ι) : kernelIntegral μ k (e i) t = ⟪row t, e i⟫_ℂ := by
    rw [kernelIntegral, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (rowMem t)] with u hu
    change row t u = conj (k (t, u)) at hu
    simp [hu, mul_comm]
  have hmeas (i : ι) : (fun t ↦ ‖kernelMap μ ν hk hC (e i) t‖ ^ 2) =ᵐ[ν]
      fun t ↦ ‖kernelIntegral μ k (e i) t‖ ^ 2 :=
    (kernelMap_ae μ ν hk hC (e i)).mono (fun _ ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht)
  have hi (i : ι) : Integrable (fun t ↦ ‖kernelIntegral μ k (e i) t‖ ^ 2) ν :=
    (bandLp_integrable_norm_sq (kernelMap μ ν hk hC (e i))).congr (hmeas i)
  simp_rw [bandLp_norm_sq_eq, integral_congr_ae (hmeas _)]
  rw [← integral_finsetSum s (fun i _ ↦ hi i),
    ← show (∫ _ : ℝ, C ^ 2 * μ.real univ ∂ν) = C ^ 2 * μ.real univ * ν.real univ by
      simp [integral_const, mul_comm]]
  apply integral_mono (integrable_finsetSum _ (fun i _ ↦ hi i)) (integrable_const _)
  intro t
  simp_rw [rowInner, norm_inner_symm (𝕜 := ℂ) (row t)]
  exact (he.sum_inner_products_le (row t)).trans (rowNorm t)

/-- A uniform finite-frame Hilbert–Schmidt bound for the native two-row band transform. -/
theorem bandTransform_sum_norm_sq_le {ι : Type*} (a b : ℝ)
    {e : ι → BandL2 a b} (he : Orthonormal ℂ e) (s : Finset ι) :
    ∑ i ∈ s, ‖bandTransform a b (e i)‖ ^ 2 ≤
      (1 + (max |a| |b|) ^ 2) * (BandMeasure a b).real univ * (BandMeasure (-1) 1).real univ := by
  have hf := kernelMap_sum_norm_sq_le (BandMeasure a b) (BandMeasure (-1) 1)
    bandPhase_measurable (C := 1) (fun x ↦ (bandPhase_norm x.1 x.2).le) he s
  have hg := kernelMap_sum_norm_sq_le (BandMeasure a b) (BandMeasure (-1) 1)
    (bandWeightedPhase_measurable a b) (bandWeightedPhase_bound a b) he s
  have hm (i : ι) : ‖bandTransform a b (e i)‖ ^ 2 =
      ‖bandFirst a b (e i)‖ ^ 2 + ‖bandSecond a b (e i)‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  simp_rw [hm, Finset.sum_add_distrib]
  calc
    _ ≤ (1 : ℝ) ^ 2 * (BandMeasure a b).real univ * (BandMeasure (-1) 1).real univ +
        (max |a| |b|) ^ 2 * (BandMeasure a b).real univ * (BandMeasure (-1) 1).real univ :=
      add_le_add hf hg
    _ = _ := by ring

/-- The literal band transform has summable squared norms on each orthonormal family. -/
theorem bandTransform_hilbertSchmidt {ι : Type*} (a b : ℝ)
    {e : ι → BandL2 a b} (he : Orthonormal ℂ e) :
    Summable (fun i ↦ ‖bandTransform a b (e i)‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (bandTransform_sum_norm_sq_le a b he)

private theorem bandExchange_norm (g : BandTimePair) : ‖bandExchange g‖ = ‖g‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp only [bandExchange_fst, bandExchange_snd, add_comm]

private theorem bandBackflow_diagonal_bound (a b : ℝ) (f : BandL2 a b) :
    ‖⟪f, bandBackflow a b f⟫_ℂ‖ ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖bandTransform a b f‖ ^ 2 := by
  change ‖⟪f, (-(2 * (Real.pi : ℂ))⁻¹) •
    (bandTransform a b).adjoint (bandExchange (bandTransform a b f))⟫_ℂ‖ ≤ _
  rw [inner_smul_right, norm_mul, norm_neg, ContinuousLinearMap.adjoint_inner_right]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [bandExchange_norm, pow_two] using
    norm_inner_le_norm (𝕜 := ℂ) (bandTransform a b f) (bandExchange (bandTransform a b f))

/-- Bounded-band backflow has uniformly summable absolute diagonals on orthonormal
families. In particular the signed eigenvalue sum is absolutely convergent. -/
theorem bandBackflow_sum_abs_inner_le {ι : Type*} (a b : ℝ)
    {e : ι → BandL2 a b} (he : Orthonormal ℂ e) (s : Finset ι) :
    ∑ i ∈ s, ‖⟪e i, bandBackflow a b (e i)⟫_ℂ‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹‖ *
        ((1 + (max |a| |b|) ^ 2) * (BandMeasure a b).real univ * (BandMeasure (-1) 1).real univ) :=
  calc
    _ ≤ ∑ i ∈ s, ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖bandTransform a b (e i)‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ ↦ bandBackflow_diagonal_bound a b (e i))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (bandTransform_sum_norm_sq_le a b he s) (norm_nonneg _)

private theorem kernelMap_adjoint (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C) :
    (kernelMap μ ν hk hC).adjoint =
      kernelMap ν μ (kernelFlip_measurable hk) (kernelFlip_bound hC) := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact kernelMap_inner μ ν hk hC f g

private theorem kernelMap_adjoint_hilbertSchmidt {ι : Type*}
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℝ × ℝ → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C)
    {e : ι → Lp ℂ 2 ν} (he : Orthonormal ℂ e) :
    Summable (fun i ↦ ‖(kernelMap μ ν hk hC).adjoint (e i)‖ ^ 2) := by
  rw [kernelMap_adjoint]
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _)
    (kernelMap_sum_norm_sq_le ν μ (kernelFlip_measurable hk) (kernelFlip_bound hC) he)

private theorem rankOne_adjoint_comp_hasSum {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (b : HilbertBasis ι ℂ F) (K L : E →L[ℂ] F)
    (hs : Summable (fun i ↦ ‖K.adjoint (b i)‖ * ‖L.adjoint (b i)‖)) :
    HasSum (fun i ↦ InnerProductSpace.rankOne ℂ (K.adjoint (b i)) (L.adjoint (b i)))
      (K.adjoint.comp L) := by
  have hr : Summable (fun i ↦ InnerProductSpace.rankOne ℂ (K.adjoint (b i)) (L.adjoint (b i))) :=
    hs.of_norm_bounded (fun i ↦ by simp)
  have hEq : (∑' i, InnerProductSpace.rankOne ℂ (K.adjoint (b i)) (L.adjoint (b i))) =
      K.adjoint.comp L := by
    ext f
    have h₁ := hr.hasSum.mapL (ContinuousLinearMap.apply ℂ E f)
    have h₂ := (b.hasSum_repr (L f)).mapL K.adjoint
    have h₂' : HasSum
        (fun i ↦ InnerProductSpace.rankOne ℂ (K.adjoint (b i)) (L.adjoint (b i)) f)
        ((K.adjoint.comp L) f) := by
      convert h₂ using 1
      · ext i
        simp [InnerProductSpace.rankOne_apply, b.repr_apply_apply,
          ContinuousLinearMap.adjoint_inner_left]
      · rfl
    exact h₁.unique h₂'
  exact hEq ▸ hr.hasSum

private theorem bandFirst_adjoint_sq_summable {ι : Type*} (a b : ℝ)
    (e : HilbertBasis ι ℂ BandTimeL2) :
    Summable (fun i ↦ ‖(bandFirst a b).adjoint (e i)‖ ^ 2) :=
  kernelMap_adjoint_hilbertSchmidt _ _ bandPhase_measurable
    (fun x ↦ (bandPhase_norm x.1 x.2).le) e.orthonormal

private theorem bandSecond_adjoint_sq_summable {ι : Type*} (a b : ℝ)
    (e : HilbertBasis ι ℂ BandTimeL2) :
    Summable (fun i ↦ ‖(bandSecond a b).adjoint (e i)‖ ^ 2) :=
  kernelMap_adjoint_hilbertSchmidt _ _ (bandWeightedPhase_measurable a b)
    (bandWeightedPhase_bound a b) e.orthonormal

private theorem summable_norm_mul_of_sq_summable {ι E : Type*} [NormedAddCommGroup E]
    {u v : ι → E} (hu : Summable (fun i ↦ ‖u i‖ ^ 2))
    (hv : Summable (fun i ↦ ‖v i‖ ^ 2)) :
    Summable (fun i ↦ ‖u i‖ * ‖v i‖) :=
  .of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i ↦ by nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]) (hu.add hv)

private theorem bandBackflow_eq_cross (a b : ℝ) :
    bandBackflow a b = (-(2 * (Real.pi : ℂ))⁻¹) •
      ((bandFirst a b).adjoint.comp (bandSecond a b) + (bandSecond a b).adjoint.comp (bandFirst
        a b)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  change ⟪g, (-(2 * (Real.pi : ℂ))⁻¹) •
      (bandTransform a b).adjoint (bandExchange (bandTransform a b f))⟫_ℂ =
    ⟪g, (-(2 * (Real.pi : ℂ))⁻¹) •
      ((bandFirst a b).adjoint (bandSecond a b f) + (bandSecond a b).adjoint (bandFirst a b f))⟫_ℂ
  simp only [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply,
    inner_add_right]
  rfl

/-- An explicit nuclear series for the literal band operator. The products of
norms are summable and the rank-one sum converges in operator norm. -/
theorem bandBackflow_nuclear {ι : Type*} (a b : ℝ) (e : HilbertBasis ι ℂ BandTimeL2) :
    ∃ u v : ι → BandL2 a b, Summable (fun i ↦ ‖u i‖ * ‖v i‖) ∧
      HasSum (fun i ↦ (-(2 * (Real.pi : ℂ))⁻¹) •
        (InnerProductSpace.rankOne ℂ (u i) (v i) + InnerProductSpace.rankOne ℂ (v i) (u i)))
        (bandBackflow a b) := by
  let K := bandFirst a b
  let L := bandSecond a b
  let u := fun i ↦ K.adjoint (e i)
  let v := fun i ↦ L.adjoint (e i)
  have hs := summable_norm_mul_of_sq_summable
    (bandFirst_adjoint_sq_summable a b e) (bandSecond_adjoint_sq_summable a b e)
  have hs' : Summable (fun i ↦ ‖v i‖ * ‖u i‖) :=
    (funext (fun i ↦ mul_comm ‖u i‖ ‖v i‖)) ▸ hs
  refine ⟨u, v, hs, ?_⟩
  rw [bandBackflow_eq_cross]
  exact ((rankOne_adjoint_comp_hasSum e K L hs).add
    (rankOne_adjoint_comp_hasSum e L K hs')).const_smul _

private theorem bandRankOne_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  have h := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)
  simpa only [InnerProductSpace.rankOne_def', ContinuousLinearMap.coe_comp, Function.comp_def]
    using h

/-- The bounded-band compression is compact, as a norm limit of the actual
finite-rank partial sums of the nuclear series. -/
theorem bandBackflow_isCompactOperator (a b : ℝ) : IsCompactOperator (bandBackflow a b) := by
  obtain ⟨_, e, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := BandTimeL2)
  obtain ⟨u, v, _, hsum⟩ := bandBackflow_nuclear a b e
  apply isCompactOperator_of_tendsto hsum
  apply Filter.Eventually.of_forall
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : BandL2 a b → BandL2 a b))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (((bandRankOne_compact (u i) (v i)).add (bandRankOne_compact (v i) (u i))).smul _).add ih

end

end C112

end
