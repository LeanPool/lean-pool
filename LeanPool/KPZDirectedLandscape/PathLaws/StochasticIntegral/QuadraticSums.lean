/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.SpatialTaylorRemainder
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.SpatialHessian
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.IsSpatialC2
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.IsContinuousFiniteVariationProcess
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartitionHasBoundedLeftMeasurableWeights
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartitionCenteredQuadraticSum
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartitionMesh
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartition

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Simple
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.QuadraticSumsAux
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Quadratic sums -/

@[expose] public section

/-!
# Quadratic sums for vector Brownian motion

Providers of group P15 for the partition argument in [BI-3.4a].
Covariance matrices may be singular. Finite variation is pathwise.
-/

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Conditional fourth moments of a vector Brownian increment obey the
Gaussian pairing formula, including repeated coordinates and singular
covariance. This is the fourth-moment input to [BI-3.4a]. -/
theorem IsBrownianVectorOn.condExp_increment_four_provider
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s t : Set.Iic T) (hst : s ≤ t) (i j k l : ι) :
    Integrable (fun ω =>
      (B t ω i - B s ω i) * (B t ω j - B s ω j) *
        (B t ω k - B s ω k) * (B t ω l - B s ω l)) P ∧
      P[(fun ω =>
        (B t ω i - B s ω i) * (B t ω j - B s ω j) *
          (B t ω k - B s ω k) * (B t ω l - B s ω l)) | ℱ s.val] =ᵐ[P]
        (fun _ => (a i j * a k l + a i k * a j l + a i l * a j k) *
          ((t.val : ℝ) - (s.val : ℝ)) ^ 2) := by
  have : IsProbabilityMeasure P := hB.probability
  let S := (((t.val : ℝ) - (s.val : ℝ)) • a)
  have hS : S.PosSemidef := hB.posSemidef.smul
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  let f := fun x : EuclideanSpace ℝ ι => x i * x j * x k * x l
  have hf : Measurable f := by fun_prop
  have hfi : Integrable f (multivariateGaussian 0 S) :=
    integrable_four_dual_gaussian (EuclideanSpace.proj i) (EuclideanSpace.proj j)
      (EuclideanSpace.proj k) (EuclideanSpace.proj l)
  -- Transfer the Gaussian fourth moment and its integrability to the increment.
  refine ⟨(hB.hasLaw_sub s t hst).integrable_comp hfi, ?_⟩
  have hc := condExp_increment_eq_integral hB s t hst f hf hfi
  have hm := (integral_mul_four_multivariateGaussian hS i j k l).2
  dsimp only [S, Matrix.smul_apply, smul_eq_mul] at hm
  have hmoment : (∫ x, f x ∂multivariateGaussian 0 S) =
      (a i j * a k l + a i k * a j l + a i l * a j k) *
        ((t.val : ℝ) - (s.val : ℝ)) ^ 2 := by
    rw [hm]
    ring
  change P[(fun ω => f (B t ω - B s ω)) | ℱ s.val] =ᵐ[P]
    (fun _ => ∫ x, f x ∂multivariateGaussian 0 S) at hc
  rw [hmoment] at hc
  simpa only [f, WithLp.ofLp_sub, Pi.sub_apply] using hc

/-- Centered coordinate increment products have conditional mean zero
and conditional second moment `(aᵢᵢ aⱼⱼ + aᵢⱼ²) Δt²`.
These are the cell estimates used for quadratic sums in [BI-3.4a]. -/
theorem IsBrownianVectorOn.condExp_centered_increment_product_sq_provider
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s t : Set.Iic T) (hst : s ≤ t) (i j : ι) :
    let Z := fun ω => (B t ω i - B s ω i) * (B t ω j - B s ω j) -
      a i j * ((t.val : ℝ) - (s.val : ℝ))
    Integrable Z P ∧ Integrable (fun ω => (Z ω) ^ 2) P ∧
      P[Z | ℱ s.val] =ᵐ[P] (fun _ => 0) ∧
      P[(fun ω => (Z ω) ^ 2) | ℱ s.val] =ᵐ[P]
        (fun _ => (a i i * a j j + (a i j) ^ 2) *
          ((t.val : ℝ) - (s.val : ℝ)) ^ 2) := by
  have : IsProbabilityMeasure P := hB.probability
  let S := (((t.val : ℝ) - (s.val : ℝ)) • a)
  let μ := multivariateGaussian 0 S
  let d := a i j * ((t.val : ℝ) - (s.val : ℝ))
  let f := fun x : EuclideanSpace ℝ ι => x i * x j
  let g := fun x : EuclideanSpace ℝ ι => f x - d
  have hS : S.PosSemidef := hB.posSemidef.smul
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  have hf2 : Integrable (fun x => (f x) ^ 2) μ := by
    convert integrable_four_dual_gaussian (μ := μ) (EuclideanSpace.proj i)
      (EuclideanSpace.proj j) (EuclideanSpace.proj i) (EuclideanSpace.proj j) using 1
    ext x
    simp only [EuclideanSpace.coe_proj]
    dsimp only [f]
    ring
  have hLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).mpr hf2
  have hfi : Integrable f μ := hLp.integrable one_le_two
  have hgi : Integrable g μ := hfi.sub' (integrable_const d)
  have hgsqi : Integrable (fun x => (g x) ^ 2) μ := by
    have hz := (hLp.sub (memLp_const d)).integrable_sq
    simpa only [Pi.sub_def] using hz
  -- Center the second moment and expand the square using the fourth moment.
  have hfmean : (∫ x, f x ∂μ) = d := by
    simpa only [f, μ, d, S, Matrix.smul_apply, smul_eq_mul, mul_comm] using
      (integral_mul_two_multivariateGaussian hS i j).2
  have hgmean : (∫ x, g x ∂μ) = 0 := by
    rw [integral_sub hfi (integrable_const d), integral_const, probReal_univ,
      one_smul, hfmean, sub_self]
  have hfsecond : (∫ x, (f x) ^ 2 ∂μ) =
      (a i i * a j j + 2 * (a i j) ^ 2) * ((t.val : ℝ) - (s.val : ℝ)) ^ 2 := by
    have hm := (integral_mul_four_multivariateGaussian hS i j i j).2
    have hsym : a j i = a i j := hB.posSemidef.isHermitian.apply i j
    calc
      _ = ∫ x : EuclideanSpace ℝ ι, x i * x j * x i * x j ∂μ := by
        congr 1; ext x; dsimp only [f]; ring
      _ = _ := by
        rw [hm]
        dsimp only [S, Matrix.smul_apply, smul_eq_mul]
        rw [hsym]
        ring
  have hgsqmean : (∫ x, (g x) ^ 2 ∂μ) =
      (a i i * a j j + (a i j) ^ 2) * ((t.val : ℝ) - (s.val : ℝ)) ^ 2 := by
    calc
      _ = ∫ x, (f x) ^ 2 - (2 * d) * f x + d ^ 2 ∂μ := by
        congr 1; ext x; dsimp only [g]; ring
      _ = (∫ x, (f x) ^ 2 ∂μ) - (2 * d) * (∫ x, f x ∂μ) + d ^ 2 := by
        rw [integral_add (hf2.sub' (hfi.const_mul (2 * d))) (integrable_const _),
          integral_sub hf2 (hfi.const_mul (2 * d)), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      _ = _ := by rw [hfmean, hfsecond]; dsimp only [d]; ring
  -- Independence from the past transfers both centered moments conditionally.
  dsimp only
  refine ⟨(hB.hasLaw_sub s t hst).integrable_comp hgi,
    (hB.hasLaw_sub s t hst).integrable_comp hgsqi, ?_, ?_⟩
  · have hc := condExp_increment_eq_integral hB s t hst g (by fun_prop) hgi
    change P[(fun ω => g (B t ω - B s ω)) | ℱ s.val] =ᵐ[P] (fun _ => ∫ x, g x ∂μ) at hc
    rw [hgmean] at hc
    simpa only [g, f, d, PiLp.sub_apply] using hc
  · have hc := condExp_increment_eq_integral hB s t hst (fun x => (g x) ^ 2)
      (by fun_prop) hgsqi
    change P[(fun ω => (g (B t ω - B s ω)) ^ 2) | ℱ s.val] =ᵐ[P]
      (fun _ => ∫ x, (g x) ^ 2 ∂μ) at hc
    rw [hgsqmean] at hc
    simpa only [g, f, d, PiLp.sub_apply] using hc

/-- Bounded left-measurable weights give a mean-zero quadratic error
whose squared `L²` norm is at most the Gaussian cell variance times the
sum of squared cell lengths. Weights may depend on the whole filtration,
as required by the Hessian weights in [BI-3.4a]. -/
theorem IsBrownianVectorOn.integral_sq_centeredQuadraticSum_le_provider
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : TimePartition T)
    (H : Set.Iic T → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hH : p.HasBoundedLeftMeasurableWeights ℱ P H C)
    (i j : ι) :
    Integrable (p.centeredQuadraticSum B a H i j) P ∧
      Integrable (fun ω => (p.centeredQuadraticSum B a H i j ω) ^ 2) P ∧
      (∫ ω, p.centeredQuadraticSum B a H i j ω ∂P) = 0 ∧
      (∫ ω, (p.centeredQuadraticSum B a H i j ω) ^ 2 ∂P) ≤
        C ^ 2 * (a i i * a j j + (a i j) ^ 2) *
          ∑ k : Fin p.count,
            ((p.point k.succ).val - (p.point k.castSucc).val : ℝ) ^ 2 := by
  have : IsProbabilityMeasure P := hB.probability
  let Z := fun k : Fin p.count => fun ω =>
    (B (p.point k.succ) ω i - B (p.point k.castSucc) ω i) *
    (B (p.point k.succ) ω j - B (p.point k.castSucc) ω j) -
    a i j * ((p.point k.succ).val - (p.point k.castSucc).val : ℝ)
  let W := fun k : Fin p.count => fun ω => H (p.point k.castSucc) ω * Z k ω
  let K := a i i * a j j + (a i j) ^ 2
  have hord (k : Fin p.count) : p.point k.castSucc ≤ p.point k.succ :=
    p.monotone_point (Fin.castSucc_le_succ k)
  have hc (k : Fin p.count) := hB.condExp_centered_increment_product_sq_provider
    (p.point k.castSucc) (p.point k.succ) (hord k) i j
  have hZ (k : Fin p.count) : MemLp (Z k) 2 P :=
    (memLp_two_iff_integrable_sq (hc k).1.aestronglyMeasurable).mpr (hc k).2.1
  have hHtop (k : Fin p.count) : MemLp (H (p.point k.castSucc)) ∞ P :=
    MemLp.of_bound (((hH.1 k).mono (ℱ.le _) le_rfl).aestronglyMeasurable) C
      (by simpa only [Real.norm_eq_abs] using hH.2 k)
  have hW (k : Fin p.count) : MemLp (W k) 2 P := (hHtop k).fun_mul (hZ k)
  have hmW (k : Fin p.count) : Measurable[ℱ (p.point k.succ).val] (W k) := by
    have hmr := hB.adapted (p.point k.succ)
    have hml := (hB.adapted (p.point k.castSucc)).mono (ℱ.mono (hord k)) le_rfl
    exact ((hH.1 k).mono (ℱ.mono (hord k)) le_rfl).mul
      ((((EuclideanSpace.proj i).measurable.comp hmr).sub
          ((EuclideanSpace.proj i).measurable.comp hml)).mul
        (((EuclideanSpace.proj j).measurable.comp hmr).sub
          ((EuclideanSpace.proj j).measurable.comp hml)) |>.sub measurable_const)
  -- Conditioning each cell at its left endpoint kills its centered product.
  have hce (k : Fin p.count) : P[W k | ℱ (p.point k.castSucc).val] =ᵐ[P] (fun _ => 0) := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hH.1 k).stronglyMeasurable
      ((hW k).integrable one_le_two) (hc k).1
    simp only [Pi.mul_def] at hpull
    filter_upwards [hpull, (hc k).2.2.1] with ω hp hz
    change P[Z k | ℱ (p.point k.castSucc).val] ω = 0 at hz
    simpa only [W, hz, mul_zero] using hp
  have hmean (k : Fin p.count) : (∫ ω, W k ω ∂P) = 0 := by
    rw [← integral_condExp (ℱ.le (p.point k.castSucc).val)]
    exact integral_eq_zero_of_ae (hce k)
  -- Distinct cells are orthogonal, including repeated partition points.
  have hordered (k l : Fin p.count) (hkl : k < l) :
      (∫ ω, W k ω * W l ω ∂P) = 0 := by
    have htime : p.point k.succ ≤ p.point l.castSucc := p.monotone_point
      (show k.succ ≤ l.castSucc from hkl)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      ((hmW k).mono (ℱ.mono htime) le_rfl).stronglyMeasurable
      ((hW k).integrable_mul (hW l)) ((hW l).integrable one_le_two)
    simp only [Pi.mul_def] at hpull
    rw [← integral_condExp (ℱ.le (p.point l.castSucc).val)]
    apply integral_eq_zero_of_ae
    filter_upwards [hpull, hce l] with ω hp hz
    simpa only [hz, mul_zero, Pi.zero_apply] using hp
  have hoff (k l : Fin p.count) (hkl : k ≠ l) : (∫ ω, W k ω * W l ω ∂P) = 0 := by
    obtain hlt | hgt := lt_or_gt_of_ne hkl
    · exact hordered k l hlt
    · simpa only [mul_comm] using hordered l k hgt
  have hsum := integral_sq_sum_of_orthogonal W hW hoff
  -- Bound each diagonal term by C² times the Gaussian cell variance.
  have hdiag (k : Fin p.count) : (∫ ω, (W k ω) ^ 2 ∂P) ≤
      C ^ 2 * K * ((p.point k.succ).val - (p.point k.castSucc).val : ℝ) ^ 2 := by
    have hvar : (∫ ω, (Z k ω) ^ 2 ∂P) =
        K * ((p.point k.succ).val - (p.point k.castSucc).val : ℝ) ^ 2 := by
      rw [← integral_condExp (ℱ.le (p.point k.castSucc).val),
        integral_congr_ae (hc k).2.2.2, integral_const, probReal_univ, one_smul]
    calc
      _ ≤ ∫ ω, C ^ 2 * (Z k ω) ^ 2 ∂P := by
        apply integral_mono_ae (hW k).integrable_sq ((hc k).2.1.const_mul _)
        filter_upwards [hH.2 k] with ω hω
        dsimp only [W]
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr hω
      _ = _ := by rw [integral_const_mul, hvar]; ring
  refine ⟨(memLp_finsetSum _ (fun k _ => hW k)).integrable one_le_two, hsum.1, ?_, ?_⟩
  · change (∫ ω, ∑ k, W k ω ∂P) = 0
    rw [integral_finsetSum _ (fun k _ => (hW k).integrable one_le_two)]
    exact Finset.sum_eq_zero fun k _ => hmean k
  · change (∫ ω, (∑ k, W k ω) ^ 2 ∂P) ≤ _
    rw [hsum.2, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hdiag k

private theorem cell_length_le_mesh {T : ℝ≥0} (p : TimePartition T) (k : Fin p.count) :
    ((p.point k.succ).val - (p.point k.castSucc).val : ℝ) ≤ (p.mesh : ℝ) := by
  have hle : (p.point k.castSucc).val ≤ (p.point k.succ).val :=
    p.monotone_point (Fin.castSucc_le_succ k)
  rw [← NNReal.coe_sub hle]
  exact_mod_cast (Finset.le_sup (f := fun k : Fin p.count =>
    (p.point k.succ).val - (p.point k.castSucc).val) (Finset.mem_univ k))

private theorem sum_cell_length {T : ℝ≥0} (p : TimePartition T) :
    (∑ k : Fin p.count, ((p.point k.succ).val - (p.point k.castSucc).val : ℝ)) = T := by
  have hfirst := Fin.sum_univ_succ (fun k : Fin (p.count + 1) => ((p.point k).val : ℝ))
  have hlast := Fin.sum_univ_castSucc (fun k : Fin (p.count + 1) => ((p.point k).val : ℝ))
  rw [p.first] at hfirst
  rw [p.last] at hlast
  simp only [NNReal.coe_zero, zero_add] at hfirst
  rw [Finset.sum_sub_distrib]
  linarith only [hfirst, hlast]

private theorem sum_sq_cell_length_le {T : ℝ≥0} (p : TimePartition T) :
    (∑ k : Fin p.count, ((p.point k.succ).val - (p.point k.castSucc).val : ℝ) ^ 2) ≤
      (p.mesh : ℝ) * T := by
  calc
    _ ≤ ∑ k : Fin p.count, (p.mesh : ℝ) *
        ((p.point k.succ).val - (p.point k.castSucc).val : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (cell_length_le_mesh p k)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (p.monotone_point (Fin.castSucc_le_succ k))))
    _ = _ := by rw [← Finset.mul_sum, sum_cell_length]

/-- Along deterministic partitions of vanishing mesh, bounded adapted
left-endpoint quadratic errors tend to zero in `L²` and in probability.
The weights may change with the partition; [BI-3.4a]. -/
theorem IsBrownianVectorOn.tendsto_centeredQuadraticSum_provider
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (H : ℕ → Set.Iic T → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ n, (p n).HasBoundedLeftMeasurableWeights ℱ P (H n) C)
    (i j : ι) :
    (∀ n, Integrable
      (fun ω => ((p n).centeredQuadraticSum B a (H n) i j ω) ^ 2) P) ∧
      Tendsto (fun n => ∫ ω,
        ((p n).centeredQuadraticSum B a (H n) i j ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n => (p n).centeredQuadraticSum B a (H n) i j)
        atTop (fun _ => 0) := by
  have : IsProbabilityMeasure P := hB.probability
  let Q := fun n => (p n).centeredQuadraticSum B a (H n) i j
  let K := C ^ 2 * (a i i * a j j + (a i j) ^ 2)
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (hB.posSemidef.diag_nonneg (i := i)) (hB.posSemidef.diag_nonneg (i := j)))
      (sq_nonneg _))
  have hb n := hB.integral_sq_centeredQuadraticSum_le_provider (p n) (H n) C hC (hH n) i j
  have hi n : Integrable (fun ω => (Q n ω) ^ 2) P := (hb n).2.1
  have ht : Tendsto (fun n => ∫ ω, (Q n ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => (K * (p n).mesh) * (T : ℝ)) atTop (𝓝 0) := by
      have hm0 : Tendsto (fun n => ((p n).mesh : ℝ)) atTop (𝓝 0) :=
        (NNReal.continuous_coe.tendsto 0).comp hmesh
      simpa only [mul_zero, zero_mul] using (hm0.const_mul K).mul_const (T : ℝ)
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) hm
    exact (hb n).2.2.2.trans (by
      change K * _ ≤ _
      calc
        _ ≤ K * ((p n).mesh * (T : ℝ)) := mul_le_mul_of_nonneg_left (sum_sq_cell_length_le (p n)) hK
        _ = _ := mul_assoc _ _ _ |>.symm)
  refine ⟨hi, ht, ?_⟩
  -- L² convergence implies convergence in probability.
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  change Tendsto (fun n => eLpNorm (Q n - (fun _ => 0)) 2 P) atTop (𝓝 0)
  have hn n : MemLp (Q n) 2 P := (memLp_two_iff_integrable_sq (hb n).1.aestronglyMeasurable).mpr (hi
    n)
  have he n : eLpNorm (Q n - (fun _ => 0)) 2 P =
      ENNReal.ofReal ((∫ ω, (Q n ω) ^ 2 ∂P) ^ (1 / 2 : ℝ)) := by
    simp only [Pi.sub_def, sub_zero]
    rw [(hn n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    norm_num
  simp only [he]
  have hr := (Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).tendsto 0 |>.comp ht
  have hr' : Tendsto (fun n => (∫ ω, (Q n ω) ^ 2 ∂P) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hr
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hr'

/-- For a continuous path and a path of finite variation, the sum of the
products of their increment norms vanishes as the mesh tends to zero.
Apply this pathwise with `(M,A)` and `(A,A)` to remove all quadratic
finite-variation terms in [BI-3.4a]. No variation moment is assumed. -/
theorem TimePartition.tendsto_sum_norm_mul_norm_of_boundedVariation_provider
    {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {T : ℝ≥0} (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (f : Set.Iic T → E) (g : Set.Iic T → G)
    (hf : Continuous f) (hg : BoundedVariationOn g Set.univ) :
    Tendsto (fun n => ∑ k : Fin (p n).count,
      ‖f ((p n).point k.succ) - f ((p n).point k.castSucc)‖ *
        ‖g ((p n).point k.succ) - g ((p n).point k.castSucc)‖)
      atTop (𝓝 0) := by
  have hcompact : IsCompact (Set.Iic T) := by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  have : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp hcompact
  apply tendsto_sum_norm_mul_norm_of_small_cells (fun n => (p n).count)
    (fun n => (p n).point) (fun n => (p n).monotone_point) ?_ f g hf hg
  intro δ hδ
  have hm : Tendsto (fun n => ((p n).mesh : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hmesh
  filter_upwards [hm.eventually_lt_const hδ] with n hn k
  have hord : (p n).point k.castSucc ≤ (p n).point k.succ :=
    (p n).monotone_point (Fin.castSucc_le_succ k)
  have hd : dist ((p n).point k.succ) ((p n).point k.castSucc) =
      (((p n).point k.succ).val - ((p n).point k.castSucc).val : ℝ) := by
    rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hord))]
  rw [hd]
  exact (cell_length_le_mesh (p n) k).trans_lt hn

/-- The sums of squared increments of Brownian motion plus a continuous
random finite-variation path converge in probability to `T * trace a`.
In particular these sums are tight, as needed for the Taylor remainder
in [BI-3.4a]. Adaptedness of the finite-variation path is unnecessary here. -/
theorem IsBrownianVectorOn.tendsto_sum_sq_norm_add_finiteVariation_provider
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P) :
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      ‖(B ((p n).point k.succ) ω + A ((p n).point k.succ) ω) -
        (B ((p n).point k.castSucc) ω + A ((p n).point k.castSucc) ω)‖ ^ 2)
      atTop (fun _ => (T : ℝ) * ∑ i, a i i) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let S := fun n ω => ∑ k : Fin (p n).count,
    ‖B ((p n).point k.succ) ω - B ((p n).point k.castSucc) ω‖ ^ 2
  let X := fun n ω => ∑ k : Fin (p n).count,
    ‖(B ((p n).point k.succ) ω + A ((p n).point k.succ) ω) -
      (B ((p n).point k.castSucc) ω + A ((p n).point k.castSucc) ω)‖ ^ 2
  let Q := fun i n => (p n).centeredQuadraticSum B a (fun _ _ => 1) i i
  have hmB (u : Set.Iic T) : Measurable (B u) := (hB.adapted u).mono (ℱ.le _) le_rfl
  have hmA (u : Set.Iic T) : Measurable (A u) := hA.1 u
  have hmS n : Measurable (S n) := by dsimp only [S]; fun_prop
  have hmX n : Measurable (X n) := by dsimp only [X]; fun_prop
  have hmQ i n : Measurable (Q i n) := by
    change Measurable (fun ω => ∑ k : Fin (p n).count, (1 : ℝ) *
      ((B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i) *
        (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i) -
        a i i * (((p n).point k.succ).val - ((p n).point k.castSucc).val : ℝ)))
    fun_prop
  have hQ i : TendstoInMeasure P (Q i) atTop (fun _ => 0) :=
    (hB.tendsto_centeredQuadraticSum_provider p hmesh (fun _ _ _ => 1) 1 (by norm_num)
      (fun _ => ⟨fun _ => measurable_const, fun _ => Filter.Eventually.of_forall
        fun _ => by norm_num⟩) i i).2.2
  -- The trace of the coordinate quadratic sums is the squared Euclidean increment sum.
  have hid n ω : (∑ i, Q i n ω) = S n ω - (T : ℝ) * ∑ i, a i i := by
    calc
      _ = ∑ i, ((∑ k : Fin (p n).count,
          (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i) ^ 2) - a i i * (T : ℝ))
            := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [Q, TimePartition.centeredQuadraticSum]
        simp only [one_mul, ← pow_two]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cell_length]
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [Finset.sum_comm]
        dsimp only [S]
        simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        ring
  have hsum := tendstoInMeasure_real_sum_zero Q hmQ hQ
  have hS : TendstoInMeasure P S atTop (fun _ => (T : ℝ) * ∑ i, a i i) := by
    have hc := tendstoInMeasure_of_tendsto_ae (μ := P)
      (fun _ => aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ => (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (T : ℝ) * ∑ i, a i i) atTop (𝓝 _)))
    have hh := tendstoInMeasure_real_binary (fun n ω => ∑ i, Q i n ω)
      (fun _ _ => (T : ℝ) * ∑ i, a i i) (fun _ => 0) (fun _ => (T : ℝ) * ∑ i, a i i)
      (fun n => Finset.measurable_sum _ (fun i _ => hmQ i n)) (fun _ => measurable_const)
      hsum hc (fun z => z.1 + z.2) (by fun_prop)
    simpa only [hid, sub_add_cancel, zero_add] using hh
  -- All finite-variation corrections vanish pathwise, with no moment on variation.
  have herr : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω - S n ω) atTop (𝓝 0) := by
    filter_upwards [hB.continuous, hA.2.1, hA.2.2] with ω hBω hAω hvω
    have hcompact : IsCompact (Set.Iic T) := by
      simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
    have : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp hcompact
    apply tendsto_sum_sq_norm_add_of_small_cells (fun n => (p n).count)
      (fun n => (p n).point) (fun n => (p n).monotone_point) ?_
      (fun u => B u ω) (fun u => A u ω) hBω hAω hvω
    intro δ hδ
    have hm : Tendsto (fun n => ((p n).mesh : ℝ)) atTop (𝓝 0) :=
      (NNReal.continuous_coe.tendsto 0).comp hmesh
    filter_upwards [hm.eventually_lt_const hδ] with n hn k
    rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (NNReal.coe_le_coe.mpr ((p n).monotone_point (Fin.castSucc_le_succ k))))]
    exact (cell_length_le_mesh (p n) k).trans_lt hn
  have he := tendstoInMeasure_of_tendsto_ae (fun n => ((hmX n).sub (hmS n)).aestronglyMeasurable)
    herr
  have hh := tendstoInMeasure_real_binary S (fun n ω => X n ω - S n ω)
    (fun _ => (T : ℝ) * ∑ i, a i i) (fun _ => 0) hmS
    (fun n => (hmX n).sub (hmS n)) hS he (fun z => z.1 + z.2) (by fun_prop)
  simpa only [add_sub_cancel, add_zero] using hh

/-- The sum of the absolute spatial Taylor remainders of order two
tends to zero in probability along vanishing-mesh partitions of a
Brownian path plus continuous finite variation; [BI-3.4a].
Only spatial `C²` regularity with a jointly continuous Hessian is needed,
so a `C^{1,2}` function with one-sided endpoint time derivatives supplies
the hypotheses. No global bound on the Hessian or on the variation is needed. -/
theorem IsBrownianVectorOn.tendsto_sum_abs_spatialTaylorRemainder_provider
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ} {T : ℝ≥0}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (F : Set.Iic T → EuclideanSpace ℝ ι → ℝ)
    (hF : IsSpatialC2 F) :
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      let s := (p n).point k.castSucc
      let t := (p n).point k.succ
      let x := B s ω + A s ω
      let h := (B t ω + A t ω) - x
      |spatialTaylorRemainder ⟨F, hF⟩ s x h|)
      atTop (fun _ => 0) := by
  have : IsProbabilityMeasure P := hB.probability
  let X := fun u ω => B u ω + A u ω
  let R := fun n ω => ∑ k : Fin (p n).count,
    |spatialTaylorRemainder ⟨F, hF⟩ ((p n).point k.castSucc)
      (X ((p n).point k.castSucc) ω)
      (X ((p n).point k.succ) ω - X ((p n).point k.castSucc) ω)|
  have hmX u : Measurable (X u) := ((hB.adapted u).mono (ℱ.le _) le_rfl).add (hA.1 u)
  have hFc u : Continuous (F u) := (hF.1 u).continuous
  have hDc u : Continuous (fderiv ℝ (F u)) :=
    ((hF.1 u).fderiv_right (m := 0) (by norm_num)).continuous
  have hHc u : Continuous (fderiv ℝ (fderiv ℝ (F u))) :=
    hF.2.comp (continuous_const.prodMk continuous_id)
  have hmR n : Measurable (R n) := by
    change Measurable (fun ω => R n ω)
    dsimp only [R, spatialTaylorRemainder, spatialHessian]
    fun_prop
  change TendstoInMeasure P R atTop (fun _ => 0)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hmR n).aestronglyMeasurable)).mpr
  intro ns hns
  have hsq := hB.tendsto_sum_sq_norm_add_finiteVariation_provider p hmesh A hA
  obtain ⟨r, hr, hlim⟩ := (hsq.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r, hr, ?_⟩
  filter_upwards [hlim, hB.continuous, hA.2.1] with ω hlimω hBω hAω
  have hcompact : IsCompact (Set.Iic T) := by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  have : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp hcompact
  apply tendsto_sum_abs_remainder_of_small_cells
    (fun n => (p (ns (r n))).count) (fun n => (p (ns (r n))).point) ?_
    F hF.1 hF.2 (fun u => X u ω) (hBω.add hAω) ((T : ℝ) * ∑ i, a i i) hlimω
  intro δ hδ
  have hm : Tendsto (fun n => ((p (ns (r n))).mesh : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp (hmesh.comp (hns.comp hr).tendsto_atTop)
  filter_upwards [hm.eventually_lt_const hδ] with n hn k
  rw [Subtype.dist_eq, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (NNReal.coe_le_coe.mpr ((p (ns (r n))).monotone_point (Fin.castSucc_le_succ k))))]
  exact (cell_length_le_mesh (p (ns (r n))) k).trans_lt hn


end PathLaws

end
