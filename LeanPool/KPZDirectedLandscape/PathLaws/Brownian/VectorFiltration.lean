/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P1VectorFiltration.IsBrownianVectorOn
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P1VectorFiltration.BrownianVectorEval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P1VectorFiltration.BrownianVectorNaturalFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P1VectorFiltration.BrownianCoordinateDifference
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P1VectorFiltration.BrownianDisjointPairDifferences
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P1VectorFiltration.BrownianVectorFutureIncrements

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltrationAux

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.Adapted

/-!
# Vector Brownian motion in a specified filtration

General foundations for group P1 of the Brownian-invariance campaign. These are
general Brownian-motion statements; the campaign labels record their uses.
The process has its actual finite time domain, and independence refers to the
specified filtration, including when that filtration observes other coordinates.

-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Joint continuity of the observation time and the vector of continuous paths;
the Brownian evaluation map used in [BI-4.5] and [BI-4.6]. -/
theorem continuous_brownianVectorEval :
    Continuous (fun p : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => brownianVectorEval p.1 p.2) := by
  -- Compact-open evaluation is jointly continuous on the locally compact time domain.
  apply (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((continuous_apply i).comp continuous_snd).prodMk continuous_fst)

omit [DecidableEq ι] in
/-- The vector natural filtration observes every coordinate up to the
current time. This is the product path filtration in [BI-4.1] and [BI-4.5]. -/
theorem brownianVectorNaturalFiltration_eq_iSup_provider (u : ℝ≥0) :
    brownianVectorNaturalFiltration (ι := ι) u =
      ⨆ (i : ι) (v : ℝ≥0) (_ : v ≤ u),
        MeasurableSpace.comap
          (fun w : ι → C(ℝ≥0, ℝ) => w i v)
          (inferInstance : MeasurableSpace ℝ) := by
  classical
  -- Vector observations and their scalar coordinates generate the same sigma-algebra.
  change (⨆ (v : ℝ≥0) (_ : v ≤ u),
    MeasurableSpace.comap (brownianVectorEval (ι := ι) v) inferInstance) = _
  have hobs (v : ℝ≥0) :
      MeasurableSpace.comap (brownianVectorEval (ι := ι) v) inferInstance =
        ⨆ i : ι, MeasurableSpace.comap
          (fun w : ι → C(ℝ≥0, ℝ) => w i v) inferInstance := by
    change MeasurableSpace.comap
      ((WithLp.toLp 2) ∘ (fun w : ι → C(ℝ≥0, ℝ) => fun i => w i v)) _ = _
    have hto : MeasurableSpace.comap (WithLp.toLp 2 :
        (ι → ℝ) → EuclideanSpace ℝ ι) inferInstance = (inferInstance : MeasurableSpace (ι → ℝ)) :=
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding.comap_eq
    rw [← MeasurableSpace.comap_comp, hto]
    exact MeasurableSpace.comap_process_pi _
  simp_rw [hobs]
  rw [iSup_comm]
  congr 1
  funext v
  exact iSup_comm

variable {ℱ : Filtration ℝ≥0 mΩ} {a : Matrix ι ι ℝ}
variable {T : ℝ≥0}
variable {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
variable {P : Measure Ω}

/-- Every coordinate of a standard vector Brownian motion has the centered
Gaussian endpoint law, including the zero time; [BI-4.1] and [BI-4.5]. -/
theorem IsBrownianVectorOn.hasLaw_coordinate
    (hB : IsBrownianVectorOn ℱ 1 T B P) (q : Set.Iic T) (i : ι) :
    HasLaw (fun ω => B q ω i) (gaussianReal 0 q.val) P := by
  -- Pinning turns the increment from zero into the endpoint vector.
  have hv : HasLaw (B q)
      (multivariateGaussian 0 ((q.val : ℝ) • (1 : Matrix ι ι ℝ))) P := by
    have h := hB.hasLaw_sub ⟨0, T.val_nonneg⟩ q (show (0 : ℝ≥0) ≤ q.val from zero_le)
    simp only [NNReal.coe_zero, sub_zero] at h
    apply h.congr
    filter_upwards [hB.zero] with ω hω
    simp only [hω, sub_zero]
  -- Project the isotropic Gaussian vector to the specified coordinate.
  have h := (measurePreserving_eval_multivariateGaussian
    (Matrix.PosSemidef.one.smul q.val.val_nonneg) (i := i)).hasLaw.comp hv
  simp only [Function.comp_def, PiLp.zero_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  convert! h using 1
  exact congrArg (gaussianReal 0) Real.toNNReal_coe.symm

/-- Restriction to a shorter deterministic horizon preserves Brownian
motion in the same filtration. Used in [BI-3.4a], [BI-4.1] and [BI-4.5]. -/
theorem IsBrownianVectorOn.restrict_provider
    (hB : IsBrownianVectorOn ℱ a T B P)
    {S : ℝ≥0} (hST : S ≤ T) :
    IsBrownianVectorOn ℱ a S
      (fun u ω => B ⟨u.val, u.property.trans hST⟩ ω) P := by
  -- Every field restricts along the continuous inclusion of the shorter interval.
  refine ⟨hB.probability, hB.posSemidef, hB.zero, ?_, ?_, ?_, ?_⟩
  · exact fun u => hB.adapted ⟨u.val, u.property.trans hST⟩
  · filter_upwards [hB.continuous] with ω hω
    exact hω.comp (continuous_subtypeVal.subtype_mk _)
  · exact fun s t hst => hB.hasLaw_sub _ _ hst
  · exact fun s t hst => hB.indep_past _ _ hst

private theorem map_multivariateGaussian_linear
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (L : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map
      (fun x : EuclideanSpace ℝ ι => WithLp.toLp 2 (L.mulVec (fun i => x i))) =
        multivariateGaussian 0 (L * S * L.transpose) := by
  let f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    (L.toEuclideanLin).toContinuousLinearMap
  have hf : (fun x : EuclideanSpace ℝ ι =>
      WithLp.toLp 2 (L.mulVec (fun i => x i))) = f := rfl
  rw [hf]
  have hLS : (L * S * L.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same L
  have hi (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
      inner ℝ (f x) y = inner ℝ x (WithLp.toLp 2 (L.transpose.mulVec y)) := by
    change inner ℝ (WithLp.toLp 2 (L.mulVec x)) y = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change y ⬝ᵥ L.mulVec x = (L.transpose.mulVec y) ⬝ᵥ x
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  apply Measure.ext_of_charFun
  funext y
  rw [charFun_apply, integral_map f.measurable.aemeasurable (by fun_prop)]
  simp_rw [hi]
  change charFun (multivariateGaussian 0 S) (WithLp.toLp 2 (L.transpose.mulVec y)) = _
  rw [charFun_multivariateGaussian hS, charFun_multivariateGaussian hLS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 3
  apply congrArg Complex.ofReal
  change (L.transpose.mulVec y) ⬝ᵥ S.mulVec (L.transpose.mulVec y) =
    y ⬝ᵥ (L * S * L.transpose).mulVec y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  exact (Matrix.dotProduct_mulVec _ _ _).symm

/-- A deterministic linear image has covariance `L * a * L.transpose`
and remains Brownian in the original filtration. Rectangular and singular
maps are allowed, as needed in [BI-3.4a] and [BI-4.5]. -/
theorem IsBrownianVectorOn.linear_image_provider
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hB : IsBrownianVectorOn ℱ a T B P)
    (L : Matrix κ ι ℝ) :
    IsBrownianVectorOn ℱ (L * a * L.transpose) T
      (fun u ω =>
        WithLp.toLp 2
          (L.mulVec (fun i => B u ω i))) P := by
  let f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    (L.toEuclideanLin).toContinuousLinearMap
  -- Apply the deterministic map to the paths, retaining the specified filtration.
  change IsBrownianVectorOn ℱ (L * a * L.transpose) T (fun u ω => f (B u ω)) P
  refine ⟨hB.probability, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.posSemidef.mul_mul_conjTranspose_same L
  · filter_upwards [hB.zero] with ω hω
    rw [hω, map_zero]
  · exact fun u => f.measurable.comp (hB.adapted u)
  · filter_upwards [hB.continuous] with ω hω
    exact f.continuous.comp hω
  · intro s t hst
    -- The image increment is Gaussian with the pushed-forward covariance.
    have hdt : 0 ≤ (t.val : ℝ) - (s.val : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
    have hcov := map_multivariateGaussian_linear (hB.posSemidef.smul hdt) L
    have hlaw : HasLaw f
        (multivariateGaussian 0 (((t.val : ℝ) - (s.val : ℝ)) • (L * a * L.transpose)))
        (multivariateGaussian 0 (((t.val : ℝ) - (s.val : ℝ)) • a)) := by
      refine ⟨f.measurable.aemeasurable, ?_⟩
      change (multivariateGaussian 0 (((t.val : ℝ) - (s.val : ℝ)) • a)).map f = _ at hcov
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using hcov
    simpa only [Function.comp_def, map_sub] using hlaw.comp (hB.hasLaw_sub s t hst)
  · intro s t hst
    -- A measurable function of an independent increment stays independent of the past.
    have hle : MeasurableSpace.comap (fun ω => f (B t ω) - f (B s ω)) inferInstance ≤
        MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance := by
      simp only [← map_sub]
      change MeasurableSpace.comap ((⇑f) ∘ (fun ω => B t ω - B s ω)) _ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono f.measurable.comap_le
    exact indep_of_indep_of_le_left (hB.indep_past s t hst) hle

/-- The difference of distinct standard Brownian coordinates has variance
rate two in the full original filtration.
Used in [BI-3.4a], [BI-4.2] and [BI-4.5]. -/
theorem IsBrownianVectorOn.difference_provider
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (i j : ι) (hij : i ≠ j) :
    IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T
      (brownianCoordinateDifference B i j) P := by
  let L : Matrix (Fin 1) ι ℝ := fun _ k =>
    (if k = j then 1 else 0) - (if k = i then 1 else 0)
  -- The difference is the linear map with row e_j - e_i.
  have heval (x : EuclideanSpace ℝ ι) :
      WithLp.toLp 2 (L.mulVec x) =
        WithLp.toLp 2 (fun _ : Fin 1 => x j - x i) := by
    congr 1
    funext k
    simp [L, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  -- Its covariance is the squared length of this row, namely two.
  have hcov : L * (1 : Matrix ι ι ℝ) * L.transpose =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.mul_one]
    ext k l
    fin_cases k
    fin_cases l
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one,
      Matrix.transpose_apply]
    change (∑ z, L 0 z * L 0 z) = 2
    norm_num [L, mul_sub, Finset.sum_sub_distrib, hij, hij.symm]
  have h := hB.linear_image_provider L
  rw [hcov] at h
  simp only [heval] at h
  exact h

/-- The two disjoint coordinate differences of standard four-dimensional
Brownian motion have covariance rate twice the identity, in the full
four-coordinate filtration. This is the Brownian input to [BI-4.5]. -/
theorem IsBrownianVectorOn.disjoint_pair_differences_provider
    {B4 : Set.Iic T → Ω → EuclideanSpace ℝ (Fin 4)}
    (hB : IsBrownianVectorOn ℱ
      (1 : Matrix (Fin 4) (Fin 4) ℝ) T B4 P) :
    IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) T
      (brownianDisjointPairDifferences B4) P := by
  let L : Matrix (Fin 2) (Fin 4) ℝ := !![-1, 1, 0, 0; 0, 0, -1, 1]
  -- Apply the two disjoint difference rows to the full vector process.
  have heval (x : EuclideanSpace ℝ (Fin 4)) :
      WithLp.toLp 2 (L.mulVec x) =
        WithLp.toLp 2 ![x 1 - x 0, x 3 - x 2] := by
    congr 1
    funext k
    fin_cases k <;> simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  -- The rows are orthogonal and both have squared length two.
  have hcov : L * (1 : Matrix (Fin 4) (Fin 4) ℝ) * L.transpose =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      norm_num [L, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have h := hB.linear_image_provider L
  rw [hcov] at h
  simp only [heval] at h
  exact h

/-- The entire future increment family after a deterministic time is
independent of the specified past sigma-algebra.
This supplies the deterministic-time input to [BI-4.1] and [BI-4.2]. -/
theorem IsBrownianVectorOn.indep_future_provider
    (hB : IsBrownianVectorOn ℱ a T B P)
    (s : Set.Iic T) :
    Indep
      (MeasurableSpace.comap
        (brownianVectorFutureIncrements B s)
        (inferInstance :
          MeasurableSpace (Set.Icc s.val T → EuclideanSpace ℝ ι)))
      (ℱ s.val) P := by
  let := hB.probability
  -- Work on the actual finite horizon and extend finite observation independence.
  let F : Filtration (Set.Iic T) mΩ :=
    ⟨fun u => ℱ u.val, fun _ _ h => ℱ.mono h, fun u => ℱ.le u.val⟩
  exact VectorFiltrationAux.indep_future F B P hB.adapted hB.indep_past s
    (fun u : Set.Icc s.val T => (⟨u.val, u.property.2⟩ : Set.Iic T)) (fun u => u.property.1)

/-- Independent standard Brownian path laws form standard vector Brownian
motion in their joint natural filtration. Used in [BI-3.4a], [BI-4.1],
[BI-4.2] and [BI-4.5]. -/
theorem isBrownianVectorOn_pi_provider
    (W : ι → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i,
      IsBrownianReal (fun u w => w u) (W i).toMeasure)
    (T : ℝ≥0) :
    IsBrownianVectorOn
      (brownianVectorNaturalFiltration (ι := ι))
      (1 : Matrix ι ι ℝ) T
      (fun u w => brownianVectorEval u.val w)
      (Measure.pi (fun i => (W i).toMeasure)) := by
  let μ := fun i => (W i).toMeasure
  -- The independent coordinate path laws give a probability measure and pinned paths.
  refine ⟨inferInstance, Matrix.PosSemidef.one, ?_, ?_, ?_, ?_, ?_⟩
  · have hz : ∀ᵐ w ∂Measure.pi μ, ∀ i, w i 0 = 0 := ae_all_iff.mpr fun i =>
      (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hW i).eval_zero_ae_eq_zero
    filter_upwards [hz] with w hw
    change WithLp.toLp 2 (fun i => w i 0) = 0
    rw [WithLp.toLp_eq_zero]
    exact funext hw
  · intro u
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (brownianVectorEval (ι := ι) u.val) _ ≤
      ⨆ (v : ℝ≥0) (_ : v ≤ u.val), MeasurableSpace.comap (brownianVectorEval v) _
    exact le_iSup₂_of_le u.val le_rfl le_rfl
  · exact Filter.Eventually.of_forall fun w =>
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_pi fun i =>
        (w i).continuous.comp continuous_subtypeVal)
  · intro s t hst
    -- Independent scalar Gaussian increments combine to the isotropic vector law.
    have hscalar (i : ι) := VectorFiltrationAux.scalar_hasLaw_sub (hW i) hst
    have hvec := (iIndepFun_pi (fun i => (hscalar i).aemeasurable)).hasLaw_pi
      (fun i => (hscalar i).comp (measurePreserving_eval μ i).hasLaw)
    have hmap : HasLaw (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
        (multivariateGaussian 0 (((t.val : ℝ) - (s.val : ℝ)) • (1 : Matrix ι ι ℝ)))
        (Measure.pi fun _ : ι => gaussianReal 0 (t.val - s.val)) := by
      refine ⟨(WithLp.measurable_toLp _ _).aemeasurable, ?_⟩
      rw [VectorFiltrationAux.map_gaussian_pi, NNReal.coe_sub hst]
    exact hmap.comp hvec
  · intro s t hst
    -- Independence holds jointly across coordinates and their entire scalar pasts.
    have hi := VectorFiltrationAux.indepFun_pi_pairs μ
      (fun _ w => w t.val - w s.val) (fun _ w (u : Set.Iic s.val) => w u)
      (fun _ => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
      (fun _ => Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
      (fun i => VectorFiltrationAux.scalar_indep_past (hW i) hst)
    have hinc := hi.comp (WithLp.measurable_toLp 2 (ι → ℝ)) measurable_id
    apply indep_of_indep_of_le_right hinc
    rw [brownianVectorNaturalFiltration_eq_iSup_provider]
    refine iSup_le fun i => iSup₂_le fun v hv => ?_
    have hm : Measurable
        (fun f : ι → Set.Iic s.val → ℝ => f i ⟨v, hv⟩) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    change MeasurableSpace.comap ((fun f : ι → Set.Iic s.val → ℝ => f i ⟨v, hv⟩) ∘
      (fun (w : ι → C(ℝ≥0, ℝ)) i (u : Set.Iic s.val) => w i u)) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le

/-- In one dimension and the natural filtration, the finite-horizon
predicate agrees with Mathlib's Brownian motion predicate.
This supplies the scalar compatibility used in [BI-4.1] and [BI-4.2]. -/
theorem isBrownianReal_iff_forall_isBrownianVectorOn_provider
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ u, Measurable (X u)) :
    IsBrownianReal X P ↔
      ∀ T : ℝ≥0,
        IsBrownianVectorOn
          (Filtration.natural X (fun u => (hm u).stronglyMeasurable))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) T
          (fun u ω =>
            WithLp.toLp 2 (fun _ : Fin 1 => X u.val ω)) P := by
  let F := Filtration.natural X (fun u => (hm u).stronglyMeasurable)
  have hmad (u : ℝ≥0) : Measurable[F u] (X u) :=
    (Filtration.stronglyAdapted_natural (fun u => (hm u).stronglyMeasurable) u).measurable
  have hemb : Measurable (fun x : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => x)) :=
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun _ => measurable_id)
  constructor
  · intro h T
    -- Embed the scalar paths and their independent Gaussian increments.
    refine ⟨(h.hasLaw_eval 0).isProbabilityMeasure, Matrix.PosSemidef.one, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
      ext i
      exact hω
    · exact fun u => hemb.comp (hmad u.val)
    · filter_upwards [h.cont] with ω hω
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        (continuous_pi fun _ => hω.comp continuous_subtypeVal)
    · intro s t hst
      have hl := VectorFiltrationAux.hasLaw_scalar_vector
        (VectorFiltrationAux.scalar_hasLaw_sub h hst)
      rw [NNReal.coe_sub hst] at hl
      exact hl
    · intro s t hst
      have hi := (VectorFiltrationAux.scalar_indep_past h hst).comp hemb measurable_id
      change Indep (.comap (fun ω => WithLp.toLp 2 (fun _ : Fin 1 => X t.val ω - X s.val ω)) _)
        (.comap (fun ω (u : Set.Iic s.val) => X u ω) _) P at hi
      rw [← Filtration.natural_eq_comap X (fun u => (hm u).stronglyMeasurable)] at hi
      exact hi
  · intro h
    let := (h 0).probability
    -- Recover all scalar increment laws by evaluating the one-dimensional vector.
    have hstep (s t : ℝ≥0) (hst : s ≤ t) :
        HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 (t - s)) P := by
      have hl := (h t).hasLaw_sub ⟨s, hst⟩ ⟨t, le_rfl⟩ hst
      have hcov : (((t : ℝ) - (s : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sub_nonneg.mpr (by exact_mod_cast hst))
      have he := (measurePreserving_eval_multivariateGaussian (μ := 0) hcov (i := (0 : Fin
        1))).hasLaw.comp hl
      convert! he using 1
      congr 1
      simp [Matrix.smul_apply, ← NNReal.coe_sub hst]
    have hz : ∀ᵐ ω ∂P, X 0 ω = 0 := by
      filter_upwards [(h 0).zero] with ω hω
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hω
    have hi (s t : ℝ≥0) (hst : s ≤ t) :
        Indep (.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P := by
      have hb := (h t).indep_past ⟨s, hst⟩ ⟨t, le_rfl⟩ hst
      apply indep_of_indep_of_le_left hb
      have heval : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
        (measurable_pi_apply 0).comp (WithLp.measurable_ofLp _ _)
      change MeasurableSpace.comap ((fun x : EuclideanSpace ℝ (Fin 1) => x 0) ∘
        (fun ω => WithLp.toLp 2 (fun _ : Fin 1 => X t ω) -
          WithLp.toLp 2 (fun _ : Fin 1 => X s ω))) _ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono heval.comap_le
    have hlaw (t : ℝ≥0) : HasLaw (X t) (gaussianReal 0 t) P := by
      have ht := hstep 0 t zero_le
      simp only [tsub_zero] at ht
      apply ht.congr
      filter_upwards [hz] with ω hω
      simp only [hω, sub_zero]
    -- Ordered increments reconstruct the finite-dimensional Brownian laws.
    have hpre := HasIndepIncrements.isPreBrownianReal_of_hasLaw hlaw
      (VectorFiltrationAux.hasIndepIncrements_of_indep_past F X P hmad hi)
    refine ⟨hpre, ?_⟩
    -- A countable collection of finite horizons gives one global continuity event.
    have hc : ∀ᵐ ω ∂P, ∀ n : ℕ,
        Continuous (fun u : Set.Iic (n : ℝ≥0) => X u.val ω) := by
      apply ae_all_iff.mpr
      intro n
      filter_upwards [(h (n : ℝ≥0)).continuous] with ω hω
      exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp hω
    exact hc.mono fun ω hω => VectorFiltrationAux.continuous_of_nat_restriction (fun t => X t ω) hω

end PathLaws

end
