/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.ClosedSlab
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ExplicitDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Stopped

/-! # Feynman kac stopped product aux -/

@[expose] public section

/-! # Finite-horizon ingredients for the Feynman–Kac stopped product -/

namespace PathLaws
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The logarithmic gradient along every continuous path has a continuous finite-horizon version,
adapted to the specified Brownian filtration.
This constructs the drift used in [BI-4.5], including the terminal endpoint. -/
theorem feynmanKac_exists_continuous_log_gradient {ι : Type*} [Fintype ι] [DecidableEq ι] (μ :
  Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w
      => brownianVectorEval u.val w) μ) (x : EuclideanSpace ℝ ι) :
    ∃ U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι), (∀ w, ∀ u : Iic T, U w u = gradient (fun y
      => Real.log (feynmanKac μ D (T - u.val) y).toReal) (x + brownianVectorEval u.val w)) ∧
      (∀ u : Iic T, Measurable[ℱ u.val] (fun w => U w u)) ∧
          (∀ w, ∀ u : Iic T, Integrable (fun v : Iic
        T => U w v) ((occupationTimeMeasure T).restrict {v | v ≤ u})) := by
  -- Closed-slab regularity gives a jointly continuous spatial differential.
  obtain ⟨_, L, heq, hreg, _, _⟩ := feynmanKac_log_pde_closed_slab_provider μ ℱ T hT D hB
  obtain ⟨_, _, hD, _, _, _⟩ := hreg
  let q : Iic T → ℝ := fun u => (T : ℝ) - (u.val : ℝ)
  have hq (u : Iic T) : q u ∈ Icc 0 (T : ℝ) := by
    exact ⟨sub_nonneg.mpr (by exact_mod_cast u.property), sub_le_self _ u.val.val_nonneg⟩
  have hmap : Continuous (fun p : Iic T × EuclideanSpace ℝ ι => (q p.1, p.2))
    := (continuous_const.sub (NNReal.continuous_coe.comp continuous_fst.subtypeVal)).prodMk
    continuous_snd
  have hd : Continuous (fun p : Iic T × EuclideanSpace ℝ ι => fderiv ℝ (L (q p.1)) p.2)
    := hD.comp_continuous hmap (fun p => ⟨hq p.1, mem_univ _⟩)
  have hg : Continuous (fun p : Iic T × EuclideanSpace ℝ ι => gradient (L (q p.1)) p.2)
    := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp hd
  have hfun (u : Iic T) : L (q u) = fun y => Real.log (feynmanKac μ D (T - u.val) y).toReal := by
    funext y
    rw [show q u = ((T - u.val : ℝ≥0) : ℝ) from (NNReal.coe_sub u.property).symm]
    exact heq _ tsub_le_self y
  -- Composition uses literal continuous paths, so no pathwise exceptional event is needed.
  let U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι) := fun w => ⟨fun u => gradient (L (q u)) (x
    + brownianVectorEval u.val w), hg.comp (continuous_id.prodMk
        (continuous_const.add (FeynmanKacRegularityAux.vectorPathOn T w).continuous))⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · intro w u
    change gradient (L (q u)) _ = _
    rw [hfun]
  · intro u
    exact ((hg.comp (continuous_const.prodMk continuous_id)).measurable.comp (measurable_const.add
      (hB.adapted u)))
  · intro w u
    exact driftCorrectedProcess_time_integrable_provider U u w
/-- Reversing a closed-slab solution gives a closed-horizon Itô test, with the negative time
derivative at both endpoints. This is the backward partition test in [BI-4.5]. -/
def C12Function.ofClosedSlabBackward {ι : Type*} [Fintype ι] {T : ℝ≥0} (H G : ℝ → EuclideanSpace ℝ ι
  → ℝ) (h : IsC12OnClosedSlab T H G) : C12Function ι T := by
  have hmem (u : Iic T) : (T : ℝ) - (u.val : ℝ) ∈ Icc 0 (T : ℝ) :=
      ⟨sub_nonneg.mpr (by exact_mod_cast
    u.property), sub_le_self _ u.val.val_nonneg⟩
  have hm : Continuous (fun p : Iic T × EuclideanSpace ℝ ι => ((T : ℝ) - (p.1.val : ℝ), p.2))
    := (continuous_const.sub (NNReal.continuous_coe.comp continuous_fst.subtypeVal)).prodMk
      continuous_snd
  have hmaps (p : Iic T × EuclideanSpace ℝ ι) : ((T : ℝ) - (p.1.val : ℝ), p.2) ∈ Icc 0
      (T : ℝ) ×ˢ univ
    := ⟨hmem p.1, mem_univ _⟩
  refine {
    toFun := fun t x => H ((T : ℝ) - t) x
    timeDeriv := fun t x => -G ((T : ℝ) - t) x
    spatialC2 := ⟨fun u => h.2.1 _ (hmem u), h.2.2.2.1.comp_continuous hm hmaps⟩
    continuous := h.1.comp_continuous hm hmaps
    continuous_gradient := h.2.2.1.comp_continuous hm hmaps
    continuous_timeDeriv := (h.2.2.2.2.1.comp_continuous hm hmaps).neg
    hasDerivWithinAt := ?_ }
  intro u x
  have hd := (hasDerivAt_const (u.val : ℝ) (T : ℝ)).sub (hasDerivAt_id (u.val : ℝ))
  have hm' : MapsTo (fun t : ℝ => (T : ℝ) - t) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  convert! (h.2.2.2.2.2 _ (hmem u) x).comp (u.val : ℝ) hd.hasDerivWithinAt hm' using 1
  simp only [zero_sub, mul_neg_one]
/-- The backward heat-plus-potential equation cancels its heat generator, leaving the negative
potential term in the density calculation of [BI-4.5]. -/
theorem C12Function.ofClosedSlabBackward_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
  (H : ℝ → EuclideanSpace ℝ ι → ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (h : IsC12OnClosedSlab T H (fun t x => (1 / 2 : ℝ) * Laplacian.laplacian (H t) x + V x * H t x))
      (u : Iic T) (x : EuclideanSpace ℝ ι) :
    (C12Function.ofClosedSlabBackward H _ h).generator 1 u x = -V x * H ((T : ℝ) - (u.val : ℝ)) x
      := by
  change -((1 / 2 : ℝ) * Laplacian.laplacian (H ((T : ℝ) - (u.val : ℝ))) x + V x *
      H ((T : ℝ) - (u.val :
    ℝ)) x) + (1 / 2 : ℝ) * (∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j *
        fderiv ℝ (fderiv ℝ (H ((T : ℝ) - (u.val : ℝ)))) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) = _
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [FeynmanKacRegularityInternal.laplacian_euclidean_formula]
  ring
/-- Multiplication by the accumulated potential cancels a backward heat-plus-potential drift. The
local stochastic integrals use the original
Brownian coordinates. This is the density Itô calculation of [BI-4.5]. -/
theorem ito_integrating_factor_local {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq
  ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (F : C12Function ι T) (V : Ω → C(Iic T, ℝ)) (hV : ∀ u,
      Measurable[ℱ u.val] (fun w => V w u))
    (hcancel : ∀ u w, F.generator 1 u (B u w) = -V w u * F.toFun (u.val : ℝ) (B u w)) :
    let C := fun u w => ∫ v in Iic u, V w v ∂occupationTimeMeasure T
    ∃ I : ι → Iic T → Ω → ℝ, (∀ i, IsLocalBrownianIntegral hB i (fun u w => Real.exp (C u w) *
      F.gradient u (B u w) (EuclideanSpace.single i 1)) (I i)) ∧ ∀ᵐ w ∂P, ∀ s t : Iic T, s ≤ t →
        Real.exp (C t w) * F.toFun (t.val : ℝ) (B t w) - Real.exp (C s w) *
            F.toFun (s.val : ℝ) (B s w)
          = ∑ i, (I i t w - I i s w) := by
  obtain ⟨_, I, hI, hformula⟩ := ito_integrating_factor hB F V hV
  refine ⟨I, hI, ?_⟩
  filter_upwards [hformula] with w hw
  intro s t hst
  have he := hw.2 s t hst
  have hz (u : Iic T) : F.generator 1 u (B u w) + V w u * F.toFun (u.val : ℝ) (B u w) = 0 := by
    rw [hcancel]
    ring
  simpa only [hz, mul_zero, integral_zero, add_zero] using he
/-- Bounded derivatives of the smooth data bound the spatial differential relative to the positive
partition, uniformly over the finite horizon.
This is the differentiation bound used to globalize the density integrals in [BI-4.5]. -/
theorem feynmanKac_relative_spatial_derivative_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (μ :
  Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))) (T : ℝ≥0) (D :
      SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w)
      μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ≥0, q ≤ T → ∀ y, ‖fderiv ℝ (fun z => (feynmanKac μ D q z).toReal) y‖
      ≤ (feynmanKac μ D q y).toReal * C := by
  let C := (∫ _u : Iic T, (D.derivativeBound : ℝ) ∂occupationTimeMeasure T) + D.derivativeBound
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => D.derivativeBound.val_nonneg)
      D.derivativeBound.val_nonneg
  refine ⟨C, hC, ?_⟩
  intro q hq y
  obtain ⟨_, _, _, _, c, _, hce, hb⟩ := FeynmanKacRegularityInternal.feynmanKac_integral_derivatives
    D hB q hq
  have hfun : (fun z => (feynmanKac μ D q z).toReal) = fun z => ∫ w, feynmanKacWeight D q z w ∂μ :=
    funext fun z => (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq z).2.2.2.2
  have hc : c ≤ C := by
    rw [hce]
    dsimp only [C]
    have hp := (time_integral_restrictHorizon (⟨q, hq⟩ : Iic T) (fun _ => (D.derivativeBound : ℝ))
      continuous_const).2.2
    rw [hp]
    exact add_le_add (setIntegral_le_integral (integrable_const _) (Filter.Eventually.of_forall fun
      _ => D.derivativeBound.val_nonneg)) le_rfl
  rw [hfun, (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq y).2.2.2.2]
  exact (hb y).1.trans (mul_le_mul_of_nonneg_left hc (integral_nonneg fun w => show 0
    ≤ feynmanKacWeight D q y w from Real.exp_nonneg _))
/-- The logarithmic-gradient coordinate is the spatial partition differential divided by the
positive partition. This identifies the density coefficient with `L * U` in [BI-4.5]. -/
theorem feynmanKac_log_gradient_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι
  → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w
      => brownianVectorEval u.val w) μ) (q : ℝ≥0) (hq : q ≤ T) (y : EuclideanSpace ℝ ι) (i : ι) :
    gradient (fun z => Real.log (feynmanKac μ D q z).toReal) y i = ((feynmanKac μ D q y).toReal)⁻¹ *
      fderiv ℝ (fun z => (feynmanKac μ D q z).toReal) y (EuclideanSpace.single i 1) := by
  have hp := feynmanKac_integrable_pos_provider μ ℱ T D hB q hq y
  have hz : (feynmanKac μ D q y).toReal ≠ 0 := (ENNReal.toReal_pos hp.2.2.1.ne' hp.2.2.2.1).ne'
  have hd := ((feynmanKac_spatial_derivatives_provider μ ℱ T D hB q hq y 0 0).2.1.differentiable (by
    norm_num) y).hasFDerivAt.log hz
  have he := inner_gradient_left (𝕜 := ℝ) (f := fun z => Real.log (feynmanKac μ D q z).toReal) (x
    := y) (y := EuclideanSpace.single i 1)
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at he
  rw [he, hd.fderiv]
  rfl
/-- Every logarithmic-gradient coordinate is bounded uniformly in the starting point and the
remaining horizon. This relative derivative bound
globalizes the smooth density coefficients in [BI-4.5]. -/
theorem feynmanKac_log_gradient_coordinate_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (μ :
  Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w
      => brownianVectorEval u.val w) μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ≥0, q ≤ T → ∀ y i,
      |gradient (fun z => Real.log (feynmanKac μ D q z).toReal) y i| ≤ C := by
  obtain ⟨C, hC, hb⟩ := feynmanKac_relative_spatial_derivative_bound μ ℱ T D hB
  refine ⟨C, hC, ?_⟩
  intro q hq y i
  have hp := feynmanKac_integrable_pos_provider μ ℱ T D hB q hq y
  have hz : 0 < (feynmanKac μ D q y).toReal := ENNReal.toReal_pos hp.2.2.1.ne' hp.2.2.2.1
  rw [feynmanKac_log_gradient_coordinate μ ℱ T D hB q hq y i, abs_mul, abs_of_pos (inv_pos.mpr hz)]
  have he := (fderiv ℝ (fun z => (feynmanKac μ D q z).toReal) y).le_opNorm (EuclideanSpace.single i
    1)
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at he
  calc _ ≤ ((feynmanKac μ D q y).toReal)⁻¹ * ((feynmanKac μ D q y).toReal * C)
    := mul_le_mul_of_nonneg_left (he.trans (hb q hq y)) (inv_nonneg.mpr hz.le)
    _ = C := by rw [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]
/-- The spatial differential of a C² primitive evaluated on a linear coordinate difference;
[BI-3.4a], [BI-4.5]. -/
theorem fderiv_primitive_linear {ι : Type*} [Finite ι] (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r) (a : ℝ) (l
  : EuclideanSpace ℝ ι →L[ℝ] ℝ) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y => r (a + l y)) z = deriv r (a + l z) • l := by
  let _ := Fintype.ofFinite ι
  exact ((hr.differentiable (by norm_num) (a + l z)).hasDerivAt.comp_hasFDerivAt z
    (l.hasFDerivAt.const_add a)).fderiv
/-- The second differential retains the variance-two direction of the coordinate difference in the
stopped Itô calculation; [BI-4.5]. -/
theorem hessian_primitive_linear {ι : Type*} [Finite ι] (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r) (a : ℝ)
  (l : EuclideanSpace ℝ ι →L[ℝ] ℝ) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (fun y => r (a + l y))) z = (deriv (deriv r) (a + l z) • l).smulRight l := by
  let _ := Fintype.ofFinite ι
  have he : fderiv ℝ (fun y => r (a + l y)) = fun y => deriv r (a + l y) • l :=
    funext fun y => fderiv_primitive_linear r hr a l y
  rw [he]
  have hd : ContDiff ℝ 1 (deriv r) := (contDiff_succ_iff_deriv.mp hr).2.2
  exact (((hd.differentiable one_ne_zero (a + l z)).hasDerivAt.comp_hasFDerivAt z
    (l.hasFDerivAt.const_add a)).smul_const l).fderiv
/-- The primitive composed with a coordinate difference is a closed-horizon Itô test. Its spatial
domain is the full Euclidean space; [BI-4.5]. -/
noncomputable def primitiveDifferenceC12 {ι : Type*} [Fintype ι] (T : ℝ≥0) (r : ℝ → ℝ) (hr :
  ContDiff ℝ 2 r) (a : ℝ) (i j : ι) : C12Function ι T :=
  C12Function.ofSpatial T (fun z => r (a + (z i - z j))) (hr.comp (contDiff_const.add ((PiLp.proj (𝕜
    := ℝ) 2 (fun _ : ι => ℝ) i).contDiff.sub
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j).contDiff)))
/-- The primitive test differential is r' times the difference of the two coordinate projections,
with the specified sign; [BI-4.5]. -/
theorem primitiveDifferenceC12_gradient {ι : Type*} [Fintype ι] (T : ℝ≥0) (r : ℝ → ℝ) (hr : ContDiff
  ℝ 2 r) (a : ℝ) (i j : ι) (u : Iic T) (z v : EuclideanSpace ℝ ι) :
    (primitiveDifferenceC12 T r hr a i j).gradient u z v = deriv r (a + (z i - z j)) * (v i - v j)
      := by
  have he := congrArg (fun A : EuclideanSpace ℝ ι →L[ℝ] ℝ => A v) (fderiv_primitive_linear r hr a
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i) - (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j)) z)
  exact he
/-- Standard vector Brownian covariance gives coefficient one for the second derivative of a
primitive of a coordinate difference; [BI-4.5]. -/
theorem primitiveDifferenceC12_generator {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℝ≥0) (r : ℝ
  → ℝ) (hr : ContDiff ℝ 2 r) (a : ℝ) (i j : ι) (hij : i ≠ j)
    (u : Iic T) (z : EuclideanSpace ℝ ι) : (primitiveDifferenceC12 T r hr a i j).generator 1 u z
      = deriv (deriv r) (a + (z i - z j)) := by
  let l : EuclideanSpace ℝ ι →L[ℝ] ℝ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i) - (PiLp.proj (𝕜
    := ℝ) 2 (fun _ : ι => ℝ) j)
  change 0 + (1 / 2 : ℝ) * ∑ k, ∑ m, (1 : Matrix ι ι ℝ) k m * fderiv ℝ (fderiv ℝ (fun y => r (a + l
    y))) z (EuclideanSpace.single k 1) (EuclideanSpace.single m 1) = _
  rw [hessian_primitive_linear r hr a l z]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, zero_add, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  simp only [l, sub_apply, PiLp.proj_apply, PiLp.single_apply]
  simp [mul_sub, Finset.sum_sub_distrib, hij, hij.symm]
  ring
/-- The finite-horizon occupation measure maps to the nonnegative-time marginal used by the
stochastic integral, including both endpoints; [BI-3.4a], [BI-4.5]. -/
theorem map_occupationTimeMeasure_nnreal (T : ℝ≥0) : (occupationTimeMeasure T).map (fun v : Iic T
  => v.val) = Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ))) := by
  rw [← OccupationExponential.map_occupationTimeMeasure T, Measure.map_map (by fun_prop) (by
    fun_prop)]
  apply congrArg (fun f => Measure.map f (occupationTimeMeasure T))
  funext v
  simp only [Function.comp_def, Real.toNNReal_coe]
/-- The time-probability integral is the expectation of the literal finite-horizon occupation
integral. This converts the stopped isometry
in [BI-4.5] to the paper's iterated-integral form. -/
theorem integral_timeProbabilityMeasure_occupation {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
  [IsProbabilityMeasure Q]
    (T : ℝ≥0) (F : ℝ≥0 × Ω → ℝ) (hF : Integrable F (timeProbabilityMeasure T Q)) :
    Integrable (fun w => ∫ v : Iic T, F (v.val, w) ∂occupationTimeMeasure T) Q ∧ (∫ z,
      F z ∂timeProbabilityMeasure T Q) = ∫ w, (∫ v : Iic T, F (v.val, w) ∂occupationTimeMeasure T)
          ∂Q
      := by
  have hp : MeasurePreserving (fun v : Iic T => v.val) (occupationTimeMeasure T) (Measure.map
    Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :=
    ⟨by fun_prop, map_occupationTimeMeasure_nnreal T⟩
  have hm : MeasurePreserving (fun p : Iic T × Ω => (p.1.val, p.2))
      ((occupationTimeMeasure T).prod Q)
    (timeProbabilityMeasure T Q) := hp.prod (MeasurePreserving.id Q)
  have hfm : Integrable F (((occupationTimeMeasure T).prod Q).map (fun p : Iic T × Ω => (p.1.val,
    p.2))) := by rw [hm.map_eq]; exact hF
  have hi := (integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable).mp hfm
  have he := integral_map hm.aemeasurable hfm.aestronglyMeasurable
  rw [hm.map_eq] at he
  exact ⟨hi.integral_prod_right, he.trans (integral_prod_symm _ hi)⟩

end PathLaws
end
