/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Exponential coordinate tilt of a possibly singular native Gaussian

Native candidate for the scalar exponential-tilt step of the conditional Wick
recurrence. The proof uses a real linear-functional MGF, continues the scalar
MGF to the imaginary axis, and uses characteristic-function uniqueness.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix EuclideanSpace InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace C173.Call31

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The exact native real exponential moment in a linear direction. -/
private theorem integral_directional_exp (m u : E) (C : Matrix ι ι ℝ) :
    (∫ x, Real.exp ⟪u, x⟫ ∂multivariateGaussian m C) =
      Real.exp (⟪u, m⟫ + covarianceBilin (multivariateGaussian m C) u u / 2) := by
  let P := multivariateGaussian m C
  let L : StrongDual ℝ E := innerSL ℝ u
  have hL : HasLaw (fun x : E => L x)
      (gaussianReal (∫ x, L x ∂P) (variance (fun x => L x) P).toNNReal) P :=
    ⟨L.continuous.measurable.aemeasurable, IsGaussian.map_eq_gaussianReal L⟩
  have hmean : (∫ x, L x ∂P) = ⟪u, m⟫ := by
    rw [L.integral_comp_id_comm (IsGaussian.integrable_id (μ := P))]
    change L (∫ x, x ∂multivariateGaussian m C) = _
    simp only [integral_id_multivariateGaussian, L, innerSL_apply_apply]
  have hvar : variance (fun x => L x) P = covarianceBilin P u u := by
    exact (covarianceBilin_self (μ := P) IsGaussian.memLp_two_id u).symm
  have hn : 0 ≤ variance (fun x => L x) P := variance_nonneg _ _
  have hh := mgf_gaussianReal hL 1
  rw [hmean, Real.coe_toNNReal _ hn, hvar] at hh
  simpa only [mgf, one_mul, one_pow, mul_one, L, innerSL_apply_apply] using hh

/-- Every real directional exponential is integrable under the native Gaussian. -/
private theorem integrable_directional_exp (m u : E) (C : Matrix ι ι ℝ) :
    Integrable (fun x : E => Real.exp ⟪u, x⟫) (multivariateGaussian m C) := by
  have hpos : 0 < mgf (fun x : E => ⟪u, x⟫) (multivariateGaussian m C) 1 := by
    simp only [mgf, one_mul, integral_directional_exp]
    exact Real.exp_pos _
  simpa only [one_mul] using (mgf_pos_iff.mp hpos)

omit [DecidableEq ι] in
/-- Equality of every real directional MGF determines a Euclidean probability.
Only the first measure needs a stated exponential-integrability premise. -/
private theorem eq_of_directional_mgf (P Q : Measure E) [IsProbabilityMeasure P]
    [IsFiniteMeasure Q]
    (hExp : ∀ v : E, ∀ r : ℝ, Integrable (fun x => Real.exp (r * ⟪v, x⟫)) P)
    (hEq : ∀ v : E, mgf (fun x => ⟪v, x⟫) P = mgf (fun x => ⟪v, x⟫) Q) :
    P = Q := by
  apply Measure.ext_of_charFun
  funext v
  let L : StrongDual ℝ E := innerSL ℝ v
  have hStrip : integrableExpSet (fun x : E => L x) P = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    exact hExp v t
  have hM : mgf (fun x : E => L x) P = mgf (fun x : E => L x) Q := hEq v
  have hHol := eqOn_complexMGF_of_mgf hM
  have hI : (1 : ℂ) * Complex.I ∈
      {z : ℂ | z.re ∈ interior (integrableExpSet (fun x : E => L x) P)} := by
    simp [hStrip]
  have h := hHol hI
  have hMeas (R : Measure E) : AEMeasurable (fun x : E ↦ L x) R :=
    L.continuous.measurable.aemeasurable
  change complexMGF (fun x : E ↦ L x) P (((1 : ℝ) : ℂ) * Complex.I) =
    complexMGF (fun x : E ↦ L x) Q (((1 : ℝ) : ℂ) * Complex.I) at h
  rw [complexMGF_mul_I (hMeas P), complexMGF_mul_I (hMeas Q)] at h
  have hL (R : Measure E) : charFun R v = charFun (R.map (fun x : E => L x)) 1 := by
    have he : (fun x : E => InnerProductSpace.toDualMap ℝ E v x) = (fun x => L x) := by
      funext x
      rfl
    calc
      charFun R v = charFunDual R (InnerProductSpace.toDualMap ℝ E v) :=
        charFun_eq_charFunDual_toDualMap v
      _ = charFun (R.map (InnerProductSpace.toDualMap ℝ E v)) 1 :=
        charFunDual_eq_charFun_map_one _
      _ = charFun (R.map (fun x : E => L x)) 1 :=
        congrArg (fun f : E → ℝ => charFun (R.map f) 1) he
  exact (hL P).trans (h.trans (hL Q).symm)

/-- Native Gaussian tilted in any real linear direction. The mean shifts by
the covariance applied to the direction, with no inverse or nonsingularity. -/
theorem gaussian_tilt_direction_eq_map_translate (m v : E) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) :
    (multivariateGaussian m C).tilted (fun x => ⟪v, x⟫) =
      (multivariateGaussian m C).map
        (fun x => x + toEuclideanCLM (𝕜 := ℝ) C v) := by
  let P := multivariateGaussian m C
  let B := covarianceBilin P
  let d := toEuclideanCLM (𝕜 := ℝ) C v
  let P₁ := P.tilted (fun x => ⟪v,x⟫)
  let : IsProbabilityMeasure P₁ := isProbabilityMeasure_tilted
    (integrable_directional_exp m v C)
  have hd (u : E) : B u v = ⟪u,d⟫ := by
    unfold B P d
    rw [covarianceBilin_multivariateGaussian hC, inner_toEuclideanCLM]
  have hTilt (u : E) :
      (∫ x, Real.exp ⟪u,x⟫ ∂P₁) =
        Real.exp (⟪u,m⟫ + B u u/2 + ⟪u,d⟫) := by
    unfold P₁
    rw [integral_exp_tilted]
    simp_rw [Pi.add_apply, ← inner_add_left]
    change (∫ x, Real.exp ⟪v+u,x⟫ ∂multivariateGaussian m C) /
      (∫ x, Real.exp ⟪v,x⟫ ∂multivariateGaussian m C) = _
    rw [integral_directional_exp,integral_directional_exp,← Real.exp_sub]
    change Real.exp (⟪v+u,m⟫ + B (v+u) (v+u)/2 -
      (⟪v,m⟫ + B v v/2)) = Real.exp (⟪u,m⟫ + B u u/2 + ⟪u,d⟫)
    have hSym : B v u = B u v := covarianceBilin_comm _ _
    congr 1
    simp only [inner_add_left, map_add, add_apply, hSym, ← hd]
    ring
  have hmap (u : E) :
      (∫ x, Real.exp ⟪u,x⟫ ∂P.map (fun x => x+d)) =
        Real.exp (⟪u,m⟫ + B u u/2 + ⟪u,d⟫) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    have he (x : E) : Real.exp (⟪u,x⟫ + ⟪u,d⟫) = Real.exp ⟪u,x⟫ * Real.exp ⟪u,d⟫ :=
      Real.exp_add _ _
    simp_rw [inner_add_right, he]
    rw [integral_mul_const]
    change (∫ x, Real.exp ⟪u,x⟫ ∂multivariateGaussian m C) * _ = _
    rw [integral_directional_exp,← Real.exp_add]
  change P₁ = P.map (fun x => x + d)
  refine eq_of_directional_mgf _ _ ?_ ?_
  · intro u r
    have hpos : 0 < mgf (fun x : E => ⟪u,x⟫) P₁ r := by
      simp only [mgf, ← real_inner_smul_left, hTilt]
      exact Real.exp_pos _
    exact mgf_pos_iff.mp hpos
  · intro u
    funext r
    simp only [mgf, ← real_inner_smul_left, hTilt, hmap]

/-- The same tilt written with the explicit log normalizer in the
Radon–Nikodym density used by the Wick argument. -/
theorem gaussian_tilt_direction_map_translate (m v : E) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) :
    (multivariateGaussian m C).withDensity
      (fun x => ENNReal.ofReal (Real.exp
        (⟪v, x⟫ - (⟪v, m⟫ + covarianceBilin (multivariateGaussian m C) v v / 2)))) =
      (multivariateGaussian m C).map
        (fun x => x + toEuclideanCLM (𝕜 := ℝ) C v) := by
  simpa only [Measure.tilted,integral_directional_exp,Real.exp_sub] using
    gaussian_tilt_direction_eq_map_translate m v hC

/-- Native normalized coordinate tilt, literally translated by the covariance
column. The exponential factor in the left measure is the initial MGF inverse
times the coordinate exponential. -/
theorem gaussian_tilt_coordinate_map_translate (m : E) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (a : ι) (h : ℝ) :
    (multivariateGaussian m C).withDensity (fun x => ENNReal.ofReal
      (Real.exp (h*x a - (h*m a + h^2*C a a/2)))) =
      (multivariateGaussian m C).map (fun x => x + WithLp.toLp 2 (fun j => h*C j a)) := by
  let e := EuclideanSpace.basisFun ι ℝ a
  have hc (j : ι) : (toEuclideanCLM (𝕜 := ℝ) C e) j = C j a := by
    rw [ofLp_toEuclideanCLM]
    simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.col]
  have hshift : toEuclideanCLM (𝕜 := ℝ) C (h • e) =
      WithLp.toLp 2 (fun j => h*C j a) := by
    ext j
    simp [hc, PiLp.smul_apply]
  have hvar : covarianceBilin (multivariateGaussian m C) (h • e) (h • e) = h^2*C a a := by
    rw [covarianceBilin_multivariateGaussian hC, ← inner_toEuclideanCLM, hshift,
      real_inner_smul_left]
    rw [show e = EuclideanSpace.basisFun ι ℝ a from rfl, EuclideanSpace.basisFun_inner]
    simp only [pow_two]
    ring
  simpa only [e, real_inner_smul_left,EuclideanSpace.basisFun_inner,hshift,hvar] using
    gaussian_tilt_direction_map_translate m (h • e) hC

/-- Integrating an observable after the coordinate tilt is exactly
integrating its translate against the original finite Gaussian. -/
theorem integral_gaussian_coordinate_tilt (m : E) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (a : ι) (h : ℝ) (F : E → ℝ) (hF : Measurable F) :
    (∫ x, Real.exp (h*x a - (h*m a + h^2*C a a/2)) * F x
      ∂multivariateGaussian m C) =
    ∫ x, F (x + WithLp.toLp 2 (fun j => h*C j a)) ∂multivariateGaussian m C := by
  let w : E → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (h*x a - (h*m a + h^2*C a a/2)))
  have hw : Measurable w := by unfold w; fun_prop
  have hfin : ∀ᵐ x ∂multivariateGaussian m C, w x < ∞ :=
    .of_forall fun x => ENNReal.ofReal_lt_top
  calc
    _ = ∫ x, F x ∂(multivariateGaussian m C).withDensity w := by
      rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
      simp [w,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
    _ = _ := by
      unfold w
      rw [gaussian_tilt_coordinate_map_translate m hC a h,
        integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- One analytic differentiation boundary in the Wick splice. For an
occurrence polynomial F the two explicit integrability premises follow
from finite Gaussian moments, real exponential moments and Hölder. -/
theorem hasDerivAt_gaussian_coordinate_weighted (m : E) (C : Matrix ι ι ℝ)
    (a : ι) (F : E → ℝ) (hF : Measurable F)
    (hi : Integrable F (multivariateGaussian m C))
    (hbound : Integrable (fun x : E => (|x a| * Real.exp |x a|) * |F x|)
      (multivariateGaussian m C)) :
    HasDerivAt (fun t : ℝ => ∫ x, Real.exp (t*x a) * F x ∂multivariateGaussian m C)
      (∫ x, x a * F x ∂multivariateGaussian m C) 0 := by
  let P := multivariateGaussian m C
  let G (t : ℝ) (x : E) := Real.exp (t*x a)*F x
  let G' (t : ℝ) (x : E) := Real.exp (t*x a)*x a*F x
  let s : Set ℝ := Metric.ball 0 1
  have hs : s ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
  have hm (t : ℝ) : Measurable (G t) := by unfold G; fun_prop
  have hm' : Measurable (G' 0) := by unfold G'; fun_prop
  have hd (x : E) (t : ℝ) : HasDerivAt (fun u => G u x) (G' t x) t := by
    unfold G G'
    simpa only [Function.comp_def,id_eq,one_mul] using
      ((Real.hasDerivAt_exp (t*x a)).comp t
        ((hasDerivAt_id t).mul_const (x a))).mul_const (F x)
  have hb (x : E) (t : ℝ) (ht : t ∈ s) :
      ‖G' t x‖ ≤ (|x a| * Real.exp |x a|) * |F x| := by
    have ht' : |t| < 1 := by
      simpa only [s,Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    have hslope : t*x a ≤ |x a| := calc
      t*x a ≤ |t*x a| := le_abs_self _
      _ = |t| * |x a| := abs_mul _ _
      _ ≤ 1 * |x a| := mul_le_mul_of_nonneg_right ht'.le (abs_nonneg _)
      _ = _ := one_mul _
    have he : Real.exp (t*x a) ≤ Real.exp |x a| := Real.exp_le_exp.mpr hslope
    simp only [G',Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    rw [mul_comm (Real.exp (t*x a)) (|x a|)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (abs_nonneg _)
  have hg0 : Integrable (G 0) P := by simpa [G,P] using hi
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := P) (F := G) (F' := G') hs (.of_forall fun t => (hm t).aestronglyMeasurable)
    hg0 hm'.aestronglyMeasurable (.of_forall hb) hbound
    (.of_forall fun x t _ => hd x t)).2
  simpa [G,G',P] using hD

end C173.Call31
