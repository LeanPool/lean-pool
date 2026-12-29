/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ReverseIntervalPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.PrefixPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.BrownianSegment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FiniteTransitionDensities
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeCovariance
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Gaussian bridge decomposition

Finite-dimensional Gaussian identification, independence of the centered bridge
and endpoint, and reassembly of the Brownian segment give the endpoint
disintegration used in [BI-4.3].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws

local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓒[" T "]" => C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)

example (v : ℝ≥0) (W : ProbabilityMeasure 𝓦) :
    (scaledPathLaw v W : Measure 𝓦) =
      (W : Measure 𝓦).map
        (fun w => Real.sqrt (v : ℝ) • w) := rfl

example (T : ℝ≥0) (x : ℝ) (w : 𝓦)
    (u : Set.Icc (0 : ℝ) (T : ℝ)) :
    brownianSegment T x w u =
      x + w ⟨u.val, u.property.1⟩ := rfl

example {T a : ℝ≥0} (ha : a ≤ T) (X : 𝓒[T])
    (u : Set.Icc (0 : ℝ) (a : ℝ)) :
    prefixPath ha X u =
      X ⟨u.val, u.property.1,
        u.property.2.trans (show (a : ℝ) ≤ (T : ℝ) from ha)⟩ := rfl

example (s t : ℝ) (X : C(↥(Set.Icc s t), ℝ))
    (u : Set.Icc s t) :
    reverseIntervalPath s t X u =
      X ⟨s + t - u.val, by
        constructor <;> linarith [u.property.1, u.property.2]⟩ := rfl

end PathLaws

namespace PathLaws.BridgeDisintegrationAux

local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓒[" T "]" => C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)

/-- Finite Gaussian vectors with matching coordinate means and covariances have the same law;
this is the finite-evaluation identification used in [BI-4.3]. -/
theorem gaussian_map_eq_of_mean_covariance
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι]
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}
    (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y ν)
    (hm : ∀ i, (∫ w, X w i ∂μ) = ∫ w, Y w i ∂ν)
    (hc : ∀ i j, cov[fun w => X w i, fun w => X w j; μ] =
      cov[fun w => Y w i, fun w => Y w j; ν]) : μ.map X = ν.map Y := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  apply Measure.ext_of_charFunDual
  ext L
  rw [hX.charFunDual_map_eq_fun, hY.charFunDual_map_eq_fun]
  let c (i : ι) := L (Pi.single i 1)
  have hL (z : ι → ℝ) : L z = ∑ i, c i * z i := by
    calc
      L z = L (∑ i, z i • Pi.single i 1) := by
        congr 1
        ext j
        simp [Pi.single_apply]
      _ = _ := by simp [c, map_sum, map_smul, smul_eq_mul, mul_comm]
  simp_rw [hL]
  have hLpX (i : ι) := (hX.eval i).memLp_two.const_mul (c i)
  have hLpY (i : ι) := (hY.eval i).memLp_two.const_mul (c i)
  have hMean : (∫ w, ∑ i, c i * X w i ∂μ) = ∫ w, ∑ i, c i * Y w i ∂ν := by
    rw [integral_finsetSum _ (fun i _ => (hLpX i).integrable (by simp)),
      integral_finsetSum _ (fun i _ => (hLpY i).integrable (by simp))]
    simp_rw [integral_const_mul, hm]
  have hVar : Var[fun w => ∑ i, c i * X w i; μ] =
      Var[fun w => ∑ i, c i * Y w i; ν] := by
    rw [variance_fun_sum hLpX, variance_fun_sum hLpY]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hc]
  rw [hMean, hVar]

private theorem gaussian_add_const {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {X : Ω → E} (hX : HasGaussianLaw X μ) (c : E) :
    HasGaussianLaw (fun w => X w + c) μ := by
  have hm : Measurable (fun z : E => z + c) := by fun_prop
  refine ⟨hm.comp_aemeasurable hX.aemeasurable, ?_⟩
  change IsGaussian (μ.map ((fun z : E => z + c) ∘ X))
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX.aemeasurable]
  have := hX.isGaussian_map
  infer_instance

/-- The scaled affine bridge has the usual Gaussian mean and covariance;
this supplies reversal and bridge addition in [BI-4.3]. -/
theorem bridge_scaled_eval {ι : Type*} [Finite ι]
    {s t : ℝ} (h : s < t) (x y c : ℝ)
    (P : Measure C(ℝ≥0, ℝ)) (hW : IsPreBrownianReal (fun u w => w u) P)
    (τ : ι → Set.Icc s t) :
    let X := fun (w : C(ℝ≥0, ℝ)) (i : ι) => brownianBridgePath h x y (c • w) (τ i)
    HasGaussianLaw X P ∧
      (∀ i, (∫ w, X w i ∂P) = x + ((τ i).val - s) / (t - s) * (y - x)) ∧
      ∀ i j, cov[fun w => X w i, fun w => X w j; P] =
        c ^ 2 * (min ((τ i).val - s) ((τ j).val - s) -
          ((τ i).val - s) * ((τ j).val - s) / (t - s)) := by
  let : Fintype ι := Fintype.ofFinite ι
  dsimp only
  let Z := fun (w : C(ℝ≥0, ℝ)) (i : ι) => brownianBridgePath h 0 0 w (τ i)
  let m := fun i => x + ((τ i).val - s) / (t - s) * (y - x)
  have hZ := hasGaussianLaw_brownianBridgePath_eval h 0 0 P hW τ
  have hEq (w : C(ℝ≥0, ℝ)) (i : ι) :
      brownianBridgePath h x y (c • w) (τ i) = c * Z w i + m i := by
    change c * w ⟨(τ i).val - s, _⟩ - ((τ i).val - s) / (t - s) *
      (c * w ⟨t - s, _⟩) + x + ((τ i).val - s) / (t - s) * (y - x) =
      c * (w ⟨(τ i).val - s, _⟩ - ((τ i).val - s) / (t - s) * w ⟨t - s, _⟩ +
        0 + ((τ i).val - s) / (t - s) * (0 - 0)) + m i
    dsimp [m]
    ring
  have hG : HasGaussianLaw (fun w i => c * Z w i + m i) P :=
    gaussian_add_const (hZ.1.fun_smul c) m
  have hMean (i : ι) : (∫ w, Z w i ∂P) = 0 := by
    simpa only [zero_add, sub_self, mul_zero] using (hZ.2.1 i).2
  have hLp (i : ι) := (hZ.1.eval i).memLp_two
  have := hG.isProbabilityMeasure
  simp_rw [hEq]
  refine ⟨hG, fun i => ?_, fun i j => ?_⟩
  · rw [integral_add ((hLp i).integrable (by simp) |>.const_mul c) (integrable_const _),
      integral_const_mul, hMean]
    simp only [mul_zero, zero_add, integral_const, probReal_univ, one_smul]
    rfl
  · rw [covariance_add_const_left, covariance_add_const_right,
      covariance_const_mul_left, covariance_const_mul_right, hZ.2.2]
    · ring
    · exact ((hLp j).integrable (by simp)).const_mul c
    · exact ((hLp i).integrable (by simp)).const_mul c

/-- Independent finite Gaussian vectors have a jointly Gaussian difference, with means
subtracted and covariance matrices added, as used in [BI-4.3]. -/
theorem gaussian_difference_prod {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite ι]
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}
    (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y ν) :
    HasGaussianLaw (fun p : Ω × Ω' => Y p.2 - X p.1) (μ.prod ν) ∧
    (∀ i, (∫ p, Y p.2 i - X p.1 i ∂μ.prod ν) =
      (∫ w, Y w i ∂ν) - ∫ w, X w i ∂μ) ∧
    ∀ i j, cov[fun p => Y p.2 i - X p.1 i, fun p => Y p.2 j - X p.1 j; μ.prod ν] =
      cov[fun w => Y w i, fun w => Y w j; ν] +
        cov[fun w => X w i, fun w => X w j; μ] := by
  let : Fintype ι := Fintype.ofFinite ι
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  have hXf : HasGaussianLaw (fun p : Ω × Ω' => X p.1) (μ.prod ν) :=
    ((hasLaw_map hX.aemeasurable).comp measurePreserving_fst.hasLaw).hasGaussianLaw
  have hYs : HasGaussianLaw (fun p : Ω × Ω' => Y p.2) (μ.prod ν) :=
    ((hasLaw_map hY.aemeasurable).comp measurePreserving_snd.hasLaw).hasGaussianLaw
  have hInd : IndepFun (fun p : Ω × Ω' => X p.1) (fun p : Ω × Ω' => Y p.2) (μ.prod ν) :=
    indepFun_prod₀ hX.aemeasurable hY.aemeasurable
  have hG := hInd.hasGaussianLaw hXf hYs
  let L : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ) - ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)
  refine ⟨hG.map_fun L, fun i => ?_, fun i j => ?_⟩
  · rw [integral_sub (hYs.eval i).integrable (hXf.eval i).integrable]
    have hIy : (∫ p : Ω × Ω', Y p.2 i ∂μ.prod ν) = ∫ w, Y w i ∂ν := by
      have he : (μ.prod ν).map Prod.snd = ν := measurePreserving_snd.map_eq
      have hi := integral_map (μ := μ.prod ν) (φ := Prod.snd) measurable_snd.aemeasurable
        (f := fun w => Y w i) (by rw [he]; exact (hY.eval i).integrable.aestronglyMeasurable)
      simpa only [he] using hi.symm
    have hIx : (∫ p : Ω × Ω', X p.1 i ∂μ.prod ν) = ∫ w, X w i ∂μ := by
      have he : (μ.prod ν).map Prod.fst = μ := measurePreserving_fst.map_eq
      have hi := integral_map (μ := μ.prod ν) (φ := Prod.fst) measurable_fst.aemeasurable
        (f := fun w => X w i) (by rw [he]; exact (hX.eval i).integrable.aestronglyMeasurable)
      simpa only [he] using hi.symm
    rw [hIy, hIx]
  · have hCxy := covariance_fst_snd_prod (hX.eval i).memLp_two (hY.eval j).memLp_two
    have hCyx : cov[fun p : Ω × Ω' => Y p.2 i, fun p => X p.1 j; μ.prod ν] = 0 := by
      rw [covariance_comm]
      exact covariance_fst_snd_prod (hX.eval j).memLp_two (hY.eval i).memLp_two
    have hCxx : cov[fun p : Ω × Ω' => X p.1 i, fun p => X p.1 j; μ.prod ν] =
        cov[fun w => X w i, fun w => X w j; μ] := by
      have he : (μ.prod ν).map Prod.fst = μ := measurePreserving_fst.map_eq
      have hc := covariance_map_fun (μ := μ.prod ν) (Z := Prod.fst)
        (X := fun w => X w i) (Y := fun w => X w j)
        (by rw [he]; exact (hX.eval i).integrable.aestronglyMeasurable)
        (by rw [he]; exact (hX.eval j).integrable.aestronglyMeasurable) measurable_fst.aemeasurable
      simpa only [he] using hc.symm
    have hCyy : cov[fun p : Ω × Ω' => Y p.2 i, fun p => Y p.2 j; μ.prod ν] =
        cov[fun w => Y w i, fun w => Y w j; ν] := by
      have he : (μ.prod ν).map Prod.snd = ν := measurePreserving_snd.map_eq
      have hc := covariance_map_fun (μ := μ.prod ν) (Z := Prod.snd)
        (X := fun w => Y w i) (Y := fun w => Y w j)
        (by rw [he]; exact (hY.eval i).integrable.aestronglyMeasurable)
        (by rw [he]; exact (hY.eval j).integrable.aestronglyMeasurable) measurable_snd.aemeasurable
      simpa only [he] using hc.symm
    rw [covariance_fun_sub_fun_sub]
    · rw [hCxy, hCyx, hCxx, hCyy]
      ring
    · exact (hYs.eval i).memLp_two
    · exact (hXf.eval i).memLp_two
    · exact (hYs.eval j).memLp_two
    · exact (hXf.eval j).memLp_two

private theorem indepFun_path_of_eval {T : ℝ≥0} {μ : Measure 𝓦}
    {X : 𝓦 → 𝓒[T]} {Y : 𝓦 → ℝ}
    (h : IndepFun (fun w u => X w u) Y μ) : IndepFun X Y μ := by
  unfold IndepFun Kernel.IndepFun at h ⊢
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simpa only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
    Function.comp_def] using h

/-- Centering removes the terminal Brownian coordinate, giving independence on path space;
this is the Gaussian independence step in [BI-4.3]. -/
theorem indepFun_standard_bridge_terminal
    (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) :
    IndepFun (brownianBridgePath hT 0 0) (fun w : 𝓦 => w T) (W : Measure 𝓦) := by
  classical
  let r (u : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ≥0 := ⟨u.val, u.property.1⟩
  let a (u : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ := u.val / T
  let X (u : Set.Icc (0 : ℝ) (T : ℝ)) (w : 𝓦) := w (r u) - a u * w T
  let Y (_ : Unit) (w : 𝓦) := w T
  -- The residual and terminal evaluations are jointly Gaussian linear combinations.
  have hG : IsGaussianProcess (Sum.elim X Y) (W : Measure 𝓦) := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (u | u)
    · refine ⟨{r u, T},
        { toFun := fun z => z ⟨r u, by simp⟩ - a u * z ⟨T, by simp⟩
          map_add' := by intros; dsimp; ring
          map_smul' := by intros; dsimp; ring }, ?_⟩
      intro w
      rfl
    · refine ⟨{T},
        { toFun := fun z => z ⟨T, by simp⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }, ?_⟩
      intro w
      rfl
  -- The Brownian covariance kernel makes every residual-terminal covariance zero.
  have hCov (u : Set.Icc (0 : ℝ) (T : ℝ)) (_ : Unit) :
      cov[X u, Y (); (W : Measure 𝓦)] = 0 := by
    have hLp (t : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    change cov[fun w => w (r u) - a u * w T, fun w => w T; (W : Measure 𝓦)] = 0
    rw [covariance_fun_sub_left (hLp _) ((hLp _).const_mul _) (hLp _),
      covariance_const_mul_left, hW.covariance_fun_eval, hW.covariance_fun_eval,
      min_eq_left (show r u ≤ T from u.property.2), min_self]
    change u.val - u.val / (T : ℝ) * (T : ℝ) = 0
    field_simp [ne_of_gt hT]
    ring
  have hInd := hG.indepFun_of_covariance_eq_zero
    (fun u => by dsimp [X]; fun_prop) (fun _ => (ContinuousMap.measurable_eval T).aemeasurable) hCov
  have hEval : IndepFun (fun w u => X u w) (fun w : 𝓦 => w T) (W : Measure 𝓦) :=
    hInd.comp measurable_id (measurable_pi_apply ())
  have hPath : IndepFun (brownianBridgePath hT 0 0) (fun w : 𝓦 => w T)
      (W : Measure 𝓦) := by
    apply indepFun_path_of_eval
    convert hEval using 1
    funext w u
    change w ⟨u.val - 0, _⟩ - (u.val - 0) / ((T : ℝ) - 0) * w ⟨(T : ℝ) - 0, _⟩ +
      0 + (u.val - 0) / ((T : ℝ) - 0) * (0 - 0) = X u w
    simp only [sub_zero, add_zero, mul_zero, X, a, r]
    rfl
  exact hPath

/-- Restore the endpoint interpolant to a centered bridge, as in [BI-4.3]. -/
noncomputable def assembleBridge (T : ℝ≥0) (x : ℝ) (p : ℝ × 𝓒[T]) : 𝓒[T] :=
  ⟨fun u => p.2 u + x + u.val / T * (p.1 - x), by fun_prop⟩

/-- Bridge reassembly is jointly continuous, as used in [BI-4.3]. -/
theorem continuous_assembleBridge (T : ℝ≥0) (x : ℝ) :
    Continuous (assembleBridge T x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × 𝓒[T]) × Set.Icc (0 : ℝ) (T : ℝ) =>
    p.1.2 p.2 + x + p.2.val / T * (p.1.1 - x))
  fun_prop

/-- Reassembly recovers the affine bridge with prescribed endpoints, as in [BI-4.3]. -/
theorem assembleBridge_centered {T : ℝ≥0} (hT : (0 : ℝ) < (T : ℝ))
    (x y : ℝ) (w : 𝓦) :
    assembleBridge T x (y, brownianBridgePath hT 0 0 w) =
      brownianBridgePath hT x y w := by
  ext u
  simp only [assembleBridge, brownianBridgePath, ContinuousMap.coe_mk,
    sub_zero, add_zero, mul_zero]

/-- Reassembly at the Brownian endpoint recovers the Brownian segment, as in [BI-4.3]. -/
theorem assembleBridge_terminal {T : ℝ≥0} (hT : (0 : ℝ) < (T : ℝ))
    (x : ℝ) (w : 𝓦) :
    assembleBridge T x (x + w T, brownianBridgePath hT 0 0 w) =
      brownianSegment T x w := by
  ext u
  simp only [assembleBridge, brownianBridgePath, brownianSegment, ContinuousMap.coe_mk,
    sub_zero, add_zero, mul_zero]
  change w ⟨u.val, u.property.1⟩ - u.val / T * w T + x + u.val / T * (x + w T - x) =
    x + w ⟨u.val, u.property.1⟩
  ring

/-- The endpoint transition-density ratio is measurable on the interval path space,
as required for the prefix density in [BI-4.3]. -/
theorem measurable_endpoint_ratio (a b c : ℝ≥0) (x y : ℝ) :
    Measurable (fun X : 𝓒[a] => ENNReal.ofReal
      (gaussianPDFReal (X ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩) b y / gaussianPDFReal x c y)) := by
  have me : Measurable (fun X : 𝓒[a] => X ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩) :=
    ContinuousMap.measurable_eval _
  unfold gaussianPDFReal
  exact ((measurable_const.mul
    (((measurable_const.sub me).pow_const 2).neg.div_const _).exp).div_const _).ennreal_ofReal

/-- The centered endpoint transition ratio is bounded by the ratio of Gaussian normalizers;
this gives the square-root prefix bound in [BI-4.3]. -/
theorem gaussianPDFReal_centered_ratio_le (v T a : ℝ≥0) (hv : 0 < v)
    (ha : a < T) (z : ℝ) :
    gaussianPDFReal z (v * (T - a)) 0 / gaussianPDFReal 0 (v * T) 0 ≤
      Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ)) := by
  have hd : (0 : ℝ) < (v * (T - a) : ℝ≥0) := mul_pos hv (tsub_pos_iff_lt.mpr ha)
  have he : (0 : ℝ) < (v * T : ℝ≥0) := mul_pos hv (lt_of_le_of_lt (show (0 : ℝ≥0) ≤ a from zero_le)
    ha)
  have hRoot : Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ)) =
      Real.sqrt (2 * Real.pi * (v * T : ℝ≥0)) /
        Real.sqrt (2 * Real.pi * (v * (T - a) : ℝ≥0)) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    simp only [NNReal.coe_mul]
    field_simp [ne_of_gt (show (0 : ℝ) < v from hv)]
  have hExp : Real.exp (-(0 - z) ^ 2 / (2 * ((v * (T - a) : ℝ≥0) : ℝ))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [hRoot]
  simp only [gaussianPDFReal, sub_self, zero_pow two_ne_zero, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * (v * (T - a) : ℝ≥0)))⁻¹ /
        (Real.sqrt (2 * Real.pi * (v * T : ℝ≥0)))⁻¹ := by
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hExp) (by positivity)
    _ = _ := by rw [div_inv_eq_mul]; ring

end PathLaws.BridgeDisintegrationAux

namespace PathLaws

open BridgeDisintegrationAux
local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓒[" T "]" => C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)

/-- The affine bridge construction is jointly continuous in its
endpoints and reference path; this supplies the joint measurability
used in [BI-4.3]. -/
theorem continuous_brownianBridgePath_joint_provider
    {s t : ℝ} (h : s < t) :
    Continuous (fun p : (ℝ × ℝ) × 𝓦 =>
      brownianBridgePath h p.1.1 p.1.2 p.2) := by
  -- Joint evaluation is continuous, and currying gives continuity into path space.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ((ℝ × ℝ) × 𝓦) × Set.Icc s t =>
    q.1.2 ⟨q.2.val - s, sub_nonneg.mpr q.2.property.1⟩ -
      (q.2.val - s) / (t - s) * q.1.2 ⟨t - s, sub_nonneg.mpr h.le⟩ +
      q.1.1.1 + (q.2.val - s) / (t - s) * (q.1.1.2 - q.1.1.1))
  fun_prop

private theorem indepFun_map_of_comp {T : ℝ≥0} {μ : Measure 𝓦} {f : 𝓦 → 𝓦}
    {X : 𝓦 → 𝓒[T]} {Y : 𝓦 → ℝ}
    (hf : Measurable f) (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun (X ∘ f) (Y ∘ f) μ) : IndepFun X Y (μ.map f) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [Measure.map_apply hf ((hX hs).inter (hY ht)),
    Measure.map_apply hf (hX hs), Measure.map_apply hf (hY ht)]
  exact h s t hs ht

variable (W : ProbabilityMeasure 𝓦)

/-- The centered bridge and the terminal Brownian value are
independent, including for scaled Brownian motion, as used in
[BI-4.3]. -/
theorem indepFun_brownianBridgePath_terminal_provider
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) :
    IndepFun (brownianBridgePath hT 0 0)
      (fun w : 𝓦 => w T)
      (scaledPathLaw v W : Measure 𝓦) := by
  have hPath := BridgeDisintegrationAux.indepFun_standard_bridge_terminal W hW T hT
  -- Deterministic scaling preserves independence and commutes with the centered bridge.
  change IndepFun _ _ ((W : Measure 𝓦).map (fun w => Real.sqrt (v : ℝ) • w))
  apply indepFun_map_of_comp (by fun_prop) (measurable_brownianBridgePath hT 0 0)
    (ContinuousMap.measurable_eval T)
  convert hPath.comp (show Measurable (fun X : 𝓒[T] => Real.sqrt (v : ℝ) • X) by
    fun_prop) (show Measurable (fun z : ℝ => Real.sqrt (v : ℝ) * z) by fun_prop) using 1
  · funext w
    ext u
    change Real.sqrt (v : ℝ) * w ⟨u.val - 0, _⟩ -
    (u.val - 0) / ((T : ℝ) - 0) * (Real.sqrt (v : ℝ) * w ⟨(T : ℝ) - 0, _⟩) +
      0 + (u.val - 0) / ((T : ℝ) - 0) * (0 - 0) =
    Real.sqrt (v : ℝ) * (w ⟨u.val - 0, _⟩ -
      (u.val - 0) / ((T : ℝ) - 0) * w ⟨(T : ℝ) - 0, _⟩ +
        0 + (u.val - 0) / ((T : ℝ) - 0) * (0 - 0))
    ring
  · rfl

private theorem map_terminal_scaled
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T : ℝ≥0) (x : ℝ) :
    (scaledPathLaw v W : Measure 𝓦).map (fun w => x + w T) =
      gaussianReal x (v * T) := by
  change ((W : Measure 𝓦).map (fun w => Real.sqrt (v : ℝ) • w)).map _ = _
  have m : Measurable (fun w : 𝓦 => x + w T) :=
    measurable_const.add (ContinuousMap.measurable_eval T)
  rw [Measure.map_map m (show Measurable (fun w : 𝓦 => Real.sqrt (v : ℝ) • w) by fun_prop)]
  have hs : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v := by
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  have h := gaussianReal_const_add
    (gaussianReal_const_mul (hW.hasLaw_eval T) (Real.sqrt (v : ℝ))) x
  simpa only [hs, mul_zero, zero_add, Function.comp_def, smul_apply,
    smul_eq_mul] using h.map_eq

/-- The independent endpoint and centered path reconstruct the Brownian segment law in [BI-4.3]. -/
theorem map_segment_eq_bridge_product
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (x : ℝ) :
    (scaledPathLaw v W : Measure 𝓦).map (brownianSegment T x) =
      ((gaussianReal x (v * T)).prod (scaledPathLaw v W : Measure 𝓦)).map
        (fun p => brownianBridgePath hT x p.1 p.2) := by
  let μ := (scaledPathLaw v W : Measure 𝓦)
  let Z := brownianBridgePath hT 0 0
  let E := fun w : 𝓦 => x + w T
  have mE : Measurable E := measurable_const.add (ContinuousMap.measurable_eval T)
  have mZ : Measurable Z := measurable_brownianBridgePath hT 0 0
  -- Independence identifies the joint law of the endpoint and centered bridge.
  have hInd : IndepFun E Z μ :=
    ((indepFun_brownianBridgePath_terminal_provider W hW v T hT).symm.comp
      (show Measurable (fun z : ℝ => x + z) by fun_prop) measurable_id)
  have hPair := hInd.map_prod_eq_prod_map_map mE.aemeasurable mZ.aemeasurable
  rw [map_terminal_scaled W hW v T x] at hPair
  have mA := (continuous_assembleBridge T x).measurable
  -- Reassemble the path from these independent pieces on both sides.
  calc
    μ.map (brownianSegment T x) = (μ.map (fun w => (E w, Z w))).map
        (assembleBridge T x) := by
      rw [Measure.map_map mA (mE.prodMk mZ)]
      congr 1
      funext w
      exact (assembleBridge_terminal hT x w).symm
    _ = ((gaussianReal x (v * T)).prod (μ.map Z)).map (assembleBridge T x) := by
      rw [hPair]
    _ = ((gaussianReal x (v * T)).prod μ).map
        (fun p => brownianBridgePath hT x p.1 p.2) := by
      have hp : (gaussianReal x (v * T)).prod (μ.map Z) =
          ((gaussianReal x (v * T)).prod μ).map (Prod.map id Z) := by
        simpa only [Measure.map_id] using
          Measure.map_prod_map (gaussianReal x (v * T)) μ measurable_id mZ
      rw [hp, Measure.map_map mA (measurable_id.prodMap mZ)]
      congr 1
      funext p
      exact assembleBridge_centered hT x p.1 p.2

/-- Affine bridge interpolation is jointly measurable, as used in [BI-4.3]. -/
theorem measurable_bridge_joint {T : ℝ≥0} (hT : (0 : ℝ) < (T : ℝ)) (x : ℝ) :
    Measurable (fun p : ℝ × 𝓦 => brownianBridgePath hT x p.1 p.2) :=
  (continuous_brownianBridgePath_joint_provider hT).measurable.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

/-- Brownian segment restriction and translation are measurable, as used in [BI-4.3]. -/
theorem measurable_segment (T : ℝ≥0) (x : ℝ) : Measurable (brownianSegment T x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact measurable_const.add (ContinuousMap.measurable_eval (⟨u.val, u.property.1⟩ : ℝ≥0))

/-- Brownian endpoint disintegration for nonnegative measurable
path functionals, as used for the partition formula in [BI-4.3]. -/
theorem lintegral_brownian_endpoint_disintegration_provider
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T : ℝ≥0) (hv : 0 < v)
    (hT : (0 : ℝ) < (T : ℝ)) (x : ℝ)
    (F : 𝓒[T] → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F (brownianSegment T x w)
      ∂(scaledPathLaw v W : Measure 𝓦)) =
    ∫⁻ y : ℝ,
      ENNReal.ofReal (gaussianPDFReal x (v * T) y) *
        (∫⁻ X, F X
          ∂(brownianBridgeLaw hT x y
            (scaledPathLaw v W) : Measure 𝓒[T])) := by
  have mB := measurable_bridge_joint hT x
  have hvT : v * T ≠ 0 := mul_ne_zero hv.ne' (NNReal.coe_pos.mp hT).ne'
  -- The independent endpoint/bridge product law gives Tonelli disintegration.
  calc
    _ = ∫⁻ X, F X ∂((scaledPathLaw v W : Measure 𝓦).map (brownianSegment T x)) :=
      (lintegral_map hF (measurable_segment T x)).symm
    _ = ∫⁻ p : ℝ × 𝓦, F (brownianBridgePath hT x p.1 p.2)
        ∂(gaussianReal x (v * T)).prod (scaledPathLaw v W : Measure 𝓦) := by
      rw [map_segment_eq_bridge_product W hW v T hT x, lintegral_map hF mB]
    _ = ∫⁻ y, ∫⁻ X, F X ∂(brownianBridgeLaw hT x y (scaledPathLaw v W) : Measure 𝓒[T])
        ∂gaussianReal x (v * T) := by
      rw [lintegral_prod (fun p : ℝ × 𝓦 => F (brownianBridgePath hT x p.1 p.2))
        (hF.comp mB).aemeasurable]
      congr 1
      funext y
      exact (lintegral_map hF (measurable_brownianBridgePath hT x y)).symm
    _ = _ := by
      rw [gaussianReal_of_var_ne_zero _ hvT]
      exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
        (by
          have hm := (show Measurable (Function.uncurry
            (fun y w => F (brownianBridgePath hT x y w))) from hF.comp mB).lintegral_prod_right (ν
              := (scaledPathLaw v W : Measure 𝓦))
          have he (y : ℝ) :
              (∫⁻ w, F (brownianBridgePath hT x y w) ∂(scaledPathLaw v W : Measure 𝓦)) =
                ∫⁻ X, F X ∂(brownianBridgeLaw hT x y (scaledPathLaw v W) : Measure 𝓒[T]) :=
            (lintegral_map hF (measurable_brownianBridgePath hT x y)).symm
          simpa only [he] using hm)

end PathLaws

end
