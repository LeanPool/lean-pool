/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileInitialTiltDeriv
public import LeanPool.C173.C173NativeMixedPartitionJets
public import LeanPool.C173.C173Call30InitialGibbsCandidate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact physical Gibbs initial marginal has the signed trap and quartic tangents -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace C173.Call47
open RootDensity Call30

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Native positive trap/quartic energy insertion before centering. -/
def nativeGraphInitialAxisPotential (T da du : ℝ) (x : ι → ℝ) : ℝ :=
  ((da/2) * radiusSq x + (du/4) * (∑ i, (x i) ^ 4))/T

private theorem graph_axis_potential (da du : ℝ) (x : ι → ℝ) :
    quarticPotential (fun _ ↦ du) 0 (harmonicGraphMatrix G da 0) x =
      da/2 * radiusSq x + du/4 * (∑ i, (x i) ^ 4) := by
  simp only [quarticPotential, harmonicGraphMatrix, zero_smul, add_zero, Matrix.smul_apply,
    smul_eq_mul, Pi.zero_apply, zero_mul, sum_const_zero]
  have h (i : ι) : (∑ j, da * (1 : Matrix ι ι ℝ) i j * x i * x j) = da * (x i) ^ 2 := by
    classical
    rw [Finset.sum_eq_single i]
    · simp [pow_two, mul_assoc]
    · intro j _ hj
      simp [Matrix.one_apply_ne hj.symm]
    · simp
  simp only [h, radiusSq, ← Finset.mul_sum]
  ring

private theorem graph_axis_shift (α κ da du t : ℝ) (x : ι → ℝ) :
    quarticPotential (fun _ ↦ t * du) 0 (harmonicGraphMatrix G (α + t * da) κ) x -
      quarticPotential 0 0 (harmonicGraphMatrix G α κ) x =
      t * (da/2 * radiusSq x + du/4 * (∑ i, (x i) ^ 4)) := by
  let K : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let D : ι → ι → ℝ := harmonicGraphMatrix G da 0
  have hM : @Eq (ι → ι → ℝ) (harmonicGraphMatrix G (α + t * da) κ) (affineStiffness K D t) := by
    simpa only [mul_zero, add_zero] using (harmonicGraphMatrix_affine G α κ da 0 t).symm
  rw [hM, ← graph_axis_potential G da du x]
  have hk : (∑ i, ∑ j, affineStiffness K D t i j * x i * x j) =
      (∑ i, ∑ j, K i j * x i * x j) + t * (∑ i, ∑ j, D i j * x i * x j) := by
    simp only [affineStiffness, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  change quarticPotential (fun _ ↦ t * du) 0 (affineStiffness K D t) x -
    quarticPotential 0 0 K x = t * quarticPotential (fun _ ↦ du) 0 D x
  simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, zero_div]
  rw [hk]
  simp only [← Finset.mul_sum, mul_assoc]
  ring

/-- For positive trap/quartic directions the time-zero native Gibbs law
has the exact signed covariance derivative against any bounded observation.
Both pure coordinate axes are covered without assuming a differentiable
model outside the physical half-neighborhood. -/
theorem nativeGraphInitialAxis_bounded_deriv [IsProbabilityMeasure P] {α κ T da du : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hda : 0 ≤ da) (hdu : 0 ≤ du)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (F : (ι → ℝ) → ℝ) (hFm : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    let Q := gibbsMeasure 0 0 (harmonicGraphMatrix G α κ) T
    let β := nativeGraphInitialAxisPotential T da du
    HasDerivWithinAt
      (fun t : ℝ ↦ ∫ x, F x ∂gibbsMeasure (fun _ ↦ t * du) 0
        (harmonicGraphMatrix G (α + t * da) κ) T)
      ((∫ x, F x * (-β x) ∂Q) + (∫ x, F x ∂Q) * (∫ x, β x ∂Q)) (Set.Ici 0) 0 := by
  let K₀ : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let K (t : ℝ) : ι → ι → ℝ := harmonicGraphMatrix G (α + t * da) κ
  let Q := gibbsMeasure 0 0 K₀ T
  let β : (ι → ℝ) → ℝ := nativeGraphInitialAxisPotential T da du
  let D (t : ℝ) := ∫ x, Real.exp (-(t * β x)) ∂Q
  let : IsProbabilityMeasure Q := by
    have hP : IsProbabilityMeasure (P.map (path.state 0)) :=
      (Measure.isProbabilityMeasure_map_iff path.state_initial.aemeasurable).2 inferInstance
    exact Eq.mp (congrArg IsProbabilityMeasure path.state_initial.map_eq) hP
  have hβm : Measurable β := by unfold β nativeGraphInitialAxisPotential radiusSq; fun_prop
  have hβ (x : ι → ℝ) : 0 ≤ β x := by unfold β nativeGraphInitialAxisPotential radiusSq; positivity
  have hK := harmonicGraphMatrix_posDef G hα hκ
  have hPow (i : ι) (n : ℕ) : Integrable (fun x : ι → ℝ ↦ (x i) ^ n) Q := by
    apply memLp_one_iff_integrable.1
    have hp := harmonic_gibbs_coordinate_pow_memLp (harmonicGraphMatrix G α κ) hK hT i n 1
      (by decide)
    change MemLp _ 1 (gibbsMeasure 0 0 (harmonicGraphMatrix G α κ) T)
    simpa only [Nat.cast_one] using hp
  have hβi : Integrable β Q := by
    unfold β nativeGraphInitialAxisPotential radiusSq
    exact (((integrable_finsetSum _ (fun i _ ↦ hPow i 2)).const_mul (da/2)).add
      ((integrable_finsetSum _ (fun i _ ↦ hPow i 4)).const_mul (du/4))).div_const T
  have hd := native_positive_tilt_bounded_deriv β F hβm hβ hβi hFm hC
  have hLaw (t : ℝ) (ht : t ∈ Set.Ici 0) :
      (∫ x, F x ∂gibbsMeasure (fun _ ↦ t * du) 0 (K t) T) =
      (∫ x, F x * Real.exp (-(t * β x)) ∂Q)/D t := by
    let Q' := gibbsMeasure (fun _ ↦ t * du) 0 (K t) T
    let Z := gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ t * du) 0 (K t) T
    have hp (x : ι → ℝ) : 0 ≤ da/2 * radiusSq x + du/4 * (∑ i, (x i) ^ 4) := by
      unfold radiusSq
      positivity
    have hshift (x : ι → ℝ) : -(0 * radiusSq x) ≤
        quarticPotential (fun _ ↦ t * du) 0 (K t) x-quarticPotential 0 0 K₀ x := by
      change -(0 * radiusSq x) ≤ quarticPotential (fun _ ↦ t * du) 0
        (harmonicGraphMatrix G (α + t * da) κ) x-quarticPotential 0 0 (harmonicGraphMatrix G α κ) x
      rw [graph_axis_shift, zero_mul, neg_zero]
      exact mul_nonneg ht (hp x)
    have hLawM := initial_moving_gibbs K₀ (K t) hT (by positivity : 0 < α/2) (le_rfl : (0 : ℝ) ≤ 0)
      (by simpa only [mul_zero] using (show (0 : ℝ) < α/2 by positivity))
      (harmonicGraphMatrix_coercive G α hκ) hshift
    have hLaw : Q' = Q.withDensity (fun x ↦ ENNReal.ofReal (initialRatio K₀ (K t) (t * du) T x)) :=
      hLawM.1
    have hMass : Q' univ = 1 := hLawM.2.1
    have hRatio (x : ι → ℝ) : initialRatio K₀ (K t) (t * du) T x = Z * Real.exp (-(t * β x)) := by
      change Z * Real.exp (-(quarticPotential (fun _ ↦ t * du) 0 (harmonicGraphMatrix G (α +
        t * da) κ) x -
        quarticPotential 0 0 (harmonicGraphMatrix G α κ) x)/T) = _
      rw [graph_axis_shift]
      congr 2
      unfold β nativeGraphInitialAxisPotential
      ring
    have hZ : 0 ≤ Z := div_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    have hInt (J : (ι → ℝ) → ℝ) :
        (∫ x, J x ∂Q') = Z * (∫ x, J x * Real.exp (-(t * β x)) ∂Q) := by
      rw [hLaw, integral_withDensity_eq_integral_toReal_smul
        ((measurable_initialRatio _ _ _ _).ennreal_ofReal)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        change (ENNReal.ofReal (initialRatio K₀ (K t) (t * du) T x)).toReal • J x =
          Z * (J x * Real.exp (-(t * β x)))
        rw [hRatio, ENNReal.toReal_ofReal (mul_nonneg hZ (Real.exp_nonneg _))]
        simp only [smul_eq_mul]
        ring
    have hZD : Z * D t = 1 := by
      have h := hInt (fun _ ↦ 1)
      rw [integral_const, measureReal_def, hMass, ENNReal.toReal_one, one_smul] at h
      simpa only [one_mul, D] using h.symm
    have hD : D t ≠ 0 := by
      intro h
      rw [h, mul_zero] at hZD
      exact zero_ne_one hZD
    rw [hInt F]
    apply (eq_div_iff hD).2
    calc
      (Z * (∫ x, F x * Real.exp (-(t * β x)) ∂Q)) * D t =
          (Z * D t) * (∫ x, F x * Real.exp (-(t * β x)) ∂Q) := by ring
      _ = _ := by rw [hZD, one_mul]
  exact hd.congr hLaw (hLaw 0 (mem_Ici.mpr le_rfl))

end C173.Call47
