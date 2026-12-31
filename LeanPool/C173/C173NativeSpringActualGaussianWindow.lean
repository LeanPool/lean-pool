/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeHarmonicPathKernel
public import LeanPool.C173.C173NativeHarmonicModeLaw
public import LeanPool.C173.C173NativeSpringOUBridgeKernel
import Mathlib.Tactic.FunProp

/-! # C173 Native Spring Actual Gaussian Window -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The literal finite collection of unweighted observed values on the
original harmonic window, seated in the positive-semidefinite native
Gaussian law with the exact sixteen-site covariance. -/
theorem actual_bright_finite_window_gaussian_psd
    {J : Type*} [Fintype J] [DecidableEq J]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (d : J → Horizon (H : ℝ)) :
    let V := Matrix.of (fun i j => brightOUCovariance α T (d i : ℝ) (d j : ℝ))
    V.PosSemidef ∧ HasLaw
      (fun w => WithLp.toLp 2 (fun j => C173.Call34.observe (path.stateSegment H w) (d j)))
      (multivariateGaussian 0 V) P := by
  let K := harmonicGraphMatrix G α κ
  have hOne : K *ᵥ (1 : ι → ℝ) = α • 1 := by
    ext i
    simpa [K, mulVec, dotProduct] using harmonicGraphMatrix_row G α κ i
  obtain ⟨hps, m⟩ := C173.native_harmonic_mode_law_and_covariance
    K (harmonicGraphMatrix_posDef G hα hκ) hT path hind hH
    (fun _ : J => (1 : ι → ℝ)) (fun _ => α) (fun j => (d j : ℝ))
    (fun _ => hOne) (fun _ => hα) (fun j => (d j).property)
  have hc : C173.harmonicModeCovariance T (fun _ : J => (1 : ι → ℝ)) (fun _ => α)
      (fun j => (d j : ℝ)) =
      Matrix.of (fun i j => brightOUCovariance α T (d i : ℝ) (d j : ℝ)) := by
    ext i j
    simp only [C173.harmonicModeCovariance, Matrix.of_apply, dotProduct, Pi.one_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h16, Nat.cast_ofNat, brightOUCovariance]
  rw [hc] at hps m
  refine ⟨hps, m.congr ?_⟩
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  filter_upwards [path.stateSegment_ae_extend hHp] with w hw
  congr 1
  funext j
  have hj := hw (d j).val (d j).property
  simp only [extendPath, projIcc_of_mem hHp.le (d j).property] at hj
  change (∑ i, path.stateSegment H w (d j) i) =
    C173.Call27.linearMode 1 (path.state (d j).val w)
  rw [hj]
  simp only [C173.Call27.linearMode, Pi.one_apply, one_mul]

/-- Genuine probe inputs: arbitrary finite native brightness labels have
joint Gaussian law and their measured coordinate covariances are exactly
the physical stationary OU kernel. Repeated observations are allowed. -/
theorem actual_bright_finite_window_covariance
    {J : Type*} [Finite J]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (d : J → Horizon (H : ℝ)) :
    let Y (w : Ω) (j : J) := C173.Call34.observe (path.stateSegment H w) (d j)
    HasGaussianLaw Y P ∧ ∀ p q : J, cov[fun w => Y w p, fun w => Y w q; P] =
      brightOUCovariance α T (d p : ℝ) (d q : ℝ) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  dsimp only
  obtain ⟨hV, hLaw⟩ := actual_bright_finite_window_gaussian_psd G h16 hα hκ hT path hind hH d
  refine ⟨?_, ?_⟩
  · exact hLaw.hasGaussianLaw.map_equiv_fun
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ))
  · intro p q
    have hEq := hLaw.covariance_fun_comp
      (f := fun z : EuclideanSpace ℝ J => z p) (g := fun z : EuclideanSpace ℝ J => z q)
      (by fun_prop) (by fun_prop)
    rw [covariance_eval_multivariateGaussian hV] at hEq
    exact hEq

end C173.SpringBridge
