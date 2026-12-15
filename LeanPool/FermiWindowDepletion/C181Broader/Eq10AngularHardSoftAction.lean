/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularFactorialProduct
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SynthesisCountAction
import LeanPool.FermiWindowDepletion.Fredholm.BlockConjugation

/-! Hard and discounted pressure from an entirely explicit continuum factorial
integral, in the original angular and true spatial aperture variables. -/
public section
noncomputable section
open MeasureTheory Set Filter Function C182TriadOp C182Fredholm ContinuousLinearMap
open scoped Pointwise ENNReal Topology

namespace C181Broader
open PhysicalKernelDeterminant

/-- The Fredholm series for the angular-frequency kernel restricted to the aperture. -/
@[expose] def eq10AngularSeries {d : ℕ} (F H : Set (PhysicalSpace d)) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (z-1)^n * coefficient (volume.restrict H) (eq10AngularCountKernel F) n

/-- At the true bounded physical window the continuum factorial series is
positive throughout [0,1], has the spatial Fredholm action on every aperture
ONB, and its hard versus saturated soft normalized actions differ by at most
the physical density divided by R. No count distribution is postulated. -/
theorem eq10Angular_series_saturation {d : ℕ} (hd : 0 < d)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let Z := eq10AngularSeries F (R • A)
    let beta := volume.real A * volume.real F / (2 * Real.pi)^d
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < Z z ∧ IsPhysicalWindowAction G z (-Real.log (Z z))) ∧
    ∀ u : ℝ, eq10EscapeRate M L ≤ u →
      0 ≤ (-Real.log (Z 0) + Real.log (Z (Real.exp (-u * R)))) / R^(d + 1) ∧
      (-Real.log (Z 0) + Real.log (Z (Real.exp (-u * R)))) / R^(d + 1) ≤ beta / R := by
  classical
  obtain ⟨I, b, x, he, hx, hs, _, sat⟩ := eq10Synthesis_saturation_real hd hM hL hR hF hH hP hA
  let Z := eq10AngularSeries F (R • A)
  have scalar (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      0 < Z z ∧ -Real.log (Z z) = ∑' i, -Real.log (1-x i + z * x i) := by
    let a := z-1
    have p := (eq10Angular_factorial_series_spectral_product F b (volume.restrict (R • A)) x he
      a).2
    let t (i : I) := (1-z) * x i
    have t0 (i) : 0 ≤ t i := mul_nonneg (sub_nonneg.mpr hz.2) (hx i).1
    have tk i : Real.exp (-(eq10EscapeRate M L) * R) ≤ 1-t i := by
      refine (hx i).2.trans (sub_le_sub_left ?_ 1)
      simpa only [t, one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hz.1) (hx i).1
    have hprod := (singleton_product_positive t (Real.exp_pos _) t0 tk (hs.mul_left (1-z))).1
    have eq (i) : 1 + a * x i = 1-t i := by dsimp [a, t]; ring
    change HasProd (fun i => 1 + a * x i) (Z z) at p
    have p' : HasProd (fun i => 1-t i) (Z z) := by simpa only [eq] using p
    have pz := p'.unique hprod
    rw [pz, Real.log_exp, ← tsum_neg]
    refine ⟨Real.exp_pos _, tsum_congr (fun i => ?_)⟩
    congr 2
    dsimp [t]
    ring
  constructor
  · intro z hz
    obtain ⟨pos, ac⟩ := scalar z hz
    refine ⟨pos, ?_⟩
    intro J _ v
    have ew (i) : -Real.log (1-x i + z * x i) = eq10ModeAction z (x i) := by
      unfold eq10ModeAction
      congr 2
      ring
    rw [show -Real.log (eq10AngularSeries F (R • A) z) = _ from ac]
    simp only [ew]
    exact PhysicalKernelDeterminant.eq10_spatial_determinant_action _ b x he (Real.exp_pos _)
      hz.1 hz.2
      (fun i => (hx i).1) (fun i => (hx i).2) hs v
  · intro u hu
    let z := Real.exp (-u * R)
    have zp := Real.exp_pos (-u * R)
    have u0 : 0 ≤ u := by
      apply le_trans _ hu
      unfold eq10EscapeRate
      have m0 : 0 ≤ M := zero_le_one.trans hM
      have l0 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      positivity
    have z1 : z ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      u0) (zero_le_one.trans hR))
    have v0 := (scalar 0 ⟨le_rfl, zero_le_one⟩).2
    have vz := (scalar z ⟨zp.le, z1⟩).2
    simp only [zero_mul, add_zero] at v0
    change 0 ≤ (-Real.log (Z 0) + Real.log (Z z)) / _ ∧ (-Real.log (Z 0) + Real.log (Z z)) / _ ≤ _
    rw [show -Real.log (Z 0) + Real.log (Z z) = (-Real.log (Z 0)) - (-Real.log (Z z)) by
      ring, v0, vz]
    exact (sat u hu).2

end C181Broader
