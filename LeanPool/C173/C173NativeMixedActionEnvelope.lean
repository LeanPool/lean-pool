/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedSignedCoefficients
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Integrate the exact signed B5 action bound on the physical clock -/
@[expose] public section
noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators NNReal

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι : Type*} [Fintype ι]

/-- Uniform scalar coefficient for the endpoint-augmented energy majorant;
only the signed quadratic shift enters, and it vanishes at the fixed base. -/
def mixedSignedEnergyRate (K₀ K : ι → ι → ℝ) (T : ℝ) : ℝ :=
  let ρ := stiffnessShiftSize K₀ K
  (ρ + (2 * absEntries K₀ * ρ + ρ ^ 2))/(4 * T)

/-- The unrestricted B5 action on the original continuous segment has
the exact quartic spring constant and an explicit signed integrated
quadratic majorant. Both endpoint penalties and the trace are retained. -/
theorem native_mixed_full_action_le_energy [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (K₀ : ι → ι → ℝ) {a k u T : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 ≤ u) (hT : 0 < T)
    (H : ℝ≥0) (p : StatePath ι H) :
    let K := harmonicGraphMatrix G a k
    let ρ := stiffnessShiftSize K₀ K
    mixedFullAction K₀ K T u H (extendPath H.coe_nonneg p) ≤
      H * (ρ/2 + 9 * (Fintype.card ι : ℝ) * T * u/(8 * a)) +
        mixedSignedEnergyRate K₀ K T * physicalEnergyPower H 1 p := by
  let K := harmonicGraphMatrix G a k
  let ρ := stiffnessShiftSize K₀ K
  let x := extendPath H.coe_nonneg p
  let W (z : ι → ℝ) := quarticPotential (fun _ ↦ u) 0 K z - quarticPotential 0 0 K₀ z
  let q (t : ℝ) := radiusSq (x t)
  let f (t : ℝ) := ∑ i, extraForce K₀ K u (x t) i * quarticForce K₀ 0 0 (x t) i
  let g (t : ℝ) := ∑ i, (extraForce K₀ K u (x t) i) ^ 2
  let v (t : ℝ) := (3 * u/2) * q t - f t/(2 * T) - g t/(4 * T)
  let c := 9 * (Fintype.card ι : ℝ) * T * u/(8 * a)
  let d := (2 * absEntries K₀ * ρ + ρ ^ 2)/(4 * T)
  let e := ρ/(4 * T)
  let J := ∫ t in 0..(H : ℝ), q t
  have hρ : 0 ≤ ρ := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have ha0 : 0 ≤ absEntries K₀ := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hQ (t : ℝ) : 0 ≤ q t := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hX : Continuous x := (map_continuous p).comp continuous_projIcc
  have hq : Continuous q := by
    have h : Continuous (radiusSq : (ι → ℝ) → ℝ) := by unfold radiusSq; fun_prop
    exact h.comp hX
  have hf : Continuous f := by
    have h : Continuous (fun z : ι → ℝ ↦
        ∑ i, extraForce K₀ K u z i * quarticForce K₀ 0 0 z i) := by
      unfold extraForce Call33.deltaForce quarticForce
      fun_prop
    exact h.comp hX
  have hg : Continuous g := by
    have h : Continuous (fun z : ι → ℝ ↦ ∑ i, (extraForce K₀ K u z i) ^ 2) := by
      unfold extraForce Call33.deltaForce
      fun_prop
    exact h.comp hX
  have hv : Continuous v :=
    (((hq.const_mul (3 * u/2)).sub (hf.div_const (2 * T))).sub (hg.div_const (4 * T)))
  have hi (w : ℝ → ℝ) (hw : Continuous w) : IntervalIntegrable w volume 0 (H : ℝ) :=
    hw.intervalIntegrable _ _
  have hV : (∫ t in 0..(H : ℝ), v t) =
      (3 * u/2) * J - (∫ t in 0..(H : ℝ), f t)/(2 * T) - (∫ t in 0..(H : ℝ), g t)/(4 * T) := by
    change (∫ t in 0..(H : ℝ), ((3 * u/2) * q t - f t/(2 * T)) - g t/(4 * T)) = _
    have hA : IntervalIntegrable (fun t ↦ (3 * u/2) * q t) volume 0 (H : ℝ) :=
      hi _ (hq.const_mul _)
    have hB : IntervalIntegrable (fun t ↦ f t/(2 * T)) volume 0 (H : ℝ) :=
      hi _ (hf.div_const _)
    have hC : IntervalIntegrable (fun t ↦ g t/(4 * T)) volume 0 (H : ℝ) :=
      hi _ (hg.div_const _)
    rw [intervalIntegral.integral_sub (hA.sub hB) hC, intervalIntegral.integral_sub hA hB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_div]
  have hVI : (∫ t in 0..(H : ℝ), v t) ≤ H * c + d * J := by
    have hD : IntervalIntegrable (fun t ↦ d * q t) volume 0 (H : ℝ) :=
      hi _ (hq.const_mul d)
    have hC : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 (H : ℝ) := hi _ continuous_const
    have hSum : IntervalIntegrable (fun t ↦ c + d * q t) volume 0 (H : ℝ) := hC.add hD
    calc
      _ ≤ ∫ t in 0..(H : ℝ), c + d * q t :=
        intervalIntegral.integral_mono_on H.coe_nonneg (hi v hv) hSum
          (fun t _ ↦ native_mixed_bulk_le G K₀ ha hk hu hT (x t))
      _ = _ := by
        rw [intervalIntegral.integral_add hC hD, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul]
        simp only [sub_zero, smul_eq_mul, J]
  have hEnd : -(W (x 0) + W (x H))/(2 * T) ≤ e * (q 0 + q H) := by
    have h0 : -(ρ * q 0/2) ≤ W (x 0) := mixed_endpoint_potential_lower K₀ K hu (x 0)
    have hH : -(ρ * q H/2) ≤ W (x H) := mixed_endpoint_potential_lower K₀ K hu (x H)
    calc
      _ ≤ -(-(ρ * q 0/2) + -(ρ * q H/2))/(2 * T) :=
        div_le_div_of_nonneg_right (neg_le_neg (add_le_add h0 hH)) (by positivity)
      _ = _ := by dsimp only [e]; field_simp [hT.ne']; ring
  have hTrace : H * (∑ i, (K i i-K₀ i i))/2 ≤ (H : ℝ) * ρ/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mixed_trace_le K₀ K) H.coe_nonneg)
      (by norm_num)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg H.coe_nonneg (fun t _ ↦ hQ t)
  have hEnergy : physicalEnergyPower H 1 p = q 0 + q H + J := by
    have h0 : (0 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨le_rfl, H.coe_nonneg⟩
    have h1 : (H : ℝ) ∈ Icc 0 (H : ℝ) := ⟨H.coe_nonneg, le_rfl⟩
    simp only [physicalEnergyPower, q, J, x, extendPath, projIcc_of_mem H.coe_nonneg h0,
      projIcc_of_mem H.coe_nonneg h1, pow_one]
  have hAction : mixedFullAction K₀ K T u H x =
      -(W (x 0) + W (x H))/(2 * T) + H * (∑ i, (K i i-K₀ i i))/2 + ∫ t in 0..(H : ℝ), v t := by
    rw [hV]
    change -(W (x 0) + W (x H))/(2 * T) + H * (∑ i, (K i i-K₀ i i))/2 +
      (3 * u/2) * J - (∫ t in 0..(H : ℝ), f t)/(2 * T) - (∫ t in 0..(H : ℝ), g t)/(4 * T) = _
    ring
  change mixedFullAction K₀ K T u H x ≤ H * (ρ/2 + c) +
    mixedSignedEnergyRate K₀ K T * physicalEnergyPower H 1 p
  rw [hAction, hEnergy]
  have hRate : mixedSignedEnergyRate K₀ K T = e + d := by
    dsimp only [mixedSignedEnergyRate, e, d, ρ]
    ring
  rw [hRate]
  have hExtra : 0 ≤ e * J + d * (q 0 + q H) :=
    add_nonneg (mul_nonneg he hJ) (mul_nonneg hd (add_nonneg (hQ 0) (hQ H)))
  exact le_trans (add_le_add (add_le_add hEnd hTrace) hVI) (by linarith only [hExtra])

end C173.Call47
