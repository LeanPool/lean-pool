/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerPositiveTimeEnvelope
public import LeanPool.C187.C187PassBResponseTimeWeight

/-! Joint positive-time continuity and measurability of the literal
differentiated Mehler integrand. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

open Mehler

private noncomputable def unitGaussian (x : ℝ) : ℝ := Real.exp (-(x^2)/4)

private theorem density_jet_rescale (n : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    iteratedDeriv n (density s) x =
      (Real.sqrt s * (2*Real.sqrt Real.pi))⁻¹ *
        ((Real.sqrt s)⁻¹ ^ n * iteratedDeriv n unitGaussian ((Real.sqrt s)⁻¹ * x)) := by
  let r := Real.sqrt s
  let a := 2 * Real.sqrt Real.pi
  let d := (r * a)⁻¹
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have ha : 0 < a := by dsimp [a]; positivity
  have hsq : r ^ 2 = s := Real.sq_sqrt hs.le
  have hscaled : Mehler.density s = fun q => d * unitGaussian (r⁻¹ * q) := by
    funext q
    unfold Mehler.density unitGaussian
    change Real.exp (-(q ^ 2) / (4 * s)) / r / a =
      (r * a)⁻¹ * Real.exp (-((r⁻¹ * q) ^ 2) / 4)
    rw [mul_pow, inv_pow, hsq]
    have harg : -(s⁻¹ * q ^ 2) / 4 = -(q ^ 2) / (4 * s) := by ring
    rw [harg]
    ring
  have hdiff : ContDiff ℝ n unitGaussian := by unfold unitGaussian; fun_prop
  rw [hscaled, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hdiff]

private theorem continuousOn_density_jet (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n (density z.1) z.2)
      {z : ℝ × ℝ | 0 < z.1} := by
  let W : Set (ℝ × ℝ) := {z | 0 < z.1}
  have hr : Continuous (fun z : ℝ × ℝ => Real.sqrt z.1) :=
    Real.continuous_sqrt.comp continuous_fst
  have hpos (z : ℝ × ℝ) (hz : z ∈ W) : Real.sqrt z.1 ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hri : ContinuousOn (fun z : ℝ × ℝ => (Real.sqrt z.1)⁻¹) W := hr.continuousOn.inv₀ hpos
  have hd := (hr.mul (continuous_const : Continuous fun _ : ℝ × ℝ => 2 *
      Real.sqrt Real.pi)).continuousOn.inv₀
    (s := W) (fun z hz => mul_ne_zero (hpos z hz) (mul_ne_zero two_ne_zero
        (Real.sqrt_pos.2 Real.pi_pos).ne'))
  have hU : ContDiff ℝ n unitGaussian := by unfold unitGaussian; fun_prop
  have hC : Continuous (iteratedDeriv n unitGaussian) := hU.continuous_iteratedDeriv n le_rfl
  have hExp := hC.comp_continuousOn (hri.mul continuous_snd.continuousOn)
  exact (hd.mul ((hri.pow n).mul hExp)).congr (fun z hz => density_jet_rescale n hz z.2)

/-- The signed mixed Gaussian derivative at the translated Mehler center. -/
noncomputable def signedMehlerJet (ωx ωy : ℝ) (k : ℕ) (t : ℝ)
    (a p : KatoPlane) : ℝ :=
  mehlerMixedGaussianDerivative k (scale ωx t) (scale ωy t) (mehlerCenter ωx ωy t a-p)

theorem continuousOn_signedMehlerJet {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (k : ℕ) :
    ContinuousOn (fun q : (ℝ × KatoPlane) × KatoPlane =>
      signedMehlerJet ωx ωy k q.1.1 q.1.2 q.2) {q | 0 < q.1.1} := by
  let W : Set ((ℝ × KatoPlane) × KatoPlane) := {q | 0 < q.1.1}
  let t (q : (ℝ × KatoPlane) × KatoPlane) := q.1.1
  let c (q : (ℝ × KatoPlane) × KatoPlane) := mehlerCenter ωx ωy (t q) q.1.2-q.2
  have ht : Continuous t := continuous_fst.fst
  have hc : Continuous c := by
    unfold c mehlerCenter drift
    fun_prop
  have hSc (ω : ℝ) : Continuous (fun q => scale ω (t q)) := by
    unfold scale
    fun_prop
  have h₁ := (continuousOn_density_jet k).comp
    (((hSc ωx).prodMk hc.fst).continuousOn) (s := W) (fun q hq => scale_pos hx hq)
  have h₂ := (continuousOn_density_jet 2).comp
    (((hSc ωy).prodMk hc.snd).continuousOn) (s := W) (fun q hq => scale_pos hy hq)
  exact h₁.mul h₂

/-- The signed Mehler derivative extended by zero at nonpositive times. -/
noncomputable def signedMehlerJetPositive (ωx ωy : ℝ) (k : ℕ)
    (t : ℝ) (a p : KatoPlane) : ℝ :=
  if 0 < t then signedMehlerJet ωx ωy k t a p else 0

theorem measurable_signedMehlerJetPositive {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (k : ℕ) :
    Measurable (fun q : (ℝ × KatoPlane) × KatoPlane =>
      signedMehlerJetPositive ωx ωy k q.1.1 q.1.2 q.2) := by
  classical
  have hW : MeasurableSet {q : (ℝ × KatoPlane) × KatoPlane | 0 < q.1.1} :=
    measurableSet_lt measurable_const measurable_fst.fst
  exact (continuousOn_signedMehlerJet hx hy k).measurable_piecewise continuousOn_const hW

end C187.PassB
