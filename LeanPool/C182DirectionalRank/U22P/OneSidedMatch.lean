/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.GaussianTarget
public import LeanPool.C182DirectionalRank.U22V.LaguerreTranslation

/-! Join the translated Laguerre polynomial projection to the *actual*
Gaussian target lower mass. No assumption on relative projection error or
normalization of a coefficient vector. This is the normal positive half-line,
before continuation/cropping and the transverse construction. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set Complex U22V.Laguerre
/-- Difference between the modulated, translated packet and its finite Laguerre projection. -/
def lagResidual {n : ℕ} (c : Fin (n + 1) → ℂ) (σ Y : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-I*(σ:ℂ)*t)*packet c (t-Y)-projected σ (translated Y c) N t

private theorem truncPacket {n : ℕ} (c : Fin (n + 1) → ℂ) (σ Y : ℝ) (N : ℕ) :
    projected σ (translated Y c) N = packet (fun i : Fin (N+1) => packetCoeff σ (translated Y c)
        i) := by
  ext t; unfold projected packet
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => packetCoeff σ (translated Y c) i * ordinary i t)]

theorem weighted_residual_integrable {n : ℕ} (c : Fin (n + 1) → ℂ) (σ Y : ℝ) (N : ℕ) :
    IntegrableOn (fun t => Real.exp (-t)*‖lagResidual c σ Y N t‖^2) (Ioi 0) := by
  let h := translated Y c
  let d := fun i : Fin (N+1) => packetCoeff σ h i
  have rt (t) : lagResidual c σ Y N t = Complex.exp (-I*(σ:ℂ)*t)*packet h t-packet d t := by
    rw [lagResidual,←packet_translated Y, truncPacket]
  have hm : Measurable (lagResidual c σ Y N) := by
    simp_rw [funext rt]
    exact ((by fun_prop : Measurable (fun t : ℝ => Complex.exp (-I*(σ:ℂ)*t))).mul
        (packet_measurable h)).sub (packet_measurable d)
  have hi := ((packetMass_integrable h).add (packetMass_integrable d)).const_mul (2:ℝ)
  apply hi.mono' ((Real.continuous_exp.measurable.comp measurable_id.neg).mul (hm.norm.pow_const
      2)).aestronglyMeasurable
  filter_upwards with t
  change ‖Real.exp (-t)*‖lagResidual c σ Y N t‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),rt]
  have he : ‖Complex.exp (-I*(σ:ℂ)*t)‖=1 := by simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have e := norm_sub_le (Complex.exp (-I*(σ:ℂ)*t)*packet h t) (packet d t)
  rw [norm_mul,he,one_mul] at e
  have e2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr e
  change Real.exp (-t)*_ ≤ 2*(packetMass h t+packetMass d t)
  unfold packetMass
  nlinarith only [mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.mpr e2),
    mul_nonneg (Real.exp_pos (-t)).le (sq_nonneg (‖packet h t‖-‖packet d t‖))]

/-- Multiplier for the weighted squared L² bound on the Laguerre projection remainder. -/
def tailC (K : ℝ) (n N : ℕ) (Y : ℝ) : ℝ :=
  (4*K*(radiusStep K)⁻¹^n*((1+radiusStep K)⁻¹)^(N+1))^2*((n:ℝ)+1)*
  (((n:ℝ)+1)*(Real.exp |Y| *2^n))^2/(1-((1+radiusStep K)⁻¹)^2)

theorem oneSidedRelative {n : ℕ} (c : Fin (n + 1) → ℂ) (N : ℕ) {R b η σ K e : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hη : 0 ≤ η) (hK : 1 + |σ| ≤ K)
    (rate : Real.exp (-R * b ^ 2) * tailC K n N (2 * b * R * η) ≤
      e ^ 2 *
        (Real.exp (-R * b ^ 2 - 2 * R * b * η - R * (η + window n / (2 * b * R)) ^ 2) * (3 / 4))) :
    let k := 2*b*R
    (∫ x in Ioi (0:ℝ), Real.exp (-R*(x+b)^2)*‖lagResidual c σ (k*η) N (k*x)‖^2) ≤
      e^2 * ∫ x in Ioc η (η+window n/k), Real.exp (-R*(x+b)^2)*‖packet c (k*(x-η))‖^2 := by
  let k := 2*b*R
  have hk : 0<k := by dsimp [k]; positivity
  let m := ∑ i, ‖c i‖^2
  let F := fun t => Real.exp (-t)*‖lagResidual c σ (k*η) N t‖^2
  have hF := weighted_residual_integrable c σ (k*η) N
  have hFs : IntegrableOn (fun x => F (k*x)) (Ioi 0) := (integrableOn_Ioi_comp_mul_left_iff F 0
      hk).mpr (by simpa [F] using hF)
  have hE := translated_projection_error hK n N (k*η) c
  have EL : (∫ t in Ioi 0, F t) ≤ tailC K n N (k*η)*m := by
    dsimp [F,lagResidual,tailC,m] at *
    convert hE using 1; ring
  have comp : (∫ x in Ioi (0:ℝ), Real.exp (-R*(x+b)^2)*‖lagResidual c σ (k*η) N (k*x)‖^2) ≤
      ∫ x in Ioi 0, Real.exp (-R*b^2)*F (k*x) := by
    apply integral_mono_of_nonneg (.of_forall (fun _ => by positivity)) (hFs.const_mul
        _) (.of_forall ?_)
    intro x
    dsimp [F]
    rw [←mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    dsimp [k]
    nlinarith [mul_nonneg hR.le (sq_nonneg x)]
  rw [integral_const_mul,integral_comp_mul_left_Ioi F 0 hk,mul_zero,smul_eq_mul] at comp
  have lo := gaussianTarget_window c hR hb hη
  let a := Real.exp (-R*b^2-2*R*b*η-R*(η+window n/k)^2)
  change k⁻¹*(a*(3/4*m)) ≤ _ at lo
  change Real.exp (-R*b^2)*tailC K n N (k*η) ≤ e^2*(a*(3/4)) at rate
  refine comp.trans ((mul_le_mul_of_nonneg_left lo (sq_nonneg e)).trans' ?_)
  have mpos : 0 ≤ m := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left EL (mul_nonneg (Real.exp_pos (-R*b^2)).le
      (inv_nonneg.mpr hk.le))
  have hr := mul_le_mul_of_nonneg_right rate (mul_nonneg (inv_nonneg.mpr hk.le) mpos)
  nlinarith only [hscaled, hr]

end U22P
