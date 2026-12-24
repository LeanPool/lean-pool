/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.Amplitude

/-! # Exact radial and transverse difference equations -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S E : Type}

/-- Remove the real projection on a unit direction. -/
def transversePart (z v : C3) : C3 :=
  fun i => v i - (c3RealPair v z : ℂ) * z i

private theorem pair_self (z : C3) : c3RealPair z z = density z := by
  simp [c3RealPair, density, Complex.normSq_apply]

private theorem project_sum (u v z : C3) :
    c3RealPair (fun i => u i + v i) z = c3RealPair u z + c3RealPair v z := by
  simp [c3RealPair, add_mul, Finset.sum_add_distrib]

private theorem project_scale (r : ℝ) (v z : C3) :
    c3RealPair (fun i => (r : ℂ) * v i) z = r * c3RealPair v z := by
  simp [c3RealPair, mul_assoc, Finset.mul_sum]

theorem transverse_orthogonal (v z : C3) (hz : density z = 1) :
    c3RealPair (transversePart z v) z = 0 := by
  have e : transversePart z v = fun i => v i + ((-c3RealPair v z : ℝ) : ℂ) * z i := by
    funext i
    simp [transversePart, sub_eq_add_neg]
  rw [e, project_sum, project_scale, pair_self, hz]
  ring

/-- The radial correction includes the change of orientation across both time steps. -/
def radialStep (h rm r rp : ℝ) (zm z zp a : C3) : Prop :=
  rp - 2 * r + rm = h^2 * c3RealPair a z +
    rp * (1 - c3RealPair zp z) + rm * (1 - c3RealPair zm z)

/-- Transverse update in the real tangent plane at the current direction. -/
def angularStep (h rm rp : ℝ) (zm z zp a : C3) : Prop :=
  ∀ i, (rp : ℂ) * transversePart z zp i + (rm : ℂ) * transversePart z zm i =
    (h : ℂ)^2 * transversePart z a i

/-- Joint equivalence, without a small - angle approximation or division by the spacing. -/
theorem split_step (h rm r rp : ℝ) (zm z zp a : C3) (hz : density z = 1) :
    (∀ i, (rp : ℂ) * zp i + (rm : ℂ) * zm i = 2 * r * z i + (h : ℂ)^2 * a i) ↔
    radialStep h rm r rp zm z zp a ∧ angularStep h rm rp zm z zp a := by
  have angular (hr : radialStep h rm r rp zm z zp a) :
      (rp : ℂ) * (c3RealPair zp z : ℂ) + (rm : ℂ) * (c3RealPair zm z : ℂ) =
        2 * r + (h : ℂ)^2 * c3RealPair a z := by
    have e : rp * c3RealPair zp z + rm * c3RealPair zm z = 2 * r + h^2 * c3RealPair a z := by
      unfold radialStep at hr
      linarith
    exact_mod_cast e
  constructor
  · intro eq
    have e : (fun i => (rp : ℂ) * zp i + (rm : ℂ) * zm i) =
        fun i => ((2 * r : ℝ) : ℂ) * z i + ((h^2 : ℝ) : ℂ) * a i := by
      funext i
      simpa using eq i
    have proj := congrArg (fun v => c3RealPair v z) e
    simp only [project_sum, project_scale, pair_self, hz] at proj
    have hr : radialStep h rm r rp zm z zp a := by
      unfold radialStep
      linarith
    refine ⟨hr, fun i => ?_⟩
    unfold transversePart
    linear_combination eq i - z i * angular hr
  · rintro ⟨hr,ha⟩ i
    specialize ha i
    unfold transversePart at ha
    linear_combination ha + z i * angular hr

/-- Apply the split to the actual native force evaluated on the middle configuration. -/
theorem native_split [Fintype S] [Fintype E] (h : ℝ) (b : E → Bond S)
    (old now : State S) (x : S) (rm r rp : ℝ) (zm z zp : C3) (hz : density z = 1)
    (hm : old.chi x = c3ScaleReal rm zm) (hc : now.chi x = c3ScaleReal r z) :
    (advance h b old now).chi x = c3ScaleReal rp zp ↔
      radialStep h rm r rp zm z zp ((acceleration now b).chi x) ∧
      angularStep h rm rp zm z zp ((acceleration now b).chi x) := by
  rw [← split_step _ _ _ _ _ _ _ _ hz, funext_iff]
  apply forall_congr'
  intro i
  simp only [advance, hm, hc, c3ScaleReal]
  constructor <;> intro e <;> linear_combination -e

end
end LeanGauge
