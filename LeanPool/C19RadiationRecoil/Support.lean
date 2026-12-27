/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Window

/-! # The full material-charge support inside the unwrapped position chart -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac LeanGauge.Matter C19Core.CoarseGraining
open scoped BigOperators
noncomputable section

variable {N : ℕ}

/-- A plane has an integer representative within the matter dependence interval. -/
def reaches (n : ℕ) (z : ZMod N) : Prop :=
  ∃ k : ℤ, |k| ≤ (n : ℤ) ∧ (k : ZMod N) = z

private theorem reaches_mono {n : ℕ} {z : ZMod N} (h : reaches n z) :
    reaches (n + 1) z := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, by omega, e⟩

private theorem reaches_right {n : ℕ} {z : ZMod N} (h : reaches n (z + 1)) :
    reaches (n + 1) z := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k - 1, ?_, ?_⟩
  · have b := abs_le.mp hk
    exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [Int.cast_sub, e, Int.cast_one, add_sub_cancel_right]

private theorem reaches_left {n : ℕ} {z : ZMod N} (h : reaches n (z - 1)) :
    reaches (n + 1) z := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k + 1, ?_, ?_⟩
  · have b := abs_le.mp hk
    exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [Int.cast_add, e, Int.cast_one, sub_add_cancel]

variable [NeZero N]

/-- The full coupled rule cannot create matter outside its previous support
and adjacent planes, even if the regulator is already illuminated there. -/
theorem zero_matter_step (h : ℝ) (p q : State (ZMod N)) (z : ZMod N)
    (hp : p.psi z = 0) (hq : q.psi z = 0)
    (hr : q.psi (z + 1) = 0) (hl : q.psi (z - 1) = 0) :
    (step h p q).psi z = 0 := by
  have hstep := congrArg Prod.fst (step_apply h p q z)
  change (step h p q).psi z = _ at hstep
  rw [hstep]
  funext k
  fin_cases k <;>
    simp [siteStep, siteForce, localForce, transportResponse, onsiteGradient, channels, atSite,
      stateOfLayer, wedge, wedgeAdjoint, c3ScaleReal, hp, hq, hr, hl, Pi.smul_apply]

theorem matter_cone (lit : Bool) (dir : ℝ) (n : ℕ) (z : ZMod N)
    (outside : ¬ reaches n z) :
    (history N lit dir n).1.psi z = 0 ∧ (history N lit dir n).2.psi z = 0 := by
  induction n generalizing z with
  | zero =>
      have h0 : z ≠ 0 := by
        intro e
        exact outside ⟨0, by simp, by simp [e]⟩
      simp [history, layers, launch_charge, h0]
  | succ n ih =>
      have mid := ih z (fun h => outside (reaches_mono h))
      have right := ih (z + 1) (fun h => outside (reaches_right h))
      have left := ih (z - 1) (fun h => outside (reaches_left h))
      exact ⟨mid.2, zero_matter_step dt _ _ z mid.1 mid.2 right.2 left.2⟩

/-- The native conserved charge has no contribution from a plane outside the
material cone. Incoming optical activity alone contributes no matter charge. -/
theorem charge_cone (lit : Bool) (dir : ℝ) (n : ℕ) (z : ZMod N)
    (outside : ¬ reaches n z) :
    charge dt (history N lit dir n).1 (history N lit dir n).2 z = 0 := by
  have h := (matter_cone lit dir n z outside).1
  simp [charge, cross, h]

/-- With the matter cone inside half the period, the normalized moment is
exactly its unwrapped integer-coordinate weighted charge. -/
theorem moment_on_unwrapped_support (lit : Bool) (dir : ℝ) (n : ℕ) (width : 2 * n < N) :
    let pair := history N lit dir n
    chargeMoment dt (centerChart N) pair.1 pair.2 =
      ∑ z, (z.valMinAbs : ℝ) * (dt * charge dt pair.1 pair.2 z) := by
  dsimp only
  unfold chargeMoment
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : reaches n z
  · obtain ⟨k, hk, rfl⟩ := h
    have size : 2 * |k| < (N : ℤ) := by omega
    have bounds := abs_lt.mp (show |k * 2| < (N : ℤ) by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℤ))]
      omega)
    have v : (k : ZMod N).valMinAbs = k :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, bounds.1, bounds.2.le⟩
    rw [chart_on_cover k size, v]
  · rw [charge_cone lit dir n z h]
    simp

/-- The finite-window optical and matter readings lie before any periodic
copy can enter the receiver's dependence cone. -/
theorem window_is_unwrapped {left right : ZMod N} {D : Finset (ZMod N)}
    {radius start count : ℕ} {cap fraction : ℝ}
    (certificate : Window left right D radius start count cap fraction)
    (k : ℕ) (inWindow : k ≤ count) :
    let p := history N true 1 (start + k)
    let q := layers (lineStep dt) (lineLaunch true true 1) (lineLaunch true false 1) (start + k)
    agrees 0 (radius + 1) (cover p.1) q.1 ∧ agrees 0 (radius + 1) (cover p.2) q.2 := by
  have size := certificate.noWrap
  exact launch_no_wrap (start + k) (radius + 1) (by omega) true 1

end
end RadiationPressure.Wide
