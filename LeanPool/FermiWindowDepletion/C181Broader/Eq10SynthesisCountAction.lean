/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalSpatialDeterminant
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalSaturation

/-! Basis-independent finite-aperture determinant actions in the aperture Hilbert
space, not just in a convenience eigenbasis on the band side. -/
public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
namespace C181Broader
open PhysicalKernelDeterminant

/-- The unique numerical action J for a continuum band-window kernel G at field z. -/
@[expose] def IsPhysicalWindowAction {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (z J : ℝ) : Prop :=
  ∀ (K : Type) [DecidableEq K] (u : HilbertBasis K ℂ Y),
    Tendsto (fun s : Finset K => -Real.log ((C182Fredholm.compression
      (eq10SpatialDiscount G z) u s).det.re)) atTop (𝓝 J)

/-- The actual two aperture determinants (rather than charges merely assigned to
the same modes) exhibit the correct normalized O(1/R) saturation difference.
The discounted action and hard endpoint are limits over arbitrary spatial ONBs. -/
theorem eq10Physical_spatial_saturation {d : ℕ} (hd : 0 < d)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L) :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let beta := volume.real A * volume.real F / (2 * Real.pi)^d
    ∃ J : ℝ → ℝ, (∀ z ∈ Icc (0 : ℝ) 1, IsPhysicalWindowAction G z (J z)) ∧
      ∀ u : ℝ, eq10EscapeRate M L ≤ u →
        0 ≤ (J 0 - J (Real.exp (-u * R))) / R^(d + 1) ∧
        (J 0 - J (Real.exp (-u * R))) / R^(d + 1) ≤ beta / R := by
  classical
  obtain ⟨I, b, x, he, hx, hs, _, saturated⟩ := eq10Synthesis_saturation_real hd hM hL hR hF hH
    hP hA
  let J (z : ℝ) := ∑' i, eq10ModeAction z (x i)
  refine ⟨J, ?_, ?_⟩
  · intro z hz K _ v
    exact eq10_spatial_determinant_action _ b x he (Real.exp_pos _) hz.1 hz.2
      (fun i => (hx i).1) (fun i => (hx i).2) hs v
  · intro u hu
    let z := Real.exp (-u * R)
    have h0 : J 0 = ∑' i, -Real.log (1-x i) := by simp [J, eq10ModeAction]
    have h1 : J z = ∑' i, -Real.log (1-x i + z * x i) := by
      apply tsum_congr
      intro i
      unfold eq10ModeAction
      rw [show z + (1-z) * (1-x i)=1-x i + z * x i by ring]
    change 0 ≤ (J 0-J z) / _ ∧ (J 0-J z) / _ ≤ _
    rw [h0, h1]
    exact (saturated u hu).2

end C181Broader
