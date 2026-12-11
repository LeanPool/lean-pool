/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10UnitaryBandFredholm
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SameCountSaturation

/-! Same count, physical Fourier-plane subspace, all fields including undiscounted zero-count.
The two factorial-moment conditions on the already given count are explicit. -/
public section
noncomputable section
open Set MeasureTheory C182Fredholm
open scoped ENNReal Pointwise
namespace C181Broader.UnitaryWindow

theorem actual_count_action {d : ℕ} (hd : 0 < d) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict (R •
      A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L)
    (ρ : Measure ℕ) (law : ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose n : ℝ) ∂ρ) = coefficient (volume.restrict (R • A))
        (eq10AngularCountKernel F) n) :
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < (∫ k : ℕ, z^k ∂ρ) ∧
      IsPhysicalWindowAction (inside F (R • A)) z (-Real.log (∫ k : ℕ, z^k ∂ρ))) ∧
      0 < ρ.real {0} ∧ IsPhysicalWindowAction (inside F (R • A)) 0 (-Real.log (ρ.real {0})) := by
  have r := eq10SameCount_saturation hd hM hL hR hF hH hP hA ρ law
  have act (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      IsPhysicalWindowAction (inside F (R • A)) z (-Real.log (∫ k : ℕ, z^k ∂ρ)) := by
    rw [(r.1 z hz).1]
    exact true_action hd hM hL hR hF hH hP hA z hz
  have atom : (∫ k : ℕ, (0 : ℝ)^k ∂ρ) = ρ.real {0} := by
    have h : (fun k : ℕ => (0 : ℝ)^k) = ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
      funext k;by_cases hk : k=0
      · subst k;simp
      · simp [hk, zero_pow hk]
    rw [h, integral_indicator_const (μ:=ρ) (1 : ℝ) (measurableSet_singleton
      (0 : ℕ)), smul_eq_mul, mul_one]
  refine ⟨fun z hz => ⟨(r.1 z hz).2.1, act z hz⟩, r.2.1, ?_⟩
  simpa only [atom] using act 0 ⟨le_rfl, zero_le_one⟩
end C181Broader.UnitaryWindow
