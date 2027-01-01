/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.PhaseSpeed
public import LeanPool.C19JeansInstability.LiveHistory
public import LeanPool.LatticeDiracDerivation.Gauge.MatterPhase

/-! # Symmetry directions of the exact occupied live first variation -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining LeanDirac Complex
noncomputable section

/-- The native V3.7 potential has zero first variation under a *global*
matter phase rotation, with every directed area bond and the χ spring kept. -/
theorem global_matter_phase_variation_zero {Site Edge : Type}
    [Fintype Site] [Fintype Edge] (s : State Site) (bond : Edge → Bond Site) :
    LeanGauge.Matter.variation s bond
      (LeanGauge.Matter.rotation s (fun _ => 1)) = 0 := by
  rw [LeanGauge.Matter.phase_variation]
  simp

/-- The constant profile is a zero-symbol mode of the exact C19 stencil. -/
theorem constant_spatial_mode {Site : Type} (g : C19Lattice Site) :
    SpatialMode g 0 (fun _ => 1) := by
  intro i
  simp [stencil_const]

/-- The tangent of the occupied matter phase circle in the rotating chart. -/
def matterPhase (b : ℝ) : Components ℝ :=
  ⟨0, matterAmplitude b, 0, 0⟩

/-- The tangent of the occupied regulator phase circle. -/
def chiPhase (b : ℝ) : Components ℝ :=
  ⟨0, 0, 0, chiAmplitude b⟩

/-- A constant matter-phase perturbation solves all four exact live tangent rows. -/
theorem matter_phase_rows (b : ℝ) (n : ℕ) :
    RippleRows b 0 (fun _ => matterPhase b) n := by
  have hzero (a : ℝ) : a - 2 * a + a = 0 := by ring
  simp [RippleRows, matterPhase, FirstDifference, SecondDifference,
    matterSpatial, chiSpatial, phaseMix, realMix, hzero]

/-- A constant χ-phase perturbation solves all four exact live tangent rows. -/
theorem chi_phase_rows (b : ℝ) (n : ℕ) :
    RippleRows b 0 (fun _ => chiPhase b) n := by
  have hzero (a : ℝ) : a - 2 * a + a = 0 := by ring
  simp [RippleRows, chiPhase, FirstDifference, SecondDifference,
    matterSpatial, chiSpatial, phaseMix, realMix, hzero]

/-- On the same occupied V3.7 orbit, each zero mode is the derivative of an
exact nonlinear history, with both Ψ and χ governed by the unmodified update. -/
theorem matter_phase_exact_derivative {Site : Type}
    (g : C19Lattice Site) (n : ℕ) :
    HistoryDerivative (fun _ : Site => 1) (matterPhase seed)
      (fun x => nativeModeHistory g seed (fun _ => 1)
        (fun _ => matterPhase seed) x n) :=
  exact_history_derivative seed_background (constant_spatial_mode g)
    (fun _ => matterPhase seed) (matter_phase_rows seed) n

theorem chi_phase_exact_derivative {Site : Type}
    (g : C19Lattice Site) (n : ℕ) :
    HistoryDerivative (fun _ : Site => 1) (chiPhase seed)
      (fun x => nativeModeHistory g seed (fun _ => 1)
        (fun _ => chiPhase seed) x n) :=
  exact_history_derivative seed_background (constant_spatial_mode g)
    (fun _ => chiPhase seed) (chi_phase_rows seed) n

theorem matter_phase_exact_update {Site : Type} [Fintype Site]
    (g : C19Lattice Site) (x : ℝ) (n : ℕ) :
    let a := nativeModeHistory g seed (fun _ => 1) (fun _ => matterPhase seed) x
    let q := fun j => carrierLayer (carrier seed ^ j) (layer (a j).1 (a j).2)
    LeanGauge.advance timeStep (c19Bond g) (q n) (q (n + 1)) = q (n + 2) :=
  perturbed_history_exact g seed_background (fun _ => 1) (fun _ => matterPhase seed) x n

theorem chi_phase_exact_update {Site : Type} [Fintype Site]
    (g : C19Lattice Site) (x : ℝ) (n : ℕ) :
    let a := nativeModeHistory g seed (fun _ => 1) (fun _ => chiPhase seed) x
    let q := fun j => carrierLayer (carrier seed ^ j) (layer (a j).1 (a j).2)
    LeanGauge.advance timeStep (c19Bond g) (q n) (q (n + 1)) = q (n + 2) :=
  perturbed_history_exact g seed_background (fun _ => 1) (fun _ => chiPhase seed) x n

/-- The matter phase tangent is nonzero because the same occupied orbit has
positive matter population. -/
theorem matter_phase_nonzero : complexMatter (matterPhase seed) ≠ 0 := by
  have hp : 0 < matterAmplitude seed :=
    Real.sqrt_pos.mpr (occupation_pos seed_background.belowVacuum)
  intro hz
  have hi : matterAmplitude seed = 0 := by
    have h := congrArg Complex.im hz
    simpa [matterPhase, complexMatter] using h
  exact hp.ne' hi

/-- The regulator phase tangent is independently nonzero. -/
theorem chi_phase_nonzero : complexChi (chiPhase seed) ≠ 0 := by
  have hp : 0 < chiAmplitude seed := Real.sqrt_pos.mpr seed_background.positive
  intro hz
  have hi : chiAmplitude seed = 0 := by
    have h := congrArg Complex.im hz
    simpa [chiPhase, complexChi] using h
  exact hp.ne' hi

end
end C19Goldstone
