/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.TwoPhaseDefect

/-! # Faithfulness of the two-phase action on the occupied native seed

Both matter and χ amplitudes of the common Goldstone seed are nonzero.
Consequently neither independent phase can be hidden in a stabilizer. This
strengthens tangent independence to exact finite-phase independence while
retaining the same occupied background and V3.7 force equilibrium. -/

@[expose] public section
namespace C19Ward

open LeanDirac C19Core.CoarseGraining C19Jeans C19Goldstone
  C19Bogoliubov Complex
noncomputable section

variable {Site : Type}

/-- The first occupied coordinate is the nonzero real matter amplitude. -/
theorem occupied_matter_coordinate (i : Site) :
    (occupiedSeed i).1 0 = (matterAmplitude seed : ℂ) := by
  simp [occupiedSeed, polarizedLayer, restPair]

/-- The second occupied coordinate is the nonzero real χ amplitude. -/
theorem occupied_chi_coordinate (i : Site) :
    (occupiedSeed i).2 1 = (chiAmplitude seed : ℂ) := by
  simp [occupiedSeed, polarizedLayer, restPair]

/-- The nonzero native matter component can resolve a phase multiplier. -/
theorem occupied_matter_complex_nonzero :
    (matterAmplitude seed : ℂ) ≠ 0 := by
  exact_mod_cast occupied_seed_matter_tangent_nonzero

/-- The nonzero native χ component independently resolves its multiplier. -/
theorem occupied_chi_complex_nonzero :
    (chiAmplitude seed : ℂ) ≠ 0 := by
  exact_mod_cast occupied_seed_chi_tangent_nonzero

/-- The two occupied coordinates read off both global phase parameters
separately; no relative phase has been imposed. -/
theorem occupied_rotated_coordinates (i : Site) (zPsi zChi : ℂ) :
    (twoPhaseRotate zPsi zChi (occupiedSeed i)).1 0 =
      zPsi * (matterAmplitude seed : ℂ) ∧
    (twoPhaseRotate zPsi zChi (occupiedSeed i)).2 1 =
      zChi * (chiAmplitude seed : ℂ) := by
  constructor
  · simp [twoPhaseRotate, rotateChi, rotatePsi, smul_eq_mul,
      occupied_matter_coordinate]
  · simp [twoPhaseRotate, rotateChi, rotatePsi, smul_eq_mul,
      occupied_chi_coordinate]

/-- Equality of two finite-phase occupied states at even one site forces
equality of both phase parameters. This is an exact, not infinitesimal,
independence statement. -/
theorem occupied_site_phase_injective (i : Site)
    (aPsi aChi bPsi bChi : ℂ)
    (h : twoPhaseRotate aPsi aChi (occupiedSeed i) =
      twoPhaseRotate bPsi bChi (occupiedSeed i)) :
    aPsi = bPsi ∧ aChi = bChi := by
  have hm := congrArg (fun p : SiteVector => p.1 0) h
  have hc := congrArg (fun p : SiteVector => p.2 1) h
  obtain ⟨ham,hac⟩ := occupied_rotated_coordinates i aPsi aChi
  obtain ⟨hbm,hbc⟩ := occupied_rotated_coordinates i bPsi bChi
  rw [ham,hbm] at hm
  rw [hac,hbc] at hc
  exact ⟨mul_right_cancel₀ occupied_matter_complex_nonzero hm,
    mul_right_cancel₀ occupied_chi_complex_nonzero hc⟩

/-- The occupied two-phase action has no nonidentity stabilizer, including
for arbitrary complex phases. Unit norm is not needed for injectivity. -/
theorem occupied_site_trivial_stabilizer (i : Site)
    (zPsi zChi : ℂ)
    (h : twoPhaseRotate zPsi zChi (occupiedSeed i) = occupiedSeed i) :
    zPsi = 1 ∧ zChi = 1 := by
  have he : twoPhaseRotate zPsi zChi (occupiedSeed i) =
      twoPhaseRotate 1 1 (occupiedSeed i) := by
    simpa [two_phase_identity] using h
  exact occupied_site_phase_injective i zPsi zChi 1 1 he

/-- On a nonempty native lattice, equality of whole occupied layers also
forces equality of both global phase parameters. -/
theorem occupied_layer_phase_injective [Nonempty Site]
    (aPsi aChi bPsi bChi : ℂ)
    (h : twoPhaseRotate aPsi aChi ∘ (occupiedSeed : VectorLayer Site) =
      twoPhaseRotate bPsi bChi ∘ occupiedSeed) :
    aPsi = bPsi ∧ aChi = bChi := by
  let i : Site := Classical.choice ‹Nonempty Site›
  exact occupied_site_phase_injective i aPsi aChi bPsi bChi
    (congrFun h i)

/-- The complete occupied layer has trivial two-phase stabilizer on any
nonempty lattice. -/
theorem occupied_layer_trivial_stabilizer [Nonempty Site]
    (zPsi zChi : ℂ)
    (h : twoPhaseRotate zPsi zChi ∘ (occupiedSeed : VectorLayer Site) =
      occupiedSeed) :
    zPsi = 1 ∧ zChi = 1 := by
  let i : Site := Classical.choice ‹Nonempty Site›
  exact occupied_site_trivial_stabilizer i zPsi zChi (congrFun h i)

/-- A change in the matter phase alone gives a distinct native occupied
state, regardless of the χ phase selected. -/
theorem occupied_matter_phase_changes_state (i : Site)
    (aPsi bPsi zChi : ℂ) (hne : aPsi ≠ bPsi) :
    twoPhaseRotate aPsi zChi (occupiedSeed i) ≠
      twoPhaseRotate bPsi zChi (occupiedSeed i) := by
  intro h
  exact hne (occupied_site_phase_injective i aPsi zChi bPsi zChi h).1

/-- An independent change in the χ phase also changes the occupied state
even when the matter phase is fixed. -/
theorem occupied_chi_phase_changes_state (i : Site)
    (zPsi aChi bChi : ℂ) (hne : aChi ≠ bChi) :
    twoPhaseRotate zPsi aChi (occupiedSeed i) ≠
      twoPhaseRotate zPsi bChi (occupiedSeed i) := by
  intro h
  exact hne (occupied_site_phase_injective i zPsi aChi zPsi bChi h).2

/-- The occupied equilibrium orbit is faithful: its distinct phase pairs
give distinct native states, all obeying the same exact rotating-frame
force balance when the phases are unit norm. -/
theorem occupied_distinct_equilibria (g : C19Lattice Site) (i : Site)
    (aPsi aChi bPsi bChi : ℂ)
    (haPsi : normSq aPsi = 1) (haChi : normSq aChi = 1)
    (hbPsi : normSq bPsi = 1) (hbChi : normSq bChi = 1)
    (hne : aPsi ≠ bPsi ∨ aChi ≠ bChi) :
    MatterRelativeEquilibrium g (-(restRate seed))
      (twoPhaseRotate aPsi aChi ∘ occupiedSeed) ∧
    MatterRelativeEquilibrium g (-(restRate seed))
      (twoPhaseRotate bPsi bChi ∘ occupiedSeed) ∧
    twoPhaseRotate aPsi aChi (occupiedSeed i) ≠
      twoPhaseRotate bPsi bChi (occupiedSeed i) := by
  have hbase := occupied_seed_relative_equilibrium g
  refine ⟨relative_equilibrium_two_phase_orbit g _ _ hbase
      aPsi aChi haPsi haChi,
    relative_equilibrium_two_phase_orbit g _ _ hbase
      bPsi bChi hbPsi hbChi, ?_⟩
  intro heq
  have hparams := occupied_site_phase_injective i
    aPsi aChi bPsi bChi heq
  exact hne.elim (fun h => h hparams.1) (fun h => h hparams.2)

end
end C19Ward
