/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage1.Equations
public import LeanPool.C19FieldSectors.Stage1.Histories

/-! # Stage1 -/

@[expose] public section

namespace LeanEinstein.Stage1
noncomputable section
open BigOperators Filter Topology Set V37Substrate
open Stage1Native.SharedAction (CubicSite infiniteGeometry)
open FlatClock.CMB (Run)

theorem core_card : exteriorUnitCore.card = 8 := by
  classical
  unfold exteriorUnitCore
  rw [Finset.card_image_of_injective]
  · decide
  · intro x y eq
    funext j
    apply Fin.ext
    have hj : ((x j).val : ℤ) = ((y j).val : ℤ) := congrFun eq j
    exact_mod_cast hj

/-- The site potential differentiated in the infinite-lattice existence proofs consists
precisely of the onsite term and the two directed copies of each incident V3.7 bond. -/
theorem incident_is_native (q : State CubicSite) (i : CubicSite) (p c : C3) :
    FlatClock.incident 19 q i p c = incidentPotential infiniteGeometry q i p c := by
  rw [incident_expansion]
  unfold FlatClock.incident springSourceSitePotential cubeTraceSitePotential
    chiSpatialIncidentEnergy FlatClock.well onsite radialWell chi0
  ring

/-- The site Euler equation holds on every consecutive triple of layers. -/
def FreelyEvolves (h : ℝ) (q : ℕ → State CubicSite) :=
  ∀ n, EulerStepForSitePotential (incidentPotential infiniteGeometry) 1 h
    (q n) (q (n+1)) (q (n+2))

theorem run_is_free {ambient : ℝ} (q : Run ambient) : FreelyEvolves q.h q.layer := by
  intro n
  have same : FlatClock.incident 19 = incidentPotential infiniteGeometry :=
    funext fun s => funext fun i => funext fun p => funext fun c => incident_is_native s i p c
  rw [← same]
  exact q.free n

/-- The control is independent of body strength. At every positive sufficiently
small strength the excess is supported on the same eight sites at every layer.
The occupied reference and body have one clock calibration at infinity. -/
theorem matched_free_histories :
    let ambient := FlatClock.RunningBody.bath
    ∃ control : Run ambient, FreelyEvolves (1/19) control.layer ∧
      (∀ n i, density ((control.layer n).psi i) = ambient) ∧
      (∀ n i, V37CycleClockLoad.clock (control.layer n) i = 10/19) ∧
      ∃ δ ∈ Ioc (0:ℝ) 1, ∀ N, 0 < N → N ≤ δ → ∃ body : Run ambient,
        FreelyEvolves (1/19) body.layer ∧
        (∀ n i, density ((body.layer n).psi i) - density ((control.layer n).psi i) =
          if i ∈ exteriorUnitCore then N else 0) ∧
        (∀ n i, i ∈ exteriorUnitCore → V37CycleClockLoad.clock (body.layer n) i < 10/19) ∧
        (∀ n, Tendsto (fun i => V37CycleClockLoad.clock (body.layer n) i) cofinite (𝓝 (10/19))) ∧
        ∀ n, Tendsto (fun i => latticeRadius i * (1-19*V37CycleClockLoad.clock (body.layer n) i/10))
          cofinite (𝓝 0) := by
  intro ambient
  obtain ⟨ref, hr, refDensity, refClock⟩ := FlatClock.CMB.occupied_control
  obtain ⟨δ, hd, existsBody⟩ := FlatClock.CMB.occupied_body
  refine ⟨ref, hr ▸ run_is_free ref, refDensity, refClock, δ, hd, ?_⟩
  intro N hn small
  obtain ⟨body, hb, occupied, dent, far, tail⟩ := existsBody N hn small
  refine ⟨body, hb ▸ run_is_free body, ?_, dent, far, tail⟩
  intro n i
  rw [occupied, refDensity]
  simp only [V37EightSiteScreening.matter, add_sub_cancel_left]

end
end LeanEinstein.Stage1
