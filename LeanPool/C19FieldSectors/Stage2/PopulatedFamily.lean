/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2

/-! # Populated Family -/

@[expose] public section

namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- Site of the infinite cubic lattice. -/
abbrev Site := FlatClock.Site

/-- A common finite positive bound on the profile and its normalized lattice Laplacian. -/
def BoundedProfile (u : Site → ℝ) := ∃ M : ℝ, 0 < M ∧
  (∀ i, |u i| ≤ M) ∧ (∀ i, |FlatClock.L u i| ≤ M)

/-- Rotating two-field history determined by a spatial profile and its strength. -/
def bodyHistory (u : Site → ℝ) (s : ℝ) := rotatingLayers (1/19) K
  (fun i => radius s (u i))
  (fun i => population s (u i) (FlatClock.L u i))

private theorem body_admissible (u : Site → ℝ) (bound : BoundedProfile u) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, 0 < radius s (u i) ∧
      0 < population s (u i) (FlatClock.L u i) ∧
      0 < V2.centeredPhaseRateSq (1/19) (radius s (u i)^2+
        population s (u i) (FlatClock.L u i)) := by
  obtain ⟨M,hm,hu,hl⟩ := bound
  exact admissible hm hu hl

theorem body_histories (u : Site → ℝ) (bound : BoundedProfile u) (decay : Tendsto u cofinite
  (𝓝 0)) : ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (bodyHistory u s) ∧
    ∀ n, (∀ i, 0 < density ((bodyHistory u s n).psi i)) ∧
      (∀ i, V37CycleClockLoad.clock (bodyHistory u s n) i = radius s (u i)/19) ∧
      Tendsto (fun i => V37CycleClockLoad.clock (bodyHistory u s n) i) cofinite (𝓝 (χref/19)) := by
  filter_upwards [body_admissible u bound] with s hs
  refine ⟨free_family _ s (fun i => (hs i).1) (fun i => (hs i).2.1) (fun i => (hs i).2.2.le),?_⟩
  intro n
  have read i := (orbit_readout _ _ (fun j => (hs j).1) (fun j => (hs j).2.1.le)
    (fun j => (hs j).2.2.le) n i).1
  refine ⟨?_,read,?_⟩
  · intro i
    change 0 < density (c3ScaleComplex _ haloDirection)
    rw [density_aligned_complex_scale _ _ (by simp [density,haloDirection,basis]),
      infinite_clock_density _ _ _ _ (hs i).2.1.le (hs i).2.2.le]
    exact (hs i).2.1
  · have target : Tendsto (fun i => radius s (u i)/19) cofinite (𝓝 (χref/19)) := by
      simpa [radius] using ((tendsto_const_nhds (x:=(χref:ℝ))).sub (decay.const_mul s)).div_const 19
    exact target.congr' (Eventually.of_forall fun i => (read i).symm)

/-- Fractional decrease of the magnitude clock relative to the ambient reading. -/
def bodyDent (u : Site → ℝ) (s : ℝ) (n : ℕ) (i : Site) :=
  1 - V37CycleClockLoad.clock (bodyHistory u s n) i / (χref/19)

/-- Both observables are taken on the same two native layers. -/
theorem measured_body (u : Site → ℝ) (bound : BoundedProfile u)
    (decay : Tendsto u cofinite (𝓝 0)) (n : ℕ) :
    (∀ i, HasDerivAt (fun s => nativeEnergy (bodyHistory u s n) (bodyHistory u s (n+1)) i)
      (12*D*FlatClock.L u i/χref) 0) ∧
    (∀ i, HasDerivAt (fun s => bodyDent u s n i) (u i/χref) 0) := by
  have energy (i : Site) := full_first_variation u i
  have clock (i : Site) : HasDerivAt (fun s => bodyDent u s n i) (u i/χref) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).mul_const (u i/χref)
    rw [one_mul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [body_histories u bound decay] with s hs
    unfold bodyDent
    rw [(hs.2 n).2.1 i]
    unfold radius
    ring
  refine ⟨?_,clock⟩
  · intro i
    have e := (energy i).congr_of_eventuallyEq (f₁ := fun s => nativeEnergy (bodyHistory u s n)
      (bodyHistory u s (n+1)) i) (by
      filter_upwards [body_admissible u bound] with s hs
      exact (orbit_readout _ _ (fun j => (hs j).1) (fun j => (hs j).2.1.le)
        (fun j => (hs j).2.2.le) n i).2)
    exact e

end
end LeanEinstein.Stage2
