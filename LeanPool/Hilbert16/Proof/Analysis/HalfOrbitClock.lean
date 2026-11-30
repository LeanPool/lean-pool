/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.PositiveTimeChangeOrbit
public import LeanPool.Hilbert16.Proof.Analysis.CompactHalfOrbit

/-! # Positive clocks on a convergent half-orbit

Source: §2.3, lines 236–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The speed bound is obtained separately on each orbit, so no uniform compact tail
neighborhood or parameter regularity is required.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16

/-- A positive continuous speed bounded below by one admits a complete clock on
any half-orbit converging to an endpoint inside the speed domain.
Source: §2.3, lines 236–249, `dt₀ = h_T dt`.
Proof: adjoining the endpoint makes the half-orbit image compact. Continuity bounds
h above there; the given lower bound and positiveTimeChangeOrbit give the clock.
The upper bound may depend on the orbit and is not asserted uniform in parameters. -/
theorem halfOrbitClock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (V : E → E) (h : E → ℝ)
    (hh : ContinuousOn h D) (hpos : ∀ z ∈ D, 1 ≤ h z)
    (γ : ℝ → E) (e : E) (he : e ∈ D) (J : Set ℝ)
    (hJ : J = Ici 0 ∨ J = Iic 0)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ V) J) (hγD : MapsTo γ J D)
    (hl : (J = Ici 0 → Tendsto γ atTop (𝓝 e)) ∧
      (J = Iic 0 → Tendsto γ atBot (𝓝 e))) :
    ∃ (M : ℝ) (ψ : ℝ → ℝ),
      PositiveOrbitClock (insert e (γ '' J)) J V h 1 M γ ψ := by
  let C := insert e (γ '' J)
  have hC : IsCompact C := isCompact_halfOrbit γ e J hJ hγ.continuousOn hl
  have hCD : C ⊆ D := by
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact he
    · exact hγD ht
  obtain ⟨M, hM⟩ := hC.bddAbove_image (hh.mono hCD)
  obtain ⟨ψ, hψ⟩ := positiveTimeChangeOrbit C J (Or.inr hJ) V h (hh.mono hCD)
    1 M zero_lt_one (fun z hz ↦ ⟨hpos z (hCD hz), hM (mem_image_of_mem h hz)⟩)
    γ hγ (fun t ht ↦ Or.inr (mem_image_of_mem γ ht))
  exact ⟨M, ψ, hψ⟩

end Hilbert16
