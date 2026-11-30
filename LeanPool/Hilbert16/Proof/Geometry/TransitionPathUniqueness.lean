/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-! # Equality of supported transition paths on their common time interval
Source: manuscript §2.4, lines 253–280; the ODE uniqueness step of the host passage.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Two transitions of the same polynomial field from the same section input agree
on their common closed time interval.

Source: manuscript §2.4, lines 253–280; G11_SeparatedPassageLocalDynamics step 1.
Restrict both integral curves to the shorter interval. Joint smoothness of the source
field gives a C¹ autonomous field on the entire plane. Apply continuous endpoint
uniqueness with initial time zero; both initial values are the same centered section
point. This does not assert equality of durations or of extensions beyond the flights.
-/
theorem transitionPath_eqOn {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    {p : Parameters s} {k : Edge s} {x y₁ y₂ L₁ L₂ : ℝ} {α β : ℝ → Plane}
    (h₁ : IsTransition D N p k x y₁ L₁ α)
    (h₂ : IsTransition D N p k x y₂ L₂ β) :
    EqOn α β (Icc 0 (min L₁ L₂)) := by
  rcases h₁ with ⟨_, _, _, _, hL₁, hα, hα0, _⟩
  rcases h₂ with ⟨_, _, _, _, hL₂, hβ, hβ0, _⟩
  have hleft : Icc (0 : ℝ) (min L₁ L₂) ⊆ Icc 0 L₁ :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hright : Icc (0 : ℝ) (min L₁ L₂) ⊆ Icc 0 L₂ :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hX : ContDiffOn ℝ 1 (parameterField d T p) univ :=
    (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp)).contDiffOn
  exact continuousEndpointUniqueness univ (parameterField d T p) isOpen_univ hX
    (Icc 0 (min L₁ L₂)) inferInstance 0 ⟨le_rfl, le_min hL₁.le hL₂.le⟩ α β
    (hα.mono hleft).continuousOn (hβ.mono hright).continuousOn
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hα.mono hleft t (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht))
    (fun t ht ↦ (hβ.mono hright t (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht))
    (hα0.trans hβ0.symm)

end Hilbert16.HostCyclicPassage
