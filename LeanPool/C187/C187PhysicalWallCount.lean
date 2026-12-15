/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WallTilingCount
public import LeanPool.C187.C187KatoGroundRayBranch
public import LeanPool.C187.C187SobolevTiling

/-! # Physical wall count -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

/-- The physical minimizing ray has the printed additive-domain count once
its continuous representative vanishes on the longitudinal collision walls. -/
theorem physical_groundState_nodalCount_of_longitudinal_walls
    {N M : ℕ} {ωx ωy g E : ℝ} {w : KatoPlane → ℝ}
    {ψ : ConfigurationL2 N M} {f : Configuration N M → ℝ}
    (hground : IsGappedPhysicalGroundState ωx ωy g w E ψ)
    (hf : Continuous f) (hae : f =ᵐ[volume] (⇑ψ))
    (hwalls : ∀ x, ¬ OffLongitudinalWalls x → f x = 0) :
    Nat.card (NodalDomains f) = N.factorial * M.factorial := by
  let hL2 : MemLp f 2 volume := (Lp.memLp ψ).ae_eq hae.symm
  have hLp : hL2.toLp f = ψ := Lp.ext (hL2.coeFn_toLp.trans hae)
  have hform : hL2.toLp f ∈ physicalFormDomain ωx ωy w := hLp ▸ hground.1
  have hweak (v) (hv : v ∈ physicalFormDomain ωx ωy w) :
      physicalForm ωx ωy g w (hL2.toLp f) v = E * ⟪hL2.toLp f, v⟫_ℝ := by
    rw [hLp]
    exact hground.2.2.1 v hv
  have hsimple (v) (hv : v ∈ physicalFormDomain ωx ωy w)
      (h : physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2) :
      ∃ c : ℝ, v = c • hL2.toLp f := by
    rw [hLp]
    exact (hground.2.2.2.2.1 v hv).mp h
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! hz
    have hz' : ψ = 0 := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume)] with x he hzero
      rw [← he, hz x, hzero]
      rfl
    simpa [hz'] using hground.2.1
  obtain ⟨x, hx⟩ := hex
  have htile := physical_groundState_nodal_tiling hf hL2 hform hweak hsimple ⟨x, hx⟩
  exact natCard_nodalDomains_of_wall_vanishing_and_tiling _ ⟨x, hx⟩
    (fun z hz ↦ by by_contra h; exact hz (hwalls z h)) htile

end C187.PassB
