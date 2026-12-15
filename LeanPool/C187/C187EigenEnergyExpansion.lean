/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ReciprocalEnergyTaylor
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Recovering the physical energy expansion from the normalized resolvent branch. -/

@[expose] public section

open Filter Asymptotics InnerProductSpace
open scoped InnerProductSpace Topology

namespace C187

/-- If the exact top eigenvectors and operator have quadratic expansions,
the associated physical energy has a quadratic expansion as well. -/
theorem exists_groundEnergy_quadraticExpansion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : ℝ → H →L[ℝ] H} {D : H →L[ℝ] H} {ψ : ℝ → H} {u V : H}
    (hR : HasQuadraticExpansion R (R 0) D) (hψ : HasQuadraticExpansion ψ u V)
    (hu : ‖u‖ = 1) (he : R 0 u = ‖R 0‖ • u) (hpos : 0 < ‖R 0‖)
    (hEig : ∀ᶠ g : ℝ in 𝓝 0, ‖ψ g‖ = 1 ∧ R g (ψ g) = ‖R g‖ • ψ g)
    (s : ℝ) :
    ∃ E₁ : ℝ, HasQuadraticExpansion (fun g ↦ ‖R g‖⁻¹ - s) (‖R 0‖⁻¹ - s) E₁ := by
  have hApply : HasQuadraticExpansion (fun g ↦ R g (ψ g)) (R 0 u)
      (D u + R 0 V) := by
    simpa [add_comm] using hψ.bilinear hR (ContinuousLinearMap.apply ℝ H)
  let value := ⟪D u + R 0 V, u⟫_ℝ + ⟪R 0 u, V⟫_ℝ
  have hpair : HasQuadraticExpansion (fun g ↦ ⟪R g (ψ g), ψ g⟫_ℝ) ‖R 0‖ value := by
    have h := hApply.bilinear hψ (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
    have hbase : ⟪R 0 u, u⟫_ℝ = ‖R 0‖ := by
      rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring
    change HasQuadraticExpansion (fun g ↦ ⟪R g (ψ g), ψ g⟫_ℝ)
      ⟪R 0 u, u⟫_ℝ value at h
    rwa [hbase] at h
  have hnorm : HasQuadraticExpansion (fun g ↦ ‖R g‖) ‖R 0‖ value := by
    unfold HasQuadraticExpansion at hpair ⊢
    refine hpair.congr' (hEig.mono fun g hg ↦ ?_) EventuallyEq.rfl
    dsimp
    rw [hg.2, real_inner_smul_left, real_inner_self_eq_norm_sq, hg.1]
    ring
  let E₁ := -(value / ‖R 0‖ ^ 2)
  refine ⟨E₁, ?_⟩
  have hinv := hnorm.inv_scalar hpos
  unfold HasQuadraticExpansion at hinv ⊢
  refine hinv.congr_left ?_
  intro g
  dsimp [E₁]
  abel

end C187
