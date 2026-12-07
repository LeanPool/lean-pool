/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.CalibratedAcquisition
import Mathlib.Tactic.Group

/-! Cancellation of the common translate on the reverse Appendix E patch. -/

@[expose] public section

namespace C179Cover

open A62U5.Deck CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane

noncomputable section

/-- The host word patch forces a presented guest subgroup to equal the original host.
The generator and identity labels use the same translate and the same right coset. -/
theorem subgroup_eq_of_reverse_patch (Γ H : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] {D : ℝ} (hΓ : DiamLe Γ D) (hD : 0 ≤ D)
    (v₀ : ℍ) (b C : Γ) (hInc : H ≤ Γ)
    (hLabels : ∀ g : Γ, g ∈ wordBall (alphabet Γ v₀ D) 85 →
      ∃ k : PGL(2, ℝ), k ∈ H ∧ ((g * b : Γ) : PGL(2, ℝ)) = k * (C : PGL(2, ℝ))) :
    H = Γ := by
  obtain ⟨k₀, hk₀, hAnchor⟩ := hLabels 1 ⟨[], by simp, by simp, by simp⟩
  rw [one_mul] at hAnchor
  let K := H.comap Γ.subtype
  have hGen := (actual_short_alphabet Γ hΓ hD v₀).2.2
  have hClosure : Subgroup.closure (alphabet Γ v₀ D) ≤ K := by
    apply (Subgroup.closure_le (K := K)).2
    intro g hg
    have hWord : g ∈ wordBall (alphabet Γ v₀ D) 85 := by
      refine ⟨[g], by simpa, ?_, by simp⟩
      change 1 ≤ 85
      decide
    obtain ⟨k, hk, hLabel⟩ := hLabels g hWord
    change (g : PGL(2, ℝ)) * (b : PGL(2, ℝ)) = k * (C : PGL(2, ℝ)) at hLabel
    change (g : PGL(2, ℝ)) ∈ H
    have hCancel : (g : PGL(2, ℝ)) = k * k₀⁻¹ := by
      calc
        _ = ((g : PGL(2, ℝ)) * (b : PGL(2, ℝ))) * (b : PGL(2, ℝ))⁻¹ := by group
        _ = _ := by rw [hLabel, hAnchor]; group
    rw [hCancel]
    exact H.mul_mem hk (H.inv_mem hk₀)
  rw [hGen] at hClosure
  exact le_antisymm hInc (fun g hg => hClosure (Subgroup.mem_top (⟨g, hg⟩ : Γ)))

end
end C179Cover
