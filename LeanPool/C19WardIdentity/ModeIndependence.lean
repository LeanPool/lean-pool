/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.NativeForceZeroModes

/-! C19 Ward identity: ModeIndependence results. -/

@[expose] public section

namespace C19Ward

open C19Jeans C19Goldstone C19Bogoliubov

noncomputable section

/-- The two field-phase components have a slope-dependent ratio supplied
by the exact mixed phase row, with no prescribed angular weight. -/
theorem chi_phase_ratio_injective {s t : ℝ}
    (hs : regulatorGap seed s ≠ 0)
    (ht : regulatorGap seed t ≠ 0)
    (h : chiPhaseRatio s = chiPhaseRatio t) : s = t := by
  have hnum : -(matterAmplitude seed * chiAmplitude seed * gamma) ≠ 0 := by
    apply neg_ne_zero.mpr
    apply mul_ne_zero
    · exact mul_ne_zero occupied_seed_matter_tangent_nonzero
        occupied_seed_chi_tangent_nonzero
    · norm_num [gamma]
  unfold chiPhaseRatio at h
  have hcross := (div_eq_div_iff hs ht).mp h
  have hgap : regulatorGap seed t = regulatorGap seed s :=
    mul_left_cancel₀ hnum hcross
  unfold regulatorGap at hgap
  linarith

/-- The two exact finite-pitch Goldstone branches approach different
matter/chi angular ratios, so they cannot collapse to one phase direction. -/
theorem two_gapless_branch_directions_distinct :
    ∃ slow fast : ℝ,
      PhaseBranch (64/1000) (65/1000) slow ∧
      PhaseBranch (2486/1000) (2487/1000) fast ∧
      chiPhaseRatio slow ≠ chiPhaseRatio fast := by
  obtain ⟨slow, fast, hs, hf⟩ := two_classical_phase_branches
  have hslow : slow ∈ slowBand := hs.isolated.interior
  have hfast : fast ∈ fastBand := hf.isolated.interior
  have hne : slow ≠ fast := by
    intro h
    have h1 := hs.isolated.interior
    have h2 := hf.isolated.interior
    rw [h] at h1
    change (64/1000 : ℝ) < fast ∧ fast < 65/1000 at h1
    change (2486/1000 : ℝ) < fast ∧ fast < 2487/1000 at h2
    linarith
  refine ⟨slow, fast, hs, hf, ?_⟩
  intro hr
  exact hne (chi_phase_ratio_injective
    (regulator_gap_nonzero (Or.inl hslow))
    (regulator_gap_nonzero (Or.inr hfast)) hr)

end
end C19Ward
