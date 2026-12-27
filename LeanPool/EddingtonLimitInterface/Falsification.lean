/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EddingtonLimitInterface.Basic
public import LeanPool.EddingtonLimitInterface.Evolution

/-! # Eddington limit interface: obstructions and kill criteria

Degeneracies are proved as obstructions, not assumed away: a single critical opacity cannot split luminosity, mass, and width, and the two-mass ratio cannot return width. Kill criteria are exact; mismatch kills, no refit.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Eddington
relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.EddingtonLimitInterface

public section
theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat,
        0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma →
        f (critOpacity lum k M H sigma) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat,
        0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma →
        f (critOpacity lum k M H sigma) = lum)
    ∧ (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat,
        0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma →
        f (critOpacity lum k M H sigma) = M)
    ∧ (¬ ∃ f : Rat → Rat, ∀ lum k r1 r2 H sigma : Rat,
        0 < lum → 0 < k → 0 < r1 → 0 < r2 → 0 < H →
        0 ≤ sigma →
        f (critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma)
          = sigma)
    ∧ (∀ lum k op H : Rat,
        margin lum k 2 op H H = margin lum k 1 op H 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1 1 1 0 (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have h2 := hf 1 1 2 1 1 (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have e1 : critOpacity 1 1 1 1 0 = 1 := by
      unfold critOpacity effMass soft; grind
    have e2 : critOpacity 1 1 2 1 1 = 1 := by
      unfold critOpacity effMass soft; grind
    rw [e1] at h1; rw [e2] at h2; grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1 1 1 0 (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have h2 := hf 2 1 4 1 1 (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have e1 : critOpacity 1 1 1 1 0 = 1 := by
      unfold critOpacity effMass soft; grind
    have e2 : critOpacity 2 1 4 1 1 = 1 := by
      unfold critOpacity effMass soft; grind
    rw [e1] at h1; rw [e2] at h2; grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1 1 1 0 (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have h2 := hf 1 1 2 1 1 (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have e1 : critOpacity 1 1 1 1 0 = 1 := by
      unfold critOpacity effMass soft; grind
    have e2 : critOpacity 1 1 2 1 1 = 1 := by
      unfold critOpacity effMass soft; grind
    rw [e1] at h1; rw [e2] at h2; grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1 1 2 1 0 (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind)
    have h2 := hf 1 1 1 2 1 1 (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind)
    have e1 : critOpacity 1 1 1 1 0 / critOpacity 1 1 2 1 0 = 1 / 2 := by
      unfold critOpacity effMass soft; grind
    have e2 : critOpacity 1 1 1 1 1 / critOpacity 1 1 2 1 1 = 1 / 2 := by
      unfold critOpacity effMass soft; grind
    rw [e1] at h1; rw [e2] at h2; grind
  · intro lum k op H
    unfold margin limitTerm effMass soft
    by_cases hH : H = 0
    · rw [hH]; grind
    · have e : H + H ≠ 0 := by grind
      grind

/-- Main: kill criteria exact: wider smaller margin, margin below sharp, hesitance growing, critical opacity below sharp and falling with width. -/
theorem falsification_kill_criteria
    {lum k M op H s1 s2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (h1 : 0 < s1)
    (hwidth : s1 < s2) :
    margin lum k M op H s2 < margin lum k M op H s1
    ∧ margin lum k M op H s1 < sharpMargin lum k M op
    ∧ hesitance H s1 < hesitance H s2
    ∧ critOpacity lum k M H s1 < sharpCritOpacity lum k M
    ∧ critOpacity lum k M H s2 < critOpacity lum k M H s1 := by
  exact ⟨margin_anti_width hk hM hop hH (by grind) hwidth,
    margin_lt_sharp hk hM hop hH h1,
    hesitance_mono_width hH (by grind) hwidth,
    critOpacity_lt_sharp hlum hk hM hH h1,
    crit_anti_width hlum hk hM hH (by grind) hwidth⟩

/-- Main: capstone: softening, margin below sharp, threshold sign, width identification, critical ratio, accumulation share. Candidate only. -/
theorem capstone_eddington_limit_interface
    {lum k M op H sigma r2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma)
    (hr2 : M < r2) :
    soft H sigma + hesitance H sigma = 1
    ∧ margin lum k M op H sigma < sharpMargin lum k M op
    ∧ (margin lum k M op H sigma < 0
        ↔ critOpacity lum k M H sigma < op)
    ∧ recoveredSigma lum k M H (critOpacity lum k M H sigma)
        = sigma
    ∧ critOpacity lum k M H sigma
        / critOpacity lum k r2 H sigma < 1
    ∧ marginSum lum k M op H sigma 1
        - sharpMargin lum k M op
        = -(k * M / op * hesitance H sigma) := by
  have hsign := margin_sign_opacity (op := op)
    (sigma := sigma) hlum hk hM hop hH (by grind)
  have hratio := crit_two_mass_ratio (sigma := sigma) hlum hk hM hr2 hH
    (by grind)
  refine ⟨soft_add_hesitance (sigma := sigma) hH (by grind),
    margin_lt_sharp hk hM hop hH hs, hsign.2.2,
    recoveredSigma_crit (sigma := sigma) hlum hk hM hH (by grind),
    hratio.2, ?_⟩
  have h1 : marginSum lum k M op H sigma 1
      = margin lum k M op H sigma := by
    rw [show (1 : Nat) = 0 + 1 from rfl, marginSum_succ,
      marginSum_zero]; grind
  rw [h1]
  exact margin_sub_sharp (sigma := sigma) hop hH (by grind)

end

end LeanPool.EddingtonLimitInterface
