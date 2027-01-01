/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/

/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Circle

/-!
# Seven cosines on a line

Source: doi:10.5281/zenodo.25456712, url:https://github.com/Tariolle/seven-cosines/blob/7ba9154a5673430405e4ef2f1f81f580a3449c5e/docs/proof.md
Authors: Florent Tariolle
Status: verified
Main declarations: `Sept.affine_cosines`, `Sept.extremal_lines`, `Sept.roots_of_unity`,
  `Sept.other_pairs`, `Sept.extremal_parametrization`, `Sept.extremal_root_lines`
Tags: cyclotomic fields, roots of unity, diophantine geometry, trigonometry
MSC: 11R18, 11D61, 11L03
-/

@[expose] public section

/-!
Sharp affine bound and equality classification for rational-angle cosines.
See `LeanPool.SevenCosines.Main` for the individual results and
`LeanPool.SevenCosines.Count` for a parametrization.
-/

namespace Sept

theorem affine_cosines (a b : ℝ) (hab : a * b ≠ 0) :
    let S := {x : ℝ | (∃ r : ℚ, x = Real.cos (2 * Real.pi * r)) ∧
                        ∃ r : ℚ, a + b * x = Real.cos (2 * Real.pi * r)}
    let φ := (1 + Real.sqrt 5) / 2
    S.encard ≤ 7 ∧
      (S.encard = 7 ↔ ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, φ} ∨
                       ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, φ⁻¹}) :=
  ⟨seven hab, seven_iff hab⟩

theorem roots_of_unity (a b : ℝ) (hab : a * b ≠ 0) :
    let P := {p : ℂ × ℂ | (∃ n : ℕ, 0 < n ∧ p.1 ^ n = 1) ∧
                          (∃ n : ℕ, 0 < n ∧ p.2 ^ n = 1) ∧
                          p.2 + p.2⁻¹ = 2 * (a : ℂ) + (b : ℂ) * (p.1 + p.1⁻¹)}
    let φ := (1 + Real.sqrt 5) / 2
    P.encard ≤ 26 ∧
      (P.encard = 26 ↔ ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, φ} ∨
                        ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, φ⁻¹}) :=
  ⟨twenty_six hab, twenty_six_iff hab⟩

theorem extremal_parametrization (a b : ℝ) (hab : a * b ≠ 0) :
    (solutions a b).encard = 7 ↔ (a, b) ∈ Set.range line := by
  rw [seven_iff hab, ← special_iff_range]
  simp [hab]

theorem extremal_root_lines :
    {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ (pairs p.1 p.2).encard = 26}.encard = 16 := by
  have H : {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ (pairs p.1 p.2).encard = 26} =
      {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ Special p.1 p.2} := by
    ext p
    exact and_congr_right (fun h ↦ twenty_six_iff h)
  rw [H, sixteen]

end Sept

/-
Upstream NOTICE (7ba9154a5673430405e4ef2f1f81f580a3449c5e):
Seven Cosines on a Line
Copyright 2026 Florent Tariolle

This repository is licensed under the Apache License, Version 2.0 (see
LICENSE). It was developed with AI agents; see README.md and the automation
section of formalization.yaml.

The Lean sources, documentation and scripts are original to this project and
contain no third-party code.

Lake dependencies
  Mathlib and the other packages pinned in lake-manifest.json are fetched
  at build time. They are not part of this repository and remain under
  their own licences.
-/
