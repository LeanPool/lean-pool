/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.ContinuumCount

/-!
# Equality of native and continuum box counts under resolved conditions

Both sides count all modes below the threshold: the native side uses the
complete action-derived finite Fourier basis, and the comparison side uses
all integer triples. Uniform support, signed-label inverses, and one
separation bound allow the per-mode C19 remainder to compare the whole
counts. The separate refinement theorem must establish that the explicit
resolution hypotheses eventually hold for each fixed off-spectrum threshold.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- The physical momentum of every integer triple in a fixed cube has a
common finite band radius at the declared box length. -/
theorem integer_cube_momentum_band (boxLength : ℝ) (cutoff : ℕ)
    (hbox : 0 < boxLength) (integerLabel : Fin 3 → ℤ)
    (hmem : integerLabel ∈ integerCube cutoff) (axis : Fin 3) :
    |2 * Real.pi * ((integerLabel axis : ℤ) : ℝ) / boxLength| ≤
      2 * Real.pi * cutoff / boxLength := by
  have hcoordinates : ∀ direction, integerLabel direction ∈
      Finset.Icc (-(cutoff : ℤ)) cutoff := by
    simpa only [integerCube, Fintype.mem_piFinset] using hmem
  have hcoord := Finset.mem_Icc.mp (hcoordinates axis)
  have hreal : -((cutoff : ℕ) : ℝ) ≤
      ((integerLabel axis : ℤ) : ℝ) ∧
      ((integerLabel axis : ℤ) : ℝ) ≤ (cutoff : ℝ) := by
    exact_mod_cast hcoord
  have habs : |((integerLabel axis : ℤ) : ℝ)| ≤ (cutoff : ℝ) :=
    abs_le.mpr hreal
  have hpi : 0 < 2 * Real.pi := by positivity
  calc
    |2 * Real.pi * ((integerLabel axis : ℤ) : ℝ) / boxLength| =
        2 * Real.pi * |((integerLabel axis : ℤ) : ℝ)| / boxLength := by
      rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hbox]
    _ ≤ 2 * Real.pi * cutoff / boxLength :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs hpi.le) hbox.le

/-- Exact equality of the complete native and continuum comparison counts
at a fixed grid size when the grid resolves one common finite low-mode cube.
The hypotheses contain only explicit support and spacing inequalities; the
action-derived mode energy and its remainder are inherited theorems. -/
theorem fixed_threshold_count_eq_of_resolved (L : ℕ) [NeZero L]
    (boxLength threshold radius : ℝ) (cutoff : ℕ)
    (site : InfiniteCubicSite)
    (hbox : 0 < boxLength) (hradius : 0 ≤ radius)
    (hnativeCutoff : boxLength ^ 2 * threshold <
      32 * (cutoff : ℝ) ^ 2)
    (hcomparisonCutoff : threshold <
      12 * (2 * Real.pi / boxLength) ^ 2 * (cutoff : ℝ) ^ 2)
    (hlarge : 2 * cutoff < L)
    (hband : ∀ integerLabel ∈ integerCube cutoff, ∀ axis,
      |2 * Real.pi * ((integerLabel axis : ℤ) : ℝ) / boxLength| ≤ radius)
    (hsmall : 2 * ((boxLength / L) * radius) ≤ 1)
    (hseparate : ∀ integerLabel ∈ integerCube cutoff,
      40 * (boxLength / L) ^ 2 * radius ^ 4 <
        |integerBoxStiffness boxLength integerLabel - threshold|) :
    finiteSpectralCount L ((boxLength / L) ^ 2 * threshold) =
      continuumSpectralCount boxLength threshold := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  have hspacing : 0 < boxLength / L := div_pos hbox hL
  have hspacingSq : 0 < (boxLength / L) ^ 2 := sq_pos_of_pos hspacing
  have hsets :
      signedLowLabels L ((boxLength / L) ^ 2 * threshold) =
      (integerCube cutoff).filter (fun integerLabel =>
        integerBoxStiffness boxLength integerLabel ≤ threshold) := by
    ext integerLabel
    constructor
    · intro hnative
      have hcube := signed_low_labels_in_integer_cube L boxLength threshold
        cutoff hnativeCutoff hnative
      change integerLabel ∈
        (Finset.univ.filter fun label : PeriodicCubicMomentum L =>
          c19TransportSymbol (periodicQuantizedMomentum L label) ≤
            (boxLength / L) ^ 2 * threshold).image
            (signedIntegerLabel L) at hnative
      obtain ⟨label, hlabel, hlabelEq⟩ := Finset.mem_image.mp hnative
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlabel
      have hlabelBand : ∀ axis,
          |physicalSignedMomentum L boxLength label axis| ≤ radius := by
        intro axis
        change |2 * Real.pi *
          (((signedIntegerLabel L label) axis : ℤ) : ℝ) / boxLength| ≤ radius
        rw [hlabelEq]
        exact hband integerLabel hcube axis
      have hlabelSeparate :
          40 * (boxLength / L) ^ 2 * radius ^ 4 <
            |continuumBoxStiffness L boxLength label - threshold| := by
        rw [finite_comparison_is_integer_box, hlabelEq]
        exact hseparate integerLabel hcube
      have hdecision := finite_mode_threshold_agrees L label
        boxLength radius threshold site hbox hradius hlabelBand
        hsmall hlabelSeparate
      have hscaled :
          c19TransportSymbol (periodicQuantizedMomentum L label) /
            (boxLength / L) ^ 2 ≤ threshold := by
        apply (div_le_iff₀ hspacingSq).mpr
        nlinarith only [hlabel]
      have hcomparison := hdecision.mp hscaled
      rw [finite_comparison_is_integer_box, hlabelEq] at hcomparison
      exact Finset.mem_filter.mpr ⟨hcube, hcomparison⟩
    · intro hcomparison
      obtain ⟨hcube, henergy⟩ := Finset.mem_filter.mp hcomparison
      let label := embeddedIntegerLabel L integerLabel
      have hlabelEq : signedIntegerLabel L label = integerLabel :=
        signed_embedded_label_of_cube L cutoff integerLabel hcube hlarge
      have hlabelBand : ∀ axis,
          |physicalSignedMomentum L boxLength label axis| ≤ radius := by
        intro axis
        change |2 * Real.pi *
          (((signedIntegerLabel L label) axis : ℤ) : ℝ) / boxLength| ≤ radius
        rw [hlabelEq]
        exact hband integerLabel hcube axis
      have hlabelSeparate :
          40 * (boxLength / L) ^ 2 * radius ^ 4 <
            |continuumBoxStiffness L boxLength label - threshold| := by
        rw [finite_comparison_is_integer_box, hlabelEq]
        exact hseparate integerLabel hcube
      have hdecision := finite_mode_threshold_agrees L label
        boxLength radius threshold site hbox hradius hlabelBand
        hsmall hlabelSeparate
      have hcontinuum :
          continuumBoxStiffness L boxLength label ≤ threshold := by
        rw [finite_comparison_is_integer_box, hlabelEq]
        exact henergy
      have hscaled := hdecision.mpr hcontinuum
      have hnative :
          c19TransportSymbol (periodicQuantizedMomentum L label) ≤
            (boxLength / L) ^ 2 * threshold := by
        have hnative' := (div_le_iff₀ hspacingSq).mp hscaled
        nlinarith only [hnative']
      change integerLabel ∈
        (Finset.univ.filter fun mode : PeriodicCubicMomentum L =>
          c19TransportSymbol (periodicQuantizedMomentum L mode) ≤
            (boxLength / L) ^ 2 * threshold).image
            (signedIntegerLabel L)
      apply Finset.mem_image.mpr
      refine ⟨label, ?_, hlabelEq⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnative
  calc
    finiteSpectralCount L ((boxLength / L) ^ 2 * threshold) =
        (signedLowLabels L ((boxLength / L) ^ 2 * threshold)).card :=
      finite_signed_count_eq L _
    _ = ((integerCube cutoff).filter (fun integerLabel =>
        integerBoxStiffness boxLength integerLabel ≤ threshold)).card := by
      rw [hsets]
    _ = continuumSpectralCount boxLength threshold :=
      (continuum_count_eq_integer_cube boxLength threshold cutoff
        hbox hcomparisonCutoff).symm

end
end WeylC19
