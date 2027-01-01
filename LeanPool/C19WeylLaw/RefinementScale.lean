/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.FixedThresholdCount
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Eventual resolution at a fixed box size

As the number of cells in one fixed box grows, the site spacing tends to
zero. A finite integer cutoff enters the signed principal chart, the C19
resolved-wave condition holds at any fixed momentum radius, and the
fourth-order spectral error falls below any positive fixed margin.
-/

@[expose] public section

namespace WeylC19

open Filter
open scoped Topology
noncomputable section


/-- The three grid-resolution inequalities needed by the exact finite
count comparison eventually hold at a fixed box length, finite momentum
radius, and positive threshold margin. -/
theorem eventually_resolved_spacing
    (boxLength radius margin : ℝ) (cutoff : ℕ)
    (hmargin : 0 < margin) :
    ∀ᶠ L : ℕ in atTop,
      2 * cutoff < L ∧
      2 * ((boxLength / L) * radius) ≤ 1 ∧
      40 * (boxLength / L) ^ 2 * radius ^ 4 < margin := by
  have hbase :
      Tendsto (fun L : ℕ => boxLength / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat boxLength
  have hmul :
      Tendsto (fun L : ℕ => (boxLength / L) * radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      hbase.mul (tendsto_const_nhds (x := radius))
  have hsmallTend :
      Tendsto (fun L : ℕ => 2 * ((boxLength / L) * radius)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul hmul
  have hsquare :
      Tendsto (fun L : ℕ => (boxLength / L) ^ 2) atTop (𝓝 0) := by
    simpa using hbase.pow 2
  have herrorTend :
      Tendsto (fun L : ℕ =>
        40 * (boxLength / L) ^ 2 * radius ^ 4) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (40 : ℝ))).mul hsquare).mul
        (tendsto_const_nhds (x := radius ^ 4))
  have hsmall : ∀ᶠ L : ℕ in atTop,
      2 * ((boxLength / L) * radius) ≤ 1 :=
    (hsmallTend.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono
      (fun _ h => h.le)
  have herror : ∀ᶠ L : ℕ in atTop,
      40 * (boxLength / L) ^ 2 * radius ^ 4 < margin :=
    herrorTend.eventually_lt_const hmargin
  filter_upwards [eventually_gt_atTop (2 * cutoff), hsmall, herror]
    with L hlarge hsmallL herrorL
  exact ⟨hlarge, hsmallL, herrorL⟩

/-- At a fixed box length and fixed off-spectrum threshold, the complete
native finite C19 count eventually equals the complete continuum integer
box count, provided one cutoff contains both sublevel sets. The cutoff
existence theorem is a separate elementary Archimedean obligation. -/
theorem fixed_threshold_count_eventually_of_cutoff
    (boxLength threshold : ℝ) (cutoff : ℕ)
    (site : LeanDirac.InfiniteCubicSite)
    (hbox : 0 < boxLength)
    (hnativeCutoff : boxLength ^ 2 * threshold <
      32 * (cutoff : ℝ) ^ 2)
    (hcomparisonCutoff : threshold <
      12 * (2 * Real.pi / boxLength) ^ 2 * (cutoff : ℝ) ^ 2)
    (havoids : ∀ integerLabel ∈ integerCube cutoff,
      integerBoxStiffness boxLength integerLabel ≠ threshold) :
    ∀ᶠ L : ℕ in atTop, ∀ hnonzero : L ≠ 0,
      @finiteSpectralCount L ⟨hnonzero⟩
        ((boxLength / L) ^ 2 * threshold) =
        continuumSpectralCount boxLength threshold := by
  obtain ⟨margin, hmargin, hmarginBound⟩ :=
    integer_cube_threshold_margin boxLength threshold cutoff havoids
  let radius : ℝ := 2 * Real.pi * cutoff / boxLength
  have hradius : 0 ≤ radius := by
    dsimp [radius]
    positivity
  filter_upwards [eventually_resolved_spacing boxLength radius margin cutoff hmargin]
    with L hresolution
  intro hnonzero
  obtain ⟨hlarge, hsmall, herror⟩ := hresolution
  apply @fixed_threshold_count_eq_of_resolved L ⟨hnonzero⟩ boxLength threshold radius
    cutoff site hbox hradius hnativeCutoff hcomparisonCutoff hlarge
  · intro integerLabel hmem axis
    exact integer_cube_momentum_band boxLength cutoff hbox integerLabel hmem axis
  · exact hsmall
  · intro integerLabel hmem
    exact lt_of_lt_of_le herror (hmarginBound integerLabel hmem)

end
end WeylC19
