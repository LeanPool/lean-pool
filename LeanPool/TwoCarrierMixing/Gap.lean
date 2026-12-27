/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoCarrierMixing.Basic

/-! # The avoided-crossing gap

Candidate model only. Claims only what Lean proves.

The eigenvalue splitting of the two carriers is `2 * s` for a declared root `s` of
the discriminant, so the squared gap is `4 * (d * d + g * g)`. This module proves
the gap theory in squared form: the root is enclosed between each magnitude and
their sum, the squared gap is at least `(2 * absRat g) ^ 2` with equality exactly
at resonance `d = 0` — the avoided crossing: at fixed nonzero coupling the levels
cannot meet, and the closest approach is exactly `2 * absRat g` in splitting —
degeneracy holds exactly when both detuning and coupling vanish, and coupling
repels the eigenvalues outside the bare levels, strictly whenever the coupling is
nonzero.

Overlap fence: this is the mixing gap of two coupled carriers. It is not a sector
readout (SectorReadout) and not a density gradient (DensityGradient); no readout
or gradient quantity appears here. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this Apache-2.0 source. The C19
foundation is Greg D. Partin's (c19-core), credited distinctly; no derivation of
`d` or `g` from C19 dynamics is claimed.
-/

namespace LeanPool.TwoCarrierMixing

public section

/-! ## Discriminant bounds -/

theorem disc_ge_d_sq (d g : Rat) :
    d * d ≤ disc d g := by
  unfold disc
  have h := sq_nonneg g
  grind

theorem disc_ge_g_sq (d g : Rat) :
    g * g ≤ disc d g := by
  unfold disc
  have h := sq_nonneg d
  grind

theorem disc_le_abs_sum_sq (d g : Rat) :
    disc d g
      ≤ (absRat d + absRat g)
        * (absRat d + absRat g) := by
  unfold disc
  have h1 := absRat_sq d
  have h2 := absRat_sq g
  have h3 := mul_nonneg' (absRat_nonneg d)
    (absRat_nonneg g)
  grind

theorem gapSq_mono_d {d1 d2 g : Rat}
    (h : d1 * d1 ≤ d2 * d2) :
    gapSq d1 g ≤ gapSq d2 g := by
  unfold gapSq disc; grind

theorem gapSq_mono_g {d g1 g2 : Rat}
    (h : g1 * g1 ≤ g2 * g2) :
    gapSq d g1 ≤ gapSq d g2 := by
  unfold gapSq disc; grind

theorem gapSq_mono_abs_d {d1 d2 g : Rat}
    (h : absRat d1 ≤ absRat d2) :
    gapSq d1 g ≤ gapSq d2 g := by
  apply gapSq_mono_d
  have h1 := sq_le_sq_of_le (absRat_nonneg d1) h
  rwa [absRat_sq, absRat_sq] at h1

theorem gapSq_mono_abs_g {d g1 g2 : Rat}
    (h : absRat g1 ≤ absRat g2) :
    gapSq d g1 ≤ gapSq d g2 := by
  apply gapSq_mono_g
  have h1 := sq_le_sq_of_le (absRat_nonneg g1) h
  rwa [absRat_sq, absRat_sq] at h1

/-! ## Root enclosures -/

theorem absRat_d_le_root {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    absRat d ≤ s := by
  apply absRat_le_of_sq_le hs0
  rw [hs]; exact disc_ge_d_sq d g

theorem absRat_g_le_root {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    absRat g ≤ s := by
  apply absRat_le_of_sq_le hs0
  rw [hs]; exact disc_ge_g_sq d g

theorem root_le_abs_sum {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    s ≤ absRat d + absRat g := by
  apply le_of_sq_le_sq hs0
    (by have h1 := absRat_nonneg d
        have h2 := absRat_nonneg g; grind)
  rw [hs]; exact disc_le_abs_sum_sq d g

theorem root_eq_absRat_d_iff {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    s = absRat d ↔ g = 0 := by
  constructor
  · intro h
    have h1 : s * s = d * d := by
      rw [h]; exact absRat_sq d
    rw [hs] at h1
    unfold disc at h1
    exact eq_zero_of_sq_eq_zero (by grind)
  · intro h
    apply root_unique_nonneg hs _ hs0
      (absRat_nonneg d)
    rw [h]; unfold disc
    have h2 := absRat_sq d
    grind

theorem root_eq_absRat_g_iff {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    s = absRat g ↔ d = 0 := by
  constructor
  · intro h
    have h1 : s * s = g * g := by
      rw [h]; exact absRat_sq g
    rw [hs] at h1
    unfold disc at h1
    exact eq_zero_of_sq_eq_zero (by grind)
  · intro h
    apply root_unique_nonneg hs _ hs0
      (absRat_nonneg g)
    rw [h]; unfold disc
    have h2 := absRat_sq g
    grind

theorem absRat_d_lt_root {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) : absRat d < s := by
  have h1 := absRat_d_le_root hs hs0
  by_cases h2 : absRat d = s
  · exfalso
    exact hg ((root_eq_absRat_d_iff hs hs0).mp h2.symm)
  · grind

theorem absRat_g_lt_root {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hd : d ≠ 0) : absRat g < s := by
  have h1 := absRat_g_le_root hs hs0
  by_cases h2 : absRat g = s
  · exfalso
    exact hd ((root_eq_absRat_g_iff hs hs0).mp h2.symm)
  · grind

/-- Main result: root enclosures. Any nonnegative declared root `s` of the
discriminant lies between each magnitude and their sum, equals the detuning
magnitude exactly when the coupling vanishes, and equals the coupling magnitude
exactly at resonance. These enclosures are the squared-quantity substitute for
every square-root estimate in the project.
-/
theorem root_enclosures {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    absRat d ≤ s
      ∧ absRat g ≤ s
      ∧ s ≤ absRat d + absRat g
      ∧ (s = absRat d ↔ g = 0)
      ∧ (s = absRat g ↔ d = 0)
      ∧ (g ≠ 0 → absRat d < s)
      ∧ (d ≠ 0 → absRat g < s) := by
  refine ⟨absRat_d_le_root hs hs0,
    absRat_g_le_root hs hs0,
    root_le_abs_sum hs hs0,
    root_eq_absRat_d_iff hs hs0,
    root_eq_absRat_g_iff hs hs0,
    fun hg => absRat_d_lt_root hs hs0 hg,
    fun hd => absRat_g_lt_root hs hs0 hd⟩

/-! ## The avoided crossing -/

theorem gapSq_ge_coupling (d g : Rat) :
    (2 * absRat g) * (2 * absRat g) ≤ gapSq d g := by
  unfold gapSq disc
  have h1 := absRat_sq g
  have h2 := sq_nonneg d
  grind

theorem gapSq_ge_detuning (d g : Rat) :
    (2 * absRat d) * (2 * absRat d) ≤ gapSq d g := by
  unfold gapSq disc
  have h1 := absRat_sq d
  have h2 := sq_nonneg g
  grind

theorem gapSq_eq_coupling_iff {d g : Rat} :
    gapSq d g = (2 * absRat g) * (2 * absRat g)
      ↔ d = 0 := by
  unfold gapSq disc
  have h1 := absRat_sq g
  constructor
  · intro h
    exact eq_zero_of_sq_eq_zero (by grind)
  · intro h; rw [h]; grind

theorem gapSq_eq_detuning_iff {d g : Rat} :
    gapSq d g = (2 * absRat d) * (2 * absRat d)
      ↔ g = 0 := by
  unfold gapSq disc
  have h1 := absRat_sq d
  constructor
  · intro h
    exact eq_zero_of_sq_eq_zero (by grind)
  · intro h; rw [h]; grind

theorem gapSq_resonance (g : Rat) :
    gapSq 0 g = (2 * absRat g) * (2 * absRat g) :=
  gapSq_eq_coupling_iff.mpr rfl

theorem gapSq_gt_coupling_of_ne {d g : Rat}
    (hd : d ≠ 0) :
    (2 * absRat g) * (2 * absRat g) < gapSq d g := by
  have h1 := gapSq_ge_coupling d g
  by_cases h2 : gapSq d g
      = (2 * absRat g) * (2 * absRat g)
  · exfalso; exact hd (gapSq_eq_coupling_iff.mp h2)
  · grind

theorem gapSq_min_at_resonance (d g : Rat) :
    gapSq 0 g ≤ gapSq d g
      ∧ (gapSq d g = gapSq 0 g ↔ d = 0) := by
  constructor
  · rw [gapSq_resonance]
    exact gapSq_ge_coupling d g
  · rw [gapSq_resonance]
    exact gapSq_eq_coupling_iff

/-- Main result: the avoided-crossing gap. The squared gap is at least `(2 * absRat g)
^ 2` — splitting at least `2 * absRat g` — with equality if and only if the
detuning vanishes; symmetrically it is at least `(2 * absRat d) ^ 2` with equality
iff the coupling vanishes. The minimum over detuning at fixed coupling is attained
exactly at resonance.
-/
theorem avoided_crossing_gap (d g : Rat) :
    (2 * absRat g) * (2 * absRat g) ≤ gapSq d g
      ∧ (gapSq d g = (2 * absRat g) * (2 * absRat g)
        ↔ d = 0)
      ∧ (2 * absRat d) * (2 * absRat d) ≤ gapSq d g
      ∧ (gapSq d g = (2 * absRat d) * (2 * absRat d)
        ↔ g = 0)
      ∧ gapSq 0 g ≤ gapSq d g
      ∧ (gapSq d g = gapSq 0 g ↔ d = 0) := by
  refine ⟨gapSq_ge_coupling d g,
    gapSq_eq_coupling_iff,
    gapSq_ge_detuning d g,
    gapSq_eq_detuning_iff,
    (gapSq_min_at_resonance d g).1,
    (gapSq_min_at_resonance d g).2⟩

/-! ## No crossing, degeneracy -/

theorem gapSq_eq_zero_iff {d g : Rat} :
    gapSq d g = 0 ↔ d = 0 ∧ g = 0 := by
  unfold gapSq
  constructor
  · intro h
    exact disc_eq_zero_iff.mp (by grind)
  · intro h
    rw [disc_eq_zero_iff.mpr h]; grind

theorem gapSq_pos_of_coupling {d g : Rat}
    (hg : g ≠ 0) : 0 < gapSq d g := by
  have h1 := gapSq_ge_coupling d g
  have h2 : 0 < (2 * absRat g) * (2 * absRat g) := by
    apply sq_pos_of_ne
    have h3 := absRat_pos_of_ne hg
    grind
  grind

theorem root_pos_of_coupling {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) : 0 < s := by
  have h1 := absRat_g_le_root hs hs0
  have h2 := absRat_pos_of_ne hg
  grind

theorem eigMinus_lt_eigPlus_of_coupling
    {m d g s : Rat} (hs : s * s = disc d g)
    (hs0 : 0 ≤ s) (hg : g ≠ 0) :
    eigMinus m s < eigPlus m s := by
  have h1 := root_pos_of_coupling hs hs0 hg
  unfold eigPlus eigMinus; grind

theorem eigMinus_le_eigPlus {m s : Rat}
    (hs0 : 0 ≤ s) :
    eigMinus m s ≤ eigPlus m s := by
  unfold eigPlus eigMinus; grind

/-- Main result: no crossing. The eigenvalues coincide if and only if detuning and
coupling both vanish — true degeneracy needs both — while nonzero coupling alone,
at any detuning, forces a strict splitting, and nonzero detuning alone does the
same. A crossing observed at nonzero coupling kills the model; see
`Falsification`.
-/
theorem no_crossing_degeneracy {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    (eigMinus m s = eigPlus m s ↔ d = 0 ∧ g = 0)
      ∧ (g ≠ 0 → eigMinus m s < eigPlus m s)
      ∧ (d ≠ 0 → eigMinus m s < eigPlus m s)
      ∧ (gapSq d g = 0 ↔ d = 0 ∧ g = 0)
      ∧ eigMinus m s ≤ eigPlus m s := by
  refine ⟨?_, ?_, ?_, gapSq_eq_zero_iff,
    eigMinus_le_eigPlus hs0⟩
  · unfold eigPlus eigMinus
    constructor
    · intro h
      have hs0' : s = 0 := by grind
      rw [hs0'] at hs
      exact disc_eq_zero_iff.mp (by grind)
    · intro h
      have h2 : disc d g = 0 := disc_eq_zero_iff.mpr h
      rw [h2] at hs
      have hs0' : s = 0 :=
        eq_zero_of_sq_eq_zero (by grind)
      rw [hs0']; grind
  · intro hg
    exact eigMinus_lt_eigPlus_of_coupling hs hs0 hg
  · intro hd
    have h1 := absRat_d_le_root hs hs0
    have h2 := absRat_pos_of_ne hd
    unfold eigPlus eigMinus; grind

/-! ## Level repulsion -/

theorem level1_le_eigPlus {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    level1 m d ≤ eigPlus m s := by
  have h1 := absRat_d_le_root hs hs0
  have h2 := le_absRat d
  unfold level1 eigPlus; grind

theorem level2_le_eigPlus {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    level2 m d ≤ eigPlus m s := by
  have h1 := absRat_d_le_root hs hs0
  have h2 := neg_le_absRat d
  unfold level2 eigPlus; grind

theorem eigMinus_le_level1 {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    eigMinus m s ≤ level1 m d := by
  have h1 := absRat_d_le_root hs hs0
  have h2 := neg_le_absRat d
  unfold level1 eigMinus; grind

theorem eigMinus_le_level2 {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    eigMinus m s ≤ level2 m d := by
  have h1 := absRat_d_le_root hs hs0
  have h2 := le_absRat d
  unfold level2 eigMinus; grind

theorem repulsion_shift_identity {d g s : Rat}
    (hs : s * s = disc d g) :
    (s - absRat d) * (s + absRat d) = g * g := by
  have h1 := absRat_sq d
  unfold disc at hs
  grind

theorem repulsion_shift_nonneg {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    0 ≤ s - absRat d := by
  have h1 := absRat_d_le_root hs hs0
  grind

theorem repulsion_shift_eq_zero_iff {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    s - absRat d = 0 ↔ g = 0 := by
  constructor
  · intro h
    have h1 : s = absRat d := by grind
    exact (root_eq_absRat_d_iff hs hs0).mp h1
  · intro h
    have h1 : s = absRat d :=
      (root_eq_absRat_d_iff hs hs0).mpr h
    grind

/-- Main result: level repulsion. Coupling pushes the upper eigenvalue at or above
both bare levels and the lower at or below both, strictly on all four sides
whenever the coupling is nonzero; the repulsion shift `s - absRat d` is
nonnegative, vanishes iff the coupling vanishes, and satisfies the exact identity
`(s - absRat d) * (s + absRat d) = g * g`.
-/
theorem level_repulsion {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    level1 m d ≤ eigPlus m s
      ∧ level2 m d ≤ eigPlus m s
      ∧ eigMinus m s ≤ level1 m d
      ∧ eigMinus m s ≤ level2 m d
      ∧ (g ≠ 0 → level1 m d < eigPlus m s
          ∧ level2 m d < eigPlus m s
          ∧ eigMinus m s < level1 m d
          ∧ eigMinus m s < level2 m d)
      ∧ 0 ≤ s - absRat d
      ∧ (s - absRat d = 0 ↔ g = 0)
      ∧ (s - absRat d) * (s + absRat d) = g * g := by
  refine ⟨level1_le_eigPlus hs hs0,
    level2_le_eigPlus hs hs0,
    eigMinus_le_level1 hs hs0,
    eigMinus_le_level2 hs hs0, ?_,
    repulsion_shift_nonneg hs hs0,
    repulsion_shift_eq_zero_iff hs hs0,
    repulsion_shift_identity hs⟩
  intro hg
  have h1 := absRat_d_lt_root hs hs0 hg
  have h2 := le_absRat d
  have h3 := neg_le_absRat d
  unfold level1 level2 eigPlus eigMinus
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end

end LeanPool.TwoCarrierMixing
