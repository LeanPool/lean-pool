/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeModeSum.Basic

/-!
# Lattice mode sums: spectrum and counting

Candidate model only. Claims only what Lean proves.

This module characterizes the declared acoustic
branch `modeFreq f0 k N = f0 * k / (N + 1)` and the
declared algebraic dispersion surrogate
`dispersion k N = x * (2 - x)`, `x = k / (N + 1)`,
for genuine modes `1 ≤ k ≤ N`: strict positivity, the
strict upper bound at the frequency scale, exact
equal spacing, strict monotonicity in the mode
index, squared-frequency bounds, dispersion bounds
between the wave number and twice it, and the
density-of-states counting function `countLE`, proved
to equal `min N M` and hence to count exactly the
modes at or below any declared threshold
`f0 * M / (N + 1)`. Interval counts and the mode
density `(N + 1) / f0` per unit frequency follow.

Background and credits are as in
`Basic`: Zenodo 10.5281/zenodo.24525538 (CC BY 4.0,
distinct from this Apache-2.0 source), C19 foundation
Greg D. Partin (c19-core), credited distinctly, not
a coauthor, no C19 derivation claimed.
-/

namespace LeanPool.LatticeModeSum

public section

/-! ## Wave number bounds -/

/-- The normalized wave number of a genuine mode
lies strictly between `0` and `1`. -/
theorem waveNumber_bounds {k N : Nat}
    (hk : 1 ≤ k) (hkN : k ≤ N) :
    0 < waveNumber k N ∧ waveNumber k N < 1 := by
  unfold waveNumber
  have hden := castSuccPos N
  have hkpos : (0 : Rat) < k := castPos hk
  have hklt : (k : Rat) < (N : Rat) + 1 := by
    have h1 := castLe hkN
    grind
  constructor
  · rw [Rat.lt_div_iff hden]; grind
  · rw [Rat.div_lt_iff hden]; grind

/-- The top mode wave number is `N / (N + 1)`, one
spacing below `1`. -/
theorem waveNumber_top (N : Nat) :
    waveNumber N N = N / ((N : Rat) + 1)
      ∧ 1 - waveNumber N N = 1 / ((N : Rat) + 1) := by
  unfold waveNumber
  have hden : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  constructor
  · rfl
  · grind

/-- Wave numbers increase strictly with mode index
at fixed chain length. -/
theorem waveNumber_strictMono {k j N : Nat}
    (h : k < j) :
    waveNumber k N < waveNumber j N := by
  unfold waveNumber
  have hden := castSuccPos N
  have hkj := castLt h
  rw [Rat.div_lt_iff hden]
  have h2 : (j : Rat) / ((N : Rat) + 1) * ((N : Rat) + 1)
      = j := by
    have hne : ((N : Rat) + 1) ≠ 0 := by grind
    grind
  grind

/-- Adjacent wave numbers differ by exactly
`1 / (N + 1)`. -/
theorem waveNumber_spacing (k N : Nat) :
    waveNumber (k + 1) N - waveNumber k N
      = 1 / ((N : Rat) + 1) := by
  unfold waveNumber
  rw [castSucc]
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

/-! ## Mode frequency bounds -/

/-- A genuine mode frequency is strictly positive
and strictly below the frequency scale: no zero
mode, and no mode reaches `f0`. -/
theorem modeFreq_bounds {f0 : Rat} {k N : Nat}
    (hf0 : 0 < f0) (hk : 1 ≤ k) (hkN : k ≤ N) :
    0 < modeFreq f0 k N ∧ modeFreq f0 k N < f0 := by
  unfold modeFreq
  have hden := castSuccPos N
  have hkpos : (0 : Rat) < k := castPos hk
  have hnum : 0 < f0 * k := Rat.mul_pos hf0 hkpos
  have hklt : (k : Rat) < (N : Rat) + 1 := by
    have h1 := castLe hkN; grind
  constructor
  · rw [Rat.lt_div_iff hden]; grind
  · rw [Rat.div_lt_iff hden]
    have h := Rat.mul_lt_mul_of_pos_left hklt hf0
    grind

/-- The fundamental mode sits one spacing above
zero: `f0 / (N + 1)`. -/
theorem modeFreq_fundamental (f0 : Rat) (N : Nat) :
    modeFreq f0 1 N = f0 / ((N : Rat) + 1) := by
  unfold modeFreq
  have h1 : ((1 : Nat) : Rat) = 1 := by grind
  rw [h1]; grind

/-- The top mode sits one spacing below the scale:
`f0 - f0 / (N + 1)`. The gap at the bottom and the
gap at the top are equal. -/
theorem modeFreq_top (f0 : Rat) (N : Nat) :
    modeFreq f0 N N = f0 * N / ((N : Rat) + 1)
      ∧ f0 - modeFreq f0 N N
        = f0 / ((N : Rat) + 1) := by
  unfold modeFreq
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  constructor
  · rfl
  · grind

/-- Mode frequencies increase strictly with mode
index at fixed chain length and positive scale. -/
theorem modeFreq_strictMono {f0 : Rat} {k j N : Nat}
    (hf0 : 0 < f0) (h : k < j) :
    modeFreq f0 k N < modeFreq f0 j N := by
  unfold modeFreq
  have hden := castSuccPos N
  have hkj := castLt h
  rw [Rat.div_lt_iff hden]
  have h2 : f0 * j / ((N : Rat) + 1) * ((N : Rat) + 1)
      = f0 * j := by
    have hne : ((N : Rat) + 1) ≠ 0 := by grind
    grind
  have h3 := Rat.mul_lt_mul_of_pos_left hkj hf0
  grind

/-- Adjacent mode frequencies differ by exactly the
spacing `f0 / (N + 1)`, at every index: the branch
is exactly equally spaced. -/
theorem modeFreq_spacing (f0 : Rat) (k N : Nat) :
    modeFreq f0 (k + 1) N - modeFreq f0 k N
      = f0 / ((N : Rat) + 1) := by
  unfold modeFreq
  rw [castSucc]
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

/-- Every mode frequency is an exact integer
multiple of the fundamental: `modeFreq f0 k N` is
`k` times `modeFreq f0 1 N`. -/
theorem modeFreq_eq_mul_fundamental
    (f0 : Rat) (k N : Nat) :
    modeFreq f0 k N = k * modeFreq f0 1 N := by
  rw [modeFreq_fundamental]
  unfold modeFreq
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

/-- Main: spectrum bounds for a genuine mode.
Frequency strictly between zero and the scale,
squared frequency strictly between zero and the
squared scale, dispersion between the wave number
and twice it and below `1`, and the squared wave
number below the dispersion. The algebraic spectrum
is enclosed on every side, with no transcendental
input. -/
theorem spectrum_bounds {f0 : Rat} {k N : Nat}
    (hf0 : 0 < f0) (hk : 1 ≤ k) (hkN : k ≤ N) :
    0 < modeFreq f0 k N
      ∧ modeFreq f0 k N < f0
      ∧ 0 < modeFreqSq f0 k N
      ∧ modeFreqSq f0 k N < f0 ^ 2
      ∧ waveNumber k N ≤ dispersion k N
      ∧ dispersion k N ≤ 2 * waveNumber k N
      ∧ dispersion k N < 1
      ∧ (waveNumber k N) ^ 2 ≤ dispersion k N
      ∧ 0 < dispersion k N := by
  obtain ⟨hfpos, hflt⟩ := modeFreq_bounds hf0 hk hkN
  obtain ⟨hxpos, hxlt⟩ := waveNumber_bounds hk hkN
  have hsqpos : 0 < modeFreqSq f0 k N := by
    unfold modeFreqSq
    have h := Rat.mul_pos hfpos hfpos
    grind
  have hsqup : modeFreqSq f0 k N < f0 ^ 2 := by
    unfold modeFreqSq
    have h1 := Rat.mul_lt_mul_of_pos_right hflt hfpos
    have h2 := Rat.mul_lt_mul_of_pos_left hflt hf0
    grind
  have hdisp : waveNumber k N ≤ dispersion k N
      ∧ dispersion k N ≤ 2 * waveNumber k N
      ∧ dispersion k N < 1
      ∧ (waveNumber k N) ^ 2 ≤ dispersion k N
      ∧ 0 < dispersion k N := by
    unfold dispersion
    have h1 : 0 ≤ waveNumber k N
        * (1 - waveNumber k N) :=
      Rat.mul_nonneg (by grind) (by grind)
    have h2 : 0 ≤ (1 - waveNumber k N) ^ 2 :=
      sq_nonneg' _
    have h3 : 0 < waveNumber k N
        * (2 - waveNumber k N) :=
      Rat.mul_pos hxpos (by grind)
    have hexp1 : waveNumber k N * (2 - waveNumber k N)
        = waveNumber k N
          + waveNumber k N * (1 - waveNumber k N) := by
      grind
    have hexp2 : waveNumber k N * (2 - waveNumber k N)
        = 2 * waveNumber k N - (waveNumber k N) ^ 2 := by
      grind
    have hexp3 : waveNumber k N * (2 - waveNumber k N)
        = 1 - (1 - waveNumber k N) ^ 2 := by grind
    have hsq : 0 ≤ (waveNumber k N) ^ 2 := sq_nonneg' _
    have hlt1 : waveNumber k N * (2 - waveNumber k N)
        < 1 := by
      have hpos2 : 0 < (1 - waveNumber k N) ^ 2 := by
        have h := Rat.mul_pos
          (show (0 : Rat) < 1 - waveNumber k N by grind)
          (show (0 : Rat) < 1 - waveNumber k N by grind)
        grind
      grind
    exact ⟨by grind, by grind, hlt1, by grind, h3⟩
  exact ⟨hfpos, hflt, hsqpos, hsqup, hdisp.1, hdisp.2.1,
    hdisp.2.2.1, hdisp.2.2.2.1, hdisp.2.2.2.2⟩

/-- Squared frequencies increase strictly with mode
index: the algebraic spectrum is ordered. -/
theorem modeFreqSq_strictMono {f0 : Rat} {k j N : Nat}
    (hf0 : 0 < f0) (hk : 1 ≤ k) (h : k < j) :
    modeFreqSq f0 k N < modeFreqSq f0 j N := by
  have h1 : modeFreq f0 k N < modeFreq f0 j N :=
    modeFreq_strictMono hf0 h
  have h2 : 0 < modeFreq f0 k N := by
    unfold modeFreq
    have hden := castSuccPos N
    have hkpos : (0 : Rat) < k := castPos hk
    rw [Rat.lt_div_iff hden]
    have := Rat.mul_pos hf0 hkpos
    grind
  unfold modeFreqSq
  have h3 := Rat.mul_lt_mul_of_pos_right h1 h2
  have h4 := Rat.mul_lt_mul_of_pos_left h1
    (show (0 : Rat) < modeFreq f0 j N by grind)
  grind

/-- Dispersion increases strictly with mode index
across the genuine modes: for `k < j ≤ N` the
surrogate is ordered, since both wave numbers lie
below `1` and the difference factors. -/
theorem dispersion_strictMono {k j N : Nat}
    (h : k < j) (hjN : j ≤ N) :
    dispersion k N < dispersion j N := by
  unfold dispersion
  have hxy : waveNumber k N < waveNumber j N :=
    waveNumber_strictMono h
  obtain ⟨hypos, hylt⟩ := waveNumber_bounds
    (Nat.le_trans (Nat.le_add_left 1 k) h) hjN
  have hxlt : waveNumber k N < 1 := by grind
  have hfact : waveNumber j N * (2 - waveNumber j N)
      - waveNumber k N * (2 - waveNumber k N)
      = (waveNumber j N - waveNumber k N)
        * (2 - waveNumber j N - waveNumber k N) := by
    grind
  have hpos : 0 < (waveNumber j N - waveNumber k N)
      * (2 - waveNumber j N - waveNumber k N) :=
    Rat.mul_pos (by grind) (by grind)
  grind

/-- Main: exact spacing and strict monotonicity of
the branch, with equal bottom and top gaps. The
modes tile the open interval below the scale at
uniform spacing `f0 / (N + 1)`. -/
theorem spectrum_spacing_monotone
    {f0 : Rat} {k j N : Nat}
    (hf0 : 0 < f0) (hk : 1 ≤ k) (h : k < j)
    (hjN : j ≤ N) :
    modeFreq f0 (k + 1) N - modeFreq f0 k N
        = f0 / ((N : Rat) + 1)
      ∧ modeFreq f0 k N < modeFreq f0 j N
      ∧ modeFreqSq f0 k N < modeFreqSq f0 j N
      ∧ dispersion k N < dispersion j N
      ∧ modeFreq f0 1 N = f0 / ((N : Rat) + 1)
      ∧ f0 - modeFreq f0 N N = f0 / ((N : Rat) + 1)
      ∧ modeFreq f0 k N = k * modeFreq f0 1 N := by
  exact ⟨modeFreq_spacing f0 k N,
    modeFreq_strictMono hf0 h,
    modeFreqSq_strictMono hf0 hk h,
    dispersion_strictMono h hjN,
    modeFreq_fundamental f0 N,
    (modeFreq_top f0 N).2,
    modeFreq_eq_mul_fundamental f0 k N⟩

/-! ## Density-of-states counting -/

/-- The counting function at threshold at or above
the mode count counts every mode. -/
theorem countLE_of_le {N M : Nat} (h : N ≤ M) :
    countLE N M = N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    show countLE k M + (if k + 1 ≤ M then 1 else 0)
      = k + 1
    rw [ih (Nat.le_trans (Nat.le_succ k) h)]
    have hif : (if k + 1 ≤ M then 1 else 0) = 1 := by
      grind
    rw [hif]

/-- The counting function at threshold at or below
the mode count counts exactly the threshold. -/
theorem countLE_of_ge {N M : Nat} (h : M ≤ N) :
    countLE N M = M := by
  induction N with
  | zero =>
    have : M = 0 := by grind
    rw [this]; rfl
  | succ k ih =>
    show countLE k M + (if k + 1 ≤ M then 1 else 0) = M
    by_cases hcase : k + 1 ≤ M
    · have hMk : M = k + 1 := by grind
      rw [countLE_of_le (by grind : k ≤ M)]
      have hif : (if k + 1 ≤ M then 1 else 0) = 1 := by
        grind
      rw [hif]; grind
    · rw [ih (by grind)]
      have hif : (if k + 1 ≤ M then 1 else 0) = 0 := by
        grind
      rw [hif]; grind

/-- The counting function never exceeds the mode
count and never exceeds the threshold. -/
theorem countLE_le (N M : Nat) :
    countLE N M ≤ N ∧ countLE N M ≤ M := by
  by_cases h : N ≤ M
  · rw [countLE_of_le h]; exact ⟨Nat.le_refl N, h⟩
  · rw [countLE_of_ge (by grind)]
    exact ⟨by grind, Nat.le_refl M⟩

/-- Main: density-of-states counting is exact.
`countLE N M = min N M`; in particular exactly `M`
of the `N` modes lie at or below frequency
`f0 * M / (N + 1)` when `M ≤ N`, every mode lies at
or below the top frequency, and the count in an
index interval `(M1, M2]` is exactly `M2 - M1`. -/
theorem dos_count_exact {f0 : Rat} {N M M1 M2 : Nat}
    (hf0 : 0 < f0) (hM : M ≤ N)
    (h12 : M1 ≤ M2) (h2N : M2 ≤ N) :
    countLE N M = M
      ∧ countLE N N = N
      ∧ countLE N M2 - countLE N M1 = M2 - M1
      ∧ (∀ k : Nat, 1 ≤ k → k ≤ N →
          (modeFreq f0 k N ≤ f0 * M / ((N : Rat) + 1)
            ↔ k ≤ M))
      ∧ (∀ k : Nat, 1 ≤ k → k ≤ N →
          modeFreq f0 k N ≤ modeFreq f0 N N) := by
  refine ⟨countLE_of_ge hM, countLE_of_le (Nat.le_refl N),
    ?_, ?_, ?_⟩
  · rw [countLE_of_ge h2N,
      countLE_of_ge (Nat.le_trans h12 h2N)]
  · intro k _ _
    unfold modeFreq
    have hden := castSuccPos N
    constructor
    · intro hle
      by_cases hkm : k ≤ M
      · exact hkm
      · have hlt : modeFreq f0 M N
            < modeFreq f0 k N :=
          modeFreq_strictMono (N := N) hf0 (by grind)
        unfold modeFreq at hlt
        grind
    · intro hkm
      by_cases heq : k = M
      · rw [heq]; grind
      · have hlt : modeFreq f0 k N
            < modeFreq f0 M N :=
          modeFreq_strictMono (N := N) hf0 (by grind)
        unfold modeFreq at hlt
        grind
  · intro k hk hkN
    by_cases heq : k = N
    · rw [heq]; grind
    · have hlt : modeFreq f0 k N < modeFreq f0 N N :=
        modeFreq_strictMono (j := N) (N := N) hf0
          (show k < N by grind)
      grind

/-- Mode density: spacing reciprocal. Exactly
`N + 1` spacings tile the interval from zero to the
scale, so the density of modes per unit frequency
is `(N + 1) / f0`, and the count below a threshold
fraction is the threshold index itself. -/
theorem mode_density {f0 : Rat} (hf0 : 0 < f0)
    (N : Nat) :
    ((N : Rat) + 1) * (f0 / ((N : Rat) + 1)) = f0
      ∧ (f0 / ((N : Rat) + 1))
          * ((N : Rat) + 1) / f0 = 1
      ∧ modeFreq f0 1 N * ((N : Rat) + 1) = f0 := by
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  have hf0ne : f0 ≠ 0 := by grind
  refine ⟨by grind, by grind, ?_⟩
  rw [modeFreq_fundamental]; grind

/-- Doubling the chain length at fixed scale halves
the spacing up to the exact correction factor:
spacing at `2 * N + 1` sites is exactly half the
spacing at `N` sites. -/
theorem spacing_halving (f0 : Rat) (N : Nat) :
    f0 / (((2 * N + 1 : Nat) : Rat) + 1)
      = (f0 / ((N : Rat) + 1)) / 2 := by
  have hcast : (((2 * N + 1 : Nat)) : Rat)
      = 2 * N + 1 := by
    have h1 := castAdd (2 * N) 1
    have h2 : (((2 * N : Nat)) : Rat) = 2 * N := by
      induction N with
      | zero => grind
      | succ k ih =>
        have h3 : (2 * (k + 1) : Nat) = 2 * k + 2 := by
          grind
        rw [h3, castAdd, castSucc]
        grind
    grind
  rw [hcast]
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

end

end LeanPool.LatticeModeSum
