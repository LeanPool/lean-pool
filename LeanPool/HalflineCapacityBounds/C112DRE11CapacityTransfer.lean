/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.C112DRE11UniformGap

/-!
Conditional transfer to capacity functions. The premises deliberately retain
all physical content: adjacent-state mixing really gives feasible chords, and
the four native affine spectral/resource bounds really bound the capacity.
Neither continuum operator analysis, spectral certification, nor resource
feasibility is proved by these scalar statements.
-/

@[expose] public section

namespace C112DRE11

/-- Native per-chord feasible bounds imply the exact piecewise scalar lower
bound on the selected low-budget interval. -/
theorem lowerEnvelope_le_capacity (C1 : ℝ → ℝ)
    (hLower : ∀ (i : Fin 4) (R : ℝ),
      lowerNode i.castSucc ≤ R → R ≤ lowerNode i.succ → lowerChord i R ≤ C1 R)
    (R : ℝ) (h10 : 10 ≤ R) (h30 : R ≤ 30) :
    lowerEnvelope R ≤ C1 R := by
  by_cases h12 : R ≤ 12
  · rw [lowerEnvelope_eq_chord0 h12]
    apply hLower 0 R
    · norm_num [lowerNode]
      linarith
    · simpa [lowerNode] using h12
  by_cases h20 : R ≤ 20
  · rw [lowerEnvelope_eq_chord1 (by linarith) h20]
    apply hLower 1 R
    · norm_num [lowerNode]
      linarith
    · simpa [lowerNode] using h20
  by_cases h25 : R ≤ 25
  · rw [lowerEnvelope_eq_chord2 (by linarith) h25]
    apply hLower 2 R
    · norm_num [lowerNode]
      linarith
    · simpa [lowerNode] using h25
  rw [lowerEnvelope_eq_chord3 (by linarith)]
  apply hLower 3 R
  · norm_num [lowerNode]
    linarith
  · simpa [lowerNode] using h30

/-- All four upper-bound premises give their pointwise minimum. -/
theorem capacity_le_upperEnvelope (C2 : ℝ → ℝ)
    (hUpper : ∀ (i : Fin 4) (R : ℝ),
      10 ≤ R → R ≤ 30 → C2 R ≤ upperLine i R)
    (R : ℝ) (h10 : 10 ≤ R) (h30 : R ≤ 30) :
    C2 R ≤ upperEnvelope R := by
  unfold upperEnvelope
  exact le_min (le_min (hUpper 0 R h10 h30) (hUpper 1 R h10 h30))
    (le_min (hUpper 2 R h10 h30) (hUpper 3 R h10 h30))

/-- Conditional exact fixed-one versus fixed-two capacity ordering throughout
[10,30], under native feasible-chord and affine-upper-bound premises. -/
theorem exact_capacity_gap_from_native_bounds (C1 C2 : ℝ → ℝ)
    (hLower : ∀ (i : Fin 4) (R : ℝ),
      lowerNode i.castSucc ≤ R → R ≤ lowerNode i.succ → lowerChord i R ≤ C1 R)
    (hUpper : ∀ (i : Fin 4) (R : ℝ),
      10 ≤ R → R ≤ 30 → C2 R ≤ upperLine i R)
    (R : ℝ) (h10 : 10 ≤ R) (h30 : R ≤ 30) :
    nativeExactMinimumGap ≤ C1 R - C2 R := by
  have hL := lowerEnvelope_le_capacity C1 hLower R h10 h30
  have hU := capacity_le_upperEnvelope C2 hUpper R h10 h30
  have hGap := uniform_exact_lower_sub_upper R h10 h30
  linarith

/-- The exact advertised decimal gap transfers without any assumed endpoint
inequalities or assumed whole-interval gap. -/
theorem capacity_gap_from_native_bounds (C1 C2 : ℝ → ℝ)
    (hLower : ∀ (i : Fin 4) (R : ℝ),
      lowerNode i.castSucc ≤ R → R ≤ lowerNode i.succ → lowerChord i R ≤ C1 R)
    (hUpper : ∀ (i : Fin 4) (R : ℝ),
      10 ≤ R → R ≤ 30 → C2 R ≤ upperLine i R)
    (R : ℝ) (h10 : 10 ≤ R) (h30 : R ≤ 30) :
    advertisedGap ≤ C1 R - C2 R :=
  advertisedGap_le_exactMinimum.trans
    (exact_capacity_gap_from_native_bounds C1 C2 hLower hUpper R h10 h30)

end C112DRE11
