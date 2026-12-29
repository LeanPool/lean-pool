/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedBinodal.Chain

/-!
# Prepared binodal: falsification criteria and capstone

Candidate only. Claims only what is proved below.

Kill criteria, stated as theorems. Any claimed global
minimizer at a mean density in `87..635` proved through a
supporting line is refuted: no supporting slope exists
there at all, and an explicit competitor density beats the
tangent line, the reflected density `722 - y` except at
the reference density `361`, where `362` is the witness.
Any claim that local convexity (`compFpp y > 0`) implies
global supporting stability is refuted in the metastable
bands `87..177` and `545..635`, with exact examples at
`177` and `545`. For a rational mean `y ≤ 86` or `y ≥ 636`,
a profile with zero total deviation from `y`, and
nonnegative coupling, the constant profile uniquely
minimizes energy among profiles of the same length.

What would kill this package: a rational density in
`87..635` with a supporting slope, a density outside with
a site beating the tangent line, or an error in the gap
factorization. Each is excluded by the exact iff theorem.
Preparation existence, full C19 dynamical stability, and
measured bounce are not claimed and remain open; a
measured tie is a separate empirical question.
-/

namespace LeanPool.PreparedBinodal

public section

open LeanPool.PreparedStability

/-! ## Explicit competitor in the middle -/

/-- Every middle density has an explicit competitor beating
its tangent line: the reflected density, except at `361`
where the competitor is `362`. This is the falsification
witness in existential form. -/
theorem exists_competitor_middle (S0 y : Rat)
    (h1 : 87 ≤ y) (h2 : y ≤ 635) :
    ∃ x : Rat, compF S0 x
      < compF S0 y + compFp y * (x - y) := by
  by_cases hy : y = 361
  · refine ⟨362, ?_⟩
    subst hy
    have hneg := gap_neg_at_reference S0
    unfold tangentGap at hneg
    grind
  · refine ⟨722 - y, ?_⟩
    have hneg := reflected_gap_neg S0 y hy
      (below_of_near y (by grind) (by grind))
    unfold tangentGap at hneg
    grind

/-- No supporting-line proof of global minimality can work
at a middle mean density, at any slope. Restated as the
kill criterion for such claims. -/
theorem supporting_minimizer_claim_refuted (S0 y s : Rat)
    (h1 : 87 ≤ y) (h2 : y ≤ 635) :
    ¬ SupportingSlopeAt S0 y s :=
  no_supporting_slope_middle S0 y s h1 h2

/-- Local convexity does not imply global stability:
refutation in both metastable bands, as one statement. -/
theorem local_convex_not_global (S0 : Rat) :
    (∀ y : Rat, 87 ≤ y → y ≤ 177 →
      0 < compFpp y ∧ ¬ SupportingAt S0 y)
    ∧ (∀ y : Rat, 545 ≤ y → y ≤ 635 →
      0 < compFpp y ∧ ¬ SupportingAt S0 y) := by
  constructor
  · intro y h1 h2
    exact spinodal_binodal_separation S0 y (Or.inl ⟨h1, h2⟩)
  · intro y h1 h2
    exact spinodal_binodal_separation S0 y (Or.inr ⟨h1, h2⟩)

/-- The spinodal boundary densities are not binodal-stable:
supporting claims at `177` or `545` are refuted by each
other, with exact negative gap. -/
theorem spinodal_boundary_not_stable (S0 : Rat) :
    ¬ SupportingAt S0 177 ∧ ¬ SupportingAt S0 545
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041
    ∧ tangentGap S0 177 545
        = -458575350058048 / 16983563041 := by
  have h := metastable_examples S0
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

/-! ## Falsification profile -/

/-- Falsification profile: explicit competitor throughout
the middle, no supporting slope there, local convexity
without global stability in both metastable bands, and
reflected-pair phase separation at the reference mean. -/
theorem falsification_profile_exact (S0 : Rat) :
    (∀ y : Rat, 87 ≤ y → y ≤ 635 →
      ∃ x : Rat, compF S0 x
        < compF S0 y + compFp y * (x - y))
    ∧ (∀ y s : Rat, 87 ≤ y → y ≤ 635 →
        ¬ SupportingSlopeAt S0 y s)
    ∧ (∀ y : Rat, 87 ≤ y → y ≤ 177 →
        0 < compFpp y ∧ ¬ SupportingAt S0 y)
    ∧ (∀ y : Rat, 545 ≤ y → y ≤ 635 →
        0 < compFpp y ∧ ¬ SupportingAt S0 y)
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041 := by
  have hlocal := local_convex_not_global S0
  refine ⟨fun y h1 h2 => exists_competitor_middle S0 y h1 h2,
    fun y s h1 h2 => no_supporting_slope_middle S0 y s h1 h2,
    hlocal.1, hlocal.2, ?_⟩
  exact (metastable_examples S0).2.2.1

/-! ## Capstone -/

/-- Capstone conjunction. The supporting-line hypothesis
that merged `PreparedStability` left unresolved is exactly
characterized: tangent supporting line at `y` iff
`19^8 <= 3 * (y - 361)^4`; at integer resolution it holds
for `y <= 86` or `y >= 636` and fails at every slope for
`87 <= y <= 635`. The metastable bands are locally convex
and globally unsupported. For `y <= 86` or `y >= 636`,
nonnegative coupling and zero total deviation from `y`,
the constant profile uniquely minimizes energy among
chains of the same length. Preparation existence, full
C19 stability, and measured bounce remain open. -/
theorem capstone_prepared_binodal (S0 : Rat) :
    (∀ y : Rat, SupportingAt S0 y
      ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4)
    ∧ (∀ y : Rat, y ≤ 86 ∨ 636 ≤ y → SupportingAt S0 y)
    ∧ (∀ y s : Rat, 87 ≤ y → y ≤ 635 →
        ¬ SupportingSlopeAt S0 y s)
    ∧ (∀ y : Rat, (87 ≤ y ∧ y ≤ 177) ∨ (545 ≤ y ∧ y ≤ 635) →
        0 < compFpp y ∧ ¬ SupportingAt S0 y)
    ∧ (∀ kappa y : Rat, ∀ xs : List Rat, 0 ≤ kappa →
        y ≤ 86 ∨ 636 ≤ y → stabDevSum y xs = 0 →
        stabChainEnergy S0 kappa (List.replicate xs.length y)
          ≤ stabChainEnergy S0 kappa xs)
    ∧ (∀ kappa y : Rat, ∀ xs : List Rat, 0 ≤ kappa →
        y ≤ 86 ∨ 636 ≤ y → stabDevSum y xs = 0 →
        stabChainEnergy S0 kappa xs
          ≤ stabChainEnergy S0 kappa
              (List.replicate xs.length y) →
        ∀ x ∈ xs, x = y)
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041 := by
  refine ⟨fun y => supporting_iff_threshold S0 y,
    fun y h => supporting_integer_region S0 y h,
    fun y s h1 h2 => no_supporting_slope_middle S0 y s h1 h2,
    fun y h => spinodal_binodal_separation S0 y h,
    fun kappa y xs hk h hmean =>
      constant_minimizer_binodal S0 kappa y xs hk h hmean,
    fun kappa y xs hk h hmean htie =>
      uniqueness_binodal S0 kappa y xs hk h hmean htie, ?_⟩
  exact (metastable_examples S0).2.2.1

end

end LeanPool.PreparedBinodal
