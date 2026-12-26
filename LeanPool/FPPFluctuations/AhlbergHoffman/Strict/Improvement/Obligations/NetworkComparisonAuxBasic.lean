/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Deterministic helpers for `networkComparison`

The signed excess of a walk portion between two occurrence coordinates differs from the signed
increment of the
potential by the (signed) defect of the portion (`signedExcess_sub_eq`). On the full event of
`coveringDefect_pathwise`
(`CoveringPathwise`) that defect is nonnegative and at most the sum of the period defects of any
window of cuts
covering the portion (`leg_le`). The window of cuts covering a leg from a cut `i` to an occurrence
whose clock is within
`6r` of the crossing parameter is the explicit integer window `[winLo, winHi)` (`window_mem`) of
length at most
`2ρ + 4` (`winSize_le`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.NetworkComparisonAux

/-- The potential at an integer occurrence coordinate is the potential at its vertex. -/
theorem occurrencePotential_intCast (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (k : ℤ) : occurrencePotential h n ω p (k : ℝ) = potential h n ω (p.val.1 k) := by
  simp [occurrencePotential]

/-- The signed excess differs from the signed potential increment by the signed defect. -/
theorem signedExcess_sub_eq (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a b :
  ℝ) :
    signedExcess h n ω p a b -
        ((occurrencePotential h n ω p b).toReal - (occurrencePotential h n ω p a).toReal) =
      if a ≤ b then occurrenceDefect h n ω p a b else -occurrenceDefect h n ω p b a := by
  unfold signedExcess occurrenceDefect
  split_ifs <;> ring

/-- The conclusion of `coveringDefect_pathwise` at one configuration. -/
def CoveringPathwise (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) : Prop :=
  ∀ (q : ParametrizedWalk) (i₀ i₁ : ℤ) (a b : ℝ),
    cutParameter q i₀ ≤ a → a ≤ b → b ≤ cutParameter q i₁ →
      0 ≤ occurrenceDefect h n ω q a b ∧
      occurrenceDefect h n ω q a b ≤
        ∑ i ∈ Finset.Ico i₀ i₁,
          occurrenceDefect h n ω q (cutParameter q i) (cutParameter q (i + 1))

/-- Each period defect is nonnegative on the full event. -/
theorem period_nonneg {h : Plane →L[ℝ] ℝ} {n : ℕ+} {ω : Config} (hx : CoveringPathwise h n ω)
    (q : ParametrizedWalk) (j : ℤ) :
    0 ≤ occurrenceDefect h n ω q (cutParameter q j) (cutParameter q (j + 1)) :=
  (hx q j (j + 1) _ _ le_rfl (Roads.monotone_cutParameter q (by linarith only))
    (by push_cast; exact le_rfl)).1

/-- A signed leg between two occurrence coordinates inside the cuts `i₀` and `i₁` has `|signed
excess - signed
potential increment|` at most the sum of the period defects of the window. -/
theorem leg_le {h : Plane →L[ℝ] ℝ} {n : ℕ+} {ω : Config} (hx : CoveringPathwise h n ω)
    (q : ParametrizedWalk) (i₀ i₁ : ℤ) (a b : ℝ)
    (ha : cutParameter q i₀ ≤ a) (ha' : a ≤ cutParameter q i₁)
    (hb : cutParameter q i₀ ≤ b) (hb' : b ≤ cutParameter q i₁) :
    ENNReal.ofReal |signedExcess h n ω q a b -
        ((occurrencePotential h n ω q b).toReal - (occurrencePotential h n ω q a).toReal)| ≤
      ∑ i ∈ Finset.Ico i₀ i₁,
        ENNReal.ofReal (occurrenceDefect h n ω q (cutParameter q i) (cutParameter q (i + 1))) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => period_nonneg hx q j, signedExcess_sub_eq]
  apply ENNReal.ofReal_le_ofReal
  split_ifs with hab
  · obtain ⟨h0, h1⟩ := hx q i₀ i₁ a b ha hab hb'
    rwa [abs_of_nonneg h0]
  · obtain ⟨h0, h1⟩ := hx q i₀ i₁ b a hb (le_of_lt (not_le.1 hab)) ha'
    rwa [abs_neg, abs_of_nonneg h0]

/-- The first cut of an integer level is at most every occurrence coordinate whose clock reaches the
level.
-/
theorem cut_le_of_clock (q : ParametrizedWalk) {t : ℤ} {u : ℝ} (h : (t : ℝ) ≤ q.val.2 u) :
    cutParameter q t ≤ u :=
  (Roads.cutParameter_le_iff q t u).2 h

/-- Every occurrence coordinate whose clock is strictly below the level is at most the first cut of
the level.
-/
theorem le_cut_of_clock (q : ParametrizedWalk) {t : ℤ} {u : ℝ} (h : q.val.2 u < t) :
    u ≤ cutParameter q t := by
  by_contra hlt
  have h1 : q.val.2 (cutParameter q t) ≤ q.val.2 u := q.property.2.1 (not_le.1 hlt).le
  rw [Roads.clock_cutParameter] at h1
  exact absurd h (not_lt.2 h1)

/-- The lower end of the window of cuts covering a leg through the cut `i` and a clock within `r6`
of `t`.
-/
noncomputable def winLo (t r6 : ℝ) (i : ℤ) : ℤ := min i ⌊t - r6⌋

/-- The upper end of the window of cuts covering a leg through the cut `i` and a clock within `r6`
of `t`.
-/
noncomputable def winHi (t r6 : ℝ) (i : ℤ) : ℤ := max i (⌊t + r6⌋ + 1)

theorem winLo_le_winHi (t r6 : ℝ) (i : ℤ) : winLo t r6 i ≤ winHi t r6 i :=
  (min_le_left _ _).trans (le_max_left _ _)

/-- The window covers the cut `i` and every occurrence whose clock is within `r6` of `t`. -/
theorem window_mem (q : ParametrizedWalk) (t r6 : ℝ) (i k : ℤ) (hk : |q.val.2 k - t| ≤ r6) :
    cutParameter q (winLo t r6 i) ≤ cutParameter q i ∧ cutParameter q i ≤ cutParameter q (winHi t r6
    i) ∧
    cutParameter q (winLo t r6 i) ≤ k ∧ (k : ℝ) ≤ cutParameter q (winHi t r6 i) := by
  obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  refine ⟨Roads.monotone_cutParameter q ?_, Roads.monotone_cutParameter q ?_, cut_le_of_clock q ?_,
    le_cut_of_clock q ?_⟩
  · exact_mod_cast min_le_left _ _
  · exact_mod_cast le_max_left _ _
  · have h1 : ((winLo t r6 i : ℤ) : ℝ) ≤ (⌊t - r6⌋ : ℝ) := by exact_mod_cast min_le_right _ _
    linarith only [h1, Int.floor_le (t - r6), hk1]
  · have h1 : (⌊t + r6⌋ + 1 : ℝ) ≤ ((winHi t r6 i : ℤ) : ℝ) := by
      have := le_max_right i (⌊t + r6⌋ + 1)
      exact_mod_cast this
    linarith only [h1, Int.lt_floor_add_one (t + r6), hk2]

/-- The window has at most `2ρ + 4` periods when the cut `i` is within `ρ` of `t` and `r6 ≤ 1`. -/
theorem winSize_le (t r6 ρ : ℝ) (i : ℤ) (hr : r6 ≤ 1) (hρ : |(i : ℝ) - t| ≤ ρ) :
    (((winHi t r6 i - winLo t r6 i : ℤ)) : ℝ) ≤ 2 * ρ + 4 := by
  obtain ⟨hi1, hi2⟩ := abs_le.1 hρ
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have hlo : t - ρ - 2 ≤ ((winLo t r6 i : ℤ) : ℝ) := by
    have : ((winLo t r6 i : ℤ) : ℝ) = min (i : ℝ) (⌊t - r6⌋ : ℝ) := by
      unfold winLo; push_cast; rfl
    rw [this]
    refine le_min (by linarith only [hi1]) ?_
    linarith only [Int.lt_floor_add_one (t - r6), hr, hρ0]
  have hhi : ((winHi t r6 i : ℤ) : ℝ) ≤ t + ρ + 2 := by
    have : ((winHi t r6 i : ℤ) : ℝ) = max (i : ℝ) ((⌊t + r6⌋ : ℝ) + 1) := by
      unfold winHi; push_cast; rfl
    rw [this]
    refine max_le (by linarith only [hi2]) ?_
    linarith only [Int.floor_le (t + r6), hr, hρ0]
  push_cast
  linarith only [hlo, hhi]

end AhlbergHoffman.Strict.Improvement.NetworkComparisonAux
