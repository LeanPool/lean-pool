/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux

/-!
# Short corrected intervals on one road (helper for `rowPrice_sub_link`)

Source: Part V, Section 9.1 ("Each nominal difference is at most `2s`. Apply Part V, (4.8) on its
covering periods").

Pathwise (no probability) estimates for the corrected signed cost `C(u, u')` of a copy between two
occurrences whose
nominal levels (clock values) are close:

* `correctedCost_succ_period`: for `u ≤ u'` with `u` in the marked period `m` and `u'` in the period
`m + 1`,
  `C(u, u') = (m + 1 - t) C_m + (t' - m - 1) C_{m+1}` (`t, t'` the nominal levels, `C_i =
  periodSlope`).
* `correctedCost_abs_le_window`: if both levels lie in `[m, m + 2)` then `|C(u, u')| ≤ |t' - t|
(|C_m| + |C_{m+1}|)`.
* `correctedCost_abs_le_center`: if one of the two occurrences has the nominal level `τ` and the
other one a level within
  `δ ≤ 1/2` of `τ`, then `|C(u, u')| ≤ δ (|C_{⌊τ⌋-1}| + |C_{⌊τ⌋}| + |C_{⌊τ⌋+1}|)`, a bound by three
  deterministic
  periods.
* `abs_toReal_sub_le`: the `EReal` bookkeeping of `rowPrice = a + link + c`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.RowPriceSubLinkAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The first cut of the integer level `m` is an occurrence of nominal level `m`. -/
theorem clock_copyCut (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (t : ℝ) :
    (copyWalk π c x).val.2 (copyCut π c x t) = t :=
  Roads.clock_cutParameter _ t

/-- The corrected period cost is the corrected cost between the first cuts of consecutive levels. -/
theorem periodSlope_eq_forward (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (m : ℤ) :
    periodSlope π c x m =
      forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x m) (copyCut π c x ((m + 1 : ℤ) : ℝ)) -
        markedGauge π c x (m + 1) + markedGauge π c x m := by
  unfold periodSlope copyForward
  simp only [Nat.cast_one, Int.cast_add, Int.cast_one]

/-- For `u ≤ u'` in consecutive marked periods `m`, `m + 1`: the corrected cost interpolates the two
period slopes.
-/
theorem correctedCost_succ_period (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {m : ℤ}
    {u u' : ℝ} (huu : u ≤ u') (hu : ⌊(copyWalk π c x).val.2 u⌋ = m)
    (hu' : ⌊(copyWalk π c x).val.2 u'⌋ = m + 1) :
    correctedCost π c x u u' =
      (((m : ℝ) + 1) - (copyWalk π c x).val.2 u) * periodSlope π c x m +
        ((copyWalk π c x).val.2 u' - ((m : ℝ) + 1)) * periodSlope π c x (m + 1) := by
  have hcm : copyCut π c x m ≤ u := GaugeInterpolationAux.copyCut_le_of_floor_eq π c x hu
  have hcm1 : copyCut π c x ((m + 1 : ℤ) : ℝ) ≤ u' :=
    GaugeInterpolationAux.copyCut_le_of_floor_eq π c x hu'
  have hlev := clock_copyCut π c x ((m + 1 : ℤ) : ℝ)
  have hlt : (copyWalk π c x).val.2 u < ((m + 1 : ℤ) : ℝ) := by
    have := Int.lt_floor_add_one ((copyWalk π c x).val.2 u)
    rw [hu] at this
    push_cast
    exact this
  have hu_cm1 : u ≤ copyCut π c x ((m + 1 : ℤ) : ℝ) := by
    by_contra hcon
    have := (copyWalk π c x).property.2.1 (le_of_lt (lt_of_not_ge hcon))
    rw [hlev] at this
    linarith only [this, hlt]
  have h1 := GaugeInterpolationAux.forwardExcess_add f.h n x.1 (copyWalk π c x) hcm hu_cm1
  have h2 := GaugeInterpolationAux.forwardExcess_add f.h n x.1 (copyWalk π c x) hu_cm1 hcm1
  have hg := GaugeInterpolationAux.gaugeAt_eq π c x hu
  have hg' := GaugeInterpolationAux.gaugeAt_eq π c x hu'
  have hps := periodSlope_eq_forward π c x m
  unfold correctedCost signedExcess
  simp only [huu, ↓reduceIte]
  rw [hg, hg']
  push_cast at *
  linarith only [h1, h2, hps]

/-- The bound `|C(u, u')| ≤ (t' - t)(|C_m| + |C_{m+1}|)` for `u ≤ u'`, `u` in the period `m` and
`u'` in the period
`m` or `m + 1`. -/
theorem correctedCost_abs_le_of_le (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {m : ℤ}
    {u u' : ℝ} (huu : u ≤ u') (hu : ⌊(copyWalk π c x).val.2 u⌋ = m)
    (hu' : ⌊(copyWalk π c x).val.2 u'⌋ = m ∨ ⌊(copyWalk π c x).val.2 u'⌋ = m + 1) :
    |correctedCost π c x u u'| ≤
      ((copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u) *
        (|periodSlope π c x m| + |periodSlope π c x (m + 1)|) := by
  have hmono : (copyWalk π c x).val.2 u ≤ (copyWalk π c x).val.2 u' :=
      (copyWalk π c x).property.2.1 huu
  have hd : 0 ≤ (copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u := sub_nonneg.2 hmono
  rcases hu' with h | h
  · rw [GaugeInterpolationAux.correctedCost_of_le π c x huu hu h, abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hd
  · rw [correctedCost_succ_period π c x huu hu h]
    have ha : 0 ≤ ((m : ℝ) + 1) - (copyWalk π c x).val.2 u := by
      have := Int.lt_floor_add_one ((copyWalk π c x).val.2 u)
      rw [hu] at this
      linarith only [this]
    have hb : 0 ≤ (copyWalk π c x).val.2 u' - ((m : ℝ) + 1) := by
      have := Int.floor_le ((copyWalk π c x).val.2 u')
      rw [h] at this
      push_cast at this
      linarith only [this]
    have hab : (((m : ℝ) + 1) - (copyWalk π c x).val.2 u) +
        ((copyWalk π c x).val.2 u' - ((m : ℝ) + 1)) =
        (copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u := by ring
    calc |(((m : ℝ) + 1) - (copyWalk π c x).val.2 u) * periodSlope π c x m +
          ((copyWalk π c x).val.2 u' - ((m : ℝ) + 1)) * periodSlope π c x (m + 1)|
        ≤ |(((m : ℝ) + 1) - (copyWalk π c x).val.2 u) * periodSlope π c x m| +
          |((copyWalk π c x).val.2 u' - ((m : ℝ) + 1)) * periodSlope π c x (m + 1)| :=
              abs_add_le _ _
      _ = (((m : ℝ) + 1) - (copyWalk π c x).val.2 u) * |periodSlope π c x m| +
          ((copyWalk π c x).val.2 u' - ((m : ℝ) + 1)) * |periodSlope π c x (m + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ ((copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u) *
          (|periodSlope π c x m| + |periodSlope π c x (m + 1)|) := by
        rw [← hab]
        nlinarith [abs_nonneg (periodSlope π c x m), abs_nonneg (periodSlope π c x (m + 1)), ha, hb]

/-- If the nominal levels of two occurrences lie in `[m, m + 2)`, then the corrected cost between
them is bounded by the
level difference times the two period slopes `C_m`, `C_{m+1}`. -/
theorem correctedCost_abs_le_window (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {m : ℤ}
    {u u' : ℝ} (hu₁ : (m : ℝ) ≤ (copyWalk π c x).val.2 u) (hu₂ : (copyWalk π c x).val.2 u <
        (m : ℝ) + 2)
    (hu'₁ : (m : ℝ) ≤ (copyWalk π c x).val.2 u') (hu'₂ : (copyWalk π c x).val.2 u' < (m : ℝ) + 2) :
    |correctedCost π c x u u'| ≤
      |(copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u| *
        (|periodSlope π c x m| + |periodSlope π c x (m + 1)|) := by
  have hfl : ∀ v : ℝ, (m : ℝ) ≤ (copyWalk π c x).val.2 v → (copyWalk π c x).val.2 v < (m : ℝ) + 2 →
      ⌊(copyWalk π c x).val.2 v⌋ = m ∨ ⌊(copyWalk π c x).val.2 v⌋ = m + 1 := by
    intro v h₁ h₂
    have a1 : m ≤ ⌊(copyWalk π c x).val.2 v⌋ := Int.le_floor.2 h₁
    have a2 : ⌊(copyWalk π c x).val.2 v⌋ < m + 2 := by
      rw [Int.floor_lt]
      push_cast
      exact h₂
    omega
  have key : ∀ {a b : ℝ}, a ≤ b → (m : ℝ) ≤ (copyWalk π c x).val.2 a →
      (copyWalk π c x).val.2 a < (m : ℝ) + 2 → (m : ℝ) ≤ (copyWalk π c x).val.2 b →
      (copyWalk π c x).val.2 b < (m : ℝ) + 2 →
      |correctedCost π c x a b| ≤
        ((copyWalk π c x).val.2 b - (copyWalk π c x).val.2 a) *
          (|periodSlope π c x m| + |periodSlope π c x (m + 1)|) := by
    intro a b hab ha₁ ha₂ hb₁ hb₂
    have hmono : (copyWalk π c x).val.2 a ≤ (copyWalk π c x).val.2 b :=
        (copyWalk π c x).property.2.1 hab
    have hfa := hfl a ha₁ ha₂
    have hfb := hfl b hb₁ hb₂
    have hfab : ⌊(copyWalk π c x).val.2 a⌋ ≤ ⌊(copyWalk π c x).val.2 b⌋ := Int.floor_le_floor hmono
    rcases hfa with hfa | hfa
    · exact correctedCost_abs_le_of_le π c x hab hfa hfb
    · have hfb' : ⌊(copyWalk π c x).val.2 b⌋ = m + 1 := by omega
      have hd : 0 ≤ (copyWalk π c x).val.2 b - (copyWalk π c x).val.2 a := sub_nonneg.2 hmono
      rw [GaugeInterpolationAux.correctedCost_of_le π c x hab hfa hfb', abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hd
  rcases le_or_gt u u' with h | h
  · have hmono : (copyWalk π c x).val.2 u ≤ (copyWalk π c x).val.2 u' :=
        (copyWalk π c x).property.2.1 h
    rw [abs_of_nonneg (sub_nonneg.2 hmono)]
    exact key h hu₁ hu₂ hu'₁ hu'₂
  · have hmono : (copyWalk π c x).val.2 u' ≤ (copyWalk π c x).val.2 u :=
        (copyWalk π c x).property.2.1 h.le
    rw [GaugeInterpolationAux.correctedCost_swap_of_lt π c x h, abs_neg,
      abs_of_nonpos (sub_nonpos.2 hmono), neg_sub]
    exact key h.le hu'₁ hu'₂ hu₁ hu₂

/-- The three periods around the nominal level `τ`. -/
noncomputable def slope3 (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (τ : ℝ) : ℝ :=
  |periodSlope π c x (⌊τ⌋ - 1)| + |periodSlope π c x ⌊τ⌋| + |periodSlope π c x (⌊τ⌋ + 1)|

/-- If one of two occurrences has the nominal level `τ` and the other one a level within `δ ≤ 1/2`
of `τ`, then the
corrected cost between them is at most `δ` times the sum of the three period slopes about `τ`. -/
theorem correctedCost_abs_le_center (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {u u' :
ℝ}
    {τ δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hone : (copyWalk π c x).val.2 u = τ ∨ (copyWalk π c x).val.2 u' = τ)
    (hu : |(copyWalk π c x).val.2 u - τ| ≤ δ) (hu' : |(copyWalk π c x).val.2 u' - τ| ≤ δ) :
    |correctedCost π c x u u'| ≤ δ * slope3 π c x τ := by
  have hdiff : |(copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u| ≤ δ := by
    rcases hone with h | h
    · rw [h] at hu ⊢
      exact hu'
    · rw [h] at hu' ⊢
      rw [abs_sub_comm]
      exact hu
  have hS0 : 0 ≤ slope3 π c x τ := by unfold slope3; positivity
  have hfl := Int.floor_le τ
  have hlt := Int.lt_floor_add_one τ
  have hu₁ := (abs_le.1 hu).1
  have hu₂ := (abs_le.1 hu).2
  have hu'₁ := (abs_le.1 hu').1
  have hu'₂ := (abs_le.1 hu').2
  by_cases hcase : (⌊τ⌋ : ℝ) ≤ (copyWalk π c x).val.2 u ∧ (⌊τ⌋ : ℝ) ≤ (copyWalk π c x).val.2 u'
  · obtain ⟨h1, h2⟩ := hcase
    have := correctedCost_abs_le_window π c x (m := ⌊τ⌋) h1 (by linarith only [hu₂, hlt, hδ])
      h2 (by linarith only [hu'₂, hlt, hδ])
    refine this.trans ?_
    unfold slope3
    have hnn := abs_nonneg (periodSlope π c x (⌊τ⌋ - 1))
    nlinarith [abs_nonneg (periodSlope π c x ⌊τ⌋), abs_nonneg (periodSlope π c x (⌊τ⌋ + 1)),
      abs_nonneg ((copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u)]
  · have hlow : (copyWalk π c x).val.2 u < (⌊τ⌋ : ℝ) ∨ (copyWalk π c x).val.2 u' < (⌊τ⌋ : ℝ) := by
      by_contra hcon
      push Not at hcon
      exact hcase hcon
    have hbd : (copyWalk π c x).val.2 u < (⌊τ⌋ : ℝ) + 1 ∧ (copyWalk π c x).val.2 u' < (⌊τ⌋ : ℝ) +
        1 :=
    by
      rcases hone with h | h
      · rw [h]
        refine ⟨hlt, ?_⟩
        rcases hlow with h' | h'
        · rw [h] at h'
          linarith only [h', hfl]
        · linarith only [h', hfl]
      · rw [h]
        refine ⟨?_, hlt⟩
        rcases hlow with h' | h'
        · linarith only [h', hfl]
        · rw [h] at h'
          linarith only [h', hfl]
    have := correctedCost_abs_le_window π c x (m := ⌊τ⌋ - 1)
      (by push_cast; linarith only [hu₁, hfl, hδ]) (by push_cast; linarith only [hbd.1])
      (by push_cast; linarith only [hu'₁, hfl, hδ]) (by push_cast; linarith only [hbd.2])
    refine this.trans ?_
    unfold slope3
    have e : ⌊τ⌋ - 1 + 1 = ⌊τ⌋ := by omega
    rw [e]
    nlinarith [abs_nonneg (periodSlope π c x ⌊τ⌋), abs_nonneg (periodSlope π c x (⌊τ⌋ + 1)),
      abs_nonneg (periodSlope π c x (⌊τ⌋ - 1)), abs_nonneg ((copyWalk π c x).val.2 u' -
          (copyWalk π c
      x).val.2 u)]

/-- The `EReal` bookkeeping of `rowPrice = a + link + c`: whether the link is finite or not,
`|(a + X + c).toReal - X.toReal| ≤ |a + c|`. -/
theorem abs_toReal_sub_le (a c : ℝ) (X : EReal) :
    |((a : EReal) + X + (c : EReal)).toReal - X.toReal| ≤ |a + c| := by
  induction X using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    have : ((a : EReal) + (r : EReal) + (c : EReal)) = ((a + r + c : ℝ) : EReal) := by
      push_cast; rfl
    rw [this, EReal.toReal_coe, EReal.toReal_coe]
    have : a + r + c - r = a + c := by ring
    rw [this]

end AhlbergHoffman.Strict.Improvement.RowPriceSubLinkAux
