/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LangmuirAdsorptionInterface.Attainment
public import LeanPool.LangmuirAdsorptionInterface.Interval
public import LeanPool.LangmuirAdsorptionInterface.Regimes

/-! # Langmuir adsorption interface: falsification

Degeneracy first. No function of the selectivity
ratio alone returns the width, because the ratio
is exact at every width. No function of species
one coverage alone, or of empty share alone,
across systems returns the width either: joint
scale-width scaling holds the share fixed while
the width changes. The width shows only in total
coverage against the sharp total, or in the empty
share against its sharp value, with the loads
known.

Kill criteria are exact. Shares sum to one. The
ratio equals load ratio. Total coverage sits below
sharp and empty share above sharp empty at any
positive width. Raising one load displaces the
other species strictly. Half coverage holds
exactly at the threshold width. A third readout
that disagrees with the recovered width kills the
candidate reading with no refit.
-/

namespace LeanPool.LangmuirAdsorptionInterface

public section

theorem no_ratio_only_width {H a b : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ f : Rat → Rat, ∀ sigma : Rat, 0 < sigma →
        f (cover1 H sigma a b
          / cover2 H sigma a b) = sigma := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf 1 (by grind)
  have h2 := hf 2 (by grind)
  have hr1 := cover_ratio_eq_selectivity hH
    (by grind : (0:Rat) < 1) ha hb
  have hr2 := cover_ratio_eq_selectivity hH
    (by grind : (0:Rat) < 2) ha hb
  rw [hr1] at h1
  rw [hr2] at h2
  grind

theorem no_cover1_only_width :
    ¬ ∃ f : Rat → Rat, ∀ H sigma a b : Rat,
        0 < H → 0 < sigma → 0 < a → 0 < b →
        f (cover1 H sigma a b) = sigma := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf 1 1 1 1 (by grind) (by grind)
    (by grind) (by grind)
  have h2 := hf 2 2 1 1 (by grind) (by grind)
    (by grind) (by grind)
  have hscale := (scale_width_scaling
    (H := 1) (sigma := 1) (a := 1) (b := 1)
    (c := 2) (by grind) (by grind) (by grind)
    (by grind) (by grind)).1
  grind

theorem no_empty_only_width :
    ¬ ∃ f : Rat → Rat, ∀ H sigma a b : Rat,
        0 < H → 0 < sigma → 0 < a → 0 < b →
        f (emptyShare H sigma a b) = sigma := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf 1 1 1 1 (by grind) (by grind)
    (by grind) (by grind)
  have h2 := hf 2 2 1 1 (by grind) (by grind)
    (by grind) (by grind)
  have hscale := (scale_width_scaling
    (H := 1) (sigma := 1) (a := 1) (b := 1)
    (c := 2) (by grind) (by grind) (by grind)
    (by grind) (by grind)).2.2.1
  grind

theorem degeneracy_obstruction {H a b : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) :
    (¬ ∃ f : Rat → Rat, ∀ sigma : Rat, 0 < sigma →
        f (cover1 H sigma a b
          / cover2 H sigma a b) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ H sigma a b : Rat,
          0 < H → 0 < sigma → 0 < a → 0 < b →
          f (cover1 H sigma a b) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ H sigma a b : Rat,
          0 < H → 0 < sigma → 0 < a → 0 < b →
          f (emptyShare H sigma a b) = sigma) :=
  ⟨no_ratio_only_width hH ha hb,
    no_cover1_only_width, no_empty_only_width⟩

theorem falsification_kill_criteria
    {H sigma a b : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (ha : 0 < a) (hb : 0 < b) :
    (cover1 H sigma a b + cover2 H sigma a b
        + emptyShare H sigma a b = 1)
      ∧ (cover1 H sigma a b / cover2 H sigma a b
          = a / b)
      ∧ (totalCover H sigma a b < sharpTotal a b)
      ∧ (sharpEmpty a b < emptyShare H sigma a b)
      ∧ (∀ d : Rat, 0 < d →
          cover2 H sigma (a + d) b
            < cover2 H sigma a b)
      ∧ ((totalCover H sigma a b = 1 / 2)
          ↔ sigma = H * (a + b - 1))
      ∧ (∀ e : Rat, emptyShare H sigma a b = e →
          sharpEmpty a b < e → e < 1 →
          recWidth H (a + b) e = sigma) := by
  have hhalf := half_coverage_threshold hH hs ha hb
  have hratio : cover1 H sigma a b
      / cover2 H sigma a b = a / b := by
    have h := cover_ratio_eq_selectivity hH hs ha hb
    unfold selectivity at h
    exact h
  refine ⟨cover_sum_eq_one hH hs ha hb, hratio,
    total_lt_sharpTotal hH hs ha hb,
    empty_gt_sharpEmpty hH hs ha hb,
    fun d hd =>
      cover2_antitone_load hH hs ha hb (by grind),
    hhalf.1, fun e he he1 he2 => ?_⟩
  have _ := he1
  have _ := he2
  rw [← he]
  exact recWidth_emptyShare hH hs ha hb

theorem capstone_langmuir_adsorption_interface
    {H sigma a b : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (ha : 0 < a) (hb : 0 < b) :
    (cover1 H sigma a b + cover2 H sigma a b
        + emptyShare H sigma a b = 1
      ∧ cover1 H sigma a b / cover2 H sigma a b
          = a / b
      ∧ totalCover H sigma a b < sharpTotal a b)
      ∧ ((totalCover H sigma a b = 1 / 2)
          ↔ sigma = H * (a + b - 1))
      ∧ (∀ d : Rat, 0 < d →
          cover2 H sigma (a + d) b
            < cover2 H sigma a b
            ∧ cover1 H sigma a b
                < cover1 H sigma (a + d) b)
      ∧ (¬ ∃ f : Rat → Rat, ∀ s : Rat, 0 < s →
          f (cover1 H s a b / cover2 H s a b) = s)
      ∧ (∀ t : Rat, 0 < t → t < sharpTotal a b →
          ∃ s : Rat, 0 < s
            ∧ totalCover H s a b = t
            ∧ ∀ s2 : Rat, 0 < s2 →
                totalCover H s2 a b = t → s2 = s) := by
  have hkill := falsification_kill_criteria hH hs
    ha hb
  have hdeg := degeneracy_obstruction hH ha hb
  have hdrive := driven_attainment hH ha hb
  exact ⟨⟨hkill.1, hkill.2.1, hkill.2.2.1⟩,
    hkill.2.2.2.2.2.1,
    fun d hd => ⟨cover2_antitone_load hH hs ha hb
        (by grind),
      cover1_mono_load hH hs ha hb (by grind)⟩,
    hdeg.1, hdrive.1⟩
