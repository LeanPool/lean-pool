/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-! # Interval readouts

A critical-stress-squared readout known only inside
an interval forces sharp recovered-width bounds,
intersected with the admissible specimen range.
Every width between the sharp bounds is attained by
a feasible readout, endpoints included, and the
specimen cut endpoint is attained exactly when it
lies inside the recovered interval. Disjoint
recovered intervals from two systems falsify a
common flaw width, errors included. -/

namespace LeanPool.GriffithFlawInterface

public section

theorem recSigma_pos {E g r : Rat} (hE : 0 < E)
    (hg : 0 < g) (hr : 0 < r) : 0 < recSigma E g r :=
  div_pos_of_pos (Rat.mul_pos hg hE) hr

theorem recSigma_mem {E g lo hi r : Rat} (hE : 0 < E)
    (hg : 0 < g) (hlo : 0 < lo) (h1 : lo ≤ r) (h2 : r ≤ hi) :
    recSigma E g hi ≤ recSigma E g r
      ∧ recSigma E g r ≤ recSigma E g lo := by
  have hr : 0 < r := by grind
  have hhi : 0 < hi := by grind
  constructor
  · exact div_anti (Rat.mul_pos hg hE) hr hhi h2
  · exact div_anti (Rat.mul_pos hg hE) hlo hr h1

theorem sigma_bounds_of_readout_mem {E g sigma lo hi : Rat}
    (hE : 0 < E) (hg : 0 < g) (hsg : 0 < sigma)
    (hlo : 0 < lo) (h1 : lo ≤ critStressSq E g sigma)
    (h2 : critStressSq E g sigma ≤ hi) :
    recSigma E g hi ≤ sigma ∧ sigma ≤ recSigma E g lo := by
  have h := recSigma_mem hE hg hlo h1 h2
  rw [recSigma_critStressSq hE hg hsg] at h
  exact h

theorem readout_attains_width {E g lo hi w : Rat}
    (hE : 0 < E) (hg : 0 < g) (hlo : 0 < lo)
    (hhi : 0 < hi) (hw : 0 < w)
    (h1 : recSigma E g hi ≤ w) (h2 : w ≤ recSigma E g lo) :
    ∃ r : Rat, lo ≤ r ∧ r ≤ hi ∧ recSigma E g r = w := by
  refine ⟨critStressSq E g w, ?_, ?_,
    recSigma_critStressSq hE hg hw⟩
  · unfold critStressSq recSigma at *
    rw [le_div_iff_of_pos hw]
    have h3 : w * lo ≤ g * E := by
      have h4 := (le_div_iff_of_pos hlo).mp h2
      grind
    grind
  · unfold critStressSq recSigma at *
    rw [div_le_iff_of_pos hw]
    have h3 : g * E ≤ w * hi := by
      have h4 := (div_le_iff_of_pos hhi).mp h1
      grind
    grind

theorem margin_mem {s E g a b sigma : Rat}
    (h1 : a ≤ sigma) (h2 : sigma ≤ b) :
    margin s E g b ≤ margin s E g sigma
      ∧ margin s E g sigma ≤ margin s E g a := by
  unfold margin; constructor <;> grind

theorem slope_mem {s E g a b sigma : Rat} (hs : 0 < s)
    (hE : 0 < E) (h1 : a ≤ sigma) (h2 : sigma ≤ b) :
    slope s E g b ≤ slope s E g sigma
      ∧ slope s E g sigma ≤ slope s E g a := by
  rw [slope_eq hs hE, slope_eq hs hE, slope_eq hs hE]
  have hd := drive_pos hs hE
  have hpos : (0 : Rat) ≤ 2 * drive s E := by grind
  constructor
  · have h := Rat.mul_le_mul_of_nonneg_left
      (show critWidth s E g - b ≤ critWidth s E g - sigma by
        grind) hpos
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (show critWidth s E g - sigma ≤ critWidth s E g - a by
        grind) hpos
    grind

theorem critStressSq_mem {E g a b sigma : Rat} (hE : 0 < E)
    (hg : 0 < g) (ha : 0 < a) (h1 : a ≤ sigma)
    (h2 : sigma ≤ b) :
    critStressSq E g b ≤ critStressSq E g sigma
      ∧ critStressSq E g sigma ≤ critStressSq E g a := by
  have hsg : 0 < sigma := by grind
  have hb : 0 < b := by grind
  constructor
  · exact div_anti (Rat.mul_pos hg hE) hsg hb h2
  · exact div_anti (Rat.mul_pos hg hE) ha hsg h1

theorem energy_mem_below {s E g a b sigma : Rat}
    (hs : 0 < s) (hE : 0 < E) (h1 : a ≤ sigma)
    (h2 : sigma ≤ b) (hb : b ≤ critWidth s E g) :
    energy s E g a ≤ energy s E g sigma
      ∧ energy s E g sigma ≤ energy s E g b := by
  constructor
  · by_cases he : a = sigma
    · rw [he]
    · have h := energy_strictMono_below hs hE
        (show a < sigma by grind)
        (show sigma ≤ critWidth s E g by grind)
      grind
  · by_cases he : sigma = b
    · rw [he]
    · have h := energy_strictMono_below hs hE
        (show sigma < b by grind) hb
      grind

theorem common_width_overlap {E1 g1 E2 g2 sigma lo1 hi1
    lo2 hi2 : Rat} (hE1 : 0 < E1) (hg1 : 0 < g1)
    (hE2 : 0 < E2) (hg2 : 0 < g2) (hsg : 0 < sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (h1 : lo1 ≤ critStressSq E1 g1 sigma)
    (h2 : critStressSq E1 g1 sigma ≤ hi1)
    (h3 : lo2 ≤ critStressSq E2 g2 sigma)
    (h4 : critStressSq E2 g2 sigma ≤ hi2) :
    recSigma E2 g2 hi2 ≤ recSigma E1 g1 lo1
      ∧ recSigma E1 g1 hi1 ≤ recSigma E2 g2 lo2
      ∧ recSigma E1 g1 hi1 ≤ sigma
      ∧ sigma ≤ recSigma E1 g1 lo1
      ∧ recSigma E2 g2 hi2 ≤ sigma
      ∧ sigma ≤ recSigma E2 g2 lo2 := by
  have ha := sigma_bounds_of_readout_mem hE1 hg1 hsg hlo1 h1 h2
  have hb := sigma_bounds_of_readout_mem hE2 hg2 hsg hlo2 h3 h4
  refine ⟨by grind, by grind, ha.1, ha.2, hb.1, hb.2⟩

/-! ## Main declarations -/

theorem interval_readout_bounds :
    ∀ {E g H sigma lo hi : Rat} (_hE : 0 < E) (_hg : 0 < g)
    (_hH : 0 < H) (_hsg : 0 < sigma) (_hlo : 0 < lo)
    (_hlohi : lo ≤ hi)
    (_h1 : lo ≤ critStressSq E g sigma)
    (_h2 : critStressSq E g sigma ≤ hi)
    (_h3 : sigma ≤ H),
    recSigma E g hi ≤ sigma ∧ sigma ≤ recSigma E g lo ∧
    sigma ≤ H ∧
    (∀ w : Rat, recSigma E g hi ≤ w → w ≤ recSigma E g lo
        → w ≤ H → ∃ r : Rat, lo ≤ r ∧ r ≤ hi
          ∧ recSigma E g r = w ∧ w ≤ H) ∧
    (∃ r : Rat, lo ≤ r ∧ r ≤ hi ∧ recSigma E g r
        = recSigma E g hi ∧ recSigma E g r ≤ H) ∧
    (recSigma E g lo ≤ H → ∃ r : Rat, lo ≤ r ∧ r ≤ hi
        ∧ recSigma E g r = recSigma E g lo) ∧
    (H ≤ recSigma E g lo → recSigma E g hi ≤ H
        → ∃ r : Rat, lo ≤ r ∧ r ≤ hi ∧ recSigma E g r = H) := by
  intro E g H sigma lo hi hE hg hH hsg hlo hlohi h1 h2 h3
  have hhi : 0 < hi := by grind
  have hb := sigma_bounds_of_readout_mem hE hg hsg hlo h1 h2
  refine ⟨hb.1, hb.2, h3, ?_, ⟨hi, hlohi, le_rfl, rfl, hb.1.trans h3⟩,
    fun _ => ⟨lo, by grind, hlohi, rfl⟩, ?_⟩
  · intro w hw1 hw2 hw3
    have hw : 0 < w := by
      have h := recSigma_pos hE hg hhi; grind
    obtain ⟨r, hr1, hr2, hr3⟩ :=
      readout_attains_width hE hg hlo hhi hw hw1 hw2
    exact ⟨r, hr1, hr2, hr3, hw3⟩
  · intro hH1 hH2
    obtain ⟨r, hr1, hr2, hr3⟩ :=
      readout_attains_width hE hg hlo hhi hH hH2 hH1
    exact ⟨r, hr1, hr2, hr3⟩

/-- Exact positive widths inside the specimen that can realize the readout band. -/
theorem interval_specimen_width_iff :
    ∀ {E g H lo hi w : Rat} (_hE : 0 < E) (_hg : 0 < g) (_hlo : 0 < lo) (_hle : lo ≤ hi),
      (∃ r : Rat, lo ≤ r ∧ r ≤ hi ∧ recSigma E g r = w ∧ w ≤ H) ↔
        recSigma E g hi ≤ w ∧ w ≤ min (recSigma E g lo) H := by
  intro E g H lo hi w hE hg hlo hhi
  have hiPositive : 0 < hi := hlo.trans_le hhi
  constructor
  · rintro ⟨r, hrlo, hrhi, rfl, hwH⟩
    have bounds := recSigma_mem hE hg hlo hrlo hrhi
    exact ⟨bounds.1, le_min bounds.2 hwH⟩
  · rintro ⟨lower, upper⟩
    have positive := (recSigma_pos hE hg hiPositive).trans_le lower
    obtain ⟨r, hrlo, hrhi, hw⟩ :=
      readout_attains_width hE hg hlo hiPositive positive lower (le_min_iff.mp upper).1
    exact ⟨r, hrlo, hrhi, hw, (le_min_iff.mp upper).2⟩

theorem interval_width_bounds :
    ∀ {s E g a b sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_ha : 0 < a) (_h1 : a ≤ sigma)
    (_h2 : sigma ≤ b),
    margin s E g b ≤ margin s E g sigma ∧
    margin s E g sigma ≤ margin s E g a ∧
    slope s E g b ≤ slope s E g sigma ∧
    slope s E g sigma ≤ slope s E g a ∧
    critStressSq E g b ≤ critStressSq E g sigma ∧
    critStressSq E g sigma ≤ critStressSq E g a ∧
    (b ≤ critWidth s E g → energy s E g a
        ≤ energy s E g sigma
        ∧ energy s E g sigma ≤ energy s E g b) := by
  intro s E g a b sigma hs hE hg ha h1 h2
  have hm := margin_mem (s := s) (E := E) (g := g) h1 h2
  have hsl := slope_mem (g := g) hs hE h1 h2
  have hc := critStressSq_mem hE hg ha h1 h2
  exact ⟨hm.1, hm.2, hsl.1, hsl.2, hc.1, hc.2,
    fun hb => energy_mem_below hs hE h1 h2 hb⟩

theorem interval_common_width :
    ∀ {E1 g1 E2 g2 sigma lo1 hi1 lo2 hi2 : Rat}
    (_hE1 : 0 < E1) (_hg1 : 0 < g1) (_hE2 : 0 < E2)
    (_hg2 : 0 < g2) (_hsg : 0 < sigma) (_hlo1 : 0 < lo1)
    (_hlo2 : 0 < lo2)
    (_h1 : lo1 ≤ critStressSq E1 g1 sigma)
    (_h2 : critStressSq E1 g1 sigma ≤ hi1)
    (_h3 : lo2 ≤ critStressSq E2 g2 sigma)
    (_h4 : critStressSq E2 g2 sigma ≤ hi2),
    recSigma E2 g2 hi2 ≤ recSigma E1 g1 lo1 ∧
    recSigma E1 g1 hi1 ≤ recSigma E2 g2 lo2 ∧
    recSigma E1 g1 hi1 ≤ sigma ∧
    sigma ≤ recSigma E1 g1 lo1 ∧
    recSigma E2 g2 hi2 ≤ sigma ∧
    sigma ≤ recSigma E2 g2 lo2 ∧
    (recSigma E1 g1 lo1 < recSigma E2 g2 hi2 → False) ∧
    (recSigma E2 g2 lo2 < recSigma E1 g1 hi1 → False) := by
  intro E1 g1 E2 g2 sigma lo1 hi1 lo2 hi2 hE1 hg1 hE2 hg2
    hsg hlo1 hlo2 h1 h2 h3 h4
  have h := common_width_overlap hE1 hg1 hE2 hg2 hsg hlo1
    hlo2 h1 h2 h3 h4
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2, fun hc => by grind, fun hc => by grind⟩

end

end GriffithFlawInterface

end LeanPool
