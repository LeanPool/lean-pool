/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.VanDerWaalsCriticalInterface.Basic

/-! # Van der Waals critical interface: interval readouts

Interval critical-temperature readouts force sharp
bounds on recovered width, with the readout interval
intersected with the feasible range at or below the
sharp critical temperature, so no negative width
bound is ever claimed. Width intervals trap every
critical readout, and two systems sharing one width
have overlapping recovered intervals. Their intersection
is exactly the set of common nonnegative widths. Candidate model only. No added
numbers: bounds are declared inputs.
-/

namespace LeanPool.VanDerWaalsCriticalInterface

public section

/-- Sharp lower width bound from an interval critical
temperature readout: raw inverse bound cut at zero. -/
@[expose] def loBoundT (a b R hi : Rat) : Rat :=
  max 0 (recSigmaT a b R hi)

theorem loBoundT_nonneg (a b R hi : Rat) :
    0 ≤ loBoundT a b R hi := by
  unfold loBoundT; grind

theorem sharpT_pos {a b R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) : 0 < sharpT a b R := by
  rw [← critT_zero]
  exact critT_pos ha hb hR (by grind : (0:Rat) ≤ 0)

theorem recSigmaT_nonneg_iff {a b R t : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (ht : 0 < t) :
    0 ≤ recSigmaT a b R t ↔ t ≤ sharpT a b R := by
  constructor
  · intro h
    by_cases hc : t ≤ sharpT a b R
    · exact hc
    · exfalso
      have h1 : recSigmaT a b R t
          < recSigmaT a b R (sharpT a b R) :=
        recSigmaT_anti ha hR (sharpT_pos ha hb hR) (by grind)
      have h2 : recSigmaT a b R (sharpT a b R) = 0 := by
        rw [← critT_zero]
        exact recSigmaT_critT ha hb hR (by grind : (0:Rat) ≤ 0)
      grind
  · intro h
    by_cases hc : t = sharpT a b R
    · subst hc
      have h2 : recSigmaT a b R (sharpT a b R) = 0 := by
        rw [← critT_zero]
        exact recSigmaT_critT ha hb hR (by grind : (0:Rat) ≤ 0)
      grind
    · have h1 : recSigmaT a b R (sharpT a b R)
          < recSigmaT a b R t :=
        recSigmaT_anti ha hR ht (by grind)
      have h2 : recSigmaT a b R (sharpT a b R) = 0 := by
        rw [← critT_zero]
        exact recSigmaT_critT ha hb hR (by grind : (0:Rat) ≤ 0)
      grind

theorem loBoundT_eq_zero {a b R hi : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hhi : 0 < hi)
    (h : sharpT a b R ≤ hi) : loBoundT a b R hi = 0 := by
  unfold loBoundT
  by_cases hc : recSigmaT a b R hi ≤ 0
  · grind
  · exfalso
    have h1 := (recSigmaT_nonneg_iff ha hb hR hhi).mp (by grind)
    by_cases he : hi = sharpT a b R
    · subst he
      have h2 : recSigmaT a b R (sharpT a b R) = 0 := by
        rw [← critT_zero]
        exact recSigmaT_critT ha hb hR (by grind : (0:Rat) ≤ 0)
      grind
    · have h3 : recSigmaT a b R hi
          < recSigmaT a b R (sharpT a b R) :=
        recSigmaT_anti ha hR (sharpT_pos ha hb hR) (by grind)
      have h2 : recSigmaT a b R (sharpT a b R) = 0 := by
        rw [← critT_zero]
        exact recSigmaT_critT ha hb hR (by grind : (0:Rat) ≤ 0)
      grind

theorem loBoundT_eq_rec {a b R hi : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hhi : 0 < hi)
    (h : hi ≤ sharpT a b R) :
    loBoundT a b R hi = recSigmaT a b R hi := by
  unfold loBoundT
  have h2 := (recSigmaT_nonneg_iff ha hb hR hhi).mpr h
  grind

theorem critT_anti_le {a b R s1 s2 : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (h1 : 0 ≤ s1) (h : s1 ≤ s2) :
    critT a b R s2 ≤ critT a b R s1 := by
  by_cases he : s1 = s2
  · subst he; grind
  · have hlt := critT_mono ha hb hR h1 (show s1 < s2 by grind)
    grind

theorem critP_anti_le {a b s1 s2 : Rat} (ha : 0 < a)
    (hb : 0 < b) (h1 : 0 ≤ s1) (h : s1 ≤ s2) :
    critP a b s2 ≤ critP a b s1 := by
  by_cases he : s1 = s2
  · subst he; grind
  · have hlt := critP_mono ha hb h1 (show s1 < s2 by grind)
    grind

theorem interval_sigma_bounds {a b R lo hi sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hs : 0 ≤ sigma)
    (hlo : 0 < lo) (h1 : lo ≤ critT a b R sigma)
    (h2 : critT a b R sigma ≤ hi) :
    loBoundT a b R hi ≤ sigma
      ∧ sigma ≤ recSigmaT a b R lo := by
  have hhi : 0 < hi := by
    have h3 := critT_pos ha hb hR hs; grind
  constructor
  · unfold loBoundT
    have h3 : recSigmaT a b R hi ≤ sigma := by
      by_cases he : critT a b R sigma = hi
      · rw [← he, recSigmaT_critT ha hb hR hs]; grind
      · have h4 : recSigmaT a b R hi
            < recSigmaT a b R (critT a b R sigma) :=
          recSigmaT_anti ha hR (critT_pos ha hb hR hs)
            (show critT a b R sigma < hi by grind)
        rw [recSigmaT_critT ha hb hR hs] at h4
        grind
    grind
  · by_cases he : lo = critT a b R sigma
    · rw [he, recSigmaT_critT ha hb hR hs]; grind
    · have h4 : recSigmaT a b R (critT a b R sigma)
          < recSigmaT a b R lo :=
        recSigmaT_anti ha hR hlo
          (show lo < critT a b R sigma by grind)
      rw [recSigmaT_critT ha hb hR hs] at h4
      grind

theorem interval_every_width_attained {a b R lo hi w : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hlo : 0 < lo)
    (hhi : 0 < hi) (hw1 : loBoundT a b R hi ≤ w)
    (hw2 : w ≤ recSigmaT a b R lo) :
    lo ≤ critT a b R w ∧ critT a b R w ≤ hi ∧ 0 ≤ w := by
  have hw0 : 0 ≤ w := by
    have h3 := loBoundT_nonneg a b R hi; grind
  refine ⟨?_, ?_, hw0⟩
  · have h3 : critT a b R (recSigmaT a b R lo)
        ≤ critT a b R w :=
      critT_anti_le ha hb hR hw0 hw2
    rw [critT_recSigmaT ha hR hlo] at h3
    exact h3
  · by_cases hc : sharpT a b R ≤ hi
    · have h3 := critT_le_sharpT ha hb hR hw0
      grind
    · have h3 : recSigmaT a b R hi ≤ w := by
        rw [loBoundT_eq_rec ha hb hR hhi (by grind)] at hw1
        exact hw1
      have h4 : critT a b R w
          ≤ critT a b R (recSigmaT a b R hi) :=
        critT_anti_le ha hb hR
          ((recSigmaT_nonneg_iff ha hb hR hhi).mpr (by grind)) h3
      rw [critT_recSigmaT ha hR hhi] at h4
      exact h4

theorem interval_span_exact {a b R lo hi : Rat} (ha : 0 < a)
    (hb : 0 < b) (hR : 0 < R) (hlo : 0 < lo) (hhi : 0 < hi)
    (h : hi ≤ sharpT a b R) :
    recSigmaT a b R lo - loBoundT a b R hi
      = 8 * a * (hi - lo) / (27 * R * lo * hi) := by
  rw [loBoundT_eq_rec ha hb hR hhi h]
  have h1 : (27 : Rat) * R * lo ≠ 0 :=
    ne_zero_of_pos (by
      have h2 : 0 < R * lo := Rat.mul_pos hR hlo; grind)
  have h2 : (27 : Rat) * R * hi ≠ 0 :=
    ne_zero_of_pos (by
      have h3 : 0 < R * hi := Rat.mul_pos hR hhi; grind)
  have h3 : (27 : Rat) * R * lo * hi ≠ 0 :=
    ne_zero_of_pos (by
      have h4 : 0 < R * lo := Rat.mul_pos hR hlo
      have h5 : 0 < R * lo * hi := Rat.mul_pos h4 hhi
      grind)
  unfold recSigmaT; grind

theorem interval_readout_bounds {a b R lo hi sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hs : 0 ≤ sigma)
    (hlo : 0 < lo) (h1 : lo ≤ critT a b R sigma)
    (h2 : critT a b R sigma ≤ hi) :
    loBoundT a b R hi ≤ sigma
      ∧ sigma ≤ recSigmaT a b R lo
      ∧ 0 ≤ loBoundT a b R hi
      ∧ (sharpT a b R ≤ hi → loBoundT a b R hi = 0)
      ∧ (hi ≤ sharpT a b R →
          recSigmaT a b R lo - loBoundT a b R hi
            = 8 * a * (hi - lo) / (27 * R * lo * hi))
      ∧ (∀ w : Rat, loBoundT a b R hi ≤ w →
          w ≤ recSigmaT a b R lo →
          lo ≤ critT a b R w ∧ critT a b R w ≤ hi
            ∧ 0 ≤ w) := by
  have hhi : 0 < hi := by
    have h3 := critT_pos ha hb hR hs; grind
  have hbds := interval_sigma_bounds ha hb hR hs hlo h1 h2
  exact ⟨hbds.1, hbds.2, loBoundT_nonneg a b R hi,
    fun h => loBoundT_eq_zero ha hb hR hhi h,
    fun h => interval_span_exact ha hb hR hlo hhi h,
    fun w hw1 hw2 =>
      interval_every_width_attained ha hb hR hlo hhi hw1 hw2⟩

theorem interval_width_bounds {a b R T V slo shi sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hT : 0 < T)
    (hlo : 0 ≤ slo) (h1 : slo ≤ sigma) (h2 : sigma ≤ shi)
    (hV : b + shi < V) :
    critV b slo ≤ critV b sigma
      ∧ critV b sigma ≤ critV b shi
      ∧ critP a b shi ≤ critP a b sigma
      ∧ critP a b sigma ≤ critP a b slo
      ∧ critT a b R shi ≤ critT a b R sigma
      ∧ critT a b R sigma ≤ critT a b R slo
      ∧ margin a b R T shi ≤ margin a b R T sigma
      ∧ margin a b R T sigma ≤ margin a b R T slo
      ∧ pressure a b R T V slo ≤ pressure a b R T V sigma
      ∧ pressure a b R T V sigma ≤ pressure a b R T V shi := by
  have hsig : 0 ≤ sigma := by grind
  have hshi : 0 ≤ shi := by grind
  have hp1 : pressure a b R T V slo
      ≤ pressure a b R T V sigma := by
    by_cases he : slo = sigma
    · subst he; grind
    · have hlt : pressure a b R T V slo
          < pressure a b R T V sigma :=
        pressure_mono_sigma hR hT (by grind) (by grind)
      grind
  have hp2 : pressure a b R T V sigma
      ≤ pressure a b R T V shi := by
    by_cases he : sigma = shi
    · subst he; grind
    · have hlt : pressure a b R T V sigma
          < pressure a b R T V shi :=
        pressure_mono_sigma hR hT (by grind) hV
      grind
  unfold critV margin
  exact ⟨by grind, by grind,
    critP_anti_le ha hb hsig h2, critP_anti_le ha hb hlo h1,
    critT_anti_le ha hb hR hsig h2,
    critT_anti_le ha hb hR hlo h1,
    by have h3 := critT_anti_le ha hb hR hsig h2; grind,
    by have h3 := critT_anti_le ha hb hR hlo h1; grind,
    hp1, hp2⟩

theorem interval_common_width
    {a b R a2 b2 R2 lo1 hi1 lo2 hi2 sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (ha2 : 0 < a2)
    (hb2 : 0 < b2) (hR2 : 0 < R2) (hs : 0 ≤ sigma)
    (hlo1 : 0 < lo1) (h1 : lo1 ≤ critT a b R sigma)
    (h2 : critT a b R sigma ≤ hi1)
    (hlo2 : 0 < lo2) (h3 : lo2 ≤ critT a2 b2 R2 sigma)
    (h4 : critT a2 b2 R2 sigma ≤ hi2) :
    loBoundT a b R hi1 ≤ recSigmaT a2 b2 R2 lo2
      ∧ loBoundT a2 b2 R2 hi2 ≤ recSigmaT a b R lo1
      ∧ loBoundT a b R hi1 ≤ sigma
      ∧ sigma ≤ recSigmaT a b R lo1
      ∧ loBoundT a2 b2 R2 hi2 ≤ sigma
      ∧ sigma ≤ recSigmaT a2 b2 R2 lo2 := by
  have hb1 := interval_sigma_bounds ha hb hR hs hlo1 h1 h2
  have hb2 := interval_sigma_bounds ha2 hb2 hR2 hs hlo2 h3 h4
  exact ⟨by grind, by grind, hb1.1, hb1.2, hb2.1, hb2.2⟩

/-- The intersection of the clipped inverse intervals gives all joint physical widths. -/
theorem common_width_mem_iff
    {a b R a2 b2 R2 lo1 hi1 lo2 hi2 sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (ha2 : 0 < a2)
    (hb2 : 0 < b2) (hR2 : 0 < R2)
    (hlo1 : 0 < lo1) (hhi1 : 0 < hi1) (hlo2 : 0 < lo2) (hhi2 : 0 < hi2) :
    (0 ≤ sigma ∧ lo1 ≤ critT a b R sigma ∧ critT a b R sigma ≤ hi1 ∧
      lo2 ≤ critT a2 b2 R2 sigma ∧ critT a2 b2 R2 sigma ≤ hi2) ↔
    (max (loBoundT a b R hi1) (loBoundT a2 b2 R2 hi2) ≤ sigma ∧
      sigma ≤ min (recSigmaT a b R lo1) (recSigmaT a2 b2 R2 lo2)) := by
  constructor
  · rintro ⟨nonnegative, firstLower, firstUpper, secondLower, secondUpper⟩
    have first := interval_sigma_bounds ha hb hR nonnegative hlo1 firstLower firstUpper
    have second := interval_sigma_bounds ha2 hb2 hR2 nonnegative hlo2 secondLower secondUpper
    grind
  · rintro ⟨lower, upper⟩
    have first := interval_every_width_attained ha hb hR hlo1 hhi1
      (w := sigma) (by grind) (by grind)
    have second := interval_every_width_attained ha2 hb2 hR2 hlo2 hhi2
      (w := sigma) (by grind) (by grind)
    exact ⟨first.2.2, first.1, first.2.1, second.1, second.2.1⟩

/-- Two positive critical-temperature bands admit a common width exactly when their
clipped inverse intervals intersect. -/
theorem common_width_exists_iff
    {a b R a2 b2 R2 lo1 hi1 lo2 hi2 : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (ha2 : 0 < a2)
    (hb2 : 0 < b2) (hR2 : 0 < R2)
    (hlo1 : 0 < lo1) (hhi1 : 0 < hi1) (hlo2 : 0 < lo2) (hhi2 : 0 < hi2) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ lo1 ≤ critT a b R sigma ∧ critT a b R sigma ≤ hi1 ∧
      lo2 ≤ critT a2 b2 R2 sigma ∧ critT a2 b2 R2 sigma ≤ hi2) ↔
    max (loBoundT a b R hi1) (loBoundT a2 b2 R2 hi2) ≤
      min (recSigmaT a b R lo1) (recSigmaT a2 b2 R2 lo2) := by
  constructor
  · rintro ⟨sigma, fit⟩
    obtain ⟨lower, upper⟩ := (common_width_mem_iff ha hb hR ha2 hb2 hR2
      hlo1 hhi1 hlo2 hhi2).mp fit
    exact Rat.le_trans lower upper
  · intro overlap
    exact ⟨_, (common_width_mem_iff ha hb hR ha2 hb2 hR2 hlo1 hhi1 hlo2 hhi2).mpr
      ⟨Rat.le_refl, overlap⟩⟩

theorem interval_disjoint_falsifies
    {a b R a2 b2 R2 lo1 hi1 lo2 hi2 : Rat}
    (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (ha2 : 0 < a2)
    (hb2 : 0 < b2) (hR2 : 0 < R2) (hlo1 : 0 < lo1)
    (hlo2 : 0 < lo2)
    (hdis : recSigmaT a b R lo1 < loBoundT a2 b2 R2 hi2) :
    ∀ sigma : Rat, 0 ≤ sigma →
      ¬ (lo1 ≤ critT a b R sigma ∧ critT a b R sigma ≤ hi1
        ∧ lo2 ≤ critT a2 b2 R2 sigma
        ∧ critT a2 b2 R2 sigma ≤ hi2) := by
  intro sigma hs h
  have hb1 := interval_sigma_bounds ha hb hR hs hlo1 h.1 h.2.1
  have hb2 := interval_sigma_bounds ha2 hb2 hR2 hs hlo2
    h.2.2.1 h.2.2.2
  grind
