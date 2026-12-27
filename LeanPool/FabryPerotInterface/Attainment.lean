/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.FabryPerotInterface.Basic

/-! # Fabry-Perot interface: attainment

Every tolerance is attained: wide width drives the
trough and contrast down to any tolerance of the
pinned peak, narrow width drives the effective
coefficient to any tolerance of sharp, and the
half-maximum load exceeds any bound. Exact finite
arrival is obstructed: the trough never reaches
the peak, contrast and effective coefficient never
reach zero, and sharp transmission at positive
phase load is attained exactly at zero width.
Driven trough, contrast, half-maximum, and margin
targets are attained uniquely inside their true
feasible ranges. Candidate model only. No added
numbers: targets and tolerance are declared
inputs.
-/

namespace LeanPool.FabryPerotInterface

public section

theorem one_sub_trough {F H sigma : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    1 - trough F H sigma
      = effF F H sigma / (1 + effF F H sigma) := by
  rw [trough_eq]
  have he := effF_pos hF hH hs
  have e : (1 + effF F H sigma) ≠ 0 := by grind
  grind

theorem effF_gap {F H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    F - effF F H sigma = F * sigma / (H + sigma) := by
  unfold effF
  have e : (H + sigma) ≠ 0 := by grind
  grind

theorem contrast_inj_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : contrast F H a = contrast F H b) : a = b := by
  by_cases hab : a < b
  · have hlt := contrast_strictAnti_sigma hF hH ha hab
    grind
  · by_cases hba : b < a
    · have hlt := contrast_strictAnti_sigma hF hH hb hba
      grind
    · grind

theorem halfS_inj_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : halfS F H a = halfS F H b) : a = b := by
  by_cases hab : a < b
  · have hlt := halfS_strictMono_sigma hF hH ha hab
    grind
  · by_cases hba : b < a
    · have hlt := halfS_strictMono_sigma hF hH hb hba
      grind
    · grind

theorem tolerance_attainment {F H eps bound : Rat}
    (hF : 0 < F) (hH : 0 < H) (heps : 0 < eps) :
    (∃ sigma : Rat, 0 ≤ sigma
        ∧ 1 - trough F H sigma < eps
        ∧ contrast F H sigma < eps)
      ∧ (∃ sigma : Rat, 0 < sigma
          ∧ F - effF F H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ bound < halfS F H sigma) := by
  have hFH := Rat.mul_pos hF hH
  refine ⟨⟨H * F / eps, ?_, ?_, ?_⟩,
    ⟨eps * H / (2 * F), ?_, ?_⟩,
    ⟨((bound + 1) ^ 2 + 1) * F * H, ?_, ?_⟩⟩
  · have hpos := div_pos_of_pos hFH heps; grind
  · have hsig : 0 ≤ H * F / eps :=
      (by have hpos := div_pos_of_pos hFH heps; grind)
    have heff : effF F H (H * F / eps) < eps := by
      unfold effF
      have hden : (0 : Rat) < H + H * F / eps := by grind
      rw [Rat.div_lt_iff hden]
      have e : eps ≠ 0 := by grind
      have h1 := Rat.mul_pos heps hH
      have e2 : eps * (H * F / eps) = H * F := by grind
      grind
    rw [one_sub_trough hF hH hsig]
    have he := effF_pos hF hH hsig
    have hlt : effF F H (H * F / eps)
        / (1 + effF F H (H * F / eps))
        < effF F H (H * F / eps) := by
      rw [Rat.div_lt_iff (by grind : (0 : Rat)
        < 1 + effF F H (H * F / eps))]
      have h1 := Rat.mul_pos he he
      grind
    grind
  · have hsig : 0 ≤ H * F / eps :=
      (by have hpos := div_pos_of_pos hFH heps; grind)
    have heff : effF F H (H * F / eps) < eps := by
      unfold effF
      have hden : (0 : Rat) < H + H * F / eps := by grind
      rw [Rat.div_lt_iff hden]
      have e : eps ≠ 0 := by grind
      have h1 := Rat.mul_pos heps hH
      have e2 : eps * (H * F / eps) = H * F := by grind
      grind
    unfold contrast
    have he := effF_pos hF hH hsig
    have hlt : effF F H (H * F / eps)
        / (2 + effF F H (H * F / eps))
        < effF F H (H * F / eps) := by
      rw [Rat.div_lt_iff (by grind : (0 : Rat)
        < 2 + effF F H (H * F / eps))]
      have h1 := Rat.mul_pos he he
      grind
    grind
  · apply div_pos_of_pos _ (by grind)
    exact Rat.mul_pos heps hH
  · have hsig : 0 < eps * H / (2 * F) :=
      div_pos_of_pos (Rat.mul_pos heps hH) (by grind)
    rw [effF_gap hH (show (0 : Rat) ≤ eps * H / (2 * F) by grind)]
    have hden : (0 : Rat) < H + eps * H / (2 * F) := by
      grind
    rw [Rat.div_lt_iff hden]
    have e1 : F ≠ 0 := by grind
    have h1 := Rat.mul_pos heps hH
    have h2 : F * (eps * H / (2 * F)) = eps * H / 2 := by
      grind
    rw [h2]
    have h3 : eps * (H + eps * H / (2 * F))
        = eps * H + eps * (eps * H / (2 * F)) := by grind
    have h4 : 0 < eps * (eps * H / (2 * F)) :=
      Rat.mul_pos heps hsig
    grind
  · have hsq := sq_nonneg (bound + 1)
    have h1 := Rat.mul_nonneg
      (show (0 : Rat) ≤ (bound + 1) ^ 2 + 1 by grind)
      (show (0 : Rat) ≤ F * H by grind)
    grind
  · have hsig : 0 ≤ ((bound + 1) ^ 2 + 1) * F * H := by
      have hsq := sq_nonneg (bound + 1)
      have h1 := Rat.mul_nonneg
        (show (0 : Rat) ≤ (bound + 1) ^ 2 + 1 by grind)
        (show (0 : Rat) ≤ F * H by grind)
      grind
    rw [halfS_eq hF hH hsig]
    rw [Rat.lt_div_iff hFH]
    have hsq := sq_nonneg bound
    have h1 : bound * (F * H)
        < ((bound + 1) ^ 2 + 1) * (F * H) := by
      have h2 := Rat.mul_pos hFH
        (show (0 : Rat)
          < ((bound + 1) ^ 2 + 1) - bound by
          have h3 := sq_nonneg (bound + 1)
          have e : (bound + 1) ^ 2
              = bound ^ 2 + 2 * bound + 1 := by grind
          grind)
      grind
    grind

theorem finite_arrival_obstruction {F H sigma s : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hv : 0 < s) :
    trough F H sigma < 1
      ∧ transmit F H sigma s < 1
      ∧ transmit F H sigma 0 = 1
      ∧ 0 < contrast F H sigma
      ∧ 0 < effF F H sigma
      ∧ (transmit F H sigma s = sharpTrans F s
          ↔ sigma = 0)
      ∧ (trough F H sigma = trough F H 0 ↔ sigma = 0)
      ∧ (contrast F H sigma = contrast F H 0
          ↔ sigma = 0) := by
  refine ⟨trough_lt_one hF hH hs,
    (transmit_lt_one_iff hF hH hs (show (0 : Rat) ≤ s by grind)).mpr hv,
    transmit_peak, contrast_pos hF hH hs,
    effF_pos hF hH hs, ?_, ?_, ?_⟩
  · have h := transmit_eq_sharp_iff hF hH hs (show (0 : Rat) ≤ s by grind)
    constructor
    · intro heq
      rcases h.mp heq with h0 | h0
      · exact h0
      · grind
    · intro h0; exact h.mpr (Or.inl h0)
  · constructor
    · intro heq
      have h1 : recSigma F H 1 (trough F H sigma)
          = recSigma F H 1 (trough F H 0) := by rw [heq]
      rw [recSigma_trough hF hH hs,
        recSigma_trough hF hH (by grind)] at h1
      exact h1
    · intro h0; rw [h0]
  · constructor
    · intro heq
      exact contrast_inj_sigma hF hH hs (by grind) heq
    · intro h0; rw [h0]

theorem contrast_target_lt_one {F c : Rat} (hF : 0 < F)
    (hc1 : c ≤ F / (2 + F)) : c < 1 := by
  have h1 : F / (2 + F) < 1 := by
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < 2 + F)]
    grind
  grind

theorem contrast_witness_nonneg {F H c : Rat}
    (hF : 0 < F) (hH : 0 < H) (hc0 : 0 < c)
    (hc1 : c ≤ F / (2 + F)) :
    0 ≤ H * (F * (1 - c) / (2 * c) - 1) := by
  have hcF : c * (2 + F) ≤ F := by
    have h1 := (le_div_iff_of_pos
      (by grind : (0 : Rat) < 2 + F)).mp hc1
    grind
  have h2 : 1 ≤ F * (1 - c) / (2 * c) := by
    rw [le_div_iff_of_pos (by grind : (0 : Rat) < 2 * c)]
    grind
  have h3 := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
    (show (0 : Rat) ≤ F * (1 - c) / (2 * c) - 1 by grind)
  grind

theorem effF_contrast_witness {F H c : Rat}
    (hF : 0 < F) (hH : 0 < H) (hc0 : 0 < c)
    (hc1 : c ≤ F / (2 + F)) :
    effF F H (H * (F * (1 - c) / (2 * c) - 1))
      = 2 * c / (1 - c) := by
  have hc2 := contrast_target_lt_one hF hc1
  unfold effF
  have e1 : c ≠ 0 := by grind
  have e2 : (1 - c) ≠ 0 := by grind
  have e3 : (H + H * (F * (1 - c) / (2 * c) - 1)) ≠ 0 := by
    have hpos : 0 < H * (F * (1 - c) / (2 * c)) := by
      apply Rat.mul_pos hH
      apply div_pos_of_pos _ (by grind)
      exact Rat.mul_pos hF (by grind)
    grind
  grind

theorem contrast_witness {F H c : Rat} (hF : 0 < F)
    (hH : 0 < H) (hc0 : 0 < c) (hc1 : c ≤ F / (2 + F)) :
    contrast F H (H * (F * (1 - c) / (2 * c) - 1)) = c := by
  have hc2 := contrast_target_lt_one hF hc1
  unfold contrast
  rw [effF_contrast_witness hF hH hc0 hc1]
  have e2 : (1 - c) ≠ 0 := by grind
  have e3 : (2 + 2 * c / (1 - c)) ≠ 0 := by
    have hpos : 0 < 2 * c / (1 - c) :=
      div_pos_of_pos (by grind) (by grind)
    grind
  grind

theorem halfS_witness_nonneg {F H u : Rat} (hF : 0 < F)
    (hH : 0 < H) (hu : 1 / F ≤ u) : 0 ≤ u * F * H - H := by
  have h1 : 1 ≤ u * F := by
    have h2 := (div_le_iff_of_pos hF).mp hu
    grind
  have h3 := Rat.mul_nonneg
    (show (0 : Rat) ≤ u * F - 1 by grind)
    (show (0 : Rat) ≤ H by grind)
  grind

theorem halfS_witness {F H u : Rat} (hF : 0 < F)
    (hH : 0 < H) (hu : 1 / F ≤ u) :
    halfS F H (u * F * H - H) = u := by
  rw [halfS_eq hF hH (halfS_witness_nonneg hF hH hu)]
  have e1 : F * H ≠ 0 := by
    have := Rat.mul_pos hF hH; grind
  grind

theorem margin_witness_nonneg {F H m : Rat} (_hF : 0 < F)
    (hH : 0 < H) (hm0 : -1 < m) (hm1 : m ≤ F - 1) :
    0 ≤ H * (F / (m + 1) - 1) := by
  have h2 : 1 ≤ F / (m + 1) := by
    rw [le_div_iff_of_pos (by grind : (0 : Rat) < m + 1)]
    grind
  have h3 := Rat.mul_nonneg (show (0 : Rat) ≤ H by grind)
    (show (0 : Rat) ≤ F / (m + 1) - 1 by grind)
  grind

theorem effF_margin_witness {F H m : Rat} (hF : 0 < F)
    (hH : 0 < H) (hm0 : -1 < m) :
    effF F H (H * (F / (m + 1) - 1)) = m + 1 := by
  unfold effF
  have e1 : (m + 1) ≠ 0 := by grind
  have e2 : (H + H * (F / (m + 1) - 1)) ≠ 0 := by
    have hpos : 0 < H * (F / (m + 1)) :=
      Rat.mul_pos hH (div_pos_of_pos hF (by grind))
    grind
  grind

theorem driven_attainment {F H t c u m : Rat}
    (hF : 0 < F) (hH : 0 < H)
    (ht0 : 0 < t) (ht1 : t < 1) (htfeas : 1 / (1 + F) ≤ t)
    (hc0 : 0 < c) (hc1 : c ≤ F / (2 + F))
    (hu : 1 / F ≤ u) (hm0 : -1 < m) (hm1 : m ≤ F - 1) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ trough F H sigma = t
        ∧ ∀ b : Rat, 0 ≤ b → trough F H b = t → b = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ contrast F H sigma = c
          ∧ ∀ b : Rat, 0 ≤ b → contrast F H b = c
            → b = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ halfS F H sigma = u
          ∧ ∀ b : Rat, 0 ≤ b → halfS F H b = u → b = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ halfMargin F H sigma = m
          ∧ ∀ b : Rat, 0 ≤ b → halfMargin F H b = m
            → b = sigma) := by
  refine ⟨⟨recSigma F H 1 t, ?_,
      trough_recSigma hF hH ht0 ht1, ?_⟩,
    ⟨H * (F * (1 - c) / (2 * c) - 1),
      contrast_witness_nonneg hF hH hc0 hc1,
      contrast_witness hF hH hc0 hc1, ?_⟩,
    ⟨u * F * H - H, halfS_witness_nonneg hF hH hu,
      halfS_witness hF hH hu, ?_⟩,
    ⟨H * (F / (m + 1) - 1),
      margin_witness_nonneg hF hH hm0 hm1, ?_, ?_⟩⟩
  · have hsharp : sharpTrans F 1 = 1 / (1 + F) := by
      unfold sharpTrans airy; grind
    exact (recSigma_nonneg_iff hF hH (by grind) ht0 ht1).mpr
      (by rw [hsharp]; exact htfeas)
  · intro b hb heq
    have h1 : recSigma F H 1 (trough F H b)
        = recSigma F H 1 t := by rw [heq]
    rw [recSigma_trough hF hH hb] at h1
    exact h1
  · intro b hb heq
    have heq2 : contrast F H b
        = contrast F H (H * (F * (1 - c) / (2 * c) - 1)) := by
      rw [heq, contrast_witness hF hH hc0 hc1]
    exact contrast_inj_sigma hF hH hb
      (contrast_witness_nonneg hF hH hc0 hc1) heq2
  · intro b hb heq
    have heq2 : halfS F H b = halfS F H (u * F * H - H) := by
      rw [heq, halfS_witness hF hH hu]
    exact halfS_inj_sigma hF hH hb
      (halfS_witness_nonneg hF hH hu) heq2
  · unfold halfMargin
    rw [effF_margin_witness hF hH hm0]; grind
  · intro b hb heq
    have heq2 : effF F H b
        = effF F H (H * (F / (m + 1) - 1)) := by
      unfold halfMargin at heq
      rw [effF_margin_witness hF hH hm0]
      grind
    exact effF_inj_sigma hF hH hb
      (margin_witness_nonneg hF hH hm0 hm1) heq2
