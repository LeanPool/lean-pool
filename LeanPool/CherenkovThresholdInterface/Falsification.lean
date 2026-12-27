/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.CherenkovThresholdInterface.Basic
public import LeanPool.CherenkovThresholdInterface.Interval
public import LeanPool.CherenkovThresholdInterface.Evolution
public import LeanPool.CherenkovThresholdInterface.Attainment
public import LeanPool.CherenkovThresholdInterface.Regimes

/-! # Cherenkov threshold interface: falsification

Joint scaling preserves threshold, load, and the algebraic cone and signed
yield diagnostics across systems, so one such readout cannot determine width.
The capstone distinguishes the strict radiation regime from the threshold
and dark regimes. The latter have zero emitted yield and no emission cone.
-/

namespace LeanPool.CherenkovThresholdInterface

public section
theorem thresh_double_scale {H sigma e : Rat} :
    thresh (2 * H) (2 * sigma) e = thresh H sigma e :=
  thresh_scale (by grind)

theorem load_double_scale {H sigma e beta : Rat} :
    load (2 * H) (2 * sigma) e beta
      = load H sigma e beta :=
  load_scale (by grind)

theorem coneSq_double_scale {H sigma e beta : Rat} :
    coneSq (2 * H) (2 * sigma) e beta
      = coneSq H sigma e beta :=
  coneSq_scale (by grind)

theorem yieldF_double_scale {H sigma e beta : Rat} :
    yieldF (2 * H) (2 * sigma) e beta
      = yieldF H sigma e beta :=
  yieldF_scale (by grind)

theorem margin_double_scale {H sigma e beta : Rat} :
    margin (2 * H) (2 * sigma) e beta
      = margin H sigma e beta :=
  margin_scale (by grind)


/-! ## Main results -/

theorem degeneracy_obstruction {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta) :
    (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (thresh H'
      s' e) = s')
    ∧ (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (load H'
      s' e beta) = s')
    ∧ (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (coneSq H'
      s' e beta) = s')
    ∧ (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (yieldF H'
      s' e beta) = s')
    ∧ thresh (2 * H) (2 * sigma) e = thresh H sigma e
    ∧ load (2 * H) (2 * sigma) e beta = load H sigma e beta
    ∧ coneSq (2 * H) (2 * sigma) e beta = coneSq H sigma e beta
    ∧ yieldF (2 * H) (2 * sigma) e beta = yieldF H sigma e beta
    ∧ 0 < thresh H sigma e
    ∧ 0 < load H sigma e beta := by
  refine ⟨?_, ?_, ?_, ?_, thresh_double_scale,
    load_double_scale, coneSq_double_scale,
    yieldF_double_scale, thresh_pos hH (by grind) he,
    load_pos hH (by grind) he hb⟩
  · intro hcon
    obtain ⟨f, hf⟩ := hcon
    have e1 := hf H sigma hH hs
    have e2 := hf (2 * H) (2 * sigma) (by grind) (by grind)
    rw [thresh_double_scale] at e2
    grind
  · intro hcon
    obtain ⟨f, hf⟩ := hcon
    have e1 := hf H sigma hH hs
    have e2 := hf (2 * H) (2 * sigma) (by grind) (by grind)
    rw [load_double_scale] at e2
    grind
  · intro hcon
    obtain ⟨f, hf⟩ := hcon
    have e1 := hf H sigma hH hs
    have e2 := hf (2 * H) (2 * sigma) (by grind) (by grind)
    rw [coneSq_double_scale] at e2
    grind
  · intro hcon
    obtain ⟨f, hf⟩ := hcon
    have e1 := hf H sigma hH hs
    have e2 := hf (2 * H) (2 * sigma) (by grind) (by grind)
    rw [yieldF_double_scale] at e2
    grind

theorem falsification_kill_criteria {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta) :
    (∀ c y : Rat, c + y ≠ 1 → ¬ ∃ H' s' e' b' : Rat, 0 < H'
    ∧ 0 < s'
    ∧ 0 < e'
    ∧ 0 < b'
    ∧ coneSq H' s' e' b' = c
    ∧ yieldF H' s' e' b' = y)
    ∧ (∀ L y : Rat, L ≤ 1 → 0 < y → ¬ ∃ H' s' e' b' : Rat, 0 < H'
    ∧ 0 < s'
    ∧ 0 < e'
    ∧ 0 < b'
    ∧ load H' s' e' b' = L
    ∧ yieldF H' s' e' b' = y)
    ∧ (∀ t : Rat, 1 ≤ t → ¬ ∃ H' s' e' : Rat, 0 < H'
    ∧ 0 < s'
    ∧ 0 < e'
    ∧ thresh H' s' e' = t)
    ∧ (∀ t : Rat, t ≤ sharpThresh e → ¬ ∃ s' : Rat, 0 < s'
    ∧ thresh H s' e = t)
    ∧ (∀ t : Rat, recWidth H e t ≠ sigma → thresh H sigma e ≠ t)
    ∧ (∀ L : Rat, recWidthLoad H e beta L ≠ sigma → load H sigma e beta
      ≠ L)
    ∧ (load H sigma e beta ≤ 1 → yieldF H sigma e beta ≤ 0)
    ∧ (beta ≤ thresh H sigma e → load H sigma e beta ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c y hcy hcon
    obtain ⟨H', s', e', b', hH', hs', he', hb', hc, hy⟩ :=
      hcon
    apply hcy
    rw [← hc, ← hy]
    exact coneSq_add_yieldF
  · intro L y hL hy hcon
    obtain ⟨H', s', e', b', hH', hs', he', hb', hload,
      hyield⟩ := hcon
    have hpos : 0 < yieldF H' s' e' b' := by
      rw [hyield]; exact hy
    have hgt := (yieldF_pos_iff_load hH' (by grind) he'
      hb').mp hpos
    rw [hload] at hgt
    grind
  · intro t ht hcon
    obtain ⟨H', s', e', hH', hs', he', hthresh⟩ := hcon
    have hlt : thresh H' s' e' < 1 :=
      thresh_lt_one hH' (by grind) he'
    rw [hthresh] at hlt
    grind
  · intro t ht hcon
    obtain ⟨s', hs', hthresh⟩ := hcon
    have hgt := sharpThresh_lt_thresh hH hs' he
    rw [hthresh] at hgt
    grind
  · intro t hrec hthresh
    apply hrec
    rw [← hthresh]
    exact recWidth_thresh hH hs he
  · intro L hrec hload
    apply hrec
    rw [← hload]
    exact recWidthLoad_load hH hs he hb
  · intro hload
    by_cases hy : 0 < yieldF H sigma e beta
    · have hgt := (yieldF_pos_iff_load hH (by grind) he
        hb).mp hy
      grind
    · grind
  · intro hbeta
    by_cases hload : 1 < load H sigma e beta
    · have hlt := (load_gt_one_iff_thresh_lt_beta hH
        (by grind) he hb).mp hload
      grind
    · grind

theorem capstone_cherenkov_threshold_interface {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    0 < soft H sigma
    ∧ soft H sigma < 1
    ∧ soft H sigma + hesitance H sigma = 1
    ∧ 0 < excess H sigma e
    ∧ excess H sigma e < e
    ∧ sharpThresh e < thresh H sigma e
    ∧ thresh H sigma e < 1
    ∧ beta < load H sigma e beta
    ∧ load H sigma e beta < sharpLoad e beta
    ∧ sharpConeSq e beta < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < sharpYield e beta
    ∧ coneSq H sigma e beta + yieldF H sigma e beta = 1
    ∧ (sigma < critWidth H e beta ↔ 1 < load H sigma e beta)
    ∧ (critWidth H e beta < sigma ↔ load H sigma e beta < 1)
    ∧ (critWidth H e beta < sigma → 1 < sharpLoad e beta → yieldF H
      sigma e beta < 0
    ∧ 0 < sharpYield e beta
    ∧ emittedYield H sigma e beta = 0
    ∧ emittedConeSq H sigma e beta = none
    ∧ 0 < emittedYield H 0 e beta)
    ∧ recWidth H e (thresh H sigma e) = sigma
    ∧ recWidthLoad H e beta (load H sigma e beta) = sigma
    ∧ (0 < yieldF H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ margin H sigma e beta < sharpMargin e beta
    ∧ (load H sigma e beta ≤ 1 →
      emittedYield H sigma e beta = 0 ∧ emittedConeSq H sigma e beta = none)
    ∧ (1 < load H sigma e beta →
      emittedYield H sigma e beta = yieldF H sigma e beta ∧
      emittedConeSq H sigma e beta = some (coneSq H sigma e beta)) := by
  refine ⟨soft_pos hH (by grind), soft_lt_one hH hs,
    soft_add_hesitance hH (by grind),
    excess_pos hH (by grind) he, excess_lt_e hH hs he,
    sharpThresh_lt_thresh hH hs he,
    thresh_lt_one hH (by grind) he,
    beta_lt_load hH (by grind) he hb,
    load_lt_sharpLoad hH hs he hb,
    sharpConeSq_lt_coneSq hH hs he hb,
    yieldF_lt_sharpYield hH hs he hb,
    coneSq_add_yieldF,
    sigma_lt_critWidth_iff_load hH hs he hb hb1,
    critWidth_lt_sigma_iff_load hH hs he hb hb1, ?_,
    recWidth_thresh hH hs he,
    recWidthLoad_load hH hs he hb,
    yieldF_pos_iff_load hH (by grind) he hb,
    margin_lt_sharpMargin hH hs he hb,
    emitted_readouts_of_dark,
    emitted_readouts_of_emission⟩
  intro hcrit hsharp
  have hload := (critWidth_lt_sigma_iff_load hH hs he hb hb1).mp hcrit
  have dark := emitted_readouts_of_dark (by grind : load H sigma e beta ≤ 1)
  have sharpEmits : 1 < load H 0 e beta := by
    rw [load_zero hH]
    exact hsharp
  have sharpDiagnostic := (yieldF_pos_iff_load hH (by grind) he hb).mpr sharpEmits
  rw [yieldF_zero hH] at sharpDiagnostic
  exact ⟨(yieldF_neg_iff_load hH (by grind) he hb).mpr hload, sharpDiagnostic,
    dark.1, dark.2, (emittedYield_pos_iff_load hH (by grind) he hb).mpr sharpEmits⟩

