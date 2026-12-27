/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RayleighTaylorInterface.Basic
public import LeanPool.RayleighTaylorInterface.Interval

/-! # Rayleigh-Taylor interface: obstructions and kill criteria

A single buoyancy readout cannot return the
width across systems: joint scaling of scale and
width leaves the readout unchanged at a different
width. A single growth readout cannot return the
width either: a different tension compensates a
different width at one wavenumber. Two
wavenumbers recover drive and tension and predict
every third readout exactly; mismatch kills, no
refit. Candidate only, no added numbers, declared
inputs only. Greg D. Partin C19 credited
distinctly in the card and formalization, not a
coauthor, no C19 result used.
-/

namespace LeanPool.RayleighTaylorInterface

public section

theorem degeneracy_obstruction
    {h l g H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk : 0 < k) :
    (buoy h l g (2 * H) (2 * sigma)
        = buoy h l g H sigma
      ∧ (2 : Rat) * sigma ≠ sigma)
      ∧ (¬ ∃ F : Rat -> Rat,
          ∀ H2 s2 : Rat, 0 < H2 → 0 < s2
            → F (buoy h l g H2 s2) = s2)
      ∧ (∃ T1 T2 s2 : Rat, 0 < s2 ∧ s2 ≠ sigma
          ∧ growthSq h l g T1 H sigma k
            = growthSq h l g T2 H s2 k) := by
  refine ⟨⟨?_, by grind⟩, ?_, ?_⟩
  · rw [buoy_eq_sharp_mul_soft, buoy_eq_sharp_mul_soft,
      soft_scale (by grind : (0 : Rat) < 2) hH hs]
  · intro hF
    obtain ⟨F, hF⟩ := hF
    have h1 := hF H sigma hH hs
    have h2 := hF (2 * H) (2 * sigma)
      (by grind) (by grind)
    have hbuoy : buoy h l g (2 * H) (2 * sigma)
        = buoy h l g H sigma := by
      rw [buoy_eq_sharp_mul_soft, buoy_eq_sharp_mul_soft,
        soft_scale (by grind : (0 : Rat) < 2) hH hs]
    rw [hbuoy] at h2
    grind
  · refine ⟨0,
      (buoy h l g H (2 * sigma) * k
        - buoy h l g H sigma * k) / (k * k * k),
      2 * sigma, by grind, by grind, ?_⟩
    have hne : k * k * k ≠ 0 := by
      apply mul_ne_zero_of_ne _ (by grind)
      exact mul_ne_zero_of_ne (by grind) (by grind)
    rw [growthSq_def, growthSq_def]
    grind

theorem three_wavenumber_closure
    {h l g T H sigma k1 k2 k3 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) :
    growthSq h l g T H sigma k3
      = buoyRec (growthSq h l g T H sigma k1) k1
          (growthSq h l g T H sigma k2) k2 * k3
        - tensionRec (growthSq h l g T H sigma k1) k1
            (growthSq h l g T H sigma k2) k2
          * k3 * k3 * k3 := by
  rw [buoyRec_correct hh hl hlt hg hH hs hk1 hk2 hne,
    tensionRec_correct hh hl hlt hg hH hs hk1 hk2 hne,
    growthSq_def]

theorem falsification_kill_criteria
    {h l g T H sigma k k1 k2 k3 G1 G2 G3 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) :
    (sharpGrowthSq h l g T k
        ≤ growthSq h l g T H sigma k → False)
      ∧ (0 ≤ growthSq l h g T H sigma k → False)
      ∧ (G3 ≠ buoyRec G1 k1 G2 k2 * k3
            - tensionRec G1 k1 G2 k2 * k3 * k3 * k3
          → ¬ (G1 = growthSq h l g T H sigma k1
              ∧ G2 = growthSq h l g T H sigma k2
              ∧ G3 = growthSq h l g T H sigma k3))
      ∧ (growthSq h l g T H sigma k < 0
          → H * (sharpBuoy h l g / (T * k * k) - 1)
            < sigma) := by
  refine ⟨fun hge => ?_, fun hge => ?_, fun hmis hcon => ?_,
    fun hneg =>
      (growthSq_neg_iff_width_gt hh hl hlt hg hT
        hH hs hk).mp hneg⟩
  · have hlt2 : growthSq h l g T H sigma k
        < sharpGrowthSq h l g T k :=
      growthSq_lt_sharp hh hl hlt hg hH hs hk
    grind
  · have hneg : growthSq l h g T H sigma k < 0 :=
      growthSq_neg_stable_stratification
        hl hh hlt hg (by grind) hH hs hk
    grind
  · obtain ⟨hG1, hG2, hG3⟩ := hcon
    apply hmis
    rw [hG1, hG2, hG3]
    exact three_wavenumber_closure hh hl hlt hg hH hs
      hk1 hk2 hne

theorem capstone_rayleigh_taylor_interface
    {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) :
    mixHeavy h l H sigma + mixLight h l H sigma
        = h + l
      ∧ atwood (mixHeavy h l H sigma)
          (mixLight h l H sigma)
        = atwood h l * soft H sigma
      ∧ buoy h l g H sigma
        = sharpBuoy h l g * soft H sigma
      ∧ buoy h l g H sigma < sharpBuoy h l g
      ∧ (growthSq h l g T H sigma k < 0
          ↔ H * (sharpBuoy h l g / (T * k * k) - 1)
            < sigma)
      ∧ 0 < growthSq h l g 0 H sigma k
      ∧ growthSq l h g T H sigma k < 0
      ∧ recoveredWidth (sharpBuoy h l g) H
          (buoy h l g H sigma)
        = sigma := by
  refine ⟨mix_sum hH hs, ?_,
    buoy_eq_sharp_mul_soft h l g H sigma,
    buoy_lt_sharp hh hl hlt hg hH hs,
    growthSq_neg_iff_width_gt hh hl hlt hg hT hH hs hk,
    growthSq_pos_no_tension hh hl hlt hg hH hs hk,
    growthSq_neg_stable_stratification
      hl hh hlt hg (by grind) hH hs hk,
    recoveredWidth_buoy hh hl hlt hg hH hs⟩
  rw [atwoodEff_eq_mixed hh hl hH hs, atwoodEff_def]
