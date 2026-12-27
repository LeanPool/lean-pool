/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RayleighTaylorInterface.Basic

/-! # Rayleigh-Taylor interface: regimes and scaling

Zero width is exactly sharp, width equal to scale
halves the drive, equal densities give exactly
the tension term, stable stratification stays
stable at every width, and the large-width drive
is bounded by sharp times scale over width. Joint
density scaling leaves the Atwood number
invariant, joint scale-width scaling leaves
softening and drive invariant, gravity scaling is
linear, and wavenumber scaling is exact.
Candidate only, no added numbers, declared inputs
only. Greg D. Partin C19 credited distinctly in
the card and formalization, not a coauthor, no
C19 result used.
-/

namespace LeanPool.RayleighTaylorInterface

public section

theorem buoy_zero_width {h l g H : Rat}
    (hH : 0 < H) :
    buoy h l g H 0 = sharpBuoy h l g := by
  rw [buoy_eq_sharp_mul_soft, soft_zero hH]
  grind

theorem growthSq_zero_width {h l g T H k : Rat}
    (hH : 0 < H) :
    growthSq h l g T H 0 k = sharpGrowthSq h l g T k := by
  rw [growthSq_def, sharpGrowthSq_def,
    buoy_zero_width hH]

theorem buoy_half_width {h l g H : Rat}
    (hH : 0 < H) :
    buoy h l g H H = sharpBuoy h l g / 2 := by
  rw [buoy_eq_sharp_mul_soft, soft_self hH]
  grind

theorem buoy_large_bound {h l g H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) :
    buoy h l g H sigma
      < sharpBuoy h l g * H / sigma := by
  have hsharp := sharpBuoy_pos_of_lt hh hl hlt hg
  have key := Rat.mul_lt_mul_of_pos_left
    (soft_large_bound hH hs) hsharp
  rw [buoy_eq_sharp_mul_soft]
  have hne : sigma ≠ 0 := by grind
  grind

theorem width_regimes
    {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 ≤ T) (hH : 0 < H)
    (hs : 0 < sigma) (hk : 0 < k) :
    buoy h l g H 0 = sharpBuoy h l g
      ∧ growthSq h l g T H 0 k
        = sharpGrowthSq h l g T k
      ∧ buoy h l g H H = sharpBuoy h l g / 2
      ∧ buoy h l g H sigma
          < sharpBuoy h l g * H / sigma
      ∧ growthSq h h g T H sigma k = -T * k * k * k
      ∧ growthSq l h g T H sigma k < 0 := by
  refine ⟨buoy_zero_width hH, growthSq_zero_width hH,
    buoy_half_width hH,
    buoy_large_bound hh hl hlt hg hH hs,
    growthSq_zero_equal_densities hh hg hH hs hk, ?_⟩
  exact growthSq_neg_stable_stratification
    hl hh hlt hg hT hH hs hk

theorem scaling_regimes
    {c h l g T H sigma k : Rat}
    (hc : 0 < c) (hh : 0 < h) (hl : 0 < l)
    (_hlt : l < h) (_hg : 0 < g)
    (hH : 0 < H) (hs : 0 < sigma) (_hk : 0 < k) :
    atwood (c * h) (c * l) = atwood h l
      ∧ soft (c * H) (c * sigma) = soft H sigma
      ∧ buoy h l g (c * H) (c * sigma)
        = buoy h l g H sigma
      ∧ buoy (c * h) (c * l) g H sigma
        = buoy h l g H sigma
      ∧ buoy h l (c * g) H sigma
        = c * buoy h l g H sigma
      ∧ growthSq h l g T H sigma (c * k)
        = c * (buoy h l g H sigma * k)
          - T * (c * k) * (c * k) * (c * k) := by
  refine ⟨atwood_scale hc hh hl, soft_scale hc hH hs,
    ?_, ?_, ?_, ?_⟩
  · rw [buoy_eq_sharp_mul_soft, buoy_eq_sharp_mul_soft,
      soft_scale hc hH hs]
  · rw [buoy_def, buoy_def, atwoodEff_def, atwoodEff_def,
      atwood_scale hc hh hl]
  · rw [buoy_def, buoy_def]
    grind
  · rw [growthSq_def]
    grind
