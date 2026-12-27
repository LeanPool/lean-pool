/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.StringModes.Basic
public import LeanPool.StringModes.Energy
public import LeanPool.StringModes.Falsification
public import LeanPool.StringModes.RealModes
public import LeanPool.StringModes.Spectrum
public import LeanPool.StringModes.Stability
public import LeanPool.StringModes.Tension

namespace LeanPool.StringModes

challenge_pair

theorem modeFreq_spacing_challenge :
    ∀ (w c L n : Rat),
      modeFreq w c L (n + 1) - modeFreq w c L n = gap w c L := modeFreq_spacing

theorem modeFreq_ratio_challenge :
    ∀ {w c L n : Rat}, 0 < w → 0 < c → 0 < L →
      modeFreq w c L n / modeFreq w c L 1 = n := modeFreq_ratio

theorem modeMassSq_pos_challenge :
    ∀ {h w c L n : Rat}, 0 < h → 0 < w → 0 < c →
      0 < L → 0 < n →
      0 < modeMass h w c L n * modeMass h w c L n := modeMassSq_pos

theorem gap_ne_of_length_ne_challenge :
    ∀ {w c L₁ L₂ : Rat}, 0 < w → 0 < c → 0 < L₁ →
      0 < L₂ → L₁ ≠ L₂ → gap w c L₁ ≠ gap w c L₂ := gap_ne_of_length_ne

theorem three_point_discrimination_challenge :
    ∀ {h w c L s n : Rat}, 0 < h → 0 < w → 0 < c →
      0 < L →
      modeMass h w c L n * modeMass h w c L n
        = stringMassSq s n →
      modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
        = stringMassSq s (n + 1) →
      modeMass h w c L (n + 2) * modeMass h w c L (n + 2)
        = stringMassSq s (n + 2) → False := three_point_discrimination

theorem phononic_dominates_iff_challenge :
    ∀ {c d k : Rat}, 0 ≤ c → 0 ≤ d → 0 ≤ k →
      ((d * (k * k)) * (d * (k * k)) ≤ (c * k) * (c * k)
        ↔ d * k ≤ c ∨ k = 0) := phononic_dominates_iff

theorem phononic_mode_bound_challenge :
    ∀ {c d w L n : Rat}, 0 < d → 0 < w → 0 < L →
      (d * (w * n / L) ≤ c ↔ n ≤ c * L / (d * w)) := phononic_mode_bound

theorem tension_ratio_eq_density_ratio_challenge :
    ∀ {rho₁ rho₂ c : Rat}, 0 < rho₁ → 0 < c →
      tension rho₂ c / tension rho₁ c = rho₂ / rho₁ := tension_ratio_eq_density_ratio

theorem tension_band_iff_challenge :
    ∀ {rho₁ rho₂ c a b : Rat}, 0 < rho₁ → 0 < c →
      ((a ≤ tension rho₂ c / tension rho₁ c
        ∧ tension rho₂ c / tension rho₁ c ≤ b)
      ↔ (a ≤ rho₂ / rho₁ ∧ rho₂ / rho₁ ≤ b)) := tension_band_iff

theorem towerEnergy_formula_challenge :
    ∀ (h w c L : Rat) (N : Nat),
      towerEnergy h w c L N
        = h * gap w c L * (N : Rat) * ((N : Rat) + 1) / 2 := towerEnergy_formula

theorem top_mode_share_challenge :
    ∀ {h w c L : Rat}, 0 < h → 0 < w → 0 < c →
      0 < L → ∀ {N : Nat}, 0 < N →
      modeEnergy h w c L (N : Rat) / towerEnergy h w c L N
        = 2 / ((N : Rat) + 1) := top_mode_share

theorem oscEnergy_nonneg_all_iff_challenge :
    ∀ {u : Rat},
      ((∀ q p : Rat, 0 ≤ oscEnergy u q p) ↔ 0 ≤ u) := oscEnergy_nonneg_all_iff

theorem oscEnergy_unbounded_of_neg_challenge :
    ∀ {u : Rat}, u < 0 → ∀ (B : Rat),
      ∃ q : Rat, oscEnergy u q 0 < B := oscEnergy_unbounded_of_neg

theorem ratio_bands_disjoint_challenge :
    ∀ {r : Rat}, |r - 2| < 1 → |r - 4| < 1 → False := ratio_bands_disjoint

theorem tension_falsification_band_challenge :
    ∀ {rho₁ rho₂ c : Rat}, 0 < rho₁ → 0 < c →
      101 / 100 ≤ rho₂ / rho₁ →
      tension rho₂ c / tension rho₁ c < 101 / 100 → False := tension_falsification_band

theorem sqrtTwo_enclosure_challenge :
    1414 / 1000 < sqrtTwo ∧ sqrtTwo < 1415 / 1000 := sqrtTwo_enclosure

theorem phononic_ratio_above_string_ratio_challenge :
    sqrtTwo + 85 / 1000 < 3 / 2 := phononic_ratio_above_string_ratio

end LeanPool.StringModes
