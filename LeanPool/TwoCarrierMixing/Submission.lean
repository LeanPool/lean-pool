/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.TwoCarrierMixing.Basic
public import LeanPool.TwoCarrierMixing.Falsification
public import LeanPool.TwoCarrierMixing.Gap
public import LeanPool.TwoCarrierMixing.Mixing
public import LeanPool.TwoCarrierMixing.Transfer

namespace LeanPool.TwoCarrierMixing

challenge_pair

theorem eigenvalues_characterization_challenge
    {m d g s lam : Rat} (hs : s * s = disc d g) :
    charPoly m d g lam
        = (lam - eigPlus m s) * (lam - eigMinus m s)
      ∧ (charPoly m d g lam = 0
        ↔ lam = eigPlus m s ∨ lam = eigMinus m s) := by
  apply eigenvalues_characterization <;> assumption

theorem trace_and_product_challenge (m d s : Rat) :
    eigPlus m s + eigMinus m s = 2 * m
      ∧ eigPlus m s * eigMinus m s
        = m * m - s * s
      ∧ level1 m d * level2 m d = m * m - d * d := by
  apply trace_and_product <;> assumption

theorem root_enclosures_challenge {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    absRat d ≤ s
      ∧ absRat g ≤ s
      ∧ s ≤ absRat d + absRat g
      ∧ (s = absRat d ↔ g = 0)
      ∧ (s = absRat g ↔ d = 0)
      ∧ (g ≠ 0 → absRat d < s)
      ∧ (d ≠ 0 → absRat g < s) := by
  apply root_enclosures <;> assumption

theorem avoided_crossing_gap_challenge (d g : Rat) :
    (2 * absRat g) * (2 * absRat g) ≤ gapSq d g
      ∧ (gapSq d g = (2 * absRat g) * (2 * absRat g)
        ↔ d = 0)
      ∧ (2 * absRat d) * (2 * absRat d) ≤ gapSq d g
      ∧ (gapSq d g = (2 * absRat d) * (2 * absRat d)
        ↔ g = 0)
      ∧ gapSq 0 g ≤ gapSq d g
      ∧ (gapSq d g = gapSq 0 g ↔ d = 0) := by
  apply avoided_crossing_gap <;> assumption

theorem no_crossing_degeneracy_challenge {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    (eigMinus m s = eigPlus m s ↔ d = 0 ∧ g = 0)
      ∧ (g ≠ 0 → eigMinus m s < eigPlus m s)
      ∧ (d ≠ 0 → eigMinus m s < eigPlus m s)
      ∧ (gapSq d g = 0 ↔ d = 0 ∧ g = 0)
      ∧ eigMinus m s ≤ eigPlus m s := by
  apply no_crossing_degeneracy <;> assumption

theorem level_repulsion_challenge {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    level1 m d ≤ eigPlus m s
      ∧ level2 m d ≤ eigPlus m s
      ∧ eigMinus m s ≤ level1 m d
      ∧ eigMinus m s ≤ level2 m d
      ∧ (g ≠ 0 → level1 m d < eigPlus m s
          ∧ level2 m d < eigPlus m s
          ∧ eigMinus m s < level1 m d
          ∧ eigMinus m s < level2 m d)
      ∧ 0 ≤ s - absRat d
      ∧ (s - absRat d = 0 ↔ g = 0)
      ∧ (s - absRat d) * (s + absRat d) = g * g := by
  apply level_repulsion <;> assumption

theorem mixing_ratio_orthogonality_challenge {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    (level1 m d - eigPlus m s)
        + g * ratioPlus d g s = 0
      ∧ g + (level2 m d - eigPlus m s)
          * ratioPlus d g s = 0
      ∧ (level1 m d - eigMinus m s)
          + g * ratioMinus d g s = 0
      ∧ g + (level2 m d - eigMinus m s)
          * ratioMinus d g s = 0
      ∧ ratioPlus d g s * ratioMinus d g s = -1
      ∧ ratioPlus d g s ≠ 0
      ∧ ratioMinus d g s ≠ 0
      ∧ (0 < g → 0 < ratioPlus d g s
          ∧ ratioMinus d g s < 0)
      ∧ (g < 0 → ratioPlus d g s < 0
          ∧ 0 < ratioMinus d g s) := by
  apply mixing_ratio_orthogonality <;> assumption

theorem mixing_weights_challenge {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s) :
    weightPlus1 d s + weightPlus2 d s = 1
      ∧ weightMinus1 d s + weightMinus2 d s = 1
      ∧ 0 ≤ weightPlus1 d s ∧ weightPlus1 d s ≤ 1
      ∧ 0 ≤ weightPlus2 d s ∧ weightPlus2 d s ≤ 1
      ∧ weightPlus1 d s - weightPlus2 d s = d / s
      ∧ weightMinus1 d s = weightPlus2 d s
      ∧ weightMinus2 d s = weightPlus1 d s
      ∧ (d = 0 → weightPlus1 d s = 1 / 2
          ∧ weightPlus2 d s = 1 / 2)
      ∧ (0 < d → 1 / 2 < weightPlus1 d s)
      ∧ (d < 0 → weightPlus1 d s < 1 / 2) := by
  apply mixing_weights <;> assumption

theorem mixing_ratio_bounds_challenge {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (hg : g ≠ 0) :
    ratioPlus d g s * ratioPlus d g s
        = (s - d) / (s + d)
      ∧ ratioMinus d g s * ratioMinus d g s
        = (s + d) / (s - d)
      ∧ (0 ≤ d → ratioPlus d g s * ratioPlus d g s
          ≤ 1)
      ∧ (d ≤ 0 → 1 ≤ ratioPlus d g s
          * ratioPlus d g s)
      ∧ (ratioPlus d g s * ratioPlus d g s = 1
          ↔ d = 0)
      ∧ ratioPlus d g s - 1 / ratioPlus d g s
        = -2 * d / g := by
  apply mixing_ratio_bounds <;> assumption

theorem transfer_amplitude_bounds_challenge {d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s)
    (h : 0 < disc d g) :
    0 ≤ transferAmp d g ∧ transferAmp d g ≤ 1
      ∧ 0 ≤ detuneShare d g ∧ detuneShare d g ≤ 1
      ∧ transferAmp d g + detuneShare d g = 1
      ∧ (g ≠ 0 → 0 < transferAmp d g)
      ∧ (g ≠ 0 → (transferAmp d g = 1 ↔ d = 0))
      ∧ (d ≠ 0 → (transferAmp d g = 0 ↔ g = 0))
      ∧ transferAmp g d = detuneShare d g
      ∧ weightPlus1 d s * weightPlus2 d s
        = transferAmp d g / 4 := by
  apply transfer_amplitude_bounds <;> assumption

theorem transfer_oscillation_challenge {d g u c : Rat}
    (h : 0 < disc d g) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ transferAt d g u
      ∧ transferAt d g u ≤ transferAmp d g
      ∧ transferAt d g 1 = transferAmp d g
      ∧ transferAt d g 0 = 0
      ∧ transferAt d g u + stayAt d g u = 1
      ∧ 0 ≤ transferAt d g ((1 - c) / 2)
      ∧ transferAt d g ((1 - c) / 2)
        ≤ transferAmp d g
      ∧ (∀ v : Rat, u ≤ v →
          transferAt d g u ≤ transferAt d g v) := by
  apply transfer_oscillation <;> assumption

theorem resonance_width_challenge {d g t : Rat}
    (h : 0 < disc d g) :
    (1 / 2 ≤ transferAmp d g ↔ absRat d ≤ absRat g)
      ∧ (1 / 2 ≤ transferAmp d g ↔ d * d ≤ g * g)
      ∧ (g ≠ 0 → (transferAmp d g = 1 / 2
          ↔ d * d = g * g))
      ∧ (t ≤ transferAmp d g
          ↔ t * (d * d) ≤ (1 - t) * (g * g))
      ∧ (d = 0 → transferAmp d g = 1 ∨ g = 0) := by
  apply resonance_width <;> assumption

theorem decoupling_limits_challenge {m d g s n : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s) :
    (g = 0 → d ≠ 0 → transferAmp d g = 0)
      ∧ (d ≠ 0 → transferAmp d g ≤ (g / d) * (g / d))
      ∧ (0 < disc d g → 0 ≤ n → n * (g * g) ≤ d * d
          → transferAmp d g ≤ 1 / (1 + n))
      ∧ (d ≠ 0 → s - absRat d
          ≤ (g * g) / (2 * absRat d))
      ∧ (g = 0 → gapSq d g
          = (2 * absRat d) * (2 * absRat d)
          ∧ s = absRat d)
      ∧ (g = 0 → 0 < d → eigPlus m s = level1 m d
          ∧ eigMinus m s = level2 m d) := by
  apply decoupling_limits <;> assumption

theorem gap_not_identifiable_challenge (d g : Rat) :
    gapSq g d = gapSq d g
      ∧ transferAmp g d = detuneShare d g
      ∧ gapSq 1 0 = gapSq 0 1
      ∧ transferAmp 1 0 = 0 ∧ transferAmp 0 1 = 1
      ∧ (0 < disc d g → d * d ≠ g * g
          → transferAmp d g ≠ transferAmp g d)
      ∧ (g ≠ 0 → gapSq d (-g) = gapSq d g
          ∧ transferAmp d (-g) = transferAmp d g) := by
  apply gap_not_identifiable <;> assumption

theorem joint_identifiability_challenge {d g : Rat}
    (h : 0 < disc d g) :
    g * g = transferAmp d g * disc d g
      ∧ d * d = detuneShare d g * disc d g
      ∧ (∀ d2 g2 : Rat, 0 < disc d2 g2
          → gapSq d g = gapSq d2 g2
          → transferAmp d g = transferAmp d2 g2
          → d * d = d2 * d2 ∧ g * g = g2 * g2)
      ∧ transferAmp 1 1 = transferAmp 2 2
      ∧ gapSq 1 1 ≠ gapSq 2 2
      ∧ (∀ k : Rat, k ≠ 0
          → transferAmp (k * d) (k * g)
            = transferAmp d g
            ∧ gapSq (k * d) (k * g)
              = (k * k) * gapSq d g) := by
  apply joint_identifiability <;> assumption

theorem falsification_thresholds_challenge {m d g s u : Rat}
    (hs : s * s = disc d g) (hs0 : 0 ≤ s)
    (h : 0 < disc d g) (hu : u ≤ 1) :
    ¬ gapSq d g < (2 * absRat g) * (2 * absRat g)
      ∧ ¬ 1 < transferAmp d g
      ∧ (1 / 2 ≤ transferAmp d g
          → absRat d ≤ absRat g)
      ∧ (g ≠ 0 → eigMinus m s ≠ eigPlus m s)
      ∧ transferAt d g u ≤ transferAmp d g
      ∧ (3 * (g * g) ≤ d * d
          → transferAmp d g ≤ 1 / 4)
      ∧ (g ≠ 0 → transferAmp d g < 1 → d ≠ 0)
      ∧ (d ≠ 0 → 0 < transferAmp d g → g ≠ 0) := by
  apply falsification_thresholds <;> assumption

theorem capstone_two_carrier_mixing_challenge {m d g s : Rat}
    (hs : s * s = disc d g) (hs0 : 0 < s)
    (h : 0 < disc d g) :
    (∀ lam : Rat, charPoly m d g lam = 0
        ↔ lam = eigPlus m s ∨ lam = eigMinus m s)
      ∧ eigPlus m s + eigMinus m s = 2 * m
      ∧ (2 * absRat g) * (2 * absRat g) ≤ gapSq d g
      ∧ (gapSq d g = (2 * absRat g) * (2 * absRat g)
          ↔ d = 0)
      ∧ (g ≠ 0 → eigMinus m s < eigPlus m s)
      ∧ (g ≠ 0 → ratioPlus d g s * ratioMinus d g s
          = -1)
      ∧ weightPlus1 d s + weightPlus2 d s = 1
      ∧ (d = 0 → weightPlus1 d s = 1 / 2
          ∧ weightPlus2 d s = 1 / 2)
      ∧ 0 ≤ transferAmp d g ∧ transferAmp d g ≤ 1
      ∧ (g ≠ 0 → (transferAmp d g = 1 ↔ d = 0))
      ∧ (1 / 2 ≤ transferAmp d g
          ↔ absRat d ≤ absRat g)
      ∧ gapSq 1 0 = gapSq 0 1
      ∧ transferAmp 1 0 ≠ transferAmp 0 1
      ∧ g * g = transferAmp d g * disc d g
      ∧ d * d = detuneShare d g * disc d g := by
  apply capstone_two_carrier_mixing <;> assumption


end LeanPool.TwoCarrierMixing
