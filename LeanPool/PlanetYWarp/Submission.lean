/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PlanetYWarp.Basic
public import LeanPool.PlanetYWarp.WarpGeometry
public import LeanPool.PlanetYWarp.Significance
public import LeanPool.PlanetYWarp.Classifier
public import LeanPool.PlanetYWarp.Degradation
public import LeanPool.PlanetYWarp.Hiding
public import LeanPool.PlanetYWarp.Falsification

namespace LeanPool.PlanetYWarp

challenge_pair

theorem warp_reproduction_enclosure_challenge :
    InInterval 13 14 reproIncl80400
      ∧ absRat (reproIncl80400 - paperWarpIncl) < 2
      ∧ InInterval 117 119 reproNode80400
      ∧ absRat (reproNode80400 - paperWarpNode) < 3
      ∧ absRat (reproSigma80400 - paperSigma80400) < 1 / 20
      ∧ reproN80200 + reproN200400 = reproN80400
      ∧ invariableIncl < reproIncl80400
      ∧ InInterval bootstrapInclLo bootstrapInclHi reproIncl80400
      ∧ naiveIncl80400 / reproIncl80400 < 51 / 100 := warp_reproduction_enclosure

theorem warp_geometry_bounds_challenge {sep : Rat}
    (hlo : absRat (reproIncl80400 - invariableIncl) ≤ sep)
    (hhi : sep ≤ reproIncl80400 + invariableIncl) :
    (∀ x y : Rat, 0 ≤ tiltSq x y)
      ∧ (∀ x y : Rat, tiltSq x y = 0 ↔ x = 0 ∧ y = 0)
      ∧ (∀ x y : Rat, x * x ≤ tiltSq x y ∧ y * y ≤ tiltSq x y)
      ∧ (∀ x y : Rat, tiltSq (-y) x = tiltSq x y)
      ∧ (∀ s x y : Rat, tiltSq (s * x) (s * y)
          = (s * s) * tiltSq x y)
      ∧ (∀ x y x' y' : Rat,
          tiltSq (x + x') (y + y') + tiltSq (x - x') (y - y')
            = 2 * tiltSq x y + 2 * tiltSq x' y')
      ∧ InInterval (1168 / 100) (1488 / 100) sep := warp_geometry_bounds hlo hhi

theorem significance_below_evidence_challenge :
    CandidateLevel paperSigma80400
      ∧ CandidateLevel reproSigma80400
      ∧ ¬ DiscoveryLevel paperSigma80400
      ∧ ¬ DiscoveryLevel reproSigma80400
      ∧ evidenceBar - reproSigma80400 = 286 / 1000
      ∧ 1 / 100 < reproFap80400 ∧ reproFap80400 < 5 / 100
      ∧ absRat (reproSigma80400 * reproSigma80400
          - 2 * reproDlogL80400) < 1 / 1000
      ∧ 9 / 2 - reproDlogL80400 = 8169 / 10000 := significance_below_evidence

theorem significance_scaling_projection_challenge {s : Rat}
    (hlo : 141 / 100 ≤ s) (hhi : s ≤ 142 / 100) :
    evidenceBar < s * reproSigma80400
      ∧ 35 / 10 < s * reproSigma80400
      ∧ s * reproSigma80400 < discoveryBar
      ∧ (∀ t : Rat, 0 < t → evidenceBar ≤ t * reproSigma80400
          → 11 / 10 < t)
      ∧ (∀ t : Rat, 0 < t → discoveryBar ≤ t * reproSigma80400
          → 184 / 100 < t) := significance_scaling_projection hlo hhi

theorem classifier_not_robust_challenge :
    ¬ RobustAcross independentTiers
      ∧ (∀ sigma ∈ independentTiers, sigma < candidateFloor)
      ∧ strictSigma < moderateSigma
      ∧ moderateSigma < anyCloneSigma
      ∧ anyCloneSigma < nonlibCc3Sigma
      ∧ nonlibCc3Sigma < strictCc3Sigma
      ∧ strictCc3Sigma < candidateFloor
      ∧ strictSigma / reproSigma80400 < 13 / 100
      ∧ strictCc3Sigma / reproSigma80400 < 73 / 100
      ∧ table1PassStrict / reproN80400 < 29 / 100
      ∧ 9 / 10 < strictNullFrac := classifier_not_robust

theorem classifier_direction_mismatch_challenge :
    31 < nodeDistance strictNode reproNode80400
      ∧ 150 < nodeDistance nonlibCc3Node reproNode80400
      ∧ strictIncl / reproIncl80400 < 15 / 100
      ∧ exclHighInclSigma < candidateFloor
      ∧ CandidateLevel exclSednoidSigma
      ∧ candidateFloor - strictSigma = 1671 / 1000 := classifier_direction_mismatch

theorem degradation_weights_bounds_challenge :
    (45 / 100 : Rat) + 25 / 100 + 20 / 100 + 10 / 100 = 1
      ∧ (∀ a m t h : Rat, InInterval 0 1 a → InInterval 0 1 m
          → InInterval 0 1 t → InInterval 0 1 h
          → InInterval 0 1 (degradationIndex a m t h))
      ∧ (∀ a m t h : Rat, 1 < degradationIndex a m t h
          → 1 < a ∨ 1 < m ∨ 1 < t ∨ 1 < h)
      ∧ (∀ c : Rat, degradationIndex c c c c = c)
      ∧ degradationIndex 0 0 0 0 = 0
      ∧ degradationIndex 1 1 1 1 = 1 := degradation_weights_bounds

theorem degradation_monotonicity_challenge :
    (∀ a a' m t h : Rat, a < a'
        → degradationIndex a m t h < degradationIndex a' m t h)
      ∧ (∀ a m m' t h : Rat, m < m'
        → degradationIndex a m t h < degradationIndex a m' t h)
      ∧ (∀ a m t t' h : Rat, t < t'
        → degradationIndex a m t h < degradationIndex a m t' h)
      ∧ (∀ a m t h h' : Rat, h < h'
        → degradationIndex a m t h < degradationIndex a m t h')
      ∧ (∀ a m t h d : Rat,
          degradationIndex (a + d) m t h - degradationIndex a m t h
            = 45 / 100 * d)
      ∧ (∀ a m t h a' m' t' h' ea em et eh : Rat,
          absRat (a' - a) ≤ ea → absRat (m' - m) ≤ em
          → absRat (t' - t) ≤ et → absRat (h' - h) ≤ eh
          → absRat (degradationIndex a' m' t' h'
              - degradationIndex a m t h)
            ≤ 45 / 100 * ea + 25 / 100 * em + 20 / 100 * et
              + 10 / 100 * eh) := degradation_monotonicity

theorem degradation_scenario_ordering_challenge :
    diFreshEarth < diFreshMercury
      ∧ diFreshMercury < diDarkenedEarth
      ∧ diDarkenedEarth < diDarkMercury
      ∧ diDarkMercury < diDeadCandidate
      ∧ diDeadCandidate < diBareEarth
      ∧ diDarkMercury - diFreshMercury = 461 / 1000
      ∧ (∀ a : Rat, InInterval (51 / 1000) (52 / 1000) a
          → absRat (degradationIndex a (2 / 10) (2 / 10) (3 / 10)
              - diFreshEarth) < 1 / 1000)
      ∧ (∀ a : Rat, InInterval (627 / 1000) (628 / 1000) a
          → absRat (degradationIndex a (8 / 10) 1 (7 / 10)
              - diDarkMercury) < 1 / 1000) := degradation_scenario_ordering

theorem degradation_nonidentifiability_challenge :
    (∀ a m t h : Rat,
        a = (degradationIndex a m t h - 25 / 100 * m
          - 20 / 100 * t - 10 / 100 * h) / (45 / 100))
      ∧ degradationIndex 1 0 0 0
          = degradationIndex 0 (18 / 10) 0 0
      ∧ ¬ (∃ f : Rat → Rat, ∀ a m t h : Rat,
          f (degradationIndex a m t h) = a)
      ∧ ¬ (∃ f : Rat → Rat, ∀ a m t h : Rat,
          f (degradationIndex a m t h) = m)
      ∧ ∀ a m t h d : Rat,
          degradationIndex (a + d) (m - 18 / 10 * d) t h
            = degradationIndex a m t h := degradation_nonidentifiability

theorem hiding_earth_bright_mercury_dark_challenge :
    ExposedAt magFreshEarth150 20
      ∧ ExposedAt magDarkenedEarth150 20
      ∧ ExposedAt magBareEarth150 20
      ∧ ¬ HidesAt magFreshMercury150 20
      ∧ HidesAt magDarkMercury150 20
      ∧ HidesAt magDarkMercury150 21
      ∧ ¬ HidesAt magDarkMercury150 22
      ∧ magFreshEarth150 < magDarkenedEarth150
      ∧ magBareEarth150 < magDarkMercury150 := hiding_earth_bright_mercury_dark

theorem hiding_distance_thresholds_challenge :
    ExposedAt magDarkMercury100 20
      ∧ HidesAt magDarkMercury150 20
      ∧ HidesAt magDarkMercury200 22
      ∧ magDarkMercury150 - magDarkMercury100 = 177 / 100
      ∧ magDarkMercury200 - magDarkMercury150 = 125 / 100
      ∧ ExposedAt magFreshEarth200 20
      ∧ HidesAt magBareEarth200 20
      ∧ ¬ HidesAt magBareEarth200 22
      ∧ ∀ limit : Rat, HidesAt magDarkMercury150 limit
          ↔ limit < 2175 / 100 := hiding_distance_thresholds

theorem falsification_criteria_challenge :
    (∀ sigma node : Rat, RevivesCandidate sigma node
        → ¬ KillsDeclaredStrength sigma node)
      ∧ ¬ RevivesCandidate strictSigma strictNode
      ∧ ¬ RevivesCandidate reproSigma80400 reproNode80400
      ∧ KillsDeclaredStrength strictSigma strictNode
      ∧ KillsDeclaredStrength moderateSigma moderateNode
      ∧ (∀ sigma : Rat, candidateFloor ≤ sigma
          → ¬ RevivesCandidate sigma nonlibCc3Node
            ∧ KillsDeclaredStrength sigma nonlibCc3Node)
      ∧ HidesAt magDarkMercury150 20
      ∧ ¬ HidesAt magDarkMercury150 22 := falsification_criteria

theorem planet_y_capstone_fence_challenge
    {discovery claim preference : Prop}
    (hclaim : claim → discovery)
    (hpref : discovery → preference)
    (hno : ¬ discovery) :
    CandidateLevel reproSigma80400
      ∧ ¬ DiscoveryLevel reproSigma80400
      ∧ absRat (reproSigma80400 - paperSigma80400) < 1 / 20
      ∧ ¬ RobustAcross independentTiers
      ∧ (∀ sigma ∈ independentTiers, sigma < candidateFloor)
      ∧ 150 < nodeDistance nonlibCc3Node reproNode80400
      ∧ diFreshEarth < diFreshMercury
      ∧ diDarkMercury < diBareEarth
      ∧ ExposedAt magBareEarth150 20
      ∧ HidesAt magDarkMercury150 20
      ∧ ¬ HidesAt magDarkMercury150 22
      ∧ ¬ claim
      ∧ (discovery → preference) := planet_y_capstone_fence hclaim hpref hno

end LeanPool.PlanetYWarp
