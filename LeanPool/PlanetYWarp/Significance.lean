/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PlanetYWarp.Basic

/-!
# Significance interval arithmetic

Candidate only. No discovery claim. The warp is not robust,
and this module proves the threshold arithmetic that keeps
that sentence honest.

Significance is carried as a declared rational number of
sigma, with declared thresholds: two sigma is the candidate
floor used in this package, three sigma the evidence bar, five
sigma the discovery bar. Those bars are conventions declared
here, not theorems of statistics. What is proved: the paper's
declared 2.74 sigma and the reproduction's 2.714 sigma both sit
above the candidate floor and below the evidence bar, far
below discovery; the false-alarm and null-Monte-Carlo declared
fractions are consistent with a few-percent fluctuation and
not with discovery; the sigma-squared against twice
delta-log-likelihood relation holds as an explicit rounding
enclosure, not an identity; and the sample-growth projection
(doubling the 80-200 AU sample at the same warp) is a
conditional statement under a declared square-root scaling
law, with the square root of two enclosed rationally. No
p-value is derived and no significance is recomputed here.
-/

namespace LeanPool.PlanetYWarp

public section

/-- Declared candidate floor, two sigma. A convention of this
package, declared so threshold statements are checkable. -/
@[expose] def candidateFloor : Rat := 2

/-- Declared evidence bar, three sigma. -/
@[expose] def evidenceBar : Rat := 3

/-- Declared discovery bar, five sigma. -/
@[expose] def discoveryBar : Rat := 5

theorem bars_ordered :
    candidateFloor < evidenceBar ∧ evidenceBar < discoveryBar := by
  unfold candidateFloor evidenceBar discoveryBar
  constructor <;> grind

/-- A significance is candidate-level in this package when it
clears the candidate floor but not the evidence bar. -/
@[expose] def CandidateLevel (sigma : Rat) : Prop :=
  candidateFloor ≤ sigma ∧ sigma < evidenceBar

/-- A significance is discovery-level when it clears the
discovery bar. Nothing declared in this package does. -/
@[expose] def DiscoveryLevel (sigma : Rat) : Prop :=
  discoveryBar ≤ sigma

theorem candidate_not_discovery {sigma : Rat}
    (h : CandidateLevel sigma) : ¬ DiscoveryLevel sigma := by
  unfold CandidateLevel DiscoveryLevel candidateFloor
    evidenceBar discoveryBar at *
  grind

theorem paper_sigma_candidate_level :
    CandidateLevel paperSigma80400
      ∧ CandidateLevel paperSigma80200
      ∧ ¬ DiscoveryLevel paperSigma80400 := by
  unfold CandidateLevel DiscoveryLevel paperSigma80400
    paperSigma80200 candidateFloor evidenceBar discoveryBar
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩

theorem repro_sigma_candidate_level :
    CandidateLevel reproSigma80400
      ∧ CandidateLevel reproSigma80200
      ∧ ¬ CandidateLevel reproSigma200400
      ∧ ¬ DiscoveryLevel reproSigma80400 := by
  unfold CandidateLevel DiscoveryLevel reproSigma80400
    reproSigma80200 reproSigma200400 candidateFloor evidenceBar
    discoveryBar
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by grind,
    by grind⟩

theorem repro_gap_to_evidence :
    evidenceBar - reproSigma80400 = 286 / 1000
      ∧ evidenceBar - paperSigma80400 = 26 / 100
      ∧ discoveryBar - reproSigma80400 > 2
      ∧ reproSigma80400 - candidateFloor = 714 / 1000 := by
  unfold evidenceBar reproSigma80400 paperSigma80400
    discoveryBar candidateFloor
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- False-alarm arithmetic: declared FAP 2.51 percent is a
97.49 percent complement, above one percent and below five
percent. A few-percent fluctuation rate, stated exactly. -/
theorem fap_arithmetic :
    1 / 100 < reproFap80400 ∧ reproFap80400 < 5 / 100
      ∧ 1 - reproFap80400 = 9749 / 10000
      ∧ absRat (reproFap80400 - nullFrac80400) < 1 / 1000
      ∧ nullFrac80400 < nullFrac80200 := by
  unfold reproFap80400 nullFrac80400 nullFrac80200 absRat
  refine ⟨by grind, by grind, by grind, by split <;> grind,
    by grind⟩

/-- Sigma-squared against twice delta-log-likelihood, as a
rounding enclosure: the declared values agree to within one
thousandth, and the enclosure is proved instead of an identity
being asserted. The conversion convention belongs to the
analysis record; this package checks its arithmetic. -/
theorem sigma_sq_enclosure :
    absRat (reproSigma80400 * reproSigma80400
        - 2 * reproDlogL80400) < 1 / 1000
      ∧ 7 < 2 * reproDlogL80400 ∧ 2 * reproDlogL80400 < 8
      ∧ reproDlogL80400 < 9 / 2 := by
  unfold reproSigma80400 reproDlogL80400 absRat
  refine ⟨by split <;> grind, by grind, by grind, by grind⟩

/-- Delta-log-likelihood shortfall to the evidence bar under
the declared conversion: three sigma needs delta-logL 4.5 in
the same convention, and the declared reproduction is short
by exactly 0.8169. Conditional on the convention, stated as
arithmetic. -/
theorem dlogl_shortfall :
    9 / 2 - reproDlogL80400 = 8169 / 10000
      ∧ reproDlogL80400 / (9 / 2) < 82 / 100
      ∧ 25 / 2 - reproDlogL80400 > 8 := by
  unfold reproDlogL80400
  refine ⟨by grind, by grind, by grind⟩

/-- Rational enclosure of the square root of two, proved by
squaring: `1.41^2 < 2 < 1.42^2`. No irrational is evaluated;
any declared scaling factor inside the enclosure inherits the
projection bounds below. -/
theorem sqrt_two_enclosure {s : Rat}
    (hlo : 141 / 100 ≤ s) (hhi : s ≤ 142 / 100) :
    (141 / 100 : Rat) * (141 / 100) < 2
      ∧ 2 < (142 / 100 : Rat) * (142 / 100)
      ∧ s * s < 202 / 100 ∧ 198 / 100 < s * s := by
  have h1 : (141 / 100 : Rat) * (141 / 100) ≤ s * s :=
    sq_mono (by grind) hlo
  have h2 : s * s ≤ (142 / 100 : Rat) * (142 / 100) :=
    sq_mono (by grind) hhi
  have e1 : (142 / 100 : Rat) * (142 / 100) = 20164 / 10000 := by grind
  have e2 : (141 / 100 : Rat) * (141 / 100) = 19881 / 10000 := by grind
  refine ⟨lt_of_eq_of_lt e2 (by grind), lt_of_lt_of_eq (by grind) e1.symm,
    by rw [e1] at h2; grind,
    by rw [e2] at h1; grind⟩

/-- Conditional sample-growth projection: IF significance
scales by a factor in the square-root-of-two enclosure when
the sample doubles at the same warp (the declared scaling
law, a hypothesis here), THEN the reproduced significance
would clear the evidence bar and 3.5 sigma, while still not
reaching discovery. The hypothesis does the physics; the
enclosure arithmetic is proved. Rubin deciding the warp is
exactly this conditional, not a promise. -/
theorem doubling_projection {s : Rat}
    (hlo : 141 / 100 ≤ s) (hhi : s ≤ 142 / 100) :
    evidenceBar < s * reproSigma80400
      ∧ 35 / 10 < s * reproSigma80400
      ∧ s * reproSigma80400 < discoveryBar
      ∧ evidenceBar < s * reproSigma80200 := by
  unfold evidenceBar discoveryBar reproSigma80400 reproSigma80200
  have h1 : (141 / 100 : Rat) * (2714 / 1000) ≤ s * (2714 / 1000) :=
    Rat.mul_le_mul_of_nonneg_right hlo (by grind)
  have h2 : s * (2714 / 1000) ≤ (142 / 100 : Rat) * (2714 / 1000) :=
    Rat.mul_le_mul_of_nonneg_right hhi (by grind)
  have h3 : (141 / 100 : Rat) * (237 / 100) ≤ s * (237 / 100) :=
    Rat.mul_le_mul_of_nonneg_right hlo (by grind)
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Significance needed from sample growth alone, inverted:
to reach the evidence bar from the reproduction by scaling
alone needs a factor above 1.10, and the square-root-of-two
enclosure clears that with room; to reach discovery needs a
factor above 1.84, which doubling does not supply. -/
theorem scaling_factor_needed {s : Rat} (_hs : 0 < s)
    (h : evidenceBar ≤ s * reproSigma80400) :
    11 / 10 < s := by
  unfold evidenceBar reproSigma80400 at h
  by_cases hc : 11 / 10 < s
  · exact hc
  · exfalso
    have hle : s ≤ 11 / 10 := by grind
    have h2 : s * (2714 / 1000) ≤ (11 / 10 : Rat) * (2714 / 1000) :=
      Rat.mul_le_mul_of_nonneg_right hle (by grind)
    grind

theorem discovery_factor_needed {s : Rat} (_hs : 0 < s)
    (h : discoveryBar ≤ s * reproSigma80400) :
    184 / 100 < s := by
  unfold discoveryBar reproSigma80400 at h
  by_cases hc : 184 / 100 < s
  · exact hc
  · exfalso
    have hle : s ≤ 184 / 100 := by grind
    have h2 : s * (2714 / 1000) ≤ (184 / 100 : Rat) * (2714 / 1000) :=
      Rat.mul_le_mul_of_nonneg_right hle (by grind)
    grind

/-- Interval propagation for significance: any significance
inside the declared reproduction enclosure is candidate-level
and not discovery-level. Rounding of the declared value
cannot move the verdict across a bar. -/
theorem enclosure_verdict_stable {sigma : Rat}
    (h : InInterval (27 / 10) (28 / 10) sigma) :
    CandidateLevel sigma ∧ ¬ DiscoveryLevel sigma := by
  unfold InInterval CandidateLevel DiscoveryLevel candidateFloor
    evidenceBar discoveryBar at *
  constructor
  · constructor <;> grind
  · grind

theorem enclosure_width_small :
    (28 / 10 : Rat) - 27 / 10 = 1 / 10
      ∧ InInterval (27 / 10) (28 / 10) reproSigma80400
      ∧ InInterval (27 / 10) (28 / 10) paperSigma80400 := by
  unfold reproSigma80400 paperSigma80400 InInterval
  refine ⟨by grind, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- Main: paper and reproduction significances are
candidate-level, below the evidence bar and far below
discovery, with exact gaps, few-percent false-alarm
arithmetic, and the sigma-squared enclosure. This is the
"candidate, not detection" fence in arithmetic form. -/
theorem significance_below_evidence :
    CandidateLevel paperSigma80400
      ∧ CandidateLevel reproSigma80400
      ∧ ¬ DiscoveryLevel paperSigma80400
      ∧ ¬ DiscoveryLevel reproSigma80400
      ∧ evidenceBar - reproSigma80400 = 286 / 1000
      ∧ 1 / 100 < reproFap80400 ∧ reproFap80400 < 5 / 100
      ∧ absRat (reproSigma80400 * reproSigma80400
          - 2 * reproDlogL80400) < 1 / 1000
      ∧ 9 / 2 - reproDlogL80400 = 8169 / 10000 := by
  exact ⟨paper_sigma_candidate_level.1,
    repro_sigma_candidate_level.1,
    paper_sigma_candidate_level.2.2,
    repro_sigma_candidate_level.2.2.2,
    repro_gap_to_evidence.1, fap_arithmetic.1, fap_arithmetic.2.1,
    sigma_sq_enclosure.1, dlogl_shortfall.1⟩

/-- Main: conditional projection. Under a declared
square-root-of-two scaling factor (sample doubling at the
same warp), significance would clear evidence and 3.5 sigma
but not discovery; reaching evidence by scaling alone needs
a factor above 1.10 and discovery above 1.84. Conditional
arithmetic only. -/
theorem significance_scaling_projection {s : Rat}
    (hlo : 141 / 100 ≤ s) (hhi : s ≤ 142 / 100) :
    evidenceBar < s * reproSigma80400
      ∧ 35 / 10 < s * reproSigma80400
      ∧ s * reproSigma80400 < discoveryBar
      ∧ (∀ t : Rat, 0 < t → evidenceBar ≤ t * reproSigma80400
          → 11 / 10 < t)
      ∧ (∀ t : Rat, 0 < t → discoveryBar ≤ t * reproSigma80400
          → 184 / 100 < t) := by
  exact ⟨(doubling_projection hlo hhi).1,
    (doubling_projection hlo hhi).2.1,
    (doubling_projection hlo hhi).2.2.1,
    fun t ht h => scaling_factor_needed ht h,
    fun t ht h => discovery_factor_needed ht h⟩

end

end LeanPool.PlanetYWarp
