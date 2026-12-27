/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PlanetYWarp.Classifier
public import LeanPool.PlanetYWarp.WarpGeometry
public import LeanPool.PlanetYWarp.Hiding

/-!
# Falsification criteria and capstone fence

Candidate only. No discovery claim. The warp is not robust.

This module states, as checkable predicates, what would
revive the Planet Y warp candidate, what would kill its
declared strength, and what a non-detection would exclude,
then collects every fence into one capstone so the numbers
cannot be quoted without them.

Revival, in this package's declared terms: an independently
classified sample (official SBDynT or equivalent) reading at
or above the evidence bar with node within thirty degrees of
the reproduced node. Kill of declared strength: an
independently classified reading below one sigma, or a node
more than ninety degrees away at candidate-level
significance, either of which the current declared tiers
already approach. Exclusion by non-detection is conditional
on completeness, as in the hiding module. These criteria are
declared conventions of this package, chosen before the
decisive data; they are not laws, and meeting the revival
criterion would still not be a discovery claim, which needs
the discovery bar and, in reality, a detected body.

Naming fence: "Bolle" is Joseph Bolle's naming preference
only in the event of a future discovery by others. The
preference is formalized as conditional, and no naming
right, priority, or discovery is claimed anywhere here.
-/

namespace LeanPool.PlanetYWarp

public section

/-- Declared revival criterion for a future independently
classified reading: significance at or above the evidence
bar and node within thirty degrees of the reproduced node.
Declared convention, fixed before the decisive data. -/
@[expose] def RevivesCandidate (sigma node : Rat) : Prop :=
  evidenceBar ≤ sigma
    ∧ nodeDistance node reproNode80400 ≤ 30

/-- Declared kill criterion for the candidate's declared
strength: significance below one sigma, or candidate-level
significance pointing more than ninety degrees away in node. -/
@[expose] def KillsDeclaredStrength (sigma node : Rat) : Prop :=
  sigma < 1
    ∨ (candidateFloor ≤ sigma
      ∧ 90 < nodeDistance node reproNode80400)

theorem revival_implies_candidate_floor {sigma node : Rat}
    (h : RevivesCandidate sigma node) :
    candidateFloor ≤ sigma := by
  unfold RevivesCandidate evidenceBar candidateFloor at *
  grind

theorem revival_not_kill {sigma node : Rat}
    (h : RevivesCandidate sigma node) :
    ¬ KillsDeclaredStrength sigma node := by
  unfold RevivesCandidate KillsDeclaredStrength evidenceBar
    candidateFloor at *
  intro hk
  rcases hk with hk | hk <;> grind

theorem kill_below_one {sigma node : Rat} (h : sigma < 1) :
    KillsDeclaredStrength sigma node := by
  unfold KillsDeclaredStrength; exact Or.inl h

/-- Current declared tiers against the criteria: no
independent tier revives the candidate, the strict and
moderate tiers already meet the kill criterion for declared
strength, and the reproduction itself does not revive under
the criterion because it is the same sample, below the
evidence bar. The candidate stands exactly where the record
puts it: reproduced on the paper sample, not robust
independently, awaiting decisive data. -/
theorem current_tiers_against_criteria :
    ¬ RevivesCandidate strictSigma strictNode
      ∧ ¬ RevivesCandidate moderateSigma moderateNode
      ∧ ¬ RevivesCandidate strictCc3Sigma strictCc3Node
      ∧ ¬ RevivesCandidate reproSigma80400 reproNode80400
      ∧ KillsDeclaredStrength strictSigma strictNode
      ∧ KillsDeclaredStrength moderateSigma moderateNode
      ∧ ¬ KillsDeclaredStrength reproSigma80400 reproNode80400 := by
  unfold RevivesCandidate KillsDeclaredStrength evidenceBar
    candidateFloor strictSigma moderateSigma strictCc3Sigma
    reproSigma80400 strictNode moderateNode strictCc3Node
    reproNode80400 nodeDistance absRat
  refine ⟨by grind, by grind, by grind, by grind,
    Or.inl (by grind), Or.inl (by grind), ?_⟩
  intro hk
  rcases hk with hk | hk
  · grind
  · split at hk <;> split at hk <;> grind

/-- The wrong-direction tier: non-librating condition-code
reading has partial significance but a node more than 150
degrees from the reproduced node, so even if its significance
rose to candidate level at that node it would meet the kill
criterion, not revival. Direction is part of the claim. -/
theorem wrong_direction_cannot_revive {sigma : Rat}
    (h : candidateFloor ≤ sigma) :
    ¬ RevivesCandidate sigma nonlibCc3Node
      ∧ KillsDeclaredStrength sigma nonlibCc3Node := by
  have hdist : 150 < nodeDistance nonlibCc3Node reproNode80400 :=
    node_direction_scatter.2.2.2.1
  constructor
  · unfold RevivesCandidate
    intro hr; grind
  · unfold KillsDeclaredStrength
    exact Or.inr ⟨h, by grind⟩

/-- Non-detection exclusion, conditional form: IF a search at
150 AU is complete to magnitude 20 (the hypothesis), THEN
every declared Earth-mass state and the fresh Mercury state
are exposed to it and only dark Mercury hides; complete to
22, nothing declared hides. Completeness is never asserted
here. -/
theorem nondetection_exclusion_conditional
    (hcomplete20 : ∀ mag : Rat, ExposedAt mag 20
      → mag ≤ 20)
    (hcomplete22 : ∀ mag : Rat, ExposedAt mag 22
      → mag ≤ 22) :
    magFreshEarth150 ≤ 20 ∧ magDarkenedEarth150 ≤ 20
      ∧ magBareEarth150 ≤ 20 ∧ magFreshMercury150 ≤ 20
      ∧ HidesAt magDarkMercury150 20
      ∧ magDarkMercury150 ≤ 22 := by
  exact ⟨hcomplete20 _ earth_mass_bright_150.2.2.2.1,
    hcomplete20 _ earth_mass_bright_150.2.2.2.2.1,
    hcomplete20 _ earth_mass_bright_150.2.2.2.2.2.1,
    hcomplete20 _ fresh_mercury_exposed_20.1,
    dark_mercury_hiding_window.1,
    hcomplete22 _ dark_mercury_hiding_window.2.2.2.1⟩

/-- Naming fence, formalized: a naming claim requires a
discovery; with no discovery there is no claim; the recorded
preference is exactly the conditional. No rights are
asserted by this package. -/
theorem naming_preference_conditional
    {discovery claim preference : Prop}
    (hclaim : claim → discovery)
    (hpref : discovery → preference)
    (hno : ¬ discovery) :
    ¬ claim ∧ (discovery → preference) := by
  constructor
  · intro hc; exact hno (hclaim hc)
  · exact hpref

/-- Sample-growth decision arithmetic: the 80-200 AU bin is
the bottleneck at n = 32; doubling it reaches 64, still below
the strict tier's 110, so Rubin-era growth and official
classification are separate gates and neither substitutes
for the other in the declared numbers. -/
theorem sample_gates_separate :
    reproN80200 = 32 ∧ 2 * reproN80200 = 64
      ∧ 2 * reproN80200 < strictN
      ∧ reproN80400 < strictN
      ∧ strictN < moderateN := by
  unfold reproN80200 strictN reproN80400 moderateN
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Main: falsification criteria. Revival and kill are
disjoint, no current declared tier revives, strict and
moderate already kill the declared strength, the
wrong-direction tier cannot revive at its node, and
non-detection exclusion is conditional on completeness. -/
theorem falsification_criteria :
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
      ∧ ¬ HidesAt magDarkMercury150 22 := by
  exact ⟨fun sigma node h => revival_not_kill h,
    current_tiers_against_criteria.1,
    current_tiers_against_criteria.2.2.2.1,
    current_tiers_against_criteria.2.2.2.2.1,
    current_tiers_against_criteria.2.2.2.2.2.1,
    fun sigma h => wrong_direction_cannot_revive h,
    dark_mercury_hiding_window.1,
    dark_mercury_hiding_window.2.2.1⟩

/-- Main capstone fence: reproduction inside enclosures and
candidate-level, independent tiers below the floor and not
robust, direction scatter, degradation ordering with the
dark Mercury hiding state, Earth-mass brightness, and the
conditional naming preference. Candidate only, warp not
robust, no discovery claim: the fences are the headline. -/
theorem planet_y_capstone_fence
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
      ∧ (discovery → preference) := by
  exact ⟨repro_sigma_candidate_level.1,
    repro_sigma_candidate_level.2.2.2,
    repro_sigma_enclosure.2.1,
    warp_not_robust.1, warp_not_robust.2.1,
    node_direction_scatter.2.2.2.1,
    di_scenario_ordering.1,
    by have h1 := di_scenario_ordering.2.2.2.1
       have h2 := di_scenario_ordering.2.2.2.2.1; grind,
    earth_mass_bright_150.2.2.2.2.2.1,
    dark_mercury_hiding_window.1,
    dark_mercury_hiding_window.2.2.1,
    (naming_preference_conditional hclaim hpref hno).1,
    (naming_preference_conditional hclaim hpref hno).2⟩

end

end LeanPool.PlanetYWarp
