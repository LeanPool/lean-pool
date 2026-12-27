/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PlanetYWarp.Significance

/-!
# Classifier robustness thresholds

Candidate only. No discovery claim. The warp is not robust to
sample definition, and this module proves that verdict from
the declared tier significances under an explicit robustness
criterion.

The independent classification in the 2026-12-26 record is
SBDynT-like, not official SBDynT: three heuristic clones per
object over 0.5 Myr, against SBDynT's ninety covariance clones
over 10 Myr, and its strict tier rejects most of the paper's
Table 1 objects on a stability cut the paper did not apply.
Classifier mismatch runs both ways, and that limitation is
part of the claim: this module does not refute Siraj, Chyba
and Tremaine (2025). It proves that, on the declared
independent tiers, no tier reaches the candidate floor, the
best tier is still below two sigma, node directions scatter
far from the paper node, and therefore the warp fails the
declared robustness criterion below. Official SBDynT on the
current catalog, plus Rubin-era sample growth, remains the
decisive replication; that sentence is a fence, not a result.
-/

namespace LeanPool.PlanetYWarp

public section

/-- Declared robustness criterion: a warp reading is robust
across a family of sample definitions when every tier in the
family clears the candidate floor. The criterion is declared
here so the verdict is checkable; it is not a law of
statistics. -/
@[expose] def RobustAcross (tiers : List Rat) : Prop :=
  ∀ sigma ∈ tiers, candidateFloor ≤ sigma

/-- The declared independent tiers at 80-400 AU: strict,
moderate, any-clone non-librating, strict with condition code
at most 3, non-librating with condition code at most 3. -/
@[expose] def independentTiers : List Rat :=
  [strictSigma, moderateSigma, anyCloneSigma, strictCc3Sigma,
    nonlibCc3Sigma]

theorem tier_ordering :
    strictSigma < moderateSigma
      ∧ moderateSigma < anyCloneSigma
      ∧ anyCloneSigma < nonlibCc3Sigma
      ∧ nonlibCc3Sigma < strictCc3Sigma
      ∧ strictCc3Sigma < candidateFloor
      ∧ candidateFloor < reproSigma80400 := by
  unfold strictSigma moderateSigma anyCloneSigma nonlibCc3Sigma
    strictCc3Sigma candidateFloor reproSigma80400
  refine ⟨by grind, by grind, by grind, by grind, by grind,
    by grind⟩

theorem every_tier_below_floor :
    ∀ sigma ∈ independentTiers, sigma < candidateFloor := by
  intro sigma h
  unfold independentTiers strictSigma moderateSigma anyCloneSigma
    strictCc3Sigma nonlibCc3Sigma candidateFloor at *
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> grind

theorem best_tier_is_cc3 :
    ∀ sigma ∈ independentTiers, sigma ≤ strictCc3Sigma := by
  intro sigma h
  unfold independentTiers strictSigma moderateSigma anyCloneSigma
    strictCc3Sigma nonlibCc3Sigma at *
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> grind

theorem worst_tier_is_strict :
    ∀ sigma ∈ independentTiers, strictSigma ≤ sigma := by
  intro sigma h
  unfold independentTiers strictSigma moderateSigma anyCloneSigma
    strictCc3Sigma nonlibCc3Sigma at *
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> grind

/-- The headline robustness verdict: the declared independent
tiers do not satisfy the declared robustness criterion, and
in fact every tier fails the candidate floor individually.
Warp not robust, in checkable form. -/
theorem warp_not_robust :
    ¬ RobustAcross independentTiers
      ∧ (∀ sigma ∈ independentTiers, sigma < candidateFloor)
      ∧ (∀ sigma ∈ independentTiers, ¬ CandidateLevel sigma) := by
  refine ⟨?_, every_tier_below_floor, ?_⟩
  · intro h
    have hmem : strictSigma ∈ independentTiers := by
      unfold independentTiers; simp
    have hle := h strictSigma hmem
    have hlt := every_tier_below_floor strictSigma hmem
    grind
  · intro sigma hmem hlevel
    have hlt := every_tier_below_floor sigma hmem
    unfold CandidateLevel at hlevel
    grind

/-- Robustness characterization: a family is robust exactly
when its minimum clears the floor, stated for a two-tier
family so the criterion's content is explicit, and robustness
is monotone under dropping tiers and under raising every
tier. -/
theorem robust_pair_iff {a b : Rat} :
    RobustAcross [a, b]
      ↔ candidateFloor ≤ a ∧ candidateFloor ≤ b := by
  unfold RobustAcross
  constructor
  · intro h
    constructor
    · exact h a (by simp)
    · exact h b (by simp)
  · intro h sigma hmem
    simp at hmem
    rcases hmem with rfl | rfl
    · exact h.1
    · exact h.2

theorem robust_of_subset {tiers tiers' : List Rat}
    (hsub : ∀ sigma ∈ tiers', sigma ∈ tiers)
    (h : RobustAcross tiers) : RobustAcross tiers' :=
  fun sigma hmem => h sigma (hsub sigma hmem)

theorem robust_singleton_iff {sigma : Rat} :
    RobustAcross [sigma] ↔ candidateFloor ≤ sigma := by
  unfold RobustAcross
  constructor
  · intro h; exact h sigma (by simp)
  · intro h tau hmem
    simp at hmem; rw [hmem]; exact h

theorem repro_alone_robust_but_family_not :
    RobustAcross [reproSigma80400]
      ∧ ¬ RobustAcross (reproSigma80400 :: independentTiers) := by
  constructor
  · rw [robust_singleton_iff]
    unfold candidateFloor reproSigma80400; grind
  · intro h
    have hmem : strictSigma ∈ reproSigma80400 :: independentTiers := by
      unfold independentTiers; simp
    have hle := h strictSigma hmem
    have hlt : strictSigma < candidateFloor := by
      unfold strictSigma candidateFloor; grind
    grind

/-- Drop ratios: the strict tier retains less than thirteen
percent of the reproduction significance, the moderate tier
less than twenty-four percent, and even the best independent
tier less than seventy-three percent. Sample definition is
the load-bearing wall, quantified. -/
theorem tier_drop_ratios :
    strictSigma / reproSigma80400 < 13 / 100
      ∧ moderateSigma / reproSigma80400 < 24 / 100
      ∧ anyCloneSigma / reproSigma80400 < 43 / 100
      ∧ strictCc3Sigma / reproSigma80400 < 73 / 100
      ∧ reproSigma80400 - strictSigma > 2 := by
  unfold strictSigma moderateSigma anyCloneSigma strictCc3Sigma
    reproSigma80400
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem tier_sample_sizes :
    reproN80400 < strictN ∧ strictN < moderateN
      ∧ moderateN < anyCloneN
      ∧ strictCc3N < strictN
      ∧ 2 * reproN80400 < strictN := by
  unfold reproN80400 strictN moderateN anyCloneN strictCc3N
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Classifier mismatch against the paper sample: only 13 of
46 Table 1 objects pass the strict tier and 25 of 46 the
moderate tier, so the strict tier is not paper-equivalent.
This fence travels with every robustness claim. -/
theorem classifier_mismatch :
    table1PassStrict / reproN80400 < 29 / 100
      ∧ table1PassModerate / reproN80400 < 55 / 100
      ∧ table1PassStrict < table1PassModerate
      ∧ table1PassModerate < reproN80400
      ∧ reproN80400 - table1PassStrict = 33 := by
  unfold table1PassStrict table1PassModerate reproN80400
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem strict_null_consistent :
    9 / 10 < strictNullFrac ∧ strictNullFrac < 1
      ∧ strictNullFrac - nullFrac80400 > 9 / 10 := by
  unfold strictNullFrac nullFrac80400
  refine ⟨by grind, by grind, by grind⟩

/-- Direction scatter: independent-tier nodes sit far from
the reproduced warp node, and the condition-code tier that
recovers partial significance points more than 150 degrees
away in node. Partial significance in the wrong direction is
not the paper warp returning. -/
theorem node_direction_scatter :
    31 < nodeDistance strictNode reproNode80400
      ∧ 14 < nodeDistance moderateNode reproNode80400
      ∧ 24 < nodeDistance strictCc3Node reproNode80400
      ∧ 150 < nodeDistance nonlibCc3Node reproNode80400
      ∧ nodeDistance nonlibCc3Node paperWarpNode > 170 := by
  unfold strictNode moderateNode strictCc3Node nonlibCc3Node
    reproNode80400 paperWarpNode nodeDistance absRat
  refine ⟨by split <;> split <;> grind,
    by split <;> split <;> grind,
    by split <;> split <;> grind,
    by split <;> split <;> grind,
    by split <;> split <;> grind⟩

theorem tier_inclinations_collapse :
    strictIncl < 2 ∧ moderateIncl < 3
      ∧ strictIncl / reproIncl80400 < 15 / 100
      ∧ moderateIncl / reproIncl80400 < 18 / 100
      ∧ strictCc3Incl < reproIncl80400 := by
  unfold strictIncl moderateIncl reproIncl80400 strictCc3Incl
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Sensitivity fences on the reproduction itself: removing
the high-inclination tail drops the Table 1 reading below
the candidate floor, while removing sednoids leaves it
candidate-level. The high-inclination objects carry much of
the signal; the sednoids do not. -/
theorem sensitivity_carriers :
    exclHighInclSigma < candidateFloor
      ∧ CandidateLevel exclSednoidSigma
      ∧ reproSigma80400 - exclHighInclSigma = 85 / 100
      ∧ reproSigma80400 - exclSednoidSigma < 21 / 100 := by
  unfold exclHighInclSigma candidateFloor exclSednoidSigma
    reproSigma80400 CandidateLevel evidenceBar candidateFloor
  refine ⟨by grind, ⟨by grind, by grind⟩, by grind, by grind⟩

/-- What robustness would take, inverted: every independent
tier would need to gain at least the stated margin to reach
the candidate floor, the strict tier more than 1.67 sigma.
No rounding of declared values closes that gap. -/
theorem robustness_gap :
    candidateFloor - strictSigma = 1671 / 1000
      ∧ candidateFloor - moderateSigma = 137 / 100
      ∧ candidateFloor - strictCc3Sigma = 22 / 1000
      ∧ ∀ sigma ∈ independentTiers,
          candidateFloor - sigma ≥ 22 / 1000 := by
  refine ⟨by unfold candidateFloor strictSigma; grind,
    by unfold candidateFloor moderateSigma; grind,
    by unfold candidateFloor strictCc3Sigma; grind, ?_⟩
  intro sigma hmem
  have h := best_tier_is_cc3 sigma hmem
  unfold candidateFloor strictCc3Sigma at *
  grind

/-- Main: classifier verdict. Every declared independent
tier is below the candidate floor, the family is not robust
under the declared criterion, drop ratios quantify the
collapse, and the classifier-mismatch fence (13 of 46 Table 1
objects passing strict) is part of the statement. -/
theorem classifier_not_robust :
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
      ∧ 9 / 10 < strictNullFrac := by
  exact ⟨warp_not_robust.1, warp_not_robust.2.1,
    tier_ordering.1, tier_ordering.2.1, tier_ordering.2.2.1,
    tier_ordering.2.2.2.1, tier_ordering.2.2.2.2.1,
    tier_drop_ratios.1, tier_drop_ratios.2.2.2.1,
    classifier_mismatch.1, strict_null_consistent.1⟩

/-- Main: direction mismatch and sensitivity carriers.
Independent nodes scatter tens of degrees from the reproduced
node, the partial-significance tier points the wrong way, and
the high-inclination tail carries the Table 1 signal below
the floor when removed. -/
theorem classifier_direction_mismatch :
    31 < nodeDistance strictNode reproNode80400
      ∧ 150 < nodeDistance nonlibCc3Node reproNode80400
      ∧ strictIncl / reproIncl80400 < 15 / 100
      ∧ exclHighInclSigma < candidateFloor
      ∧ CandidateLevel exclSednoidSigma
      ∧ candidateFloor - strictSigma = 1671 / 1000 := by
  exact ⟨node_direction_scatter.1,
    node_direction_scatter.2.2.2.1,
    tier_inclinations_collapse.2.2.1,
    sensitivity_carriers.1, sensitivity_carriers.2.1,
    robustness_gap.1⟩

end

end LeanPool.PlanetYWarp
