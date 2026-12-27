/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYWarpEvolution.Classifier

/-!
# Planet Y warp evolution: falsification and capstone

Candidate only. No discovery claim. Claims only what
Lean proves.

Declared revival and kill criteria for the evolving
state, stated before any new data arrives. Revival:
the accumulator attains the evidence bar and the
tilt alignment with the declared node direction is
positive. Kill: the accumulator falls below the kill
line (`1` sigma, `deltaLogL = 1 / 2`). The criteria
are disjoint; the declared record sits in neither,
candidate-level limbo, which is exactly its status;
a wrong-direction state under identity precession
with non-positive forced alignment never revives at
any time; a killed accumulator under non-positive
batch gain stays killed; and no declared classifier
tier revives, each being below even the candidate
floor. Non-detection exclusion is not asserted
anywhere: it would be conditional on search
completeness, which this package does not model.

The capstone collects the dynamical verdict in one
statement: closed-form evolution, strict contraction
without finite-time arrival, exact attainment
criteria for evidence and discovery, the declared
doubling arithmetic, classifier no-reattainment, and
disjoint falsification criteria, with the declared
record below discovery throughout. Candidate only;
the warp is not robust; no discovery claim.
-/

namespace LeanPool.PlanetYWarpEvolution

public section

/-- Declared revival criterion for an evolved state:
evidence attained and tilt alignment with the
declared node direction `u` positive. -/
@[expose] def Revives (s : WarpState) (u : Tilt) : Prop :=
  evidenceD ≤ s.deltaLogL ∧ 0 < dot s.tilt u

/-- Declared kill criterion: accumulator below the
kill line. -/
@[expose] def Killed (s : WarpState) : Prop :=
  s.deltaLogL < killD

theorem revival_kill_disjoint (s : WarpState) (u : Tilt) :
    ¬ (Revives s u ∧ Killed s) := by
  intro h
  have hbars := bars_ordered
  unfold Revives Killed at h
  grind

theorem declared_neither_revives_nor_killed (u : Tilt) :
    ¬ Revives declaredState u ∧ ¬ Killed declaredState := by
  unfold Revives Killed declaredState declaredDeltaLogL
    evidenceD killD
  constructor <;> intro h <;> grind

/-- Wrong-direction persistence: identity precession,
non-positive forced alignment, non-positive initial
deviation alignment, non-negative retention. The
evolved alignment stays non-positive at every time,
so the state never revives, whatever the accumulator
does. -/
theorem wrong_direction_never_revives {p : WarpParams}
    (ha : p.rotA = 1) (hb : p.rotB = 0)
    (hr : 0 ≤ p.retention)
    {s : WarpState} {u : Tilt}
    (hforced : dot p.forced u ≤ 0)
    (hdev : dot (deviation p s) u ≤ 0) (t : Nat) :
    dot (evolve p s t).tilt u ≤ 0 ∧
      ¬ Revives (evolve p s t) u := by
  have hpow := powR_nonneg hr t
  have hmul : powR p.retention t *
      dot (deviation p s) u ≤ 0 := by
    have h := Rat.mul_le_mul_of_nonneg_left hdev hpow
    grind
  have halign : dot (evolve p s t).tilt u ≤ 0 := by
    rw [alignment_evolve_identity ha hb]; grind
  constructor
  · exact halign
  · intro hrev
    unfold Revives at hrev
    grind

theorem killed_persists {p : WarpParams}
    (hg : p.batchGain ≤ 0) {s : WarpState}
    (hk : Killed s) (t : Nat) :
    Killed (evolve p s t) := by
  unfold Killed at hk ⊢
  exact never_attains_bar_of_nonpos_gain hg hk t

theorem tier_never_revives_sigma (t : Nat) :
    tierSigma (t + 1) < floorSigma ∧
      tierSigma (t + 1) < 3 ∧
      tierSigma (t + 1) < 5 := by
  have h := tierSigma_succ_lt_floor t
  unfold floorSigma at h
  exact ⟨tierSigma_succ_lt_floor t, by grind, by grind⟩

/-- **Main 14: falsification criteria for the
evolution.** Revival (evidence attained, alignment
positive) and kill (accumulator below the kill line)
are disjoint for every state; the declared record
satisfies neither, candidate-level limbo; a
wrong-direction state under the stated hypotheses
never revives at any time; a killed state under
non-positive batch gain stays killed at every time;
and every declared classifier tier is below the
candidate floor, evidence, and discovery in sigma.
Criteria are declared conventions, stated in
advance; no exclusion from non-detection is claimed. -/
theorem falsification_evolution_criteria
    {p : WarpParams} (ha : p.rotA = 1) (hb : p.rotB = 0)
    (hr : 0 ≤ p.retention) (hg : p.batchGain ≤ 0)
    {s : WarpState} {u : Tilt}
    (hforced : dot p.forced u ≤ 0)
    (hdev : dot (deviation p s) u ≤ 0)
    (hk : Killed s) (t : Nat) :
    (¬ (Revives (evolve p s t) u ∧
      Killed (evolve p s t))) ∧
    (¬ Revives declaredState u ∧
      ¬ Killed declaredState) ∧
    ¬ Revives (evolve p s t) u ∧
    Killed (evolve p s t) ∧
    tierSigma (t + 1) < floorSigma := by
  exact ⟨revival_kill_disjoint _ u,
    declared_neither_revives_nor_killed u,
    (wrong_direction_never_revives ha hb hr hforced
      hdev t).2,
    killed_persists hg hk t,
    tierSigma_succ_lt_floor t⟩

/-- **Main 15: capstone fence.** The dynamical
verdict in one statement, on the declared record and
the declared dynamics only. The declared state is
candidate-level and below evidence and discovery;
one declared doubling batch attains evidence and not
discovery while three attain discovery, conditional
on the declared gain; every declared classifier tier
is below the candidate floor and never re-attains it
under further filtering; a state off the forced
plane with nonzero retention never attains it in
finite time; revival and kill are disjoint and the
declared record meets neither. Candidate only. The
warp is not robust. No discovery claim, no naming
right, no priority claim is asserted; any naming
preference would be conditional on a future
discovery by others. -/
theorem capstone_planet_y_warp_evolution
    {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (hr : p.retention ≠ 0)
    {s : WarpState} (hs : s.tilt ≠ p.forced)
    {c : Rat} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (u : Tilt) (t : Nat) :
    (floorD ≤ declaredDeltaLogL ∧
      declaredDeltaLogL < evidenceD ∧
      declaredDeltaLogL < discoveryD) ∧
    (evidenceD ≤
        (evolve declaredDoublingParams
          declaredState 1).deltaLogL ∧
      (evolve declaredDoublingParams
          declaredState 1).deltaLogL < discoveryD ∧
      discoveryD ≤
        (evolve declaredDoublingParams
          declaredState 3).deltaLogL) ∧
    (tierSigma (t + 1) < floorSigma ∧
      filterEvolve c (tierSigma (t + 1)) t <
        floorSigma) ∧
    (evolve p s t).tilt ≠ p.forced ∧
    (¬ (Revives declaredState u ∧
      Killed declaredState)) ∧
    (¬ Revives declaredState u ∧
      ¬ Killed declaredState) := by
  have hdouble := declared_doubling_attainment
  have htier := classifier_no_reattainment hc0 hc1
    (tierSigma_nonneg (t + 1))
    (tierSigma_succ_lt_floor t) t
  exact ⟨declared_candidate_level,
    ⟨hdouble.2.2.1, hdouble.2.2.2.1,
      hdouble.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨tierSigma_succ_lt_floor t, htier.2.2⟩,
    never_attains_forced hunit hr hs t,
    revival_kill_disjoint declaredState u,
    declared_neither_revives_nor_killed u⟩

end

end LeanPool.PlanetYWarpEvolution
