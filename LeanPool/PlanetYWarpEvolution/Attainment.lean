/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYWarpEvolution.Evolution

/-!
# Planet Y warp evolution: attainment

Candidate only. No discovery claim. Claims only what
Lean proves.

Attainment is the finite-time question the static
record cannot ask: what does the evolved state reach,
exactly, and what does it provably never reach?

For the tilt, the answer is sharp. With unit
precession the evolved tilt equals the forced plane
if and only if the state started there, or retention
is zero and at least one step has run. Strict
contraction approaches without arriving. Conversely,
any prescribed target tilt is attained at any
prescribed time by an explicitly constructed initial
tilt (un-contract and un-precess the target
deviation), and that attainment does not determine
the full state: accumulator and sample ride along
freely.

For significance, attainment of a bar is an exact
if-and-only-if in the accumulated batch gain:
evidence is attained after `t` batches exactly when
`t * batchGain` covers the shortfall, discovery
exactly when it covers the larger shortfall, and
discovery attainment implies evidence attainment
while the converse fails on the declared numbers.
An explicit batch gain attaining either bar exactly
after any prescribed positive number of batches is
constructed. On the declared record (`deltaLogL =
3.68`, `n = 46`), one declared doubling batch
(gain `3.68`, batch `46`) attains evidence and not
discovery, two batches still do not attain
discovery, and three do. That is conditional
arithmetic on a declared gain, not a forecast: the
gain is an input, and Rubin-era data will supply
whatever it supplies.
-/

namespace LeanPool.PlanetYWarpEvolution

public section

/-! ## Tilt attainment: the sharp criterion -/

theorem tiltScale_eq_zero_iff {c : Rat} {u : Tilt} :
    tiltScale c u = tiltZero ↔ c = 0 ∨ u = tiltZero := by
  constructor
  · intro h
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hx : c * u.x = 0 := by
        have h1 := congrArg Tilt.x h
        simpa [tiltScale, tiltZero] using h1
      have hy : c * u.y = 0 := by
        have h1 := congrArg Tilt.y h
        simpa [tiltScale, tiltZero] using h1
      apply tilt_ext <;> simp [tiltZero] <;> grind
  · intro h
    rcases h with rfl | rfl
    · exact tiltScale_zero u
    · exact tiltScale_tiltZero c

theorem rotPow_eq_zero_iff {a b : Rat}
    (hunit : a * a + b * b = 1) {t : Nat} {u : Tilt} :
    rotPow a b t u = tiltZero ↔ u = tiltZero := by
  constructor
  · intro h
    have hnorm : normSq u = 0 := by
      have h1 := normSq_rotPow_unit hunit t u
      rw [h, normSq_zero] at h1
      exact h1.symm
    exact normSq_eq_zero_iff.mp hnorm
  · intro h; rw [h]; exact rotPow_zero_tilt a b t

theorem deviation_evolve_eq_zero_iff {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) (t : Nat) :
    deviation p (evolve p s t) = tiltZero ↔
      powR p.retention t = 0 ∨ s.tilt = p.forced := by
  rw [deviation_evolve, tiltScale_eq_zero_iff,
    rotPow_eq_zero_iff hunit]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (tilt_eq_forced_of_deviation_eq_zero h)
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr
        (deviation_eq_zero_of_tilt_eq_forced h)

/-- **Main 6: finite-time tilt attainment, iff.**
With unit precession, the evolved tilt equals the
forced plane after `t` steps if and only if the state
started on the forced plane, or retention is zero
and at least one step has run. In particular, for
nonzero retention a state off the forced plane never
attains it in finite time, however strict the
contraction: approach is not arrival, and no finite
evolution of the declared dynamics manufactures the
forced plane out of a deviation. -/
theorem finite_time_attainment_iff {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) (t : Nat) :
    (evolve p s t).tilt = p.forced ↔
      s.tilt = p.forced ∨ (0 < t ∧ p.retention = 0) := by
  have hdev : (evolve p s t).tilt = p.forced ↔
      deviation p (evolve p s t) = tiltZero := by
    constructor
    · intro h
      exact deviation_eq_zero_of_tilt_eq_forced h
    · intro h
      exact tilt_eq_forced_of_deviation_eq_zero h
  rw [hdev, deviation_evolve_eq_zero_iff hunit]
  constructor
  · intro h
    rcases h with h | h
    · right
      by_cases ht : 0 < t
      · exact ⟨ht, (powR_eq_zero_iff ht).mp h⟩
      · have ht0 : t = 0 := by omega
        subst ht0
        rw [powR_zero] at h
        grind
    · exact Or.inl h
  · intro h
    rcases h with h | ⟨ht, hr⟩
    · exact Or.inr h
    · left
      exact (powR_eq_zero_iff ht).mpr hr

/-- Corollary fence: nonzero retention, off-plane
start, no finite-time attainment, at any time. -/
theorem never_attains_forced {p : WarpParams}
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (hr : p.retention ≠ 0) {s : WarpState}
    (hs : s.tilt ≠ p.forced) (t : Nat) :
    (evolve p s t).tilt ≠ p.forced := by
  intro h
  rcases (finite_time_attainment_iff hunit s t).mp h
    with h1 | ⟨_, h2⟩
  · exact hs h1
  · exact hr h2

/-! ## Explicit attainment constructions -/

/-- The explicitly constructed initial state attaining
a prescribed target tilt after `t` steps: un-contract
by `1 / retention ^ t` and un-precess the target
deviation, keeping accumulator and sample from the
given state. -/
@[expose] def attainingState (p : WarpParams)
    (s : WarpState) (target : Tilt) (t : Nat) :
    WarpState where
  tilt := tiltAdd p.forced
    (tiltScale (1 / powR p.retention t)
      (rotPowInv p.rotA p.rotB t
        (tiltSub target p.forced)))
  deltaLogL := s.deltaLogL
  sample := s.sample

theorem deviation_attainingState (p : WarpParams)
    (s : WarpState) (target : Tilt) (t : Nat) :
    deviation p (attainingState p s target t) =
      tiltScale (1 / powR p.retention t)
        (rotPowInv p.rotA p.rotB t
          (tiltSub target p.forced)) := by
  unfold deviation attainingState
  simp only []
  rw [tiltSub_add_cancel]

theorem attainingState_attains {p : WarpParams}
    (hr : p.retention ≠ 0)
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) (target : Tilt) (t : Nat) :
    (evolve p (attainingState p s target t) t).tilt =
      target := by
  have hpow : powR p.retention t ≠ 0 := powR_ne_zero hr t
  have hscale : powR p.retention t *
      (1 / powR p.retention t) = 1 := by grind
  rw [tilt_evolve, deviation_attainingState,
    rotPow_scale, rotPow_rotPowInv hunit,
    tiltScale_scale, hscale, tiltScale_one]
  exact tiltAdd_sub_cancel _ _

/-- **Main 7: driven attainment constructions.**
Three explicit constructions, each attaining exactly
what it claims and nothing more. (1) Any prescribed
target tilt is attained after any prescribed number
of steps by the constructed initial state, with
accumulator and sample carried from the given state.
(2) After any prescribed positive number of batches,
the explicit batch gain `(evidenceD - deltaLogL) / t`
attains the evidence bar exactly. (3) The explicit
batch gain `(discoveryD - deltaLogL) / t` attains the
discovery bar exactly, and exceeds the evidence gain
by exactly `8 / t`. Constructions (2) and (3) name
the gain that would be needed; they do not claim
any real survey delivers it. -/
theorem driven_attainment_constructions {p : WarpParams}
    (hr : p.retention ≠ 0)
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) (target : Tilt) {t : Nat}
    (ht : 0 < t) :
    (evolve p (attainingState p s target t) t).tilt =
        target ∧
      (attainingState p s target t).deltaLogL =
        s.deltaLogL ∧
      (attainingState p s target t).sample =
        s.sample ∧
      (evolve { p with
          batchGain := (evidenceD - s.deltaLogL) / t }
        s t).deltaLogL = evidenceD ∧
      (evolve { p with
          batchGain := (discoveryD - s.deltaLogL) / t }
        s t).deltaLogL = discoveryD ∧
      (discoveryD - s.deltaLogL) / t -
          (evidenceD - s.deltaLogL) / t = 8 / t := by
  have htR : (t : Rat) ≠ 0 := by
    have h : (0 : Rat) < t := by
      exact_mod_cast ht
    grind
  refine ⟨attainingState_attains hr hunit s target t,
    rfl, rfl, ?_, ?_, ?_⟩
  · rw [deltaLogL_evolve]; grind
  · rw [deltaLogL_evolve]; grind
  · unfold discoveryD evidenceD; grind

/-- **Main 8: attainment is not unique.** The same
target tilt is attained at the same time by two
genuinely different initial states (accumulators
differing by exactly `1`), so tilt attainment does
not determine the state; and the evidence bar is
attained after `t` batches both by the exact gain
and by twice that gain, with different evolved
accumulators whenever the shortfall is nonzero.
Attainment is a property of a history, not a
fingerprint of one. -/
theorem attainment_nonunique {p : WarpParams}
    (hr : p.retention ≠ 0)
    (hunit : p.rotA * p.rotA + p.rotB * p.rotB = 1)
    (s : WarpState) (target : Tilt) {t : Nat}
    (ht : 0 < t)
    (hshort : s.deltaLogL ≠ evidenceD) :
    ∃ s1 s2 : WarpState,
      (evolve p s1 t).tilt = target ∧
      (evolve p s2 t).tilt = target ∧
      s2.deltaLogL = s1.deltaLogL + 1 ∧
      s1 ≠ s2 ∧
      (evolve { p with
          batchGain := (evidenceD - s.deltaLogL) / t }
        s t).deltaLogL = evidenceD ∧
      (evidenceD <
        (evolve { p with
            batchGain :=
              2 * ((evidenceD - s.deltaLogL) / t) }
          s t).deltaLogL ∨
      (evolve { p with
            batchGain :=
              2 * ((evidenceD - s.deltaLogL) / t) }
          s t).deltaLogL < evidenceD) := by
  have htR : (t : Rat) ≠ 0 := by
    have h : (0 : Rat) < t := by exact_mod_cast ht
    grind
  refine ⟨attainingState p s target t,
    attainingState p
      { s with deltaLogL := s.deltaLogL + 1 } target t,
    attainingState_attains hr hunit s target t,
    attainingState_attains hr hunit _ target t,
    rfl, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg WarpState.deltaLogL h
    simp [attainingState] at h1
    grind
  · rw [deltaLogL_evolve]; grind
  · rw [deltaLogL_evolve]
    have hkey : (t : Rat) *
        (2 * ((evidenceD - s.deltaLogL) / t)) =
        2 * (evidenceD - s.deltaLogL) := by grind
    rw [hkey]
    by_cases hlt : s.deltaLogL < evidenceD
    · left; grind
    · right; grind

/-! ## Significance attainment: exact criteria -/

/-- Generic bar criterion: a bar is attained after
`t` batches if and only if the accumulated gain
covers the shortfall. -/
theorem attains_bar_iff (p : WarpParams) (s : WarpState)
    (bar : Rat) (t : Nat) :
    bar ≤ (evolve p s t).deltaLogL ↔
      bar - s.deltaLogL ≤ (t : Rat) * p.batchGain := by
  rw [deltaLogL_evolve]; constructor <;> intro h <;> grind

theorem never_attains_bar_of_nonpos_gain
    {p : WarpParams} (hg : p.batchGain ≤ 0)
    {s : WarpState} {bar : Rat}
    (hs : s.deltaLogL < bar) (t : Nat) :
    (evolve p s t).deltaLogL < bar := by
  rw [deltaLogL_evolve]
  have ht : (0 : Rat) ≤ t := by exact_mod_cast Nat.zero_le t
  have hmul : (t : Rat) * p.batchGain ≤ 0 := by
    have h := Rat.mul_le_mul_of_nonneg_left hg ht
    grind
  grind

theorem attains_bar_mono_of_nonneg_gain
    {p : WarpParams} (hg : 0 ≤ p.batchGain)
    (s : WarpState) {bar : Rat} {m t : Nat}
    (hm : bar ≤ (evolve p s m).deltaLogL) (hmt : m ≤ t) :
    bar ≤ (evolve p s t).deltaLogL := by
  rw [deltaLogL_evolve] at hm ⊢
  have hcast : (m : Rat) ≤ t := by exact_mod_cast hmt
  have hmul := Rat.mul_le_mul_of_nonneg_right hcast hg
  grind

/-- **Main 9: evidence attainment, iff.** The evolved
accumulator reaches the evidence bar (`3` sigma,
`deltaLogL = 9 / 2`) after `t` batches if and only if
the accumulated gain covers the shortfall
`9 / 2 - deltaLogL`; with non-positive batch gain a
state below evidence never attains it; with
non-negative gain attainment persists to all later
times. On the declared record the shortfall is
exactly `41 / 50`. -/
theorem evidence_attainment_iff (p : WarpParams)
    (s : WarpState) (t : Nat) :
    (evidenceD ≤ (evolve p s t).deltaLogL ↔
      evidenceD - s.deltaLogL ≤
        (t : Rat) * p.batchGain) ∧
    (p.batchGain ≤ 0 → s.deltaLogL < evidenceD →
      (evolve p s t).deltaLogL < evidenceD) ∧
    (0 ≤ p.batchGain →
      evidenceD ≤ (evolve p s t).deltaLogL →
      ∀ u : Nat, t ≤ u →
        evidenceD ≤ (evolve p s u).deltaLogL) ∧
    evidenceD - declaredDeltaLogL = 41 / 50 := by
  refine ⟨attains_bar_iff p s evidenceD t, ?_, ?_,
    declared_evidence_shortfall⟩
  · intro hg hs
    exact never_attains_bar_of_nonpos_gain hg hs t
  · intro hg hle u htu
    exact attains_bar_mono_of_nonneg_gain hg s hle htu

/-- **Main 10: discovery attainment, iff, and the
evidence fence.** The discovery bar (`5` sigma,
`deltaLogL = 25 / 2`) is attained after `t` batches
if and only if accumulated gain covers the discovery
shortfall; discovery attainment implies evidence
attainment at the same time; the bars differ by
exactly `8` in `deltaLogL` units; and on the declared
record the discovery shortfall is exactly `441 / 50`,
more than ten times the evidence shortfall. Evidence
is not discovery, in exact arithmetic. -/
theorem discovery_attainment_iff (p : WarpParams)
    (s : WarpState) (t : Nat) :
    (discoveryD ≤ (evolve p s t).deltaLogL ↔
      discoveryD - s.deltaLogL ≤
        (t : Rat) * p.batchGain) ∧
    (discoveryD ≤ (evolve p s t).deltaLogL →
      evidenceD ≤ (evolve p s t).deltaLogL) ∧
    discoveryD - evidenceD = 8 ∧
    discoveryD - declaredDeltaLogL = 441 / 50 ∧
    10 * (evidenceD - declaredDeltaLogL) <
      discoveryD - declaredDeltaLogL := by
  refine ⟨attains_bar_iff p s discoveryD t, ?_,
    discovery_gap_from_evidence,
    declared_discovery_shortfall, ?_⟩
  · intro h
    have hbars := bars_ordered
    grind
  · unfold discoveryD evidenceD declaredDeltaLogL
    grind

/-! ## The declared doubling batches -/

/-- Declared doubling parameters: each batch adds the
declared accumulator again (`batchGain = 3.68`) and
`46` objects, the sample-doubling scenario of the
static record, as a declared input. Retention and
precession are set to the identity chart values
because this scenario is about the accumulator; the
tilt clauses of the theorem do not use them. -/
@[expose] def declaredDoublingParams : WarpParams where
  retention := 1
  rotA := 1
  rotB := 0
  forced := tiltZero
  batchGain := declaredDeltaLogL
  batchSize := declaredSample

/-- Declared starting state: accumulator `3.68`,
sample `46`, tilt at the reference plane. -/
@[expose] def declaredState : WarpState where
  tilt := tiltZero
  deltaLogL := declaredDeltaLogL
  sample := declaredSample

/-- **Main 11: declared doubling attainment.**
Conditional on the declared doubling gain, exactly:
at time `0` the state is candidate-level and below
evidence; after one batch the accumulator is
`184 / 25`, attaining evidence and not discovery,
sample `92`; after two batches `276 / 25`, still
below discovery, sample `138`; after three batches
`368 / 25`, attaining discovery, sample `184`. The
gain is a declared scenario input, not a prediction
that any survey delivers it; if the real gain is
smaller, Main 9 and Main 10 give the exact covering
condition instead. No discovery is claimed. -/
theorem declared_doubling_attainment :
    (floorD ≤ declaredState.deltaLogL ∧
      declaredState.deltaLogL < evidenceD) ∧
    (evolve declaredDoublingParams declaredState 1).deltaLogL =
        184 / 25 ∧
    evidenceD ≤
        (evolve declaredDoublingParams declaredState 1).deltaLogL ∧
    (evolve declaredDoublingParams declaredState 1).deltaLogL <
        discoveryD ∧
    (evolve declaredDoublingParams declaredState 1).sample =
        92 ∧
    (evolve declaredDoublingParams declaredState 2).deltaLogL =
        276 / 25 ∧
    (evolve declaredDoublingParams declaredState 2).deltaLogL <
        discoveryD ∧
    (evolve declaredDoublingParams declaredState 2).sample =
        138 ∧
    (evolve declaredDoublingParams declaredState 3).deltaLogL =
        368 / 25 ∧
    discoveryD ≤
        (evolve declaredDoublingParams declaredState 3).deltaLogL ∧
    (evolve declaredDoublingParams declaredState 3).sample =
        184 := by
  have h1 := deltaLogL_evolve declaredDoublingParams
    declaredState 1
  have h2 := deltaLogL_evolve declaredDoublingParams
    declaredState 2
  have h3 := deltaLogL_evolve declaredDoublingParams
    declaredState 3
  have hn1 := sample_evolve declaredDoublingParams
    declaredState 1
  have hn2 := sample_evolve declaredDoublingParams
    declaredState 2
  have hn3 := sample_evolve declaredDoublingParams
    declaredState 3
  refine ⟨⟨declared_candidate_level.1,
    declared_candidate_level.2.1⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    simp only [declaredState, declaredDoublingParams,
      declaredDeltaLogL]
    grind
  · rw [h1]
    simp only [declaredState, declaredDoublingParams,
      declaredDeltaLogL, evidenceD]
    grind
  · rw [h1]
    simp only [declaredState, declaredDoublingParams,
      declaredDeltaLogL, discoveryD]
    grind
  · rw [hn1]
    simp only [declaredState, declaredDoublingParams,
      declaredSample]
  · rw [h2]
    simp only [declaredState, declaredDoublingParams,
      declaredDeltaLogL]
    grind
  · rw [h2]
    simp only [declaredState, declaredDoublingParams,
      declaredDeltaLogL, discoveryD]
    grind
  · rw [hn2]
    simp only [declaredState, declaredDoublingParams,
      declaredSample]
  · rw [h3]
    simp only [declaredState, declaredDoublingParams,
      declaredDeltaLogL]
    grind
  · rw [h3]
    simp only [declaredState, declaredDoublingParams,
      declaredDeltaLogL, discoveryD]
    grind
  · rw [hn3]
    simp only [declaredState, declaredDoublingParams,
      declaredSample]
end

end LeanPool.PlanetYWarpEvolution
