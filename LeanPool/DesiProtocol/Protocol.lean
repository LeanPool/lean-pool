/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DesiProtocol.Holdout
public import LeanPool.DesiProtocol.PenaltyProtocol
public import LeanPool.DesiProtocol.Pinning

/-!
# The combined protocol: when it decides and when it abstains

Candidate model only. Claims only what is proved here.

The four protocol gates are pinning (unrounded periods, phases,
and amplitudes pinned before unblinding), split (disjoint,
pre-registered, holdout-decided), penalty (selected in advance,
gain outside the abstention zone), and holdout (blinded, epoch
partitioned, verdict locked before unblinding). This module
combines them into the single decision rule and applies it to
the declared record.

On the current record the pinning gate is `unknown`: periods are
reported at one decimal, and `Pinning` proves that cannot
certify a hundredth-of-a-Gyr pin. With any gate unknown and none
failed, the protocol abstains. That abstention is the honest
headline: the present record is a chosen fit awaiting a
protocol, not a prediction that has passed one. The decision
table makes the asymmetry exact: of the 81 combinations of four
three-valued gates, exactly one accepts, 65 reject, and 15
abstain. Acceptance is the narrow outcome by design.

Nothing here restates the readout results of `DesiOscillation`
(beat, chi-squared drift, identifiability, falsification bands).
Declared inputs are chosen-fit and flagged. Sources: DESI DR2,
arXiv:2503.14738 and arXiv:2503.14739; Planck 2018,
arXiv:1807.06209; Joseph Bolle, DESI prediction note,
https://doi.org/10.5281/zenodo.24614099 (CC BY), main paper
https://doi.org/10.5281/zenodo.24525538 (CC BY); this code is
Apache-2.0. Greg D. Partin's C19 work is distinct context; no
C19 result is used here.
-/

namespace LeanPool.DesiProtocol

public section

/-- The four protocol gates, in registration order: pinning,
split, penalty, holdout. -/
@[expose] def protocolDecision
    (pinning split penalty holdout : Gate) : Decision :=
  decisionOf [pinning, split, penalty, holdout]

theorem protocolDecision_accept_iff
    {pinning split penalty holdout : Gate} :
    protocolDecision pinning split penalty holdout = .accept
      ↔ pinning = .pass ∧ split = .pass ∧ penalty = .pass
        ∧ holdout = .pass := by
  unfold protocolDecision
  rw [decisionOf_accept_iff]
  constructor
  · intro h
    exact ⟨h pinning (by simp), h split (by simp),
      h penalty (by simp), h holdout (by simp)⟩
  · intro h g hg
    simp at hg
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases hg with
    | inl hg => rw [hg]; exact h1
    | inr hg =>
      cases hg with
      | inl hg => rw [hg]; exact h2
      | inr hg =>
        cases hg with
        | inl hg => rw [hg]; exact h3
        | inr hg => rw [hg]; exact h4

theorem protocolDecision_reject_iff
    {pinning split penalty holdout : Gate} :
    protocolDecision pinning split penalty holdout = .reject
      ↔ pinning = .fail ∨ split = .fail ∨ penalty = .fail
        ∨ holdout = .fail := by
  unfold protocolDecision
  rw [decisionOf_reject_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    cases h with
    | inl h => exact Or.inl h.symm
    | inr h =>
      cases h with
      | inl h => exact Or.inr (Or.inl h.symm)
      | inr h =>
        cases h with
        | inl h => exact Or.inr (Or.inr (Or.inl h.symm))
        | inr h => exact Or.inr (Or.inr (Or.inr h.symm))
  · intro h
    cases h with
    | inl h => exact Or.inl h.symm
    | inr h =>
      cases h with
      | inl h => exact Or.inr (Or.inl h.symm)
      | inr h =>
        cases h with
        | inl h => exact Or.inr (Or.inr (Or.inl h.symm))
        | inr h => exact Or.inr (Or.inr (Or.inr h.symm))

theorem protocolDecision_abstain_iff
    {pinning split penalty holdout : Gate} :
    protocolDecision pinning split penalty holdout = .abstain
      ↔ (pinning = .unknown ∨ split = .unknown
          ∨ penalty = .unknown ∨ holdout = .unknown)
        ∧ pinning ≠ .fail ∧ split ≠ .fail
        ∧ penalty ≠ .fail ∧ holdout ≠ .fail := by
  unfold protocolDecision
  rw [decisionOf_abstain_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    obtain ⟨hunk, hnf⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases hunk with
      | inl h => exact Or.inl h.symm
      | inr h =>
        cases h with
        | inl h => exact Or.inr (Or.inl h.symm)
        | inr h =>
          cases h with
          | inl h => exact Or.inr (Or.inr (Or.inl h.symm))
          | inr h => exact Or.inr (Or.inr (Or.inr h.symm))
    · intro hf; exact hnf (Or.inl hf.symm)
    · intro hf; exact hnf (Or.inr (Or.inl hf.symm))
    · intro hf; exact hnf (Or.inr (Or.inr (Or.inl hf.symm)))
    · intro hf; exact hnf (Or.inr (Or.inr (Or.inr hf.symm)))
  · intro h
    obtain ⟨hunk, h1, h2, h3, h4⟩ := h
    constructor
    · cases hunk with
      | inl h => exact Or.inl h.symm
      | inr h =>
        cases h with
        | inl h => exact Or.inr (Or.inl h.symm)
        | inr h =>
          cases h with
          | inl h => exact Or.inr (Or.inr (Or.inl h.symm))
          | inr h => exact Or.inr (Or.inr (Or.inr h.symm))
    · intro hmem
      cases hmem with
      | inl h => exact h1 h.symm
      | inr h =>
        cases h with
        | inl h => exact h2 h.symm
        | inr h =>
          cases h with
          | inl h => exact h3 h.symm
          | inr h => exact h4 h.symm

/-- One failed gate rejects however good the rest are, including
when other gates are still unknown: failure does not wait. -/
theorem protocol_one_fail_rejects
    {pinning split penalty holdout : Gate}
    (h : pinning = .fail) :
    protocolDecision pinning split penalty holdout
      = .reject :=
  protocolDecision_reject_iff.mpr (Or.inl h)

/-- One unknown gate blocks acceptance however good the rest
are: excellence elsewhere does not substitute for a missing
pin, split, penalty registration, or holdout. -/
theorem protocol_one_unknown_blocks
    {split penalty holdout : Gate} :
    protocolDecision .unknown split penalty holdout
      ≠ .accept := by
  intro h
  have := protocolDecision_accept_iff.mp h
  simp at this

/-- Upgrading a single unknown gate to pass while another stays
unknown still abstains: the protocol decides only when nothing
is unknown. -/
theorem protocol_partial_upgrade_abstains :
    protocolDecision .pass .unknown .pass .pass = .abstain
      ∧ protocolDecision .pass .pass .unknown .pass = .abstain
      ∧ protocolDecision .pass .pass .pass .unknown = .abstain
      ∧ protocolDecision .unknown .pass .pass .pass
        = .abstain := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem protocol_all_pass_accepts :
    protocolDecision .pass .pass .pass .pass = .accept := rfl

theorem protocol_all_unknown_abstains :
    protocolDecision .unknown .unknown .unknown .unknown
      = .abstain := rfl

theorem protocol_all_fail_rejects :
    protocolDecision .fail .fail .fail .fail = .reject := rfl

/-- All 81 combinations of four three-valued gates. -/
@[expose] def allGateCombos : List (Gate × Gate × Gate × Gate) :=
  [Gate.pass, Gate.fail, Gate.unknown].flatMap fun a =>
  [Gate.pass, Gate.fail, Gate.unknown].flatMap fun b =>
  [Gate.pass, Gate.fail, Gate.unknown].flatMap fun c =>
  [Gate.pass, Gate.fail, Gate.unknown].map fun d => (a, b, c, d)

theorem allGateCombos_length : allGateCombos.length = 81 := by
  decide

/-- MAIN. The decision table, counted exactly: of 81 gate
combinations, 1 accepts, 65 reject, 15 abstain. Acceptance is
the narrow outcome by design; most of the table is rejection,
and the abstention band is precisely the combinations with no
failure and at least one unknown. -/
theorem protocol_decision_table :
    (allGateCombos.filter (fun g =>
      protocolDecision g.1 g.2.1 g.2.2.1 g.2.2.2
        = .accept)).length = 1
      ∧ (allGateCombos.filter (fun g =>
          protocolDecision g.1 g.2.1 g.2.2.1 g.2.2.2
            = .reject)).length = 65
      ∧ (allGateCombos.filter (fun g =>
          protocolDecision g.1 g.2.1 g.2.2.1 g.2.2.2
            = .abstain)).length = 15 := by
  refine ⟨by decide, by decide, by decide⟩

theorem protocol_table_sums :
    1 + 65 + 15 = 81 := rfl

/-- The declared record's gate state: pinning unknown because
periods are reported at one decimal and cannot certify a
hundredth-of-a-Gyr pin; the remaining gates are not registered
in the record either, so they are unknown, not passed. -/
@[expose] def declaredGateState :
    Gate × Gate × Gate × Gate :=
  (.unknown, .unknown, .unknown, .unknown)

/-- MAIN. Capstone fence: on the declared record the protocol
abstains. The pinning obstruction is proved from the reporting
resolution, acceptance would require all four gates to pass,
any single failure would reject, and abstention is neither
acceptance nor rejection. The current record is a chosen fit
awaiting a protocol, not a prediction that has passed one. -/
theorem protocol_capstone_fence :
    protocolDecision declaredGateState.1 declaredGateState.2.1
        declaredGateState.2.2.1 declaredGateState.2.2.2
      = .abstain
      ∧ ¬ (∀ x : Rat,
          InReport reportedPeriod1 reportResolution x
            → absRat (x - reportedPeriod1) ≤ 1 / 100)
      ∧ (∀ pinning split penalty holdout : Gate,
          protocolDecision pinning split penalty holdout
              = .accept
            → pinning = .pass ∧ split = .pass
              ∧ penalty = .pass ∧ holdout = .pass)
      ∧ (∀ pinning split penalty holdout : Gate,
          pinning = .fail
            → protocolDecision pinning split penalty holdout
              = .reject)
      ∧ Decision.abstain ≠ .accept
      ∧ Decision.abstain ≠ .reject := by
  refine ⟨rfl, declared_periods_not_pinned.2.2.2.2.2.1,
    fun p s q h => protocolDecision_accept_iff.mp,
    fun p s q h hf => protocol_one_fail_rejects hf,
    abstain_ne_accept, abstain_ne_reject⟩

/-- What would change the verdict: publishing unrounded periods
at resolution at most `1/50` certifies a hundredth-of-a-Gyr pin,
moving pinning from unknown toward pass, but the protocol still
abstains until split, penalty, and holdout are also registered
and passed. No single fix decides. -/
theorem protocol_no_single_fix_decides :
    (∀ x : Rat, InReport reportedPeriod1 (1 / 50) x
        → absRat (x - reportedPeriod1) ≤ 1 / 100)
      ∧ protocolDecision .pass .unknown .unknown .unknown
        = .abstain
      ∧ protocolDecision .unknown .pass .unknown .unknown
        = .abstain
      ∧ protocolDecision .unknown .unknown .pass .unknown
        = .abstain
      ∧ protocolDecision .unknown .unknown .unknown .pass
        = .abstain := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro x hx
  exact report_resolution_sufficient (by norm_num) (by norm_num) x hx

end

end LeanPool.DesiProtocol
