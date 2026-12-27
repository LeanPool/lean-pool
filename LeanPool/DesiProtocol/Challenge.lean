/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DesiProtocol.Basic
public import LeanPool.DesiProtocol.Holdout
public import LeanPool.DesiProtocol.PenaltyProtocol
public import LeanPool.DesiProtocol.Pinning
public import LeanPool.DesiProtocol.Protocol
public import LeanPool.DesiProtocol.Splits

namespace LeanPool.DesiProtocol

challenge_pair

theorem decisionOf_accept_iff_challenge {gs : List Gate} :
    decisionOf gs = .accept ↔ ∀ g ∈ gs, g = .pass := sorry

theorem decisionOf_reject_iff_challenge {gs : List Gate} :
    decisionOf gs = .reject ↔ Gate.fail ∈ gs := sorry

theorem decisionOf_abstain_iff_challenge {gs : List Gate} :
    decisionOf gs = .abstain ↔
      Gate.unknown ∈ gs ∧ Gate.fail ∉ gs := sorry

theorem marginDecision_zone_width_challenge {t m : Rat} (hm : 0 < m) :
    marginDecision (t - m) t m = .accept
      ∧ marginDecision (t + m) t m = .reject
      ∧ marginDecision t t m = .abstain
      ∧ (t + m) - (t - m) = 2 * m := sorry

theorem report_certifies_iff_challenge {r h eps : Rat} (hh : 0 ≤ h) :
    (∀ x : Rat, InReport r h x → absRat (x - r) ≤ eps)
      ↔ h / 2 ≤ eps := sorry

theorem declared_periods_not_pinned_challenge :
    InReport reportedPeriod1 reportResolution (2775 / 100)
      ∧ InReport reportedPeriod1 reportResolution (2785 / 100)
      ∧ (2785 / 100 : Rat) - 2775 / 100 = 1 / 10
      ∧ InReport reportedPeriod2 reportResolution (1255 / 100)
      ∧ InReport reportedPeriod2 reportResolution (1265 / 100)
      ∧ ¬ (∀ x : Rat,
          InReport reportedPeriod1 reportResolution x
            → absRat (x - reportedPeriod1) ≤ 1 / 100)
      ∧ ¬ (∀ x : Rat,
          InReport reportedPeriod2 reportResolution x
            → absRat (x - reportedPeriod2) ≤ 1 / 100) := sorry

theorem eight_point_split_fence_challenge {train holdout : Nat}
    (h : train + holdout = declaredPoints) :
    (7 ≤ train → holdout ≤ 1)
      ∧ (2 ≤ holdout → train ≤ declaredParams)
      ∧ (train ≤ declaredParams → train - declaredParams = 0) := sorry

theorem best_split_selection_bias_challenge {scores : List Rat}
    {preregistered : Rat} (h : preregistered ∈ scores) :
    listMin scores ≤ preregistered
      ∧ listMin [3, 1, 2] < 3
      ∧ listMin [3, 1, 2] = 1 := sorry

theorem posthoc_penalty_vacuity_challenge {gain : Rat} {extra : Nat}
    (hgain : 0 < gain) (hextra : 0 < extra) :
    (∃ penalty : Rat, 0 ≤ penalty ∧ penaltyWin gain penalty extra)
      ∧ (∃ penalty : Rat, 0 ≤ penalty
          ∧ ¬ penaltyWin gain penalty extra) := sorry

theorem penalty_interval_abstain_zone_challenge {gain lo hi : Rat}
    {extra : Nat} (hextra : 0 ≤ (extra : Rat)) (hle : lo ≤ hi) :
    (¬ (∀ penalty : Rat, lo ≤ penalty → penalty ≤ hi
          → penaltyWin gain penalty extra)
      ∧ ¬ (∀ penalty : Rat, lo ≤ penalty → penalty ≤ hi
          → ¬ penaltyWin gain penalty extra))
      ↔ lo * extra < gain ∧ gain ≤ hi * extra := sorry

theorem blinded_verdict_invariance_challenge {Dataset Summary : Type}
    {blind : Dataset → Summary} {decide : Summary → Decision}
    {d1 d2 : Dataset} (h : blind d1 = blind d2) :
    blindedVerdict blind decide d1
      = blindedVerdict blind decide d2 := sorry

theorem epoch_partition_counts_challenge (cutoff : Rat)
    (epochs : List Rat) :
    (earlyEpochs cutoff epochs).length
        + (lateEpochs cutoff epochs).length
      = epochs.length := sorry

theorem holdout_margin_stability_challenge {s s' t m u : Rat}
    (hm : 0 < m) (hu : absRat (s' - s) ≤ u) :
    (s ≤ t - m - u → marginDecision s' t m = .accept)
      ∧ (t + m + u ≤ s → marginDecision s' t m = .reject) := sorry

theorem protocol_decision_table_challenge :
    (allGateCombos.filter (fun g =>
      protocolDecision g.1 g.2.1 g.2.2.1 g.2.2.2
        = .accept)).length = 1
      ∧ (allGateCombos.filter (fun g =>
          protocolDecision g.1 g.2.1 g.2.2.1 g.2.2.2
            = .reject)).length = 65
      ∧ (allGateCombos.filter (fun g =>
          protocolDecision g.1 g.2.1 g.2.2.1 g.2.2.2
            = .abstain)).length = 15 := sorry

theorem protocol_capstone_fence_challenge :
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
      ∧ Decision.abstain ≠ .reject := sorry

theorem protocol_no_single_fix_decides_challenge :
    (∀ x : Rat, InReport reportedPeriod1 (1 / 50) x
        → absRat (x - reportedPeriod1) ≤ 1 / 100)
      ∧ protocolDecision .pass .unknown .unknown .unknown
        = .abstain
      ∧ protocolDecision .unknown .pass .unknown .unknown
        = .abstain
      ∧ protocolDecision .unknown .unknown .pass .unknown
        = .abstain
      ∧ protocolDecision .unknown .unknown .unknown .pass
        = .abstain := sorry

end LeanPool.DesiProtocol
