/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.MuonProtocol.Basic
public import LeanPool.MuonProtocol.Blinding
public import LeanPool.MuonProtocol.Decision
public import LeanPool.MuonProtocol.ErrorBudget
public import LeanPool.MuonProtocol.Methods

namespace LeanPool.MuonProtocol

challenge_pair

theorem blind_threshold_equivariant :
    ∀ (b t x : Rat),
    passes (t + b) (x + b) ↔ passes t x
    := sorry

theorem blind_fixed_threshold_can_flip :
    ∀ {b t : Rat} (_hb : b ≠ 0),
    ∃ x, ¬ (passes t (x + b) ↔ passes t x)
    := sorry

theorem posthoc_threshold_always_decides :
    ∀ (x : Rat),
    (∃ t, passes t x) ∧ (∃ t, ¬ passes t x)
    := sorry

theorem verdict_trichotomy :
    ∀ {lo hi t : Rat} (_h : lo ≤ hi),
    (DecidesAbove lo hi t ∧ ¬ DecidesBelow lo hi t
        ∧ ¬ Straddles lo hi t)
      ∨ (DecidesBelow lo hi t ∧ ¬ DecidesAbove lo hi t
        ∧ ¬ Straddles lo hi t)
      ∨ (Straddles lo hi t ∧ ¬ DecidesAbove lo hi t
        ∧ ¬ DecidesBelow lo hi t)
    := sorry

theorem centered_on_threshold_never_decides :
    ∀ {t r : Rat} (_hr : 0 < r),
    Straddles (t - r) (t + r) t
      ∧ ¬ DecidesAbove (t - r) (t + r) t
      ∧ ¬ DecidesBelow (t - r) (t + r) t
    := sorry

theorem shrinking_decides_off_threshold :
    ∀ {c t r : Rat} (_hct : c ≠ t)
    (_hr : r < absRat (c - t)) (_hr0 : 0 ≤ r),
    (t < c → DecidesAbove (c - r) (c + r) t)
      ∧ (c < t → DecidesBelow (c - r) (c + r) t)
    := sorry

theorem threshold_separates_iff_gap :
    ∀ {aLo aHi bLo bHi : Rat},
    (∃ t, DecidesBelow aLo aHi t ∧ DecidesAbove bLo bHi t)
      ↔ aHi < bLo
    := sorry

theorem totalSq_between :
    ∀ {a b rho : Rat} (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (_hlo : -1 ≤ rho) (_hhi : rho ≤ 1),
    (a - b) * (a - b) ≤ totalSq a b rho
      ∧ totalSq a b rho ≤ (a + b) * (a + b)
    := sorry

theorem declared_lattice_dominates_variance :
    latticeErr * latticeErr > 9 * (expErr * expErr)
      ∧ expErr * expErr < totalSq latticeErr expErr 0 / 10
    := sorry

theorem experimental_improvement_cannot_decide :
    ∀ e : Rat, 0 ≤ e →
      38 * 38 < totalSq latticeErr e 0
    := sorry

theorem bins_needed_at_signal_top :
    ∀ {n : Nat} {z : Rat} (_hz : z ≤ signalHi)
    (_hz0 : 0 ≤ z) (_h : 9 ≤ combinedSq n z),
    36 ≤ n
    := sorry

theorem closer_method_midpoint_iff :
    ∀ {a b x : Rat} (_hab : a < b),
    absRat (x - a) < absRat (x - b) ↔ x < (a + b) / 2
    := sorry

theorem robust_method_decision_iff :
    ∀ {a b ra rb : Rat} (_hab : a < b),
    (∃ t, DecidesBelow (a - ra) (a + ra) t
        ∧ DecidesAbove (b - rb) (b + rb) t)
      ↔ ra + rb < b - a
    := sorry

theorem tolerance_agreement_not_transitive :
    ∀ {tol : Rat} (_htol : 0 < tol),
    AgreesWithin tol 0 tol
      ∧ AgreesWithin tol tol (2 * tol)
      ∧ ¬ AgreesWithin tol 0 (2 * tol)
    := sorry

theorem capstone_protocol_decision_limits :
    Straddles (residual - residualErr)
        (residual + residualErr) 0
      ∧ (∀ b t : Rat, b ≠ 0 →
          ∃ x, ¬ (passes t (x + b) ↔ passes t x))
      ∧ (∀ x : Rat, (∃ t, passes t x) ∧ (∃ t, ¬ passes t x))
      ∧ (∀ n : Nat, ∀ z : Rat, z ≤ signalHi → 0 ≤ z →
          9 ≤ combinedSq n z → 36 ≤ n)
      ∧ (∀ n : Nat, ∀ z : Rat, z ≤ signalLo → 0 ≤ z →
          9 ≤ combinedSq n z → 100 ≤ n)
      ∧ (∀ e : Rat, 0 ≤ e → 38 * 38 < totalSq latticeErr e 0)
      ∧ (∃ t, DecidesBelow (residual - residualErr)
            (residual + residualErr) t
          ∧ DecidesAbove (dispersiveResidual - residualErr)
              (dispersiveResidual + residualErr) t)
    := sorry

end LeanPool.MuonProtocol
