/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Line
public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.PhaseSeparation

/-!
# Prepared coexistence obstruction: thresholds and capstone

No rational common tangent exists in the stated model.
For a reflected pair away from the reference density, the
energy comparison specializes PreparedStability's coupled
energy and critical-coupling results. The integer pair
`87, 635` is one rational specialization. The C19 action
is due to Greg D. Partin.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## Two-site coupling threshold -/

private theorem reflected_pair_excess_eq_coupledDelta (S0 kappa x : Rat) :
    stabChainEnergy S0 kappa [x, 722 - x] - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 (x - 361) := by
  have hleft : 361 + (x - 361) = x := by grind
  have hright : 361 - (x - 361) = 722 - x := by grind
  simpa only [hleft, hright] using stabSplitPair_excess_eq_coupledDelta S0 kappa 361 (x - 361)

/-- Two-site energy difference, general reflected pair: the
pair `x, 722 - x` against the uniform reference pair, at
coupling `kappa`, differs by the tilted cubic profile plus
the coupling cost `2 * kappa * (x - 361)^2`. -/
theorem two_site_reflected_difference (S0 kappa x : Rat) :
    stabChainEnergy S0 kappa [x, 722 - x]
      - stabChainEnergy S0 kappa [361, 361]
    = 2 * ((x - 361) ^ 6 / (4 * 19 ^ 8) - (x - 361) ^ 2 / 4)
      + 2 * kappa * (x - 361) ^ 2 := by
  rw [reflected_pair_excess_eq_coupledDelta, coupledDelta, splitDelta_361]
  grind

/-! ## General reflected pair threshold -/

/-- General reflected-pair coupling threshold. Away from
the reference density, the reflected pair beats the uniform
pair exactly when
`kappa < 1 / 4 - (x - 361)^4 / (4 * 19^8)`, ties at
equality, and loses above. Far out it turns negative, so at
nonnegative coupling uniformity wins there. The threshold
curve is exact, with no refit. -/
theorem two_site_reflected_threshold_general
    (S0 kappa x : Rat) (hx : x ≠ 361) :
    stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 (x - 361)
    ∧ stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * (x - 361) ^ 2
        * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
    ∧ (stabChainEnergy S0 kappa [x, 722 - x]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8))
    ∧ (stabChainEnergy S0 kappa [x, 722 - x]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)) := by
  have hd : x - 361 ≠ 0 := by grind
  have hcoupled := reflected_pair_excess_eq_coupledDelta S0 kappa x
  have hcritical : kappaCrit 361 (x - 361) = 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8) := by
    rw [kappaCrit_361]
    grind
  have hneg := coupledDelta_neg_iff (kappa := kappa) (S0 := S0) (y := 361) hd
  have hzero := coupledDelta_eq_zero_iff (kappa := kappa) (S0 := S0) (y := 361) hd
  rw [hcritical, ← hcoupled] at hneg hzero
  refine ⟨hcoupled, ?_, ?_, ?_⟩
  · rw [hcoupled, coupledDelta_eq_factor, hcritical]
    grind
  · grind
  · grind

/-- Far reflected pairs lose at nonnegative coupling: once
`(x - 361)^4 ≥ 19^8`, the general threshold is at or below
zero, so the uniform pair is no worse than the reflected
pair for every `kappa ≥ 0`. -/
theorem uniform_wins_far_reflected (S0 kappa x : Rat)
    (hx : x ≠ 361) (hfar : 19 ^ 8 ≤ (x - 361) ^ 4)
    (hkappa : 0 ≤ kappa) :
    stabChainEnergy S0 kappa [361, 361]
      ≤ stabChainEnergy S0 kappa [x, 722 - x] := by
  have hgen := two_site_reflected_threshold_general
    S0 kappa x hx
  by_cases heq : stabChainEnergy S0 kappa [x, 722 - x]
      < stabChainEnergy S0 kappa [361, 361]
  · exfalso
    have hk := hgen.2.2.1.mp heq
    grind
  · grind

/-- Specialize the general reflected-pair comparison to the
integer pair of displacements `-274` and `274`. -/
theorem integer_pair_coupling_threshold (S0 kappa : Rat) :
    stabChainEnergy S0 kappa [87, 635]
        - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 274
    ∧ (stabChainEnergy S0 kappa [87, 635]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 11347157265 / 67934252164)
    ∧ (stabChainEnergy S0 kappa [87, 635]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 11347157265 / 67934252164) := by
  have hgen := two_site_reflected_threshold_general S0 kappa 87 (by grind)
  have e : (722 : Rat) - 87 = 635 := by grind
  rw [← e]
  refine ⟨?_, ?_, ?_⟩
  · have h := hgen.1
    have heven : coupledDelta kappa S0 361 (87 - 361)
        = coupledDelta kappa S0 361 274 := by
      rw [coupledDelta_eq_factor, coupledDelta_eq_factor, kappaCrit_361, kappaCrit_361]
      grind
    grind
  · constructor <;> intro h
    · have := hgen.2.2.1.mp h; grind
    · exact hgen.2.2.1.mpr (by grind)
  · constructor <;> intro h
    · have := hgen.2.2.2.mp h; grind
    · exact hgen.2.2.2.mpr (by grind)

/-- Capstone conjunction of separate unconditional facts:
no rational common tangent, strict minorant, reflected-pair
threshold reusing coupledDelta, integer pair threshold. -/
theorem capstone_prepared_coexistence (S0 kappa x : Rat) :
    (∀ a b : Rat, ¬ CommonTangent S0 a b)
    ∧ (∀ y : Rat, minorantLine S0 y < compF S0 y)
    ∧ (x ≠ 361 →
        (stabChainEnergy S0 kappa [x, 722 - x]
            < stabChainEnergy S0 kappa [361, 361]
          ↔ kappa < 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
    ∧ (stabChainEnergy S0 kappa [87, 635]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 11347157265 / 67934252164) := by
  refine ⟨fun a b => no_rational_common_tangent S0 a b,
    fun y => (minorant_global_strict S0 y).1, ?_,
    (integer_pair_coupling_threshold S0 kappa).2.1⟩
  intro hx
  exact (two_site_reflected_threshold_general S0 kappa x hx).2.2.1
