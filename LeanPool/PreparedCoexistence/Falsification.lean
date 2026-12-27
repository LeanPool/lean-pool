/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Line
public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.PhaseSeparation

/-!
# Prepared coexistence obstruction: thresholds and capstone

Candidate only. No rational common tangent exists.
Reflected-pair comparison unconditional and reuses
PreparedStability coupledDelta and kappaCrit comparison.
Integer pair 87, 635 exact threshold. Greg D. Partin C19
credited distinctly, not coauthor.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## Two-site coupling threshold -/

/-- Two-site energy difference, general reflected pair: the
pair `x, 722 - x` against the uniform reference pair, at
coupling `kappa`, differs by the tilted cubic profile plus
the coupling cost `2 * kappa * (x - 361)^2`. -/
theorem two_site_reflected_difference (S0 kappa x : Rat) :
    stabChainEnergy S0 kappa [x, 722 - x]
      - stabChainEnergy S0 kappa [361, 361]
    = 2 * ((x - 361) ^ 6 / (4 * 19 ^ 8) - (x - 361) ^ 2 / 4)
      + 2 * kappa * (x - 361) ^ 2 := by
  have hpair := stabChainEnergy_pair S0 kappa x (722 - x)
  have hunif := stabChainEnergy_pair S0 kappa 361 361
  have havg := reflected_average_exact S0 x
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
  have hdiff := two_site_reflected_difference S0 kappa x
  have htpos : 0 < (x - 361) ^ 2 :=
    sq_pos_of_ne_coex (by grind)
  have hsign := mul_sign_coex (t := 2 * (x - 361) ^ 2)
    (d := kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
    (by grind)
  have hdiff_eq : stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * (x - 361) ^ 2
        * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8))) := by
    grind
  have hcoupled : stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 (x - 361) := by
    have havg := reflected_average_exact S0 x
    unfold coupledDelta splitDelta
    simp only [compF_polynomial]
    grind
  refine ⟨hcoupled, hdiff_eq, ?_, ?_⟩
  · constructor
    · intro hk
      have hneg : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          < 0 := by grind
      have := hsign.1.mp hneg
      grind
    · intro hk
      have hneg : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          < 0 := hsign.1.mpr (by grind)
      grind
  · constructor
    · intro hk
      have hzero : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          = 0 := by grind
      have := hsign.2.1.mp hzero
      grind
    · intro hk
      have hzero : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          = 0 := hsign.2.1.mpr (by grind)
      grind

/-- Far reflected pairs lose at nonnegative coupling: once
`(x - 361)^4 ≥ 19^8`, the general threshold is at or below
zero, so the uniform pair is no worse than the reflected
pair for every `kappa ≥ 0`. Coexistence winning is a
bounded-window phenomenon, not a tail effect. -/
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

/-- Integer pair coupling threshold, unconditional specialization
of general reflected pair at displacement 274. No rational
coexistence pair or 1/6 attained threshold is claimed. -/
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
      unfold coupledDelta splitDelta
      simp only [compF_polynomial]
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
