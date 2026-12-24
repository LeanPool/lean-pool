/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200UncodedHeld

/-! # Frozen C200 v1: one thermal register, three distinct recovery tasks -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 C200.Coding.InnerBits Filter Finset
open scoped NNReal ENNReal

/-- The exact finite-depth bounds in the paper's Eq. (6), for the ideal
    whole-origin observer. This does not silently discard physical mixing error
    at a finite read time or give the reader timestamps. -/
def PrintedOriginBounds (D : ℕ) (u T : ℝ) : Prop :=
  let p := thermalSite u T
  ∀ (K : ℕ) (dec : (Fin K → G D) → G D → ℝ≥0∞) (_ : ∀ y, ∑ g, dec y g ≤ 1),
    experiment K (chargeMass p D) (fun g y => (dec y g).toReal) ≤ (1 - rho p K / 2) ^ D ∧
      experiment K (chargeMass p D)
          (fun g y => chargeLoss g (originDecoder K D (chargeMass p D) y)) ≤
        D * (Real.sqrt (1 - (integerCapacity p) ^ 2) ^ K / 2)

/-- The paper's best uncoded fair success, given the entire exact held
    charge. A maximizing deterministic shift attains the limit; no randomized
    rule beats it, and the true one-site maximum parity bounds it. -/
def PrintedCommandBounds (D : ℕ) (u T : ℝ) : Prop :=
  let p := thermalSite u T
  ∃ z : G D,
    (∀ y, ∑ g, guessShift z y g = 1) ∧
      uncodedFair p (guessShift z) = integerCharge p D z ∧
        integerCharge p D z ≤ parityPeak p ^ D ∧
          ∀ dec : G D → G D → ℝ≥0∞,
            (∀ y, ∑ g, dec y g ≤ 1) → uncodedFair p dec ≤ integerCharge p D z

/-- The actual observed physical code and its paid resources, the ideal
    whole-origin comparison both finitely and logarithmically, and the optimal
    uncoded fair command comparison. All use the same original integer charge,
    Gaussian parameters, and original physical depth, not overlapping substitutes. -/
theorem frozen_three_tasks {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
    (rc : r < integerCapacity (thermalSite u T)) :
    let k := logExtra (integerCapacity (thermalSite u T)) r
    ∃ A : ℕ,
      ∃ ri ro : ℚ,
        0 < ri ∧
          0 < ro ∧
            ri < 1 ∧
              ro < 1 ∧
                ∃ M prec num den : ℕ,
                  0 < M ∧
                    0 < prec ∧
                      0 < den ∧
                        ∃ c : ℝ,
                          0 < c ∧
                            ∀ᶠ D : ℕ in atTop,
                              StreamPhysicalAt U Temp tp k r c ri ro M prec num den A 1 D ∧
                                OperatingAt (k + 1) D u T ∧
                                  PrintedOriginBounds D u T ∧ PrintedCommandBounds D u T :=
  by
  intro k
  obtain ⟨A, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ok⟩ :=
    observed_log_operational U Temp tp rp rc
  refine ⟨A, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ?_⟩
  filter_upwards [ok] with D proof
  exact
    ⟨proof.1, proof.2, fun K dec norm => thermal_exact_origin u tp D K dec norm,
      optimal_fair_command _ (thermalSite_norm u tp)⟩
end C200.Physical.Patch.Array
