/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FundedPhysical
public import LeanPool.ConservedThermalRegister.C200ClosedHold
public import LeanPool.ConservedThermalRegister.C200Separation

/-! # Frozen v1: one physical coding, sparse-clock and fair-origin operational statement -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Jump Filter Finset
open scoped NNReal ENNReal Topology

/-- A sparse contact budget and the exact physical time for all K reports,
not K unit-cost samples. The exported alphabet uses precisely K*D bits. -/
def SparseOperatingAt (K D : ℕ) (u T : ℝ) : Prop :=
  (0 < logBudget D ∧ logBudget D ≤ D ∧ (logBudget D : ℝ) < D / Real.log ((D : ℝ) + 2) + 1) ∧
    Fintype.card (Fin K → G D) = 2 ^ (K * D) ∧
      ∀ (η p : ℝ),
        0 < η →
          η ≤ 1 →
            ((D : ℝ) + 2) ^ (-p) ≤ η →
              K * paperElapsed D (logBudget D) u T η ≤
                (K * readExponent u T 1 * rateScale T) *
                  ((D : ℝ) + 2) ^ (p + 10 * costSlope T + 1)

theorem sparse_operating_at (K D : ℕ) (hd : 0 < D) (u : ℝ) {T : ℝ} (tp : 0 < T) :
    SparseOperatingAt K D u T :=
  by
  obtain ⟨mp, mx, mr, _⟩ := logBudget_spec hd
  exact ⟨⟨mp, mx, mr⟩, output_card .., fun _ _ a b c => total_elapsed_poly hd K u tp a b c⟩

/-- Only the ideal fair-origin observer is used in this logarithmic necessary
and sufficient reference count, in contrast with the funded physical message
code. There is no claim that arbitrary extra trajectory information is bounded. -/
def FairOriginAt (D : ℕ) (u T : ℝ) : Prop :=
  ∀ {ε : ℝ},
    0 < ε →
      ε ≤ 1 / 2 →
        ∀ K : ℕ,
          (∀ (dec : (Fin K → G D) → G D → ℝ≥0∞),
              (∀ y, ∑ g, dec y g ≤ 1) →
                1 - ε ≤
                    experiment K (chargeMass (thermalSite u T) D)
                      (fun g y => (dec y g).toReal) →
                  Real.log ((D : ℝ) / (4 * ε)) / (-Real.log (originBase u T)) ≤ K) ∧
            (Real.log ((D : ℝ) / (2 * ε)) / (-Real.log (liftBase u T)) ≤ K →
              experiment K (chargeMass (thermalSite u T) D)
                  (fun g y =>
                    chargeLoss g (originDecoder K D (chargeMass (thermalSite u T) D) y)) ≤
                ε)

theorem fair_origin_at (D : ℕ) (hd : 0 < D) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (cp : 0 < integerCapacity (thermalSite u T)) : FairOriginAt D u T :=
  by
  intro ε he hb K
  exact
    ⟨fun dec norm ok => origin_log_necessary u tp hd dec norm he hb ok, fun enough =>
      origin_log_sufficient u tp cp hd he enough⟩

/-- The core 3.4 operational contrast, on one frozen physical register and
at the *same* depth and physical parameters: a fixed report count and
polynomial gate/time coded storage versus logarithmically many ideal reports
for exact fair-origin recovery. Finite deterministic hold times all have
their actual original charge-conserving, Gibbs-stationary jump kernel. -/
theorem funded_operational_separation {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
    (low : r < integerCapacity (thermalSite u T)) :
    ∃ A k : ℕ,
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
                              FundedPhysicalAt U Temp tp k r c ri ro M prec num den A 1 D ∧
                                SparseOperatingAt (k + 1) D u T ∧
                                  FairOriginAt D u T ∧
                                    ∀ t : ℝ≥0,
                                      (∀ x : Fin (D + 2) → ℤ, ∑' y, oldHold u T t x y = 1) ∧
                                        (∀ y : Fin (D + 2) → ℤ,
                                            ∑' x, gibbsProduct u T x * oldHold u T t x y =
                                              gibbsProduct u T y) ∧
                                          ∀ x y : Fin (D + 2) → ℤ,
                                            oldHold u T t x y ≠ 0 →
                                              specimenCharge y = specimenCharge x :=
  by
  obtain ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ok⟩ :=
    funded_physical_all_rates U Temp tp rp low
  refine ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ?_⟩
  filter_upwards [ok, eventually_gt_atTop 0] with D code hd
  refine ⟨code, sparse_operating_at _ _ hd u tp, fair_origin_at D hd u tp (rp.trans low), ?_⟩
  intro t; obtain ⟨norm, sta⟩ := oldHold_stationary (d := D) u tp t
  exact
    ⟨norm, sta, fun _ _ nz => by
      by_contra different
      exact nz (oldHold_charge_support u T t different)⟩
end C200.Physical.Patch.Array
