/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ProposalLedger

/-! # The all-rate code's exact number of exported bits and sparse physical work -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 C200.Coding C200.Coding.InnerBits C200.Coding.Resource Filter Finset Jump
open scoped NNReal ENNReal Topology

/-- Nonnegative realization of exactly the deterministic physical interval
used to stop each native read. It is not a sampler budget in place of time. -/
def paperTau (D m : ℕ) (u T η : ℝ) : ℝ≥0 :=
  (paperElapsed D m u T η).toNNReal

theorem paperTau_val (D m : ℕ) (u T : ℝ) {η : ℝ} (hp : 0 < η) :
    (paperTau D m u T η : ℝ) = paperElapsed D m u T η :=
  by
  have base := base_pos hp D m
  have pg : 0 ≤ (paperGap D m T η : ℝ) := NNReal.coe_nonneg _
  apply Real.coe_toNNReal
  unfold paperElapsed readInterval readExponent; positivity

/-- Complete sparse-clock resource statement. The K*D-bit alphabet and
real time, expected number of attempted dry updates, physical support at
every deterministic hold duration, and ideal-origin bounds share D,u,T. -/
structure OperatingAt (K D : ℕ) (u T : ℝ) : Prop where
  /-- Sparse placement and real elapsed time, for every admissible η. -/
  placement : SparseOperatingAt K D u T
  /-- Logarithmic ideal origin-report count, necessary and sufficient. -/
  exactOrigin : FairOriginAt D u T
  /-- The original two-anchor hold never leaks the binary write's charge. -/
  closedHold :
    ∀ t : ℝ≥0,
      (∀ x : Fin (D + 2) → ℤ, ∑' y, oldHold u T t x y = 1) ∧
        (∀ y : Fin (D + 2) → ℤ,
            ∑' x, gibbsProduct u T x * oldHold u T t x y = gibbsProduct u T y) ∧
          ∀ x y : Fin (D + 2) → ℤ, oldHold u T t x y ≠ 0 → specimenCharge y = specimenCharge x
  /-- Every positive time read uses the actual sign-marked proposals;
    the two anchors and the old triples are not misbilled as extras. -/
  extra :
    ∀ (md : 0 < D) {η : ℝ} (hp : 0 < η) (h₁ : η ≤ 1),
      let m := logBudget D
      let τ := paperTau D m u T η
      let s := 3 * (design D m).length - 2
      s ≤ m ∧
        (τ : ℝ) = paperElapsed D m u T η ∧
          extraAttempts (logBudget_spec md).1 (logBudget_spec md).2.1 hp h₁ (K * τ) =
            ENNReal.ofReal (2 * (s : ℝ) * η * K * (τ : ℝ))

/-- One uniform resource certificate valid at any nonempty depth, not tied
to one existential choice of the coding constants. -/
theorem operatingAt_of_positive (K D : ℕ) (dpos : 0 < D) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (cx : 0 < integerCapacity (thermalSite u T)) : OperatingAt K D u T :=
  by
  refine ⟨sparse_operating_at K D dpos u tp, fair_origin_at D dpos u tp cx, ?_, ?_⟩
  · intro t; obtain ⟨n, s⟩ := oldHold_stationary (d := D) u tp t
    exact ⟨n, s, fun _ _ nz => by by_contra bad; exact nz (oldHold_charge_support u T t bad)⟩
  · intro md η hp h₁ m τ s
    obtain ⟨h0, hmax, _, _⟩ := logBudget_spec md
    have z : s ≤ m := by simpa [s, contact_card] using (anchor_and_tip h0 hmax).2.2.2
    exact ⟨z, paperTau_val D m u T hp, K_extraAttempts h0 hmax hp h₁ K τ⟩

/-- Frozen v1 same-specimen operational result. The resource witness includes
the expected actual extra proposals, not an asserted or imposed count cap.
The ideal fair-origin contrast does not condition on a perfectly mixed
finite-time read. -/
theorem complete_operating_code {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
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
                                OperatingAt (k + 1) D u T :=
  by
  obtain ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ok⟩ :=
    funded_physical_all_rates U Temp tp rp low
  refine ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ?_⟩
  filter_upwards [ok, eventually_gt_atTop 0] with D code hd
  exact ⟨code, operatingAt_of_positive _ D hd u tp (rp.trans low)⟩
end C200.Physical.Patch.Array
