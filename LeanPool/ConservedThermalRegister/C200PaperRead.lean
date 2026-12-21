/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FixedKPhysical
public import LeanPool.ConservedThermalRegister.PhysicalClock

/-! # Paper Read -/

@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology
namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Entropy.Pulse Filter

/-- Per-attempt lower spectral rate for the manuscript's marked η read clocks. -/
def paperGap (d m : ℕ) (T η : ℝ) :=
  rate (5 * (1 + d / m)) T (ENNReal.ofReal (η / clockBase d m η))
/-- Actual total signed proposal intensity: both signs of each old source at
rate one and both signs at each additional dry contact at rate η. -/
def paperClock (d m : ℕ) (η : ℝ) (hη : 0 < η) : ℝ≥0 :=
  ⟨2 * clockBase d m η, by positivity [base_pos hη d m]⟩

/-- The manuscript's exact scheduler gives a strictly positive, bounded
discrete-step spectral rate before converting to physical elapsed time. -/
theorem paperGap_bounds (d m : ℕ) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < paperGap d m T η ∧ paperGap d m T η ≤ 2 :=
  by
  have z :=
    rate_bounds (5 * (1 + d / m)) T (ENNReal.ofReal_pos.mpr (div_pos hη (base_pos hη d m)))
  exact ⟨z.1, by change rate _ _ _ ≤ 2; exact_mod_cast z.2.trans (by norm_num : (1 : ℝ) ≤ 2)⟩

/-- Attach the already checked variational estimate to the literal weighted raw
bank in the original d+2 coordinate order, without approximating the dry rates. -/
def paperBank {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hη1 : η ≤ 1) : BankData (d + 2) u T (paperGap d m T η) :=
  by
  let n := lengthSum (design d m)
  have hn : n = d + 2 := (design_size hm hd).2.2.2.1
  apply hn ▸ (show BankData n u T _ from ?_)
  let w := attemptLaw hm hd η hη hη1
  let v := physicalCol d m
  refine ⟨nativeK u T w v, ?_, clocked_gap hm hd u hT hη hη1⟩
  have bal :=
    row_balance (gibbsProduct (m := n) u T) (proposal w v) (proposal_neg w v)
      (fun x => (gibbs_valid u hT x).1) (fun x => (gibbs_valid u hT x).2)
  intro y
  change (∑' x, gibbsProduct u T x * row (gibbsProduct u T) (proposal w v) x y) = _
  simp_rw [bal]; rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- The true ordered read transition at the specified exponent-one error budget. -/
def paperRead {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hη1 : η ≤ 1) :=
  let clock := paperClock d m η hη
  let γ : ℝ := (clock : ℝ) * ((paperGap d m T η : ℝ≥0) : ℝ) / 2
  have hγ : 0 < γ := by
    have h := (paperGap_bounds d m T hη).1
    change 0 < (2 * clockBase d m η) * ((paperGap d m T η : ℝ≥0) : ℝ) / 2
    exact
      div_pos (mul_pos (mul_pos (by norm_num) (base_pos hη d m)) (by exact_mod_cast h))
        (by norm_num)
  heat (paperBank hm hd u hT hη hη1).K clock (interval u T 1 (by norm_num) γ hγ (d + 2))

open Classical in
/-- Frozen v1 §§3–5: same coded binary commands and public decoder from the
constant-report constructive theorem, now on its own unbounded CTMC, in physical
time. Non-unit dry marks and every stationary closed hold are allowed. The
threshold here remains the fixed-(k+1) conditional Shannon rate, not yet C. -/
theorem paper_fixedK (k : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ hj hd : ℝ,
      Tendsto
          (fun d =>
            shannon
                (directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T) (shared 0 Fin.succ)) /
              d)
          atTop (𝓝 hj) ∧
        Tendsto
            (fun d =>
              shannon
                  (directLaw (k + 2) k d (fun _ => u) (fun _ => T) (sideProfile Fin.succ)) /
                d)
            atTop (𝓝 hd) ∧
          hd ≤ hj ∧
            ∀ R : ℝ,
              0 < R →
                R < 1 - (hj - hd) / Real.log 2 →
                  ∃ c : ℝ,
                    0 < c ∧
                      ∀ᶠ d : ℕ in atTop,
                        ∃ w l : ℕ,
                          let F := GaloisField 2 w
                          R * d ≤ (w : ℝ) * l ∧
                            Nat.card (Fin l → F) = 2 ^ (w * l) ∧
                              ∃ enc : (Fin l → F) → Fin d → Bool,
                                ∃ dec : (Fin (k + 1) → G d) → (Fin l → F),
                                  ∀ (msg : Fin l → F) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d)
                                    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1),
                                    let P := fun x y => paperRead hm hm' u hT hη hη1 x y
                                    ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                                      (∀ x, ∑' z, H x z = 1) →
                                        (∀ z,
                                            (∑' x, gibbsProduct u T x * H x z) =
                                              gibbsProduct u T z) →
                                          holdReadTest (gibbsProduct u T)
                                              (firstRead H P (addr (enc msg))) P k
                                              (reject enc dec msg) ≤
                                            (ee (-(d : ℝ)) + ee (-c * d)) +
                                              2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ)) :=
  by
  obtain ⟨hj, hd, jt, st, ord, go⟩ := native_fixedK_achievable k u hT
  refine ⟨hj, hd, jt, st, ord, ?_⟩
  intro R pos lim
  obtain ⟨c, hc, tail⟩ := go R pos lim; refine ⟨c, hc, ?_⟩
  filter_upwards [tail] with d cert
  obtain ⟨w, l, bits, card, enc, dec, all⟩ := cert
  refine ⟨w, l, bits, card, enc, dec, ?_⟩
  intro msg m hm hm' η hη hη1 P H hn sta
  have clk : 0 < paperClock d m η hη := by
    change (0 : ℝ) < 2 * clockBase d m η
    positivity [base_pos hη d m]
  exact
    all msg (paperGap d m T η) (paperGap_bounds d m T hη).1 (paperGap_bounds d m T hη).2
      (paperBank hm hm' u hT hη hη1) (paperClock d m η hη) clk H hn sta
end C200.Physical.Patch.Array
