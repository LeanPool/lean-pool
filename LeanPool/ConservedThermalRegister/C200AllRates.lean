/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200JointLedger
public import LeanPool.ConservedThermalRegister.C200AreaSelect
public import LeanPool.ConservedThermalRegister.C200Elapsed

/-! # A constant number of actual physical reports at every positive R below C -/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal Topology
namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Entropy.Pulse Filter Finset

open Classical in
/-- Maximal per-message coding reliability for one and the same encoder and
decoder across all allowed sparse clocks and every stationary closed hold. -/
def PhysicalAttain (u : ℝ) {T : ℝ} (hT : 0 < T) (R : ℝ) (k : ℕ) : Prop :=
  ∃ c : ℝ,
    0 < c ∧
      ∀ᶠ d : ℕ in atTop,
        ∃ w l : ℕ,
          let F := GaloisField 2 w
          R * d ≤ (w : ℝ) * l ∧
            Nat.card (Fin l → F) = 2 ^ (w * l) ∧
              ∃ enc : (Fin l → F) → Fin d → Bool,
                ∃ dec : (Fin (k + 1) → G d) → (Fin l → F),
                  ∀ (msg : Fin l → F) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ) (hη : 0 < η)
                    (hη1 : η ≤ 1),
                    let P := fun x y => paperRead hm hm' u hT hη hη1 x y
                    ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                      (∀ x, ∑' z, H x z = 1) →
                        (∀ z, (∑' x, gibbsProduct u T x * H x z) = gibbsProduct u T z) →
                          holdReadTest (gibbsProduct u T) (firstRead H P (addr (enc msg))) P k
                              (reject enc dec msg) ≤
                            (ee (-(d : ℝ)) + ee (-c * d)) +
                              2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

/-- Every strictly sub-capacity positive rate of the frozen fair-input thermal
register requires only a constant K, independent of d. The chosen original
native code has exponentially small per-message error under every allowed
stationary hold. This relies on the finite area inequality, not on identifying
the sharper exponential deficit in the paper with this coarse selection. -/
theorem physical_all_rates (u : ℝ) {T : ℝ} (hT : 0 < T) {R : ℝ} (hR : 0 < R)
    (low : R < integerCapacity (thermalSite u T)) : ∃ k : ℕ, PhysicalAttain u hT R k :=
  by
  let p := chargeMass (thermalSite u T)
  let C := integerCapacity (thermalSite u T)
  have pn (d) : ∑ g, p d g = 1 :=
    toReal_norm _ (integerCharge_norm _ (thermalSite_norm u hT) d)
  have cLim : Tendsto (fun d => ceilRate (p d)) atTop (𝓝 C) :=
    by
    have h := (integer_spatial_limit (thermalSite u T) (thermalSite_norm u hT)).2
    simpa only [sub_sub_cancel, ceilRate, p, C] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub h
  choose hj hs joint side _order go using fun k => paper_fixedK k u hT
  let c : ℕ → ℝ := fun K => Nat.casesOn K 0 (fun k => 1 - (hj k - hs k) / Real.log 2)
  have limk (K : ℕ) : Tendsto (fun d => siteRate (p d) K) atTop (𝓝 (c K)) := by
    cases K with
    |
      zero =>
      have hz (d : ℕ) : siteRate (p d) 0 = 0 := by
        simp only [siteRate, payload_entropy_identity _ (pn d), no_reports_entropy, zero_add,
          add_zero, single_report_entropy _ (pn d), sub_self, zero_div]
      change Tendsto (fun d => siteRate (p d) 0) atTop (𝓝 (0 : ℝ))
      simpa only [hz] using
        (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | succ
      k =>
      apply
        Tendsto.congr' (f₁ := fun d =>
          1 -
            ((shannon
                    (directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T)
                      (shared 0 Fin.succ)) /
                  d) -
                (shannon
                    (directLaw (k + 2) k d (fun _ => u) (fun _ => T) (sideProfile Fin.succ)) /
                  d)) /
              Real.log 2)
          ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with d hd;
        exact (original_site_rate hd k u hT).symm
      · exact tendsto_const_nhds.sub (((joint k).sub (side k)).div_const _)
  obtain ⟨K, hK⟩ := area_select p (fun _ _ => ENNReal.toReal_nonneg) pn C c cLim limk low
  cases K with
  | zero => exact False.elim ((lt_asymm hR hK).elim)
  | succ k => exact ⟨k, go k R hR hK⟩

end C200.Physical.Patch.Array
