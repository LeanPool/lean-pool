/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdThreshold
public import LeanPool.ConservedThermalRegister.C200AllRates

/-! # Same *implemented* original code at all strictly sub-capacity physical rates -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.Resource C200.Coding.Resource.Binary
  C200.Coding.InnerScan
open C200.Entropy.Pulse Filter Finset
open scoped NNReal ENNReal Topology
noncomputable section

/-- Named binary coefficient-vector encoder and receiver on the original-rate,
unbounded physical chain. Its code is independent of the hold, m and η. -/
def ColdPhysicalAt (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ) (target ri ro c : ℝ)
    (M prec num den D : ℕ) : Prop :=
  let L := geom M D
  let n := D / L
  let b := D % L
  let d := n * L + b
  let w := ⌊ri * L⌋₊
  let q := ⌊ro * n⌋₊
  let z := (n - q) / 2
  let tab :=
    (coldMachine L k (2 ^ w) (fun _ : Fin (k + 2) => name) (2 * (prec * L)) 0 Fin.succ num den
        d (weightAt L L) (weightAt L (L - 1))).1
  d = D ∧
    target * D ≤ (w : ℝ) * q ∧
      ∃ hw : 0 < w,
        ∃ space : n ≤ 2 ^ w,
          ∃ room : 2 ^ w ≤ tab.kept.card,
            let enc := encodeMsg (b := b) (m := q) hw space tab room
            let dec := decodeMsg (b := b) (m := q) hw space tab z
            ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ) (hp : 0 < η)
              (h₁ : η ≤ 1),
              let P := fun x y => paperRead hm hm' u tp hp h₁ x y
              ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                (∀ x, ∑' z, H x z = 1) →
                  (∀ z, (∑' x, gibbsProduct u T x * H x z) = gibbsProduct u T z) →
                    holdReadTest (gibbsProduct u T) (firstRead H P (addr (enc msg))) P k
                        (reject enc dec msg) ≤
                      (ee (-(D : ℝ)) + ee (-c * D)) +
                        2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

/-- The same concrete code design, without replacement or post-hoc choice
after seeing the clock/hold, transfers to the actual CTMC. -/
theorem literal_cold_transfer (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ)
    (target ri ro c : ℝ) (M prec num den D : ℕ) :
    ColdAt (fun _ : Fin (k + 2) => name) (fun _ => u) (fun _ => T) 0 Fin.succ target ri ro c M
        prec num den D →
      ColdPhysicalAt name u tp k target ri ro c M prec num den D :=
  by
  intro h
  obtain ⟨eq, rate, hw, space, room, ideal⟩ := h
  refine ⟨eq, rate, hw, space, room, ?_⟩
  intro enc dec msg m hm hm' η hp h₁ P H hn sta
  let L := geom M D
  let d := (D / L) * L + D % L
  have clk : 0 < paperClock d m η hp := by
    change (0 : ℝ) < 2 * clockBase d m η
    positivity [base_pos hp d m]
  exact
    transfer_code u 1 (by norm_num) tp _ (paperGap_bounds d m T hp).1
      (paperGap_bounds d m T hp).2 (paperBank hm hm' u tp hp h₁) (paperClock d m η hp) clk enc
      dec msg _ (ideal msg) H hn sta

/-- Every strictly sub-capacity positive rate on original frozen C200 has a
constant number K of reads, a fixed rational geometry and named cold/inner/
outer algorithms on the true hold/read experiment. This is the full physical
coding *correctness* theorem for these algorithms; total bit-cost Accounting
remains an additional assertion, not a consequence of a proof's executability. -/
theorem cold_physical_all_rates (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) {target : ℝ} (rp : 0 < target)
    (low : target < integerCapacity (thermalSite u T)) :
    ∃ k : ℕ,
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
                              ColdPhysicalAt name u tp k target ri ro c M prec num den D :=
  by
  classical
  let p := chargeMass (thermalSite u T)
  let C := integerCapacity (thermalSite u T)
  have pn (d) : ∑ g, p d g = 1 :=
    toReal_norm _ (integerCharge_norm _ (thermalSite_norm u tp) d)
  have cLim : Tendsto (fun d => ceilRate (p d)) atTop (𝓝 C) :=
    by
    have h := (integer_spatial_limit (thermalSite u T) (thermalSite_norm u tp)).2
    simpa only [sub_sub_cancel, ceilRate, p, C] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub h
  choose hj hs joint side _ go using fun k : ℕ =>
    cold_native_threshold (R := k + 2) (k := k) (fun _ => u) (fun _ => T) (fun _ => tp)
      (fun _ => name) (fun _ => valid) 0 Fin.succ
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
        exact (original_site_rate hd k u tp).symm
      · exact tendsto_const_nhds.sub (((joint k).sub (side k)).div_const _)
  obtain ⟨K, hK⟩ := area_select p (fun _ _ => ENNReal.toReal_nonneg) pn C c cLim limk low
  cases K with
  | zero => exact False.elim ((lt_asymm rp hK).elim)
  | succ
    k =>
    obtain ⟨ri, ro, hi, ho, hi', ho', M, prec, num, den, mp, pp, db, c, cp, works⟩ :=
      go k target rp hK
    refine ⟨k, ri, ro, hi, ho, hi', ho', M, prec, num, den, mp, pp, db, c, cp, ?_⟩
    filter_upwards [works] with D h
    exact literal_cold_transfer name u tp k target ri ro c M prec num den D h

end
end C200.Physical.Patch.Array
