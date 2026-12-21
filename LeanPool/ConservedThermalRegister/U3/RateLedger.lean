/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Information

/-! # U3 Rate Ledger -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d : ℕ}
/-- Payload mutual information per active site for a block of `k` reports. -/
def siteRate (p : G d → ℝ) (k : ℕ) := payloadI p k / d
/-- The rate ceiling in bits per site, given by one minus the noise entropy per site. -/
def ceilRate (p : G d → ℝ) := 1 - Hfin p / d
/-- Remaining conditional entropy of the shared origin per active site after `k` reports. -/
def posteriorRate (p : G d → ℝ) (k : ℕ) := originGiven p k / d

/-- All terms refer to a single Haar origin and fresh independent emissions; k may be zero. -/
theorem finite_deficit (p : G d → ℝ) (hn : ∑ z, p z = 1) (hd : 0 < d) (k : ℕ) :
    ceilRate p - siteRate p k = finiteCMI (Y := Fin k → G d) (freshLatent p) / d ∧
    ceilRate p - siteRate p k = posteriorRate p k - posteriorRate p (k + 1) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  unfold ceilRate siteRate posteriorRate
  rw [latent_fresh_entropy p hn, payload_entropy_identity p hn]
  unfold originGiven
  rw [entropy_latent_reports p hn, entropy_latent_reports p hn]
  push_cast; constructor <;> field_simp <;> ring

theorem finite_consecutive (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) :
    siteRate p (k + 1) - siteRate p k = finiteCMI (Y := Fin k → G d) (freshPair p) / d := by
  unfold siteRate; rw [payload_entropy_identity p hn, payload_entropy_identity p hn,
    fresh_pair_entropy p hn]
  ring

theorem finite_area_remainder (p : G d → ℝ) (hn : ∑ z, p z = 1) (hd : 0 < d) (m : ℕ) :
    (∑ k ∈ range m, (ceilRate p - siteRate p k)) + posteriorRate p m = 1 := by
  induction m with
  | zero =>
    simp [posteriorRate, originGiven, entropy_latent_reports p hn, no_reports_entropy,
      (ne_of_gt hd)]
  | succ m ih =>
    rw [sum_range_succ, (finite_deficit p hn hd m).2]; linarith

end
end U3
