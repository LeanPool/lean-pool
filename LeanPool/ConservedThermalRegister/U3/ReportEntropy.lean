/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.SharedReports

/-! # U3 Report Entropy -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d : ℕ}
/-- Entropy of the full report block with the shared origin averaged out. -/
def blockH (p : G d → ℝ) (k : ℕ) := Hfin (A := Fin k → G d) (reports p)
/-- Joint entropy of the latent origin and its report block. -/
def latentH (p : G d → ℝ) (k : ℕ) :=
  Hfin (fun u : G d × (Fin k → G d) => latentJoint p u.1 u.2)
/-- Joint entropy of the fair write address and the reports generated after its single noisy
write. -/
def writeH (p : G d → ℝ) (k : ℕ) :=
  Hfin (fun u : G d × (Fin k → G d) => writtenMass p u.1 u.2)

theorem entropy_fresh_row (p : G d → ℝ) (θ : G d) :
    Hfin (fun a => p (θ - a)) = Hfin p :=
  entropy_equiv (antiShift θ) p

theorem entropy_conditional_reports (p : G d → ℝ) (hn : ∑ z, p z = 1) (θ : G d) (k : ℕ) :
    Hfin (A := Fin k → G d) (like p θ) = (k : ℝ) * Hfin p := by
  induction k with
  | zero => simp [Hfin, like, bitTerm]
  | succ k ih =>
    change (∑ y : Fin (k + 1) → G d, bitTerm (like p θ y)) = _
    rw [sum_report_cons]
    simp_rw [like_cons]
    have h (a : G d) : (∑ t : Fin k → G d, bitTerm (p (θ - a) * like p θ t)) =
        bitTerm (p (θ - a)) + p (θ - a) * (k * Hfin p) := by
      rw [← ih]; exact entropy_scale _ _ (like_normalized p hn θ k)
    simp only [h, sum_add_distrib, ← sum_mul, shift_sum, hn, one_mul, Nat.cast_add, Nat.cast_one]
    rw [show (∑ a, bitTerm (p (θ - a))) = Hfin p from entropy_fresh_row p θ]; ring

theorem entropy_latent_reports (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) :
    latentH p k = (d : ℝ) + (k : ℝ) * Hfin p := by
  unfold latentH latentJoint
  rw [entropy_kernel (fun _ : G d => haarMass d) _ (fun θ => like_normalized p hn θ k), haar_bits]
  simp_rw [entropy_conditional_reports p hn]
  rw [← sum_mul, haar_normalized, one_mul]

theorem entropy_written_reports (p : G d → ℝ) (k : ℕ) : writeH p k = blockH p (k + 1) := by
  unfold writeH blockH
  simp_rw [written_joint_exchangeable]
  exact entropy_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => G d)) (reports p)

theorem no_reports_entropy (p : G d → ℝ) : blockH p 0 = 0 := by
  simp [blockH, Hfin, reports, latentJoint, like, haarMass, bitTerm]

theorem single_report_entropy (p : G d → ℝ) (hn : ∑ z, p z = 1) : blockH p 1 = (d : ℝ) := by
  rw [← Nat.zero_add 1, ← entropy_written_reports, writeH, Hfin, Fintype.sum_prod_type]
  simp [writtenMass, like, hn]
  simpa [Hfin] using haar_bits d

end
end U3
