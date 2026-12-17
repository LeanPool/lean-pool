/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.ReportEntropy

/-! # U3 Information -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
/-- Entropy in bits of a joint mass on two finite coordinates. -/
def pairH (f : A → B → ℝ) : ℝ := ∑ a, ∑ b, bitTerm (f a b)
/-- Entropy in bits of a joint mass on three finite coordinates. -/
def tripleH (f : A → B → Y → ℝ) : ℝ := ∑ a, ∑ b, ∑ y, bitTerm (f a b y)
/-- Mutual information in bits, expressed as the sum of the two marginal entropies minus their
joint entropy. -/
def finiteMI (j : A → B → ℝ) : ℝ :=
  Hfin (fun a => ∑ b, j a b) + Hfin (fun b => ∑ a, j a b) - pairH j
/-- Conditional mutual information between the first two coordinates given the third, expressed
using joint entropies. -/
def finiteCMI (j : A → B → Y → ℝ) : ℝ :=
  pairH (fun a y => ∑ b, j a b y) + pairH (fun b y => ∑ a, j a b y) -
    Hfin (fun y => ∑ a, ∑ b, j a b y) - tripleH j

variable {d : ℕ}
/-- Mutual information between the fair write address and its block of `k` reports. -/
def payloadI (p : G d → ℝ) (k : ℕ) := finiteMI (B := Fin k → G d) (writtenMass p)
/-- Entropy of the shared origin conditional on the report block, computed by subtracting report
entropy from joint entropy. -/
def originGiven (p : G d → ℝ) (k : ℕ) := latentH p k - blockH p k
/-- Joint mass of two fresh reports and an existing report block, with the same latent origin
integrated out. -/
def freshPair (p : G d → ℝ) {k : ℕ} (a b : G d) (y : Fin k → G d) :=
  reports p (Fin.cons a (Fin.cons b y))
/-- Joint mass of the latent origin, one fresh report and an existing report block. -/
def freshLatent (p : G d → ℝ) {k : ℕ} (θ a : G d) (y : Fin k → G d) :=
  latentJoint p θ (Fin.cons a y)

theorem pairH_cons (p : G d → ℝ) (k : ℕ) :
    pairH (fun a (y : Fin k → G d) => reports p (Fin.cons a y)) = blockH p (k + 1) :=
  (sum_report_cons (fun y => bitTerm (reports p y))).symm

theorem payload_entropy_identity (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) :
    payloadI p k = d + blockH p k - blockH p (k + 1) := by
  have hw : pairH (B := Fin k → G d) (writtenMass p) = writeH p k := by
    unfold writeH Hfin; rw [Fintype.sum_prod_type]; rfl
  unfold payloadI finiteMI
  rw [hw, entropy_written_reports]
  simp_rw [written_marginal p hn, written_joint_exchangeable]
  simp only [prefix_marginal p hn, haar_bits, blockH]

theorem fresh_pair_symmetric (p : G d → ℝ) {k : ℕ} (a b : G d) (y : Fin k → G d) :
    freshPair p a b y = freshPair p b a y := by
  unfold freshPair reports latentJoint
  simp_rw [like_cons]; apply sum_congr rfl; intro θ _; ring

theorem fresh_pair_entropy (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) :
    finiteCMI (Y := Fin k → G d) (freshPair p) =
      2 * blockH p (k + 1) - blockH p k - blockH p (k + 2) := by
  have h₁ (b : G d) (y : Fin k → G d) : (∑ a, freshPair p a b y) = reports p (Fin.cons b y) :=
    prefix_marginal p hn _
  have h₂ (a : G d) (y : Fin k → G d) : (∑ b, freshPair p a b y) = reports p (Fin.cons a y) := by
    simp_rw [fresh_pair_symmetric p a]; exact h₁ a y
  have h₃ : tripleH (Y := Fin k → G d) (freshPair p) = blockH p (k + 2) := by
    unfold tripleH blockH Hfin freshPair
    rw [sum_report_cons]; apply sum_congr rfl; intro a _
    exact (sum_report_cons (fun t => bitTerm (reports p (Fin.cons a t)))).symm
  unfold finiteCMI
  simp only [h₂, h₁, prefix_marginal p hn, pairH_cons, h₃]; unfold blockH; ring

theorem latent_fresh_entropy (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) :
    finiteCMI (Y := Fin k → G d) (freshLatent p) =
      originGiven p k - originGiven p (k + 1) := by
  have h₁ (θ : G d) (y : Fin k → G d) : (∑ a, freshLatent p θ a y) = latentJoint p θ y := by
    simp only [freshLatent, latentJoint, like_cons, ← mul_sum, ← sum_mul, shift_sum, hn, one_mul]
  have h₂ (a : G d) (y : Fin k → G d) : (∑ θ, freshLatent p θ a y) = reports p (Fin.cons a y) := rfl
  have h₃ (m : ℕ) : pairH (B := Fin m → G d) (fun θ y => latentJoint p θ y) = latentH p m := by
    unfold latentH Hfin; rw [Fintype.sum_prod_type]; rfl
  have h₄ : tripleH (Y := Fin k → G d) (freshLatent p) = latentH p (k + 1) := by
    rw [← h₃]; unfold tripleH pairH freshLatent
    apply sum_congr rfl; intro θ _; exact (sum_report_cons (fun t : Fin (k + 1) → G d => bitTerm
      (latentJoint p θ t))).symm
  unfold finiteCMI originGiven
  simp only [h₁, h₂, h₃, h₄, pairH_cons]; change _ = (_-blockH p k) - _; unfold blockH reports; ring

end
end U3
