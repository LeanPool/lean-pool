/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalContestMixture

/-! # Thermal Color Transfer -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Ordinary finite expectation under a real mass function. -/
def fExpectation {Q : Type*} [Fintype Q] (μ X : Q → ℝ) : ℝ :=
  ∑ q, μ q * X q

/-- The two-color product law of independent finite gas copies. -/
def doubleMass {Q : Type*} (μ : Q → ℝ) (p : Q × Q) : ℝ :=
  μ p.1 * μ p.2

/-- Mixed moment minus the product of marginal moments. -/
def fCovariance {Q : Type*} [Fintype Q] (μ X Y : Q → ℝ) : ℝ :=
  fExpectation μ (fun q => X q * Y q) - fExpectation μ X * fExpectation μ Y

theorem double_covariance_identity {Q : Type*} [Fintype Q] (μ X Y : Q → ℝ)
    (hm : ∑ q, μ q = 1) :
    (∑ p : Q × Q, doubleMass μ p * ((X p.1 - X p.2) * (Y p.1 - Y p.2))) =
      2 * fCovariance μ X Y :=
  by
  rw [Fintype.sum_prod_type]
  unfold doubleMass fCovariance fExpectation
  have he (a b : Q) :
    μ a * μ b * ((X a - X b) * (Y a - Y b)) =
      (μ a * (X a * Y a)) * μ b + μ a * (μ b * (X b * Y b)) - (μ a * X a) * (μ b * Y b) -
        (μ a * Y a) * (μ b * X b) :=
    by ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hm, mul_one, one_mul]
  ring

/-- A weighted bridge event. A color swap can cancel all the non-bridge contributions
if it preserves the two-copy law, exchanges the local value, and leaves the remote value fixed.
-/
theorem color_swap_covariance_bound {Q : Type*} [Fintype Q] (μ X Y : Q → ℝ)
    (hμ : ∀ q, 0 ≤ μ q) (hm : ∑ q, μ q = 1) (hX : ∀ q, |X q| ≤ 1) (hY : ∀ q, |Y q| ≤ 1)
    (bridge : Q × Q → Prop) (swap : Q × Q ≃ Q × Q)
    (hMass : ∀ p, doubleMass μ (swap p) = doubleMass μ p)
    (hInv : ∀ p, bridge (swap p) ↔ bridge p)
    (hSwap :
      ∀ p,
        ¬bridge p →
          X (swap p).1 = X p.2 ∧
            X (swap p).2 = X p.1 ∧ Y (swap p).1 = Y p.1 ∧ Y (swap p).2 = Y p.2) :
    |fCovariance μ X Y| ≤ 2 * finiteEventMass (doubleMass μ) bridge := by
  classical
  let F := fun p : Q × Q => doubleMass μ p * ((X p.1 - X p.2) * (Y p.1 - Y p.2))
  let off := fun p : Q × Q => if bridge p then 0 else F p
  let on := fun p : Q × Q => if bridge p then F p else 0
  have hnegs (p : Q × Q) : off p = -off (swap p) :=
    by
    by_cases h : bridge p
    · simp [off, h, (hInv p).mpr h]
    · have hn : ¬bridge (swap p) := fun hs => h ((hInv p).mp hs)
      obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := hSwap p h
      simp only [off, h, hn, ite_false, F, hMass, hx₁, hx₂, hy₁, hy₂]
      ring
  have hcancel : ∑ p, off p = 0 :=
    by
    have hs := Fintype.sum_equiv swap off (fun p => -off p) hnegs
    rw [sum_neg_distrib] at hs
    linarith
  have hpart : ∑ p, F p = ∑ p, on p :=
    by
    have he : (∑ p, F p) = (∑ p, (off p + on p)) :=
      by
      apply sum_congr rfl
      intro p _
      by_cases h : bridge p <;> simp [off, on, h]
    rw [he, sum_add_distrib, hcancel, zero_add]
  have hbound : |∑ p, on p| ≤ 4 * finiteEventMass (doubleMass μ) bridge :=
    by
    refine (abs_sum_le_sum_abs on univ).trans ?_
    unfold finiteEventMass
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    by_cases h : bridge p
    · simp only [on, h, ite_true, F, abs_mul,
        abs_of_nonneg (show 0 ≤ doubleMass μ p from mul_nonneg (hμ p.1) (hμ p.2))]
      have hxb : |X p.1 - X p.2| ≤ 2 := by
        apply abs_le.mpr
        have h1 := abs_le.mp (hX p.1)
        have h2 := abs_le.mp (hX p.2)
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hyb : |Y p.1 - Y p.2| ≤ 2 := by
        apply abs_le.mpr
        have h1 := abs_le.mp (hY p.1)
        have h2 := abs_le.mp (hY p.2)
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hxy := mul_le_mul hxb hyb (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))
      have hh :=
        mul_le_mul_of_nonneg_left hxy
          (show 0 ≤ doubleMass μ p from mul_nonneg (hμ p.1) (hμ p.2))
      linarith only [hh, show (2 : ℝ) * 2 = 4 by norm_num,
        show doubleMass μ p * 4 = 4 * doubleMass μ p by ring]
    · simp [on, h]
  have hcov := double_covariance_identity μ X Y hm
  change (∑ p, F p) = 2 * fCovariance μ X Y at hcov
  rw [hpart] at hcov
  rw [hcov, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hbound
  linarith only [hbound]

end
end U1.OpenFace
