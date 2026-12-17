/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalGasDeletion
public import LeanPool.NoisyCubicShell.U1.TriangleContestScore

/-! # Thermal Contest Mixture -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Marginal detector law after the correlated thermal configuration has been hidden. -/
def mixtureMass {H Q : Type*} [Fintype H] (heat : H → ℝ) (conditional : H → Q → ℝ) (q : Q) :
    ℝ :=
  ∑ h, heat h * conditional h q

theorem mixture_event {H Q : Type*} [Fintype H] [Fintype Q] (heat : H → ℝ)
    (conditional : H → Q → ℝ) (E : Q → Prop) :
    finiteEventMass (mixtureMass heat conditional) E =
      ∑ h, heat h * finiteEventMass (conditional h) E :=
  by
  classical
  unfold finiteEventMass mixtureMass
  have h (q : Q) :
    (if E q then (∑ h, heat h * conditional h q) else 0) =
      ∑ h, heat h * (if E q then conditional h q else 0) :=
    by by_cases he : E q <;> simp [he]
  simp_rw [h]
  rw [sum_comm]
  simp only [mul_sum]

/-- Drop the bad-heat event as a single mass. On its complement use the conditional
detector bound; the heat law is arbitrary and can have dependent coordinates. -/
theorem mixture_contest_le {H Q : Type*} [Fintype H] [Fintype Q] (heat : H → ℝ)
    (conditional : H → Q → ℝ) (E : Q → Prop) (good : H → Prop) (hHeat : ∀ h, 0 ≤ heat h)
    (hNorm : ∑ h, heat h = 1) (A : ℝ) (hA : 0 ≤ A)
    (hOne : ∀ h, finiteEventMass (conditional h) E ≤ 1)
    (hGood : ∀ h, good h → finiteEventMass (conditional h) E ≤ A) :
    finiteEventMass (mixtureMass heat conditional) E ≤
      A + finiteEventMass heat (fun h => ¬good h) :=
  by
  classical
  rw [mixture_event]
  calc
    _ ≤ ∑ h, (heat h * A + if ¬good h then heat h else 0) :=
      by
      apply sum_le_sum
      intro h _
      by_cases g : good h
      · simpa [g] using mul_le_mul_of_nonneg_left (hGood h g) (hHeat h)
      · have hm := mul_le_mul_of_nonneg_left (hOne h) (hHeat h)
        simp only [g, not_false_eq_true, ite_true]
        nlinarith [mul_nonneg (hHeat h) hA]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, hNorm, one_mul, finiteEventMass]
      congr 1
      apply sum_congr rfl
      intro h _
      by_cases e : good h <;> simp [e]

theorem finiteEventMass_mono_pred {Q : Type*} [Fintype Q] (μ : Q → ℝ) (hn : ∀ q, 0 ≤ μ q)
    {E F : Q → Prop} (hEF : ∀ q, E q → F q) : finiteEventMass μ E ≤ finiteEventMass μ F := by
  classical
  unfold finiteEventMass
  apply sum_le_sum
  intro q _
  by_cases e : E q
  · simp [e, hEF q e]
  · by_cases f : F q <;> simp [e, f, hn q]

theorem finiteEventMass_le_one_of_total {Q : Type*} [Fintype Q] (μ : Q → ℝ)
    (hn : ∀ q, 0 ≤ μ q) (ht : ∑ q, μ q = 1) (E : Q → Prop) : finiteEventMass μ E ≤ 1 := by
  classical
  refine (finiteEventMass_mono_pred μ hn (F := fun _ => True) (fun _ _ => trivial)).trans ?_
  simp [finiteEventMass, ht]

/-- Finite thermal contest estimate from the compatible-object gas, its rooted
activity/coverage bounds, and the (separately checked) good-heat detector estimate.
No independence of occupied objects or of the shell thermal signs is assumed. -/
theorem planar_gas_detector_contest {Γ Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Q]
    (Allowed : Finset Γ → Prop) (h₀ : Allowed ∅)
    (hher : ∀ U V : Finset Γ, V ⊆ U → Allowed U → Allowed V) (act coverage objectMass : Γ → ℝ)
    (hact : ∀ γ, 0 ≤ act γ) (conditional : Finset Γ → Q → ℝ)
    (hcond : ∀ h q, 0 ≤ conditional h q) (hcondNorm : ∀ h, ∑ q, conditional h q = 1)
    (E : Q → Prop) (good : Finset Γ → Prop) (α B C w : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : 0 < w) (ha : ∀ γ, 0 ≤ coverage γ)
    (hcap : ∀ γ, coverage γ ≤ C * objectMass γ * Real.sqrt w)
    (hRoot : ∑ γ, act γ * coverage γ * Real.exp (8 * C * B * objectMass γ) ≤ w / 8)
    (hbad : ∀ h, ¬good h → w / 4 ≤ gasCharge coverage (gasOcc h))
    (hGood : ∀ h, good h → finiteEventMass (conditional h) E ≤ Real.exp (-α * w / 8)) :
    finiteEventMass (mixtureMass (gasMass Allowed act) conditional) E ≤
      Real.exp (-α * w / 8) + Real.exp (-B * Real.sqrt w) :=
  by
  have hm :=
    mixture_contest_le (H := Finset Γ) (Q := Q) (gasMass Allowed act) conditional E good
      (gasMass_nonneg Allowed h₀ act hact) (gasMass_total Allowed h₀ act hact) _
      (Real.exp_nonneg _)
      (fun h => finiteEventMass_le_one_of_total _ (hcond h) (hcondNorm h) E) hGood
  have ht :=
    planar_fault_tail (gasMass Allowed act) (gasMass_nonneg Allowed h₀ act hact) gasOcc act
      coverage objectMass C B w hw hB hC ha hact hcap (gas_delete Allowed h₀ hher act hact)
      hRoot
  have ha' :
    finiteEventMass (gasMass Allowed act) (fun h => ¬good h) ≤
      finiteEventMass (gasMass Allowed act)
        (fun h => w / 4 ≤ gasCharge coverage (gasOcc h)) :=
    finiteEventMass_mono_pred (gasMass Allowed act) (gasMass_nonneg Allowed h₀ act hact) hbad
  have hr := ha'.trans ht
  exact hm.trans (add_le_add le_rfl hr)

end
end U1.OpenFace
