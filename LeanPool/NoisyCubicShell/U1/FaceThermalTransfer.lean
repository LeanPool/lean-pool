/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceCleanDecoder

/-! # Face Thermal Transfer -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Convert a binary additive label to its physical sign. -/
def bitSign (b : Bit) : ℝ :=
  if b = 0 then 1 else -1

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 :=
  (show ∀ c : Bit, c = 0 ∨ c = 1 by decide) a

theorem bitSign_add (a b : Bit) : bitSign (a + b) = bitSign a * bitSign b :=
  by
  have he : (1 : Bit) + 1 = 0 := by decide
  have he' : (2 : Bit) = 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    norm_num [bitSign, he, he']
  exact he'

theorem error_indicator_eq_sign (a b : Bit) :
    (if a ≠ b then (1 : ℝ) else 0) = (1 - bitSign a * bitSign b) / 2 := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    norm_num [bitSign]

/-- The disagreement probability of a bit decision and a designated target in a joint law. -/
def bitRisk {Q : Type*} [Fintype Q] (μ : Q → ℝ) (decision target : Q → Bit) : ℝ :=
  finiteEventMass μ (fun q => decision q ≠ target q)

/-- Signed correlation between a decision and a bit target in the actual joint law. -/
def bitAlignment {Q : Type*} [Fintype Q] (μ : Q → ℝ) (decision target : Q → Bit) : ℝ :=
  ∑ q, μ q * (bitSign (decision q) * bitSign (target q))

theorem bitRisk_formula {Q : Type*} [Fintype Q] (μ : Q → ℝ) (hn : ∑ q, μ q = 1)
    (decision target : Q → Bit) :
    bitRisk μ decision target = (1 - bitAlignment μ decision target) / 2 := by
  classical
  unfold bitRisk finiteEventMass bitAlignment
  have h (q : Q) :
    @ite ℝ (decision q ≠ target q) (Classical.propDecidable _) (μ q) 0 =
      μ q * ((1 - bitSign (decision q) * bitSign (target q)) / 2) :=
    by
    rw [← error_indicator_eq_sign]
    by_cases he : decision q ≠ target q <;> simp [he]
  calc
    _ = ∑ q, (μ q - μ q * (bitSign (decision q) * bitSign (target q))) / 2 :=
      sum_congr rfl fun q _ => (h q).trans (by ring)
    _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, hn]

/-- Thermal sign at the center multiplied by the decision/clean-center alignment. -/
def thermalAlignment {Q : Type*} [Fintype Q] (μ : Q → ℝ) (decision clean heat : Q → Bit) :
    ℝ :=
  ∑ q, μ q * (bitSign (heat q) * (bitSign (decision q) * bitSign (clean q)))

theorem bitAlignment_heated {Q : Type*} [Fintype Q] (μ : Q → ℝ)
    (decision clean heat : Q → Bit) :
    bitAlignment μ decision (fun q => clean q + heat q) =
      thermalAlignment μ decision clean heat :=
  by
  unfold bitAlignment thermalAlignment
  apply sum_congr rfl
  intro q _
  rw [bitSign_add]
  ring

/-- Algebraic form of the manuscript heat-transfer estimate. The sole thermal input
is the center-versus-shell mixed moment estimate for the actual decision. -/
theorem heat_risk_transfer {Q : Type*} [Fintype Q] (μ : Q → ℝ) (hn : ∑ q, μ q = 1)
    (decision clean heat : Q → Bit) (m δ : ℝ)
    (h :
      |thermalAlignment μ decision clean heat - m * bitAlignment μ decision clean| ≤ 2 * δ) :
    |bitRisk μ decision (fun q => clean q + heat q) - (1 - m) / 2 -
          m * bitRisk μ decision clean| ≤
      δ :=
  by
  rw [bitRisk_formula μ hn, bitRisk_formula μ hn, bitAlignment_heated]
  have he :
    (1 - thermalAlignment μ decision clean heat) / 2 - (1 - m) / 2 -
        m * ((1 - bitAlignment μ decision clean) / 2) =
      -(thermalAlignment μ decision clean heat - m * bitAlignment μ decision clean) / 2 :=
    by ring
  rw [he, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa [mul_comm] using h)

/-- A full-shell optimal risk is bounded below by q minus the thermal transfer error,
and above by the specific face decoder's clean error plus the same transfer error. -/
theorem physical_risk_sandwich {Q O : Type*} [Fintype Q] (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q)
    (hn : ∑ q, μ q = 1) (obs : Q → O) (clean heat : Q → Bit) (m δ E : ℝ) (hm : 0 ≤ m)
    (hMix :
      ∀ d : O → Bit,
        |thermalAlignment μ (d ∘ obs) clean heat - m * bitAlignment μ (d ∘ obs) clean| ≤
          2 * δ)
    (face best : O → Bit) (hface : bitRisk μ (face ∘ obs) clean ≤ E)
    (hbest :
      bitRisk μ (best ∘ obs) (fun q => clean q + heat q) ≤
        bitRisk μ (face ∘ obs) (fun q => clean q + heat q)) :
    (1 - m) / 2 - δ ≤ bitRisk μ (best ∘ obs) (fun q => clean q + heat q) ∧
      bitRisk μ (best ∘ obs) (fun q => clean q + heat q) ≤ (1 - m) / 2 + m * E + δ :=
  by
  have h₁ := abs_le.mp (heat_risk_transfer μ hn (best ∘ obs) clean heat m δ (hMix best))
  have h₂ := abs_le.mp (heat_risk_transfer μ hn (face ∘ obs) clean heat m δ (hMix face))
  have hp : 0 ≤ bitRisk μ (best ∘ obs) clean := finiteEventMass_nonneg μ hμ _
  constructor
  · linarith [mul_nonneg hm hp]
  · linarith [mul_le_mul_of_nonneg_left hface hm]

end
end U1.OpenFace
