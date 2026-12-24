/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRisk
public import LeanPool.NoisyCubicShell.U1.CubicPunctureCorner

/-! # Cubic Puncture Bayes -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The second component is the observed, key-oriented corner symbol. -/
def punctureCornerLaw (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (y : RF) : PunctureLatent S × Bool → ℝ := fun z =>
  punctureMass S u hu hs δ z.1 * bsc δ (punctureCornerNoise y z.1 z.2)

/-- The punctured detector word together with the reported Boolean corner. -/
def punctureCornerObservation {S : Finset Site} (z : PunctureLatent S × Bool) :
    (↥S → Bit) × Bool :=
  (punctureData z.1, z.2)

/-- Evaluate the extended ground character on the sum of the two supplied labels. -/
def punctureCornerTarget {S : Finset Site} (x y : RF) (z : PunctureLatent S × Bool) : Bit :=
  cubicHaarExtend (puncturePacket S) z.1.2.1 (x + y)

theorem punctureCornerLaw_total (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (y : RF) : ∑ z, punctureCornerLaw S u hu hs δ y z = 1 :=
  by
  rw [Fintype.sum_prod_type]
  simp only [punctureCornerLaw, ← mul_sum]
  have hc (z : PunctureLatent S) : (∑ b : Bool, bsc δ (punctureCornerNoise y z b)) = 1 := by
    cases h : decide (punctureCorner y z ≠ 0) <;> simp [punctureCornerNoise, h, bsc, sign] <;>
      ring
  simp only [hc, mul_one, punctureMass_total]

/-- The alignment groups by the complete reported data and the two corner symbols. -/
theorem punctureCornerAlignment (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (x y : RF) (d : (↥S → Bit) × Bool → Bit) :
    bitAlignment (punctureCornerLaw S u hu hs δ y) (d ∘ punctureCornerObservation)
        (punctureCornerTarget x y) =
      ∑ o : (↥S → Bit) × Bool,
        bitSign (d o) * punctureCornerSignedAtom (punctureMass S u hu hs δ) δ x y o.1 o.2 :=
  by
  unfold bitAlignment punctureCornerLaw punctureCornerSignedAtom punctureSignedAtom
  rw [Fintype.sum_prod_type (α₁ := PunctureLatent S), Fintype.sum_prod_type (α₁ := ↥S → Bit),
    sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_fiberwise univ (fun z : PunctureLatent S => punctureData z)]
  apply sum_congr rfl
  intro o _
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  have he := (mem_filter.mp hz).2
  simp only [Function.comp_apply, punctureCornerObservation, punctureCornerTarget,
    punctureTargetA, he]
  ring

/-- The exact signed decision score gives the attained risk in the key-oriented lower word. -/
theorem punctureCornerRisk_eq (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (x y : RF) :
    finiteBitMinimum
        (fun d : (↥S → Bit) × Bool → Bit =>
          bitRisk (punctureCornerLaw S u hu hs δ y) (d ∘ punctureCornerObservation)
            (punctureCornerTarget x y)) =
      (1 - punctureDecision S u hu hs δ x y) / 2 :=
  by
  let a (o : (↥S → Bit) × Bool) :=
    punctureCornerSignedAtom (punctureMass S u hu hs δ) δ x y o.1 o.2
  have hva : punctureDecision S u hu hs δ x y = ∑ o, |a o| :=
    by
    rw [punctureDecision_eq_cornerScoreSum _ _ _ _ _ hδ, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro o _
    simp only [a, Fintype.sum_bool, add_comm]
  let d₀ (o : (↥S → Bit) × Bool) : Bit := if 0 ≤ a o then 0 else 1
  have hr (d : (↥S → Bit) × Bool → Bit) :
    bitRisk (punctureCornerLaw S u hu hs δ y) (d ∘ punctureCornerObservation)
        (punctureCornerTarget x y) =
      (1 - ∑ o, bitSign (d o) * a o) / 2 :=
    by rw [bitRisk_formula _ (punctureCornerLaw_total S u hu hs δ y), punctureCornerAlignment]
  apply (finiteBitMinimum_isLeast _).unique
  constructor
  · refine ⟨d₀, ?_⟩
    dsimp only
    rw [hr, hva]
    congr 2
    apply sum_congr rfl
    intro o _
    by_cases h : 0 ≤ a o
    · simp [d₀, h, bitSign, abs_of_nonneg]
    · simp [d₀, h, bitSign, abs_of_neg (lt_of_not_ge h)]
  · rintro _ ⟨d, rfl⟩
    dsimp only
    rw [hr, hva]
    have hsum : ∑ o, bitSign (d o) * a o ≤ ∑ o, |a o| :=
      by
      apply sum_le_sum
      intro o _
      rcases bit_cases (d o) with h | h
      · simpa [h, bitSign] using le_abs_self (a o)
      · simpa [h, bitSign] using neg_le_abs (a o)
    linarith

end
end U1.N5
