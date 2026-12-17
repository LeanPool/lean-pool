/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPunctureDecision
public import LeanPool.NoisyCubicShell.U1.CubicDetectorReadback

/-! # Cubic Puncture Corner -/

@[expose] public section

namespace U1.N5

open Finset U1.Chi U1.OpenFace
noncomputable section

/-- The unobserved corner bit in the key-supplied orientation. -/
def punctureCorner {S : Finset Site} (y : RF) (z : PunctureLatent S) : Bit :=
  cubicHaarExtend (puncturePacket S) z.2.1 y + z.1 (punctureOrigin S)

/-- The fresh BSC bit required to produce observed corner b. -/
def punctureCornerNoise {S : Finset Site} (y : RF) (z : PunctureLatent S) (b : Bool) : Bool :=
  Bool.xor (decide (punctureCorner y z ≠ 0)) b

theorem punctureCornerNoise_read {S : Finset Site} (y : RF) (z : PunctureLatent S)
    (b : Bool) :
    detectorBit (punctureCornerNoise y z b) = punctureCorner y z + detectorBit b :=
  detectorBit_response (fun _ : Unit => punctureCorner y z) (fun _ => b) ()

theorem punctureTargetA_mul_corner {S : Finset Site} (x y : RF) (z : PunctureLatent S) :
    punctureTargetA x y z * bitSign (punctureCorner y z) = punctureTargetB x z :=
  by
  unfold punctureTargetA punctureTargetB punctureCorner
  rw [← bitSign_add, map_add]
  let g := cubicHaarExtend (puncturePacket S) z.2.1
  have h : g y + g y = 0 := by
    rcases bit_cases (g y) with hy | hy
    · simp [hy]
    · rw [hy]
      decide
  change bitSign (g x + g y + (g y + _)) = _
  rw [add_assoc (g x), ← add_assoc (g y), h, zero_add]

/-- Signed mass of the punctured data and an observed corner symbol under the
same physical targets and one fresh original BSC coordinate. -/
def punctureCornerSignedAtom {S : Finset Site} (μ : PunctureLatent S → ℝ) (δ : ℝ) (x y : RF)
    (d : ↥S → Bit) (b : Bool) : ℝ :=
  punctureSignedAtom μ (fun z => punctureTargetA x y z * bsc δ (punctureCornerNoise y z b)) d

theorem punctureCornerSignedAtom_eq {S : Finset Site} (μ : PunctureLatent S → ℝ) (δ : ℝ)
    (x y : RF) (d : ↥S → Bit) (b : Bool) :
    punctureCornerSignedAtom μ δ x y d b =
      (punctureSignedAtom μ (punctureTargetA x y) d +
          sign b * δ * punctureSignedAtom μ (punctureTargetB x) d) /
        2 :=
  by
  unfold punctureCornerSignedAtom punctureSignedAtom
  rw [mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro z _
  dsimp only
  unfold bsc punctureCornerNoise
  rw [sign_bool_xor, ← bitSign_bad, ← punctureTargetA_mul_corner x y z]
  ring

-- This is the finite absolute-pair identity in the source's Corner donor.
private theorem abs_pair_max (u v : ℝ) : (|u + v| + |u - v|) / 2 = max |u| |v| := by
  rcases le_total 0 (u + v) with a | a <;> rcases le_total 0 (u - v) with b | b <;>
        simp only [abs_eq_max_neg, max_def] <;>
      split_ifs <;>
    linarith

/-- Summing the two absolute signed masses of the corner symbols gives the
exact score on each actual data atom before the outer data sum. -/
theorem punctureCornerScore_eq {S : Finset Site} (μ : PunctureLatent S → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (x y : RF) (d : ↥S → Bit) :
    |punctureCornerSignedAtom μ δ x y d false| + |punctureCornerSignedAtom μ δ x y d true| =
      posteriorScore δ (punctureSignedAtom μ (punctureTargetA x y) d)
        (punctureSignedAtom μ (punctureTargetB x) d) :=
  by
  rw [punctureCornerSignedAtom_eq, punctureCornerSignedAtom_eq]
  simp only [sign, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_mul]
  rw [← sub_eq_add_neg, abs_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ←
    add_div, abs_pair_max, abs_mul, abs_of_nonneg hδ, posteriorScore]

/-- The decision value sums the exact absolute signed masses of the complete data. -/
theorem punctureDecision_eq_cornerScoreSum (S : Finset Site) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ : 0 ≤ δ) (x y : RF) :
    punctureDecision S u hu hs δ x y =
      ∑ d : ↥S → Bit,
        (|punctureCornerSignedAtom (punctureMass S u hu hs δ) δ x y d false| +
          |punctureCornerSignedAtom (punctureMass S u hu hs δ) δ x y d true|) :=
  by
  unfold punctureDecision
  exact sum_congr rfl fun d _ => (punctureCornerScore_eq _ _ hδ x y d).symm


end
end U1.N5
