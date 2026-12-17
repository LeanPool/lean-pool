/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.PhysicalDetectorFlipBound

/-! # Physical Detector Paired Risk -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pair clean labels by a mass-preserving permutation that flips the target
and adds the same fixed word to the clean readings. Independent heat may
be revealed to the decision. -/
theorem physicalDetector_cleanRisk_lower {H G W : Type*}
    [Fintype H] [Fintype G] [Fintype W] [DecidableEq W]
    (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (μ : H → ℝ) (hμ : ∀ h, 0 ≤ μ h) (hμN : ∑ h, μ h = 1)
    (ν : G → ℝ) (hν : ∀ g, 0 ≤ ν g) (hνN : ∑ g, ν g = 1)
    (flip : G ≃ G) (hνflip : ∀ g, ν (flip g) = ν g)
    (target : G → Bit) (word : G → W → Bit) (e : W → Bit)
    (ht : ∀ g, target (flip g) = target g + 1)
    (hw : ∀ g w, word (flip g) w = word g w + e w)
    (heat : H → W → Bit) (d : H → (W → Bit) → Bit) :
    (1 - δ ^ 2) ^ (univ.filter fun w => e w ≠ 0).card / 4 ≤
      bitRisk (spinDataProduct μ (spinDataProduct ν (physicalDetectorMass δ)))
        (fun p => d p.1 (fun w => word p.2.1 w + heat p.1 w + detectorBit (p.2.2 w)))
        (fun p => target p.2.1) := by
  let P := physicalDetectorMass (W := W) δ
  let L := (1 - δ ^ 2) ^ (univ.filter fun w => e w ≠ 0).card / 4
  let read (h : H) (g : G) (y : W → Bool) (w : W) :=
    word g w + heat h w + detectorBit (y w)
  let R (h : H) (g : G) :=
    finiteEventMass P (fun y => d h (read h g y) ≠ target g)
  have hread (h : H) (g : G) (y : W → Bool) :
      read h (flip g) (detectorFlipEquiv e y) = read h g y := by
    funext w
    change word (flip g) w + heat h w + detectorBit (detectorFlipEquiv e y w) = _
    rw [hw, detectorBit_flip]
    have he : e w + e w = 0 := by
      rcases bit_cases (e w) with h | h <;> simp [h, show (1 : Bit) + 1 = 0 by decide]
    change word g w + e w + heat h w + (e w + detectorBit (y w)) =
      word g w + heat h w + detectorBit (y w)
    calc
      _ = word g w + heat h w + detectorBit (y w) + (e w + e w) := by abel
      _ = _ := by rw [he, add_zero]
  have hR (h : H) (g : G) :
      R h (flip g) =
        finiteEventMass (P ∘ detectorFlipEquiv e)
          (fun y => d h (read h g y) ≠ target g + 1) := by
    unfold R finiteEventMass
    nth_rw 1 [← (detectorFlipEquiv e).sum_comp]
    apply sum_congr rfl
    intro y _
    dsimp only [Function.comp_apply]
    simp only [hread, ht]
    exact congrArg
      (fun b : Decidable (d h (read h g y) ≠ target g + 1) =>
        @ite ℝ _ b (P (detectorFlipEquiv e y)) 0) (Subsingleton.elim _ _)
  have hpair (h : H) (g : G) : L ≤ (R h g + R h (flip g)) / 2 := by
    rw [hR]
    exact physicalDetector_two_branch_error δ h₀ h₁ e (target g) (fun y => d h (read h g y))
  have hcond (h : H) : L ≤ ∑ g, ν g * R h g := by
    have hsymm : (∑ g, ν g * R h (flip g)) = ∑ g, ν g * R h g := by
      simpa only [hνflip] using flip.sum_comp (fun g => ν g * R h g)
    calc
      L = ∑ g, ν g * L := by rw [← sum_mul, hνN, one_mul]
      _ ≤ ∑ g, ν g * ((R h g + R h (flip g)) / 2) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpair h g) (hν g)
      _ = ∑ g, ν g * R h g := by
        simp_rw [← mul_div_assoc, mul_add]
        rw [← sum_div, sum_add_distrib, hsymm, add_self_div_two]
  have hrisk :
      bitRisk (spinDataProduct μ (spinDataProduct ν P))
        (fun p => d p.1 (read p.1 p.2.1 p.2.2)) (fun p => target p.2.1) =
      ∑ h, μ h * ∑ g, ν g * R h g := by
    unfold bitRisk finiteEventMass spinDataProduct
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro g _
    unfold R finiteEventMass
    simp only [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hE : d h (read h g y) ≠ target g <;> simp [hE]
  change L ≤ bitRisk (spinDataProduct μ (spinDataProduct ν P))
    (fun p => d p.1 (read p.1 p.2.1 p.2.2)) (fun p => target p.2.1)
  rw [hrisk]
  calc
    L = ∑ h, μ h * L := by rw [← sum_mul, hμN, one_mul]
    _ ≤ _ := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hcond h) (hμ h)

end
end U1.Chi
