/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel

public import LeanPool.NoisyCubicShell.U1.CubicSelectedStrongLimit
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Cubic Selected Haar Risk -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

theorem cubicHaarExtend_subtype (O : Finset Site) (l : CubicGroundDual O)
    (v : labSpan (fun p : ↥O => siteM p.val) 1) : cubicHaarExtend O l v.val = l v :=
  by
  dsimp [cubicHaarExtend]
  rw [Submodule.projectionOnto_apply_left]

theorem cubicHaarExtend_observation (O : Finset Site) (l : CubicGroundDual O) (p : ↥O) :
    cubicHaarExtend O l (siteM p.val) = haarGroundRead O l p :=
  cubicHaarExtend_subtype O l (labelV _ _ p)

theorem cubicHaarExtend_center (O : Finset Site) (l : CubicGroundDual O) :
    cubicHaarExtend O l 1 = l (centerV _ _) :=
  cubicHaarExtend_subtype O l (centerV _ _)

theorem cubicHaarExtend_actual_center (O : Finset Site) (h : (0 : Site) ∈ O)
    (l : CubicGroundDual O) : cubicHaarExtend O l 1 = haarGroundRead O l ⟨0, h⟩ :=
  by
  rw [← cubicHaarExtend_observation]
  have h0 : siteM (0 : Site) = 1 := by simp [siteM]
  rw [h0]

/-- Unit weights on the actual finite Haar ground character group. -/
def cubicHaarMass (O : Finset Site) (_ : CubicGroundDual O) : ℝ :=
  1 / (Fintype.card (CubicGroundDual O) : ℝ)

theorem cubicHaarMass_nonneg (O : Finset Site) (p : CubicGroundDual O) :
    0 ≤ cubicHaarMass O p := by unfold cubicHaarMass; positivity

theorem cubicHaarMass_total (O : Finset Site) : ∑ p, cubicHaarMass O p = 1 :=
  by
  unfold cubicHaarMass
  rw [sum_const, card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀]
  exact
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩) :
        (0 : ℝ) < Fintype.card (CubicGroundDual O)).ne'

/-- Original selected shell-only Bayes risk with the actual finite Haar ground
factor and exact joint selected thermal factor on center plus shell. -/
def cubicSelectedHaarRisk (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) : ℝ :=
  selectedBayesRisk Subtype.val (cubicPacketCenter R) (cubicPacketShell R) u hu hs δ
    (cubicHaarMass (cubicPredictionPacket R)) (cubicHaarExtend (cubicPredictionPacket R))

/-- Concrete Haar- and selected-state strong side on the original physical
prediction packet, at the explicit sufficient inverse-radius threshold. -/
theorem cubicSelectedHaarRisk_strong (hDet : NativeDetectorContest) (u B : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9)
    (hB : 131072 ≤ B) (δ : ℕ → ℝ) (hδ₀ : ∀ R, 0 ≤ δ R) (hδ₁ : ∀ R, δ R ≤ 1)
    (hScale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (δ R) ^ 2 * (R : ℝ)) :
    Tendsto (fun R => cubicSelectedHaarRisk R u hu hs (δ R)) atTop
      (𝓝 ((1 - selectedMagnetization u hu hs) / 2)) :=
  selectedBayesRisk_strong_inverse_radius hDet (Z := fun R => ↥(cubicPredictionPacket R))
    (G := fun R => CubicGroundDual (cubicPredictionPacket R)) (fun _ => Subtype.val)
    cubicPacketCenter cubicPacketShell (fun _ => rfl) (fun _ _ => rfl) u B hu hs hAct hB δ hδ₀
    hδ₁ hScale (fun R => cubicHaarMass (cubicPredictionPacket R))
    (fun R => cubicHaarMass_nonneg (cubicPredictionPacket R))
    (fun R => cubicHaarMass_total (cubicPredictionPacket R))
    (fun R => cubicHaarExtend (cubicPredictionPacket R))

end
end U1.Chi
