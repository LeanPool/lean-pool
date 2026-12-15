/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.CubicalClifford

/-!
# Exhaustive classification of the two cubical four-component sectors

The cubical flavor involution commutes with every native cubical transport
generator and with the mass grading.  This file proves the missing converse:
its `+1` and `-1` eigenspaces are exactly the images of the two already
constructed four-component embeddings.  Consequently the eight-corner
fiber is the direct sum of two, and only two, rank-four sectors.

This is an algebraic prediction of the declared cubical root.  It does not
assert that a measurement dynamically selects one sector, nor that the two
sectors are two independently localized particles.
-/

@[expose] public section

namespace LeanDirac

noncomputable section
open Complex

/-- Project a cube amplitude to the positive eigenspace of the flavor involution. -/
def cubicalFlavorPlusProjection (amplitude : CubicalCell8) : CubicalCell8 :=
  fun corner => (amplitude corner + cubicalFlavor amplitude corner) / 2

/-- Project a cube amplitude to the negative eigenspace of the flavor involution. -/
def cubicalFlavorMinusProjection (amplitude : CubicalCell8) : CubicalCell8 :=
  fun corner => (amplitude corner - cubicalFlavor amplitude corner) / 2

theorem cubical_flavor_projection_decomposition (amplitude : CubicalCell8) :
    (fun corner =>
      cubicalFlavorPlusProjection amplitude corner +
        cubicalFlavorMinusProjection amplitude corner) = amplitude := by
  funext corner
  simp [cubicalFlavorPlusProjection, cubicalFlavorMinusProjection]
  ring

theorem cubical_flavor_plus_projection_is_positive (amplitude : CubicalCell8) :
    cubicalFlavor (cubicalFlavorPlusProjection amplitude) =
      cubicalFlavorPlusProjection amplitude := by
  funext corner
  fin_cases corner <;>
    simp [cubicalFlavorPlusProjection, cubicalFlavor, cubicalFlavorSign,
      cubicalFlip1, cubicalFlip2, cubicalBit2] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem cubical_flavor_minus_projection_is_negative (amplitude : CubicalCell8) :
    cubicalFlavor (cubicalFlavorMinusProjection amplitude) =
      fun corner => -cubicalFlavorMinusProjection amplitude corner := by
  funext corner
  fin_cases corner <;>
    simp [cubicalFlavorMinusProjection, cubicalFlavor, cubicalFlavorSign,
      cubicalFlip1, cubicalFlip2, cubicalBit2] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

/-- Four standard coordinates recovered from a positive-flavor amplitude. -/
def cubicalPositiveFlavorRead (amplitude : CubicalCell8) : CubicalCell4
  | 0 => amplitude 5
  | 1 => -amplitude 0
  | 2 => amplitude 1
  | _ => amplitude 4

/-- Four standard coordinates recovered from a negative-flavor amplitude. -/
def cubicalNegativeFlavorRead (amplitude : CubicalCell8) : CubicalCell4
  | 0 => amplitude 0
  | 1 => amplitude 5
  | 2 => amplitude 4
  | _ => -amplitude 1

private theorem cubical_flavor_readout_coordinates (amplitude : CubicalCell8) :
    cubicalFlavor amplitude 2 = I * amplitude 1 ∧
    cubicalFlavor amplitude 3 = -I * amplitude 0 ∧
    cubicalFlavor amplitude 6 = I * amplitude 5 ∧
    cubicalFlavor amplitude 7 = -I * amplitude 4 := by
  simp [cubicalFlavor, cubicalFlavorSign, cubicalFlip1, cubicalFlip2,
    cubicalBit2]

theorem positive_flavor_is_exactly_plus_embedding
    (amplitude : CubicalCell8) (hflavor : cubicalFlavor amplitude = amplitude) :
    cubicalDiracEmbedPlus (cubicalPositiveFlavorRead amplitude) = amplitude := by
  obtain ⟨hTwo, hThree, hSix, hSeven⟩ :=
    cubical_flavor_readout_coordinates amplitude
  funext corner
  fin_cases corner
  · exact neg_neg _
  · rfl
  · simpa [cubicalDiracEmbedPlus, cubicalEmbedPlus, standardToCubicalPlus,
      cubicalPositiveFlavorRead]
      using hTwo.symm.trans (congrFun hflavor 2)
  · simpa [cubicalDiracEmbedPlus, cubicalEmbedPlus, standardToCubicalPlus,
      cubicalPositiveFlavorRead]
      using hThree.symm.trans (congrFun hflavor 3)
  · rfl
  · rfl
  · simpa [cubicalDiracEmbedPlus, cubicalEmbedPlus, standardToCubicalPlus,
      cubicalPositiveFlavorRead]
      using hSix.symm.trans (congrFun hflavor 6)
  · simpa [cubicalDiracEmbedPlus, cubicalEmbedPlus, standardToCubicalPlus,
      cubicalPositiveFlavorRead]
      using hSeven.symm.trans (congrFun hflavor 7)

theorem negative_flavor_is_exactly_minus_embedding
    (amplitude : CubicalCell8)
    (hflavor : cubicalFlavor amplitude = fun corner => -amplitude corner) :
    cubicalDiracEmbedMinus (cubicalNegativeFlavorRead amplitude) = amplitude := by
  obtain ⟨hTwo, hThree, hSix, hSeven⟩ :=
    cubical_flavor_readout_coordinates amplitude
  funext corner
  fin_cases corner
  · rfl
  · exact neg_neg _
  · simpa [cubicalDiracEmbedMinus, cubicalEmbedMinus, standardToCubicalMinus,
      cubicalNegativeFlavorRead]
      using congrArg Neg.neg (hTwo.symm.trans (congrFun hflavor 2))
  · simpa [cubicalDiracEmbedMinus, cubicalEmbedMinus, standardToCubicalMinus,
      cubicalNegativeFlavorRead]
      using congrArg Neg.neg (hThree.symm.trans (congrFun hflavor 3))
  · rfl
  · rfl
  · simpa [cubicalDiracEmbedMinus, cubicalEmbedMinus, standardToCubicalMinus,
      cubicalNegativeFlavorRead]
      using congrArg Neg.neg (hSix.symm.trans (congrFun hflavor 6))
  · simpa [cubicalDiracEmbedMinus, cubicalEmbedMinus, standardToCubicalMinus,
      cubicalNegativeFlavorRead]
      using congrArg Neg.neg (hSeven.symm.trans (congrFun hflavor 7))

theorem cubical_flavor_copies_intersect_only_at_zero
    (amplitude : CubicalCell8)
    (hplus : cubicalFlavor amplitude = amplitude)
    (hminus : cubicalFlavor amplitude = fun corner => -amplitude corner) :
    amplitude = 0 := by
  funext corner
  have h := congrFun (hplus.symm.trans hminus) corner
  simp only [Pi.zero_apply]
  have hzero : amplitude corner - (-amplitude corner) = 0 :=
    sub_eq_zero.mpr h
  linear_combination (1 / 2 : ℂ) * hzero

/-- The decomposition of the oriented cube into its two four-component flavor eigenspaces. -/
structure CubicalFlavorClassificationCertificate : Prop where
  everyAmplitudeDecomposes : ∀ amplitude,
    (fun corner =>
      cubicalFlavorPlusProjection amplitude corner +
        cubicalFlavorMinusProjection amplitude corner) = amplitude
  positiveProjectionHasPositiveFlavor : ∀ amplitude,
    cubicalFlavor (cubicalFlavorPlusProjection amplitude) =
      cubicalFlavorPlusProjection amplitude
  negativeProjectionHasNegativeFlavor : ∀ amplitude,
    cubicalFlavor (cubicalFlavorMinusProjection amplitude) =
      fun corner => -cubicalFlavorMinusProjection amplitude corner
  positiveCopyIsExhaustive : ∀ amplitude,
    cubicalFlavor amplitude = amplitude →
      cubicalDiracEmbedPlus (cubicalPositiveFlavorRead amplitude) = amplitude
  negativeCopyIsExhaustive : ∀ amplitude,
    cubicalFlavor amplitude = (fun corner => -amplitude corner) →
      cubicalDiracEmbedMinus (cubicalNegativeFlavorRead amplitude) = amplitude
  positiveEmbeddingIsInjective : Function.Injective cubicalDiracEmbedPlus
  negativeEmbeddingIsInjective : Function.Injective cubicalDiracEmbedMinus
  copyIntersectionIsZero : ∀ amplitude,
    cubicalFlavor amplitude = amplitude →
    cubicalFlavor amplitude = (fun corner => -amplitude corner) →
      amplitude = 0

theorem cubical_flavor_classification :
    CubicalFlavorClassificationCertificate where
  everyAmplitudeDecomposes := cubical_flavor_projection_decomposition
  positiveProjectionHasPositiveFlavor :=
    cubical_flavor_plus_projection_is_positive
  negativeProjectionHasNegativeFlavor :=
    cubical_flavor_minus_projection_is_negative
  positiveCopyIsExhaustive := positive_flavor_is_exactly_plus_embedding
  negativeCopyIsExhaustive := negative_flavor_is_exactly_minus_embedding
  positiveEmbeddingIsInjective := cubical_dirac_embed_plus_injective
  negativeEmbeddingIsInjective := cubical_dirac_embed_minus_injective
  copyIntersectionIsZero := cubical_flavor_copies_intersect_only_at_zero

end
end LeanDirac
