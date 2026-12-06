/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualCompressedEdges

/-!
# C143: actual compressed edge Recipes, self Pair and SAME access

Both literal Recipes use the SAME collective R for their shell and filters.
Their nested products are exactly (((P * reverse(K)) * K) * P) and
(((P * reverse(L)) * L) * P), with the accepted filteredHopRecipe's -1/J
unchanged. The actual operators have global factorial self Pair. Their
Boolean/action laws remain the bounded Stage B laws; no global projector is
introduced. Accessibility comes from the accepted Recipe/tag multiplication
theorem, never from presumed associative closure of the generated Lie algebra.

The final joins derive R from the actual connected full Option V graph and
real nonzero J,U. Each SAME join calls the actual common collective theorem
once, then uses that one literal R throughout both graphs. No desired action,
Gram, leakage, Access or normalizer agreement is assumed. Empty interiors have
no edge indices; singleton/zero labels, arbitrary root occupations and repeated
calibration weights remain included. Target products, counting and physical
response jets are outside this source.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualCompressedEdges

open scoped BigOperators ComplexConjugate
open AbPhLean.C143ActualRootAlgebra AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualRestrictedShell AbPhLean.C143ActualFilteredHopping
open AbPhLean.C143ActualNoCollisionGram

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Global factorial self Pair, with no index ordering or occupation bound. -/
theorem pair_compressedHop (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : J ≠ 0)
    (i j : Fin (Fintype.card V)) :
    Pair (compressedHop G J U i j) (compressedHop G J U i j) := by
  have hP := pair_shellOp (V := V)
  have hK := pair_filteredHop G J U hJ i j
  have hp := pair_mul (pair_mul (pair_mul hP hK) hK) hP
  simpa only [compressedHop, Complex.conj_inv, Complex.conj_natCast, mul_assoc] using
    pair_smul (hopFactor i j : ℂ)⁻¹ hp

/-- Reversal swaps L and its actual partner, preserving the displayed order. -/
theorem pair_compressedRoot (G : SimpleGraph (Option V))
    (i : Fin (Fintype.card V)) :
    Pair (compressedRoot G i) (compressedRoot G i) := by
  have hP := pair_shellOp (V := V)
  have hL := pair_filteredRoot G i
  have hp := pair_mul (pair_mul (pair_mul hP (pair_symm hL)) hL) hP
  simpa only [compressedRoot, Complex.conj_inv, Complex.conj_natCast, mul_assoc] using
    pair_smul (rootFactor i : ℂ)⁻¹ hp

/-- Finite recipe for the normalized shell compression of a filtered interior hop. -/
def compressedHopRecipe (n : ℕ) (J U : ℝ) (R : Recipe) (i j : Fin n) : Recipe :=
  .smul ((hopFactor i j : ℂ)⁻¹)
    (.mul (.mul (.mul (shellRecipe n U R)
      (reverseRecipe (filteredHopRecipe n J U R i j)))
      (filteredHopRecipe n J U R i j)) (shellRecipe n U R))

/-- Finite recipe for the normalized shell compression of filtered root creation. -/
def compressedRootRecipe (n : ℕ) (U : ℝ) (R : Recipe) (i : Fin n) : Recipe :=
  .smul ((rootFactor i : ℂ)⁻¹)
    (.mul (.mul (.mul (shellRecipe n U R)
      (reverseRecipe (filteredRootRecipe n U R i)))
      (filteredRootRecipe n U R i)) (shellRecipe n U R))

/-- Auxiliary evaluation; the actual collective premise is discharged below. -/
theorem compressedHopRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i j : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (compressedHopRecipe (Fintype.card V) J U R i j) = compressedHop G J U i j := by
  have hP : Recipe.eval G (J : ℂ) (U : ℂ)
      (shellRecipe (Fintype.card V) U R) = shellOp :=
    partialRecipe_eval G J U hU R hR (shellMass (Fintype.card V)) (Fintype.card V)
  change (hopFactor i j : ℂ)⁻¹ •
    (((Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) *
      Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (filteredHopRecipe (Fintype.card V) J U R i j))) *
      Recipe.eval G (J : ℂ) (U : ℂ) (filteredHopRecipe (Fintype.card V) J U R i j)) *
      Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R)) = _
  rw [hP, filteredHopRecipe_reverse_eval G J U hJ hU R hR i j,
    filteredHopRecipe_eval G J U hJ hU R hR i j]
  rfl

theorem compressedRootRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (compressedRootRecipe (Fintype.card V) U R i) = compressedRoot G i := by
  have hP : Recipe.eval G (J : ℂ) (U : ℂ)
      (shellRecipe (Fintype.card V) U R) = shellOp :=
    partialRecipe_eval G J U hU R hR (shellMass (Fintype.card V)) (Fintype.card V)
  change (rootFactor i : ℂ)⁻¹ •
    (((Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) *
      Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (filteredRootRecipe (Fintype.card V) U R i))) *
      Recipe.eval G (J : ℂ) (U : ℂ) (filteredRootRecipe (Fintype.card V) U R i)) *
      Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R)) = _
  rw [hP, filteredRootRecipe_reverse_eval G J U hU R hR i,
    filteredRootRecipe_eval G J U hU R hR i]
  rfl

theorem compressedHopRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i j : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (compressedHopRecipe (Fintype.card V) J U R i j)) =
        compressedHop G J U i j :=
  reverse_eval_of_pair G J U _ (compressedHopRecipe_eval G J U hJ hU R hR i j)
    (pair_compressedHop G J U hJ i j)

theorem compressedRootRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (compressedRootRecipe (Fintype.card V) U R i)) = compressedRoot G i :=
  reverse_eval_of_pair G J U _ (compressedRootRecipe_eval G J U hU R hR i)
    (pair_compressedRoot G i)

/-- The two Access entries retain the forward and reverse evaluated orientations. -/
theorem compressedHop_paired_access_of_collective (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i j : Fin (Fintype.card V)) :
    let E := compressedHop G J U i j
    let RE := compressedHopRecipe (Fintype.card V) J U R i j
    Recipe.eval G (J : ℂ) (U : ℂ) RE = E ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RE) = E ∧
    Pair E E ∧ Access G (J : ℂ) (U : ℂ) E ∧ Access G (J : ℂ) (U : ℂ) E := by
  dsimp only
  have he := compressedHopRecipe_eval G J U hJ hU R hR i j
  have hr := compressedHopRecipe_reverse_eval G J U hJ hU R hR i j
  have ha := paired_recipe_accessibility G J U hJ hU
    (compressedHopRecipe (Fintype.card V) J U R i j)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

theorem compressedRoot_paired_access_of_collective (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i : Fin (Fintype.card V)) :
    let E := compressedRoot G i
    let RE := compressedRootRecipe (Fintype.card V) U R i
    Recipe.eval G (J : ℂ) (U : ℂ) RE = E ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RE) = E ∧
    Pair E E ∧ Access G (J : ℂ) (U : ℂ) E ∧ Access G (J : ℂ) (U : ℂ) E := by
  dsimp only
  have he := compressedRootRecipe_eval G J U hU R hR i
  have hr := compressedRootRecipe_reverse_eval G J U hU R hR i
  have ha := paired_recipe_accessibility G J U hJ hU
    (compressedRootRecipe (Fintype.card V) U R i)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

theorem actual_uniform_compressedHop_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (i j : Fin (Fintype.card V)) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    let E := compressedHop G J U i j
    let RE := compressedHopRecipe (Fintype.card V) J U R i j
    Recipe.eval G (J : ℂ) (U : ℂ) RE = E ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RE) = E ∧
    Pair E E ∧ Access G (J : ℂ) (U : ℂ) E ∧ Access G (J : ℂ) (U : ℂ) E := by
  dsimp only
  exact compressedHop_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1 i j

theorem actual_uniform_compressedRoot_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (i : Fin (Fintype.card V)) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    let E := compressedRoot G i
    let RE := compressedRootRecipe (Fintype.card V) U R i
    Recipe.eval G (J : ℂ) (U : ℂ) RE = E ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RE) = E ∧
    Pair E E ∧ Access G (J : ℂ) (U : ℂ) E ∧ Access G (J : ℂ) (U : ℂ) E := by
  dsimp only
  exact compressedRoot_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1 i

/-- ONE literal composite from the actual common collective, in BOTH graphs. -/
theorem actual_equal_moments_common_compressedHop_recipe
    (G G' : SimpleGraph (Option V)) (hG : G.Connected) (hG' : G'.Connected)
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') (i j : Fin (Fintype.card V)) :
    ∃ RE : Recipe,
      RE = compressedHopRecipe (Fintype.card V) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) i j ∧
      RE = compressedHopRecipe (Fintype.card V) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) i j ∧
      (let E := compressedHop G J U i j
       Recipe.eval G (J : ℂ) (U : ℂ) RE = E ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RE) = E ∧
       Pair E E ∧ Access G (J : ℂ) (U : ℂ) E ∧ Access G (J : ℂ) (U : ℂ) E) ∧
      (let E' := compressedHop G' J U i j
       Recipe.eval G' (J : ℂ) (U : ℂ) RE = E' ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RE) = E' ∧
       Pair E' E' ∧ Access G' (J : ℂ) (U : ℂ) E' ∧ Access G' (J : ℂ) (U : ℂ) E') := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨compressedHopRecipe (Fintype.card V) J U R i j,
    congrArg (fun S => compressedHopRecipe (Fintype.card V) J U S i j) hR,
    congrArg (fun S => compressedHopRecipe (Fintype.card V) J U S i j) hR',
    compressedHop_paired_access_of_collective G J U hJ hU R he.1 i j,
    compressedHop_paired_access_of_collective G' J U hJ hU R he'.1 i j⟩

theorem actual_equal_moments_common_compressedRoot_recipe
    (G G' : SimpleGraph (Option V)) (hG : G.Connected) (hG' : G'.Connected)
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') (i : Fin (Fintype.card V)) :
    ∃ RE : Recipe,
      RE = compressedRootRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) i ∧
      RE = compressedRootRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) i ∧
      (let E := compressedRoot G i
       Recipe.eval G (J : ℂ) (U : ℂ) RE = E ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RE) = E ∧
       Pair E E ∧ Access G (J : ℂ) (U : ℂ) E ∧ Access G (J : ℂ) (U : ℂ) E) ∧
      (let E' := compressedRoot G' i
       Recipe.eval G' (J : ℂ) (U : ℂ) RE = E' ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RE) = E' ∧
       Pair E' E' ∧ Access G' (J : ℂ) (U : ℂ) E' ∧ Access G' (J : ℂ) (U : ℂ) E') := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨compressedRootRecipe (Fintype.card V) U R i,
    congrArg (fun S => compressedRootRecipe (Fintype.card V) U S i) hR,
    congrArg (fun S => compressedRootRecipe (Fintype.card V) U S i) hR',
    compressedRoot_paired_access_of_collective G J U hJ hU R he.1 i,
    compressedRoot_paired_access_of_collective G' J U hJ hU R he'.1 i⟩

end AbPhLean.C143ActualCompressedEdges
