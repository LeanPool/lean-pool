/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedBoxWitnesses
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic

/-!
# Marked sites in positive-coordinate boxes

Finite range indices correspond bijectively to lattice sites in a positive-coordinate box.
Filtering this bijection by the marked-event condition defines the normalized count used in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- The index rectangle for the positive-coordinate box, `eq:count`. -/
def positiveBoxIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range n ×ˢ Finset.range n

/-- The lattice sites with both coordinates in `{1, …, n}`, `eq:count`. -/
def positiveBox (n : ℕ) : Finset Lattice :=
  (positiveBoxIndices n).image markedBoxPoint

/-- The index-to-site map is injective, `eq:count`. -/
theorem markedBoxPoint_injective : Function.Injective markedBoxPoint := by
  classical
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only [markedBoxPoint] at h₁ h₂
  apply Prod.ext
  · exact_mod_cast add_right_cancel h₁
  · exact_mod_cast add_right_cancel h₂

/-- The indexed box and its lattice-site version have the same cardinality, `eq:count`. -/
theorem positiveBox_card (n : ℕ) : (positiveBox n).card = n * n := by
  classical
  rw [positiveBox, Finset.card_image_of_injective _ markedBoxPoint_injective]
  simp [positiveBoxIndices]

/-- A site is in the positive box exactly when it is an indexed box point, `eq:count`. -/
theorem mem_positiveBox_iff (n : ℕ) (z : Lattice) :
    z ∈ positiveBox n ↔ ∃ p ∈ positiveBoxIndices n, markedBoxPoint p = z := by
  classical
  exact Finset.mem_image

/-- The positive box sites are in bijection with the original range indices, `eq:count`. -/
noncomputable def positiveBoxIndexEquiv (n : ℕ) :
    {p : ℕ × ℕ // p ∈ positiveBoxIndices n} ≃
      {z : Lattice // z ∈ positiveBox n} := by
  have hImage : markedBoxPoint '' (positiveBoxIndices n : Set (ℕ × ℕ)) =
      (positiveBox n : Set Lattice) := by
    rw [positiveBox, Finset.coe_image]
  exact (Equiv.Set.image markedBoxPoint (positiveBoxIndices n : Set (ℕ × ℕ))
    markedBoxPoint_injective).trans (Set.equivOfEq hImage)

/-- Marked sites are the points of the positive box satisfying `eq:mark`. -/
noncomputable def markedSites {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment) (n : ℕ) : Finset Lattice := by
  classical
  exact (positiveBox n).filter fun z => ω ∈ markedEvent P D ζ₁ ζ₂ δ z

/-- Membership in the site set records box membership and the same marked event, `eq:mark`. -/
theorem mem_markedSites_iff
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment) (n : ℕ)
    (z : Lattice) :
    z ∈ markedSites P D ζ₁ ζ₂ δ ω n ↔
      z ∈ positiveBox n ∧ ω ∈ markedEvent P D ζ₁ ζ₂ δ z := by
  classical
  simp only [markedSites, Finset.mem_filter]

open scoped Classical in
/-- The site count recovers the original filtered range-index count, `eq:count`. -/
theorem markedSites_card_eq_filtered_index_card
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment) (n : ℕ) :
    (markedSites P D ζ₁ ζ₂ δ ω n).card =
      ((positiveBoxIndices n).filter fun p =>
        ω ∈ markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p)).card := by
  classical
  let isMarked : Lattice → Prop := fun z => ω ∈ markedEvent P D ζ₁ ζ₂ δ z
  let indexIsMarked : ℕ × ℕ → Prop := fun p => isMarked (markedBoxPoint p)
  -- Filtering before the injective image is the same as filtering the sites.
  have hFilterImage :
      ((positiveBoxIndices n).filter indexIsMarked).image markedBoxPoint =
        (positiveBox n).filter isMarked := by
    simpa only [positiveBox, indexIsMarked] using
      (Finset.filter_image (s := positiveBoxIndices n)
        (f := markedBoxPoint) (p := isMarked)).symm
  rw [markedSites, ← hFilterImage,
    Finset.card_image_of_injective _ markedBoxPoint_injective]

/-- The normalized count divides by `n²` and equals zero for the empty box, `eq:count`. -/
noncomputable def normalizedMarkedCount {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (n : ℕ) (ω : WeightEnvironment) : ℝ :=
  ((markedSites P D ζ₁ ζ₂ δ ω n).card : ℝ) / (n : ℝ) ^ 2

open scoped Classical in
/-- The normalized site count is the original filtered count divided by `n²`, `eq:count`. -/
theorem normalizedMarkedCount_eq_filtered_index_count
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (n : ℕ) (ω : WeightEnvironment) :
    normalizedMarkedCount P D ζ₁ ζ₂ δ n ω =
      (((positiveBoxIndices n).filter fun p =>
        ω ∈ markedEvent P D ζ₁ ζ₂ δ (markedBoxPoint p)).card : ℝ) / (n : ℝ) ^ 2 := by
  classical
  simp only [normalizedMarkedCount, markedSites_card_eq_filtered_index_card]

/-- At `n = 0` both the site set and the normalized count vanish, `eq:count`. -/
theorem normalizedMarkedCount_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (ω : WeightEnvironment) :
    normalizedMarkedCount P D ζ₁ ζ₂ δ 0 ω = 0 := by
  classical
  simp [normalizedMarkedCount, markedSites, positiveBox, positiveBoxIndices]

end LPP.NoThreeGeodesics
