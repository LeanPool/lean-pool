/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualMomentUniqueness
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# C143: an actual rational odd normalizer and the SAME collective Recipe

The nodes are DISTINCT VALUES of the actual final rational integer weights.
Repeated vertex weights remain allowed. Positivity from full Option V
connectedness makes squaring injective on these values and fixes the sign.
The rational Lagrange Q has nodes v^2 and values 1/v; P=X*Q(X^2) is odd.
Accepted actual moment equality supplies the squared multiset via objective B,
then positivity gives equal value finsets and literally equal Q and P.

Finite coefficient recursion uses only the existing actual odd Recipes, the
same n,J,U, and the common rational polynomial q. Its evaluated normalization,
factorial Pair and both Access orientations are derived. The final theorem
exhibits ONE literal Recipe for both graphs, rather than supplying a desired
normalizer, reconstruction, or collective-access premise.

The n=0 case retains Q=P=0 and the zero Recipe. A connected singleton has
Q=1, P=X and the neighbor Recipe with the displayed zero/add syntax. All
operators remain on the unrestricted actual polynomial core. This is the
algebraic calibration join in DRE3 (16)-(17), not physical jet recovery, an
explicit primitive-root-expression datatype, optimized marked-leaf degree,
d_cal, occupation/selectors/shells, or global graph identification.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualCommonNormalizer

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualFullSupportIteration
open AbPhLean.C143ActualIntegralWeights
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualMomentUniqueness
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Rational cast BEFORE interpolation and squaring, at exactly Nat n-1. -/
def finalWeightQ (G : SimpleGraph (Option V)) (i : V) : ℚ :=
  weightsZ G (Fintype.card V - 1) i

/-- Deduplicate values, never assert injectivity of vertex weights. -/
def actualValues (G : SimpleGraph (Option V)) : Finset ℚ :=
  Finset.univ.image (finalWeightQ G)

theorem finalWeightQ_cast (G : SimpleGraph (Option V)) (i : V) :
    (finalWeightQ G i : ℝ) = weights G (Fintype.card V - 1) i := by
  simp only [finalWeightQ, Rat.cast_intCast, weightsZ_cast]

theorem finalWeightQ_pos (G : SimpleGraph (Option V)) (hG : G.Connected) (i : V) :
    0 < finalWeightQ G i := by
  have hz := weightsZ_one_le_of_pos G _ i (weights_pos_at_card_sub_one G hG i)
  have hq : (1 : ℚ) ≤ (weightsZ G (Fintype.card V - 1) i : ℚ) := by
    exact_mod_cast hz
  exact lt_of_lt_of_le (by norm_num) hq

theorem actualValues_card_le (G : SimpleGraph (Option V)) :
    (actualValues G).card ≤ Fintype.card V := by
  simpa only [actualValues, Finset.card_univ] using
    (Finset.card_image_le (s := (Finset.univ : Finset V)) (f := finalWeightQ G))

theorem actualValues_nonempty (G : SimpleGraph (Option V))
    (hn : 0 < Fintype.card V) : (actualValues G).Nonempty := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  exact ⟨finalWeightQ G i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

theorem actualValues_pos (G : SimpleGraph (Option V)) (hG : G.Connected)
    {v : ℚ} (hv : v ∈ actualValues G) : 0 < v := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact finalWeightQ_pos G hG i

/-- Injectivity is only on the finite set of positive VALUES. -/
theorem actual_square_injOn (G : SimpleGraph (Option V)) (hG : G.Connected) :
    Set.InjOn (fun v : ℚ => v ^ 2) (actualValues G : Set ℚ) := by
  intro v hv t ht hvt
  exact (sq_eq_sq₀ (actualValues_pos G hG hv).le
    (actualValues_pos G hG ht).le).mp hvt

/-- Interpolate the inverse weights at their distinct squared values. -/
def actualNormalizer (G : SimpleGraph (Option V)) : Polynomial ℚ :=
  Lagrange.interpolate (actualValues G) (fun v => v ^ 2) (fun v => v⁻¹)

/-- Odd polynomial that maps each realized weight to one. -/
def actualOddNormalizer (G : SimpleGraph (Option V)) : Polynomial ℚ :=
  Polynomial.X * (actualNormalizer G).comp (Polynomial.X ^ 2)

theorem actualNormalizer_node (G : SimpleGraph (Option V)) (hG : G.Connected)
    {v : ℚ} (hv : v ∈ actualValues G) :
    (actualNormalizer G).eval (v ^ 2) = v⁻¹ := by
  exact Lagrange.eval_interpolate_at_node (fun v : ℚ => v⁻¹)
    (actual_square_injOn G hG) hv

/-- Bottom-valued degree is valid even for empty interpolation. -/
theorem actualNormalizer_degree_lt (G : SimpleGraph (Option V)) (hG : G.Connected) :
    (actualNormalizer G).degree < ((actualValues G).card : WithBot ℕ) := by
  exact Lagrange.degree_interpolate_lt (fun v : ℚ => v⁻¹) (actual_square_injOn G hG)

/-- The zero polynomial is handled before converting to natural degree. -/
theorem actualNormalizer_natDegree_lt_values (G : SimpleGraph (Option V))
    (hG : G.Connected) (hs : (actualValues G).Nonempty) :
    (actualNormalizer G).natDegree < (actualValues G).card := by
  by_cases hq : actualNormalizer G = 0
  · simpa only [hq, Polynomial.natDegree_zero] using Finset.card_pos.mpr hs
  · exact (Polynomial.natDegree_lt_iff_degree_lt hq).mpr
      (actualNormalizer_degree_lt G hG)

theorem actualNormalizer_natDegree_lt (G : SimpleGraph (Option V))
    (hG : G.Connected) (hn : 0 < Fintype.card V) :
    (actualNormalizer G).natDegree < Fintype.card V := by
  exact lt_of_lt_of_le (actualNormalizer_natDegree_lt_values G hG
    (actualValues_nonempty G hn)) (actualValues_card_le G)

theorem actualOddNormalizer_zero (G : SimpleGraph (Option V)) :
    (actualOddNormalizer G).eval 0 = 0 := by
  simp [actualOddNormalizer]

theorem actualOddNormalizer_odd (G : SimpleGraph (Option V)) (x : ℚ) :
    (actualOddNormalizer G).eval (-x) = -(actualOddNormalizer G).eval x := by
  simp [actualOddNormalizer, Polynomial.eval_comp]

theorem actualOddNormalizer_node (G : SimpleGraph (Option V)) (hG : G.Connected)
    {v : ℚ} (hv : v ∈ actualValues G) : (actualOddNormalizer G).eval v = 1 := by
  simp only [actualOddNormalizer, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_pow, actualNormalizer_node G hG hv]
  exact mul_inv_cancel₀ (ne_of_gt (actualValues_pos G hG hv))

theorem actualOddNormalizer_natDegree_le_values (G : SimpleGraph (Option V))
    (hG : G.Connected) (hs : (actualValues G).Nonempty) :
    (actualOddNormalizer G).natDegree ≤ 2 * (actualValues G).card - 1 := by
  have hq := actualNormalizer_natDegree_lt_values G hG hs
  have hp : (actualOddNormalizer G).natDegree ≤
      1 + (actualNormalizer G).natDegree * 2 := by
    calc
      (actualOddNormalizer G).natDegree ≤
          (Polynomial.X : Polynomial ℚ).natDegree +
            ((actualNormalizer G).comp (Polynomial.X ^ 2)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 + (actualNormalizer G).natDegree * 2 := by
        have hc := Polynomial.natDegree_comp_le (p := actualNormalizer G)
          (q := (Polynomial.X : Polynomial ℚ) ^ 2)
        rw [Polynomial.natDegree_X_pow (R := ℚ) 2] at hc
        simpa only [Polynomial.natDegree_X] using Nat.add_le_add_left hc 1
  omega

theorem actualOddNormalizer_natDegree_le (G : SimpleGraph (Option V))
    (hG : G.Connected) (hn : 0 < Fintype.card V) :
    (actualOddNormalizer G).natDegree ≤ 2 * Fintype.card V - 1 := by
  have hp := actualOddNormalizer_natDegree_le_values G hG (actualValues_nonempty G hn)
  have hs := actualValues_card_le G
  omega

/-- Squared-bag equality is an intermediate lemma, not the final data premise. -/
theorem actualValues_subset_of_squared_eq (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected)
    (hbag : actualSquaredWeights G = actualSquaredWeights G') :
    actualValues G ⊆ actualValues G' := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  have hm : (finalWeightQ G i) ^ 2 ∈ actualSquaredWeights G := by
    change (finalWeightQ G i) ^ 2 ∈
      Finset.univ.val.map (fun j => (finalWeightQ G j) ^ 2)
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [hbag] at hm
  obtain ⟨j, hj⟩ : ∃ j, (finalWeightQ G' j) ^ 2 = (finalWeightQ G i) ^ 2 := by
    simpa only [actualSquaredWeights, familyValues, finalWeightQ,
      Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] using hm
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
    (sq_eq_sq₀ (finalWeightQ_pos G' hG' j).le (finalWeightQ_pos G hG i).le).mp hj⟩

/-- Actual moment data derive bag, value-set and LITERAL rational polynomial equality. -/
theorem actual_equal_moments_same_normalizer (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected)
    (hdata : actualMomentData G = actualMomentData G') :
    actualSquaredWeights G = actualSquaredWeights G' ∧
    actualValues G = actualValues G' ∧
    actualNormalizer G = actualNormalizer G' ∧
    actualOddNormalizer G = actualOddNormalizer G' := by
  have hb := actual_squared_weights_multiset_eq G G' hdata
  have hs : actualValues G = actualValues G' := Finset.Subset.antisymm
    (actualValues_subset_of_squared_eq G G' hG hG' hb)
    (actualValues_subset_of_squared_eq G' G hG' hG hb.symm)
  have hq : actualNormalizer G = actualNormalizer G' := by
    simp only [actualNormalizer, hs]
  exact ⟨hb, hs, hq, by simp only [actualOddNormalizer, hq]⟩

/-- A finite scalar-coefficient Recipe: q,n,J,U are its entire input. -/
def coefficientRecipe (n : ℕ) (J U : ℝ) (q : Polynomial ℚ) : ℕ → Recipe
  | 0 => .smul 0 .one
  | j + 1 => .add (coefficientRecipe n J U q j)
      (.smul (q.coeff j : ℂ) (actualOddRecipe n J U j))

/-- Full coefficient recipe for the collective built from the normalizer. -/
def collectiveRecipe (n : ℕ) (J U : ℝ) (q : Polynomial ℚ) : Recipe :=
  coefficientRecipe n J U q n

/-- Coefficient recursion evaluates by actual odd powers, without functional calculus. -/
theorem coefficientRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (q : Polynomial ℚ) (j : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (coefficientRecipe (Fintype.card V) J U q j) =
      bWeight (fun i => ∑ k ∈ Finset.range j,
        (q.coeff k : ℝ) * weights G (Fintype.card V - 1) i ^ (2 * k + 1)) := by
  induction j with
  | zero => simp [coefficientRecipe, Recipe.eval, bWeight, weighted]
  | succ j ih =>
    change Recipe.eval G (J : ℂ) (U : ℂ)
        (coefficientRecipe (Fintype.card V) J U q j) +
      (q.coeff j : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ)
        (actualOddRecipe (Fintype.card V) J U j) = _
    rw [ih, (actual_odd_paired_access G J U hJ hU j).1]
    have hc : (q.coeff j : ℂ) = ((q.coeff j : ℝ) : ℂ) := by norm_cast
    rw [hc]
    change weighted _ siteA + ((q.coeff j : ℝ) : ℂ) • weighted _ siteA = weighted _ siteA
    rw [← weighted_scale, ← weighted_add]
    congr 1
    funext i
    exact (Finset.sum_range_succ (fun k =>
      (q.coeff k : ℝ) * weights G (Fintype.card V - 1) i ^ (2 * k + 1)) j).symm

theorem actualNormalizer_real_node (G : SimpleGraph (Option V))
    (hG : G.Connected) (i : V) :
    (actualNormalizer G).eval₂ (Rat.castHom ℝ)
      (weights G (Fintype.card V - 1) i ^ 2) =
        (weights G (Fintype.card V - 1) i)⁻¹ := by
  have hi : finalWeightQ G i ∈ actualValues G :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hx : weights G (Fintype.card V - 1) i ^ 2 =
      (Rat.castHom ℝ) (finalWeightQ G i ^ 2) := by
    simp only [map_pow, Rat.coe_castHom, finalWeightQ_cast]
  rw [hx, Polynomial.eval₂_at_apply, actualNormalizer_node G hG hi]
  simp only [Rat.coe_castHom, Rat.cast_inv, finalWeightQ_cast]

/-- Rational node evaluation plus the finite expansion gives each actual coefficient one. -/
theorem actual_normalized_weight (G : SimpleGraph (Option V))
    (hG : G.Connected) (i : V) :
    (∑ k ∈ Finset.range (Fintype.card V),
      ((actualNormalizer G).coeff k : ℝ) *
        weights G (Fintype.card V - 1) i ^ (2 * k + 1)) = 1 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have he := Polynomial.eval₂_eq_sum_range' (Rat.castHom ℝ)
    (actualNormalizer_natDegree_lt G hG hn)
    (weights G (Fintype.card V - 1) i ^ 2)
  calc
    _ = weights G (Fintype.card V - 1) i *
        (actualNormalizer G).eval₂ (Rat.castHom ℝ)
          (weights G (Fintype.card V - 1) i ^ 2) := by
      rw [he, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Rat.coe_castHom, pow_mul, pow_succ]
      ring
    _ = 1 := by
      rw [actualNormalizer_real_node G hG i]
      exact mul_inv_cancel₀ (ne_of_gt (weights_pos_at_card_sub_one G hG i))

/-- The normalizer and both accessible orientations are derived from actual sources. -/
theorem actual_uniform_collective_recipe (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1) ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) = bWeightPlus (fun _ : V => 1) ∧
    Pair (bWeight (fun _ : V => 1)) (bWeightPlus (fun _ : V => 1)) ∧
    Access G (J : ℂ) (U : ℂ) (bWeight (fun _ : V => 1)) ∧
    Access G (J : ℂ) (U : ℂ) (bWeightPlus (fun _ : V => 1)) := by
  dsimp only
  have he := coefficientRecipe_eval G J U hJ hU (actualNormalizer G) (Fintype.card V)
  change Recipe.eval G (J : ℂ) (U : ℂ)
    (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) = _ at he
  have hw : (fun i => ∑ k ∈ Finset.range (Fintype.card V),
      ((actualNormalizer G).coeff k : ℝ) *
        weights G (Fintype.card V - 1) i ^ (2 * k + 1)) = (fun _ : V => 1) :=
    funext (actual_normalized_weight G hG)
  rw [hw] at he
  have hr := reverse_collective_eval G J U _ _ he
  have ha := paired_recipe_accessibility G J U hJ hU
    (collectiveRecipe (Fintype.card V) J U (actualNormalizer G))
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-- ONE literal syntax, with the same q,n,J,U, works in BOTH full connected graphs. -/
theorem actual_equal_moments_common_collective_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') :
    ∃ R : Recipe,
      R = collectiveRecipe (Fintype.card V) J U (actualNormalizer G) ∧
      R = collectiveRecipe (Fintype.card V) J U (actualNormalizer G') ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1) ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) = bWeightPlus (fun _ : V => 1) ∧
       Pair (bWeight (fun _ : V => 1)) (bWeightPlus (fun _ : V => 1)) ∧
       Access G (J : ℂ) (U : ℂ) (bWeight (fun _ : V => 1)) ∧
       Access G (J : ℂ) (U : ℂ) (bWeightPlus (fun _ : V => 1))) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1) ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe R) = bWeightPlus (fun _ : V => 1) ∧
       Pair (bWeight (fun _ : V => 1)) (bWeightPlus (fun _ : V => 1)) ∧
       Access G' (J : ℂ) (U : ℂ) (bWeight (fun _ : V => 1)) ∧
       Access G' (J : ℂ) (U : ℂ) (bWeightPlus (fun _ : V => 1))) := by
  have hq := (actual_equal_moments_same_normalizer G G' hG hG' hdata).2.2.1
  have hr : collectiveRecipe (Fintype.card V) J U (actualNormalizer G) =
      collectiveRecipe (Fintype.card V) J U (actualNormalizer G') :=
    congrArg (collectiveRecipe (Fintype.card V) J U) hq
  refine ⟨collectiveRecipe (Fintype.card V) J U (actualNormalizer G),
    rfl, hr, actual_uniform_collective_recipe G hG J U hJ hU, ?_⟩
  rw [hr]
  exact actual_uniform_collective_recipe G' hG' J U hJ hU

theorem actual_empty_normalization (G : SimpleGraph (Option V))
    (hcard : Fintype.card V = 0) (J U : ℝ) :
    actualValues G = ∅ ∧ actualNormalizer G = 0 ∧ actualOddNormalizer G = 0 ∧
    collectiveRecipe (Fintype.card V) J U (actualNormalizer G) = .smul 0 .one := by
  have : IsEmpty V := ⟨fun i => by
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    omega⟩
  have hs : actualValues G = ∅ := by simp [actualValues]
  have hq : actualNormalizer G = 0 := by
    simp only [actualNormalizer, hs, Lagrange.interpolate_empty]
  exact ⟨hs, hq, by simp [actualOddNormalizer, hq],
    by simp only [hcard, collectiveRecipe, coefficientRecipe]⟩

theorem actual_singleton_normalization (G : SimpleGraph (Option V))
    (hG : G.Connected) (hcard : Fintype.card V = 1) (J U : ℝ) :
    actualValues G = {1} ∧ actualNormalizer G = 1 ∧
    actualOddNormalizer G = Polynomial.X ∧
    collectiveRecipe (Fintype.card V) J U (actualNormalizer G) =
      .add (.smul 0 .one) (.smul 1 .neighbor) := by
  have hw := (actual_singleton_data G hG hcard).1
  have hn : 0 < Fintype.card V := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  have hs : actualValues G = {1} := by
    ext v
    simp only [actualValues, Finset.mem_image, finalWeightQ, hw, Int.cast_one,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      exact h.symm
    · intro h
      exact ⟨i, h.symm⟩
  have hq : actualNormalizer G = 1 := by
    simp [actualNormalizer, hs]
  refine ⟨hs, hq, by simp [actualOddNormalizer, hq], ?_⟩
  simp [hcard, hq, collectiveRecipe, coefficientRecipe, actualOddRecipe, oddRecipe, recipe]

end AbPhLean.C143ActualCommonNormalizer
