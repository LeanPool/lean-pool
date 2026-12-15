/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualCommonNormalizer

/-!
# C143: actual uniform cubic cancellation and the SAME finite Recipe

The accepted FPlus/P identity retains the actual interior hopping and the
linear -2U B correction. At uniform weight, adding 2F cancels only hopping.
The resulting Recipe depends on U and the supplied finite Recipe R alone.
The final joins derive R from actual connected-graph normalization and actual
equal moment data; no cubic/occupation/access premise is supplied. Pair is
the actual factorial coefficient relation on unrestricted Option V polynomials.
Access uses accepted Recipe tags, including the proved tag multiplication
identity, with no associative-product closure premise for the generated Lie span.

Arbitrary finite interiors, repeated weights, n=0 and n=1 remain covered.
Occupation powers, normal ordering, selectors, shells, physical jets, primitive
syntax, optimized bounds and global identification remain separate dependencies.

-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualUniformCubic

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer

universe u
variable {V : Type u} [Fintype V]

/-- Exact actual hopping cancellation, retaining the linear correction. -/
theorem uniform_cubic_cancellation (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) :
    comm (FPlus G J U (fun _ : V => 1)) (P G J U (fun _ : V => 1)) +
      (2 : ℂ) • F G J U (fun _ : V => 1) =
    (-2 * (U : ℂ)) • (cWeight (fun _ : V => 1) + bWeight (fun _ : V => 1)) := by
  have hc : cubeWeight (fun _ : V => 1) = (fun _ : V => 1) := by
    funext i
    norm_num [cubeWeight, squareWeight]
  have hd : (fun i => squareWeight (fun _ : V => 1) i *
      adjacency G (fun _ : V => 1) i) = adjacency G (fun _ : V => 1) := by
    funext i
    simp [squareWeight]
  rw [FPlus_P G J U hU, F_expansion, hc, hd]
  module

theorem uniform_cubic_extraction (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) :
    cWeight (fun _ : V => 1) = (-2 * (U : ℂ))⁻¹ •
      (comm (FPlus G J U (fun _ : V => 1)) (P G J U (fun _ : V => 1)) +
        (2 : ℂ) • F G J U (fun _ : V => 1)) - bWeight (fun _ : V => 1) := by
  have hUc : (U : ℂ) ≠ 0 := by exact_mod_cast hU
  have h2U : -2 * (U : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hUc
  rw [uniform_cubic_cancellation G J U hU, smul_smul, inv_mul_cancel₀ h2U, one_smul]
  abel

/-- Existing finite syntax only; neither a graph nor a degree vector enters. -/
def uniformCubicRecipe (U : ℝ) (R : Recipe) : Recipe :=
  .add (.smul (-2 * (U : ℂ))⁻¹
    (.add (commRecipe (reverseRecipe (FRecipe R)) (PRecipe U R))
      (.smul 2 (FRecipe R)))) (.smul (-1) R)

theorem uniformCubicRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (uniformCubicRecipe U R) =
      cWeight (fun _ : V => 1) := by
  change (-2 * (U : ℂ))⁻¹ •
    (Recipe.eval G (J : ℂ) (U : ℂ)
      (commRecipe (reverseRecipe (FRecipe R)) (PRecipe U R)) +
      (2 : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ) (FRecipe R)) +
      (-1 : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ) R = _
  rw [eval_commRecipe, reverse_FRecipe_eval G J U R _ hR,
    PRecipe_eval G J U R _ hR, FRecipe_eval G J U R _ hR, hR]
  calc
    _ = (-2 * (U : ℂ))⁻¹ •
        (comm (FPlus G J U (fun _ : V => 1)) (P G J U (fun _ : V => 1)) +
          (2 : ℂ) • F G J U (fun _ : V => 1)) - bWeight (fun _ : V => 1) := by module
    _ = _ := (uniform_cubic_extraction G J U hU).symm

theorem uniformCubicRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (uniformCubicRecipe U R)) =
      cWeightPlus (fun _ : V => 1) :=
  reverse_eval_of_pair G J U (uniformCubicRecipe U R)
    (uniformCubicRecipe_eval G J U hU R hR) (pair_cWeight (fun _ : V => 1))

theorem uniform_cubic_paired_access_of_collective (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (uniformCubicRecipe U R) = cWeight (fun _ : V => 1) ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (uniformCubicRecipe U R)) =
      cWeightPlus (fun _ : V => 1) ∧
    Pair (cWeight (fun _ : V => 1)) (cWeightPlus (fun _ : V => 1)) ∧
    Access G (J : ℂ) (U : ℂ) (cWeight (fun _ : V => 1)) ∧
    Access G (J : ℂ) (U : ℂ) (cWeightPlus (fun _ : V => 1)) := by
  have he := uniformCubicRecipe_eval G J U hU R hR
  have hr := uniformCubicRecipe_reverse_eval G J U hU R hR
  have ha := paired_recipe_accessibility G J U hJ hU (uniformCubicRecipe U R)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-- The actual normalizer supplies the input R; no desired cubic premise. -/
theorem actual_uniform_cubic_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ) (uniformCubicRecipe U R) = cWeight (fun _ : V => 1) ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (uniformCubicRecipe U R)) =
      cWeightPlus (fun _ : V => 1) ∧
    Pair (cWeight (fun _ : V => 1)) (cWeightPlus (fun _ : V => 1)) ∧
    Access G (J : ℂ) (U : ℂ) (cWeight (fun _ : V => 1)) ∧
    Access G (J : ℂ) (U : ℂ) (cWeightPlus (fun _ : V => 1)) := by
  dsimp only
  exact uniform_cubic_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1

/-- Equal actual moments derive ONE literal cubic Recipe for BOTH full graphs. -/
theorem actual_equal_moments_common_cubic_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') :
    ∃ RC : Recipe,
      RC = uniformCubicRecipe U (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) ∧
      RC = uniformCubicRecipe U (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RC = cWeight (fun _ : V => 1) ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RC) = cWeightPlus (fun _ : V => 1) ∧
       Pair (cWeight (fun _ : V => 1)) (cWeightPlus (fun _ : V => 1)) ∧
       Access G (J : ℂ) (U : ℂ) (cWeight (fun _ : V => 1)) ∧
       Access G (J : ℂ) (U : ℂ) (cWeightPlus (fun _ : V => 1))) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RC = cWeight (fun _ : V => 1) ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RC) = cWeightPlus (fun _ : V => 1) ∧
       Pair (cWeight (fun _ : V => 1)) (cWeightPlus (fun _ : V => 1)) ∧
       Access G' (J : ℂ) (U : ℂ) (cWeight (fun _ : V => 1)) ∧
       Access G' (J : ℂ) (U : ℂ) (cWeightPlus (fun _ : V => 1))) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨uniformCubicRecipe U R, congrArg (uniformCubicRecipe U) hR,
    congrArg (uniformCubicRecipe U) hR',
    uniform_cubic_paired_access_of_collective G J U hJ hU R he.1,
    uniform_cubic_paired_access_of_collective G' J U hJ hU R he'.1⟩

end AbPhLean.C143ActualUniformCubic
