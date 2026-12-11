/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DifferenceWalk
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.Module.Basic

/-!
# Block rewards and boundary growth of the shape

The rewards from the better of two row paths are independent and identically distributed. Their
strong-law limit bounds the shape from below and forces its excess over the mean linear
contribution to diverge. This supports Lemma A.1 of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LPPDifferentiability LPPStatements
open scoped BigOperators Topology NNReal

namespace LPP.NoThreeGeodesics

private def blockSite (m : ℕ) (p : ℕ × (Fin (m + 1) ⊕ Fin m)) : Lattice :=
  match p.2 with
  | .inl i => ((p.1 * m + i.val : ℕ), p.1)
  | .inr i => ((p.1 * m + i.val : ℕ), (p.1 + 1 : ℕ))

private theorem blockSite_injective (m : ℕ) : Function.Injective (blockSite m) := by
  intro ⟨j, a⟩ ⟨k, b⟩ h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hj : j = k := by
        have hs := congrArg Prod.snd h
        change (j : ℤ) = (k : ℤ) at hs
        exact_mod_cast hs
      subst k
      have hab : a = b := by
        apply Fin.ext
        have hf := congrArg Prod.fst h
        change ((j * m + a.val : ℕ) : ℤ) = ((j * m + b.val : ℕ) : ℤ) at hf
        omega
      subst b
      rfl
    | inr b =>
      have hj : j = k + 1 := by
        have hs := congrArg Prod.snd h
        change (j : ℤ) = ((k + 1 : ℕ) : ℤ) at hs
        exact_mod_cast hs
      subst j
      have hf : (k + 1) * m + a.val = k * m + b.val := by
        have hs := congrArg Prod.fst h
        change (((k + 1) * m + a.val : ℕ) : ℤ) = ((k * m + b.val : ℕ) : ℤ) at hs
        exact_mod_cast hs
      rw [Nat.succ_mul] at hf
      have hb := b.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      have hk : k = j + 1 := by
        have hs := (congrArg Prod.snd h).symm
        change (k : ℤ) = ((j + 1 : ℕ) : ℤ) at hs
        exact_mod_cast hs
      subst k
      have hf : j * m + a.val = (j + 1) * m + b.val := by
        have hs := congrArg Prod.fst h
        change ((j * m + a.val : ℕ) : ℤ) = (((j + 1) * m + b.val : ℕ) : ℤ) at hs
        exact_mod_cast hs
      rw [Nat.succ_mul] at hf
      have ha := a.isLt
      omega
    | inr b =>
      have hj : j = k := by
        have hs := congrArg Prod.snd h
        change ((j + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) at hs
        omega
      subst k
      have hab : a = b := by
        apply Fin.ext
        have hf := congrArg Prod.fst h
        change ((j * m + a.val : ℕ) : ℤ) = ((j * m + b.val : ℕ) : ℤ) at hf
        omega
      subst b
      rfl

private noncomputable def rewardFromCoordinates (m : ℕ)
    (x : (Fin (m + 1) ⊕ Fin m) → ℝ) : ℝ :=
  x (.inl 0) + max (∑ i : Fin m, x (.inl i.succ)) (∑ i : Fin m, x (.inr i))

private theorem measurable_rewardFromCoordinates (m : ℕ) :
    Measurable (rewardFromCoordinates m) := by
  unfold rewardFromCoordinates
  fun_prop

private theorem rewardFromCoordinates_blockSite (ω : WeightEnvironment) (m j : ℕ) :
    rewardFromCoordinates m (fun i => ω (blockSite m (j, i))) = blockReward ω m j := by
  simp only [rewardFromCoordinates, blockReward, blockWeight, blockWeightPrime,
    blockSite, Fin.val_zero, Nat.add_zero, Fin.val_succ, blockStart]

/-- The rewards of disjoint blocks are mutually independent, in Lemma A.1. -/
theorem iIndepFun_blockReward (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    iIndepFun (fun j ω => blockReward ω m j) (environmentLaw μ) := by
  -- The start and the two rows form disjoint coordinate sets, including at width zero.
  have h := (iIndepFun_injective_site_blocks μ (blockSite m) (blockSite_injective m)).comp
    (fun _ => rewardFromCoordinates m) (fun _ => measurable_rewardFromCoordinates m)
  simpa only [Function.comp_def, rewardFromCoordinates_blockSite] using h

/-- All block rewards have the same law, in Lemma A.1. -/
theorem identDistrib_blockReward (μ : Measure ℝ) [IsProbabilityMeasure μ] (m j k : ℕ) :
    IdentDistrib (fun ω => blockReward ω m j) (fun ω => blockReward ω m k)
      (environmentLaw μ) (environmentLaw μ) := by
  simpa only [Function.comp_def, rewardFromCoordinates_blockSite] using
    (identDistrib_injective_site_blocks μ (blockSite m) (blockSite_injective m) j k).comp
      (measurable_rewardFromCoordinates m)

private theorem integrable_blockWeight (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (m j : ℕ) :
    Integrable (fun ω => blockWeight ω m j) (environmentLaw μ) :=
  integrable_finsetSum _ (fun _ _ => integrable_environment_eval μ hμ _)

private theorem integrable_blockWeightPrime (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (m j : ℕ) :
    Integrable (fun ω => blockWeightPrime ω m j) (environmentLaw μ) :=
  integrable_finsetSum _ (fun _ _ => integrable_environment_eval μ hμ _)

/-- A finite first moment makes the block rewards integrable, in Lemma A.1. -/
theorem integrable_blockReward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (m j : ℕ) :
    Integrable (fun ω => blockReward ω m j) (environmentLaw μ) :=
  (integrable_environment_eval μ hμ _).add
    ((integrable_blockWeight μ hμ m j).sup (integrable_blockWeightPrime μ hμ m j))

/-- The expected block reward is the mean contribution of all its weights plus half the expected
absolute walk displacement (Lemma A.1). -/
theorem integral_blockReward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (m : ℕ) :
    (∫ ω, blockReward ω m 0 ∂environmentLaw μ) =
      ((m : ℝ) + 1) * weightMean μ +
        (∫ ω, |differenceWalk ω m| ∂environmentLaw μ) / 2 := by
  have hX := integrable_blockWeight μ hμ m 0
  have hX' := integrable_blockWeightPrime μ hμ m 0
  have hS := (integrable_differenceWalk μ hμ m).abs
  have hmean : (∫ ω, blockWeight ω m 0 ∂environmentLaw μ) = (m : ℝ) * weightMean μ := by
    unfold blockWeight
    rw [integral_finsetSum _ (fun _ _ => integrable_environment_eval μ hμ _)]
    simp only [integral_environment_eval μ hμ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, weightMean]
  have hmean' : (∫ ω, blockWeightPrime ω m 0 ∂environmentLaw μ) =
      (m : ℝ) * weightMean μ := by
    unfold blockWeightPrime
    rw [integral_finsetSum _ (fun _ _ => integrable_environment_eval μ hμ _)]
    simp only [integral_environment_eval μ hμ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, weightMean]
  -- Express the maximum by its symmetric sum and absolute difference.
  have hmax (x y : ℝ) : max x y = (x + y + |x - y|) / 2 := by
    simpa only [smul_eq_mul, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv, abs_sub_comm y x] using
      sup_eq_half_smul_add_add_abs_sub' ℝ x y
  have heq (ω : WeightEnvironment) : blockReward ω m 0 = ω (blockStart m 0) +
      (blockWeight ω m 0 + blockWeightPrime ω m 0 + |differenceWalk ω m|) / 2 := by
    rw [blockReward, hmax, blockWeight_sub_blockWeightPrime]
  simp_rw [heq]
  have hsum : Integrable (fun ω => blockWeight ω m 0 + blockWeightPrime ω m 0)
      (environmentLaw μ) := hX.add hX'
  have hthird : Integrable (fun ω =>
      (blockWeight ω m 0 + blockWeightPrime ω m 0 + |differenceWalk ω m|) / 2)
      (environmentLaw μ) := ((hsum.add hS).div_const 2)
  rw [integral_add (integrable_environment_eval μ hμ _) hthird,
    integral_div, integral_add hsum hS, integral_add hX hX',
    integral_environment_eval μ hμ, hmean, hmean']
  unfold weightMean
  ring

/-- The strong law for the independent, identically distributed rewards, in Lemma A.1. -/
theorem ae_tendsto_average_blockReward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (m : ℕ) :
    ∀ᵐ ω ∂environmentLaw μ, Tendsto
      (fun n : ℕ => (∑ j ∈ Finset.range n, blockReward ω m j) / (n : ℝ))
      atTop (𝓝 (∫ ω, blockReward ω m 0 ∂environmentLaw μ)) :=
  strong_law_ae_real (fun j ω => blockReward ω m j) (integrable_blockReward μ hμ m 0)
    (fun _ _ h => (iIndepFun_blockReward μ m).indepFun h)
    (fun j => identDistrib_blockReward μ m j 0)

/-- The shape approximates passage times along the block endpoints, in Lemma A.1. -/
theorem ae_tendsto_lastPassage_blocks (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hg : IsShapeFunction μ g) (m : ℕ) :
    ∀ᵐ ω ∂environmentLaw μ, Tendsto
      (fun n : ℕ => lastPassage ω 0 (n * m, n) / (n : ℝ)) atTop (𝓝 (g (m, 1))) := by
  filter_upwards [hg.2.2.2] with ω hω
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let a : ℝ := (m : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N, hN⟩ := hω (ε / (2 * a)) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hnN := (le_max_left N 1).trans hn
  have hn1 := (le_max_right N 1).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb := hN (n * m, n) (by dsimp; omega)
  -- Homogeneity converts the shape at the endpoint to `n` times the block shape.
  have hscale : g ((n * m : ℕ), (n : ℕ)) = (n : ℝ) * g (m, 1) := by
    simpa only [Nat.cast_mul, mul_one, NNReal.coe_natCast] using hg.2.1 (n : ℝ≥0) (m, 1)
  rw [hscale] at hb
  rw [Real.dist_eq]
  have heq : lastPassage ω 0 (n * m, n) / (n : ℝ) - g (m, 1) =
      (lastPassage ω 0 (n * m, n) - (n : ℝ) * g (m, 1)) / (n : ℝ) := by
    field_simp [ne_of_gt hnpos]
  rw [heq, abs_div, abs_of_pos hnpos]
  apply (div_lt_iff₀ hnpos).mpr
  calc
    |lastPassage ω 0 (n * m, n) - (n : ℝ) * g (m, 1)| ≤
        (ε / (2 * a)) * ((n * m + n : ℕ) : ℝ) := hb
    _ = (ε / 2) * (n : ℝ) := by
      push_cast
      dsimp [a]
      field_simp
    _ < ε * (n : ℝ) := mul_lt_mul_of_pos_right (by linarith) hnpos

/-- The shape at the block endpoint is at least the expected block reward (Lemma A.1). -/
theorem integral_blockReward_le_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (g : Quadrant → ℝ) (hg : IsShapeFunction μ g) (m : ℕ) :
    (∫ ω, blockReward ω m 0 ∂environmentLaw μ) ≤ g (m, 1) := by
  -- Use the shape and strong-law limits on the same environment.
  obtain ⟨ω, hLLN, hshape⟩ :=
    ((ae_tendsto_average_blockReward μ hμ m).and
      (ae_tendsto_lastPassage_blocks μ g hg m)).exists
  apply le_of_tendsto_of_tendsto hLLN hshape
  exact Filter.Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (sum_blockReward_le_lastPassage ω m n) (Nat.cast_nonneg n)

/-- The shape excess over the mean contribution bounds half the expected absolute walk
displacement (Lemma A.1). -/
theorem differenceWalk_shape_excess_bound (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (g : Quadrant → ℝ) (hg : IsShapeFunction μ g) (m : ℕ) :
    (∫ ω, |differenceWalk ω m| ∂environmentLaw μ) / 2 ≤
      g (m, 1) - (m : ℝ) * weightMean μ - weightMean μ := by
  have h := integral_blockReward_le_shape μ hμ g hg m
  rw [integral_blockReward μ hμ] at h
  linarith only [h]

/-- The boundary shape excess tends to infinity, in Lemma A.1. -/
theorem tendsto_shape_sub_mean_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c)
    (g : Quadrant → ℝ) (hg : IsShapeFunction μ g) :
    Tendsto (fun m : ℕ => g (m, 1) - (m : ℝ) * weightMean μ) atTop atTop := by
  have hwalk := (tendsto_integral_abs_differenceWalk_atTop μ hμ hnonconstant).atTop_div_const
    (by norm_num : (0 : ℝ) < 2)
  have hlower := tendsto_atTop_add_const_right atTop (weightMean μ) hwalk
  apply tendsto_atTop_mono (fun m => ?_) hlower
  have h := differenceWalk_shape_excess_bound μ hμ g hg m
  linarith only [h]

end LPP.NoThreeGeodesics
