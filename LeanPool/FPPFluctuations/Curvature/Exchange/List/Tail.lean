/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.List.BlockPick
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-! A Hoeffding bound for the number of failed tests on a random spaced list (pl:5134–5136). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private def blockFailureChoices {B J : ℕ} (Fail : Finset ℕ) (j : Fin J) : Finset (Fin B) :=
  Finset.univ.filter fun k => 2 * B * (j : ℕ) + (k : ℕ) ∈ Fail

private theorem sum_card_blockFailureChoices_le {B J : ℕ} (Fail : Finset ℕ) :
    ∑ j : Fin J, (blockFailureChoices (B := B) Fail j).card ≤ Fail.card := by
  let index (j : Fin J) (k : Fin B) := 2 * B * (j : ℕ) + (k : ℕ)
  let hits (j : Fin J) := (blockFailureChoices Fail j).image (index j)
  have hcard (j : Fin J) : (hits j).card = (blockFailureChoices (B := B) Fail j).card := by
    apply Finset.card_image_of_injective
    intro k l h
    exact Fin.ext (Nat.add_left_cancel h)
  have hsep {i j : Fin J} (hij : i < j) (k l : Fin B) : index i k < index j l := by
    have h := Nat.mul_le_mul_left (2 * B) (show (i : ℕ) + 1 ≤ j from hij)
    rw [Nat.mul_succ] at h
    have hk := k.isLt
    dsimp [index]
    omega
  have hdisj : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint hits := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro n hi hj
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hsep h k l).ne (hk.trans hl.symm)
    · exact (hsep h l k).ne (hl.trans hk.symm)
  calc
    ∑ j : Fin J, (blockFailureChoices (B := B) Fail j).card =
        (Finset.univ.biUnion hits).card := by
          rw [Finset.card_biUnion hdisj]
          simp_rw [hcard]
    _ ≤ Fail.card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hk).2

private theorem uniformOn_blockPick_prod {B J : ℕ} :
    uniformOn (univ : Set (Fin J → Fin B)) =
      Measure.pi (fun _ : Fin J => uniformOn (univ : Set (Fin B))) := by
  simpa only [Set.pi_univ] using
    (uniformOn_pi (f := fun _ : Fin J => (univ : Set (Fin B))))

private noncomputable def blockHit {B J : ℕ} (Fail : Finset ℕ) (j : Fin J) (k : Fin B) : ℝ :=
  if k ∈ blockFailureChoices Fail j then 1 else 0

private theorem integral_blockHit {B J : ℕ} [NeZero B] (Fail : Finset ℕ) (j : Fin J) :
    ∫ s : Fin J → Fin B, blockHit Fail j (s j) ∂uniformOn univ =
      ((blockFailureChoices (B := B) Fail j).card : ℝ) / B := by
  let T : Finset (Fin B) := blockFailureChoices Fail j
  let ν := uniformOn (univ : Set (Fin B))
  have hEval := measurePreserving_eval (μ := fun _ : Fin J => ν) j
  have hFun : (fun s : Fin J → Fin B => blockHit Fail j (s j)) =
      ((Function.eval j) ⁻¹' (T : Set (Fin B))).indicator (1 : (Fin J → Fin B) → ℝ) := by
    ext s
    simp [blockHit, T, Set.indicator, Set.mem_preimage]
  rw [hFun, uniformOn_blockPick_prod, integral_indicator_one
    (hEval.measurable T.measurableSet), measureReal_def]
  rw [← Measure.map_apply hEval.measurable T.measurableSet, hEval.map_eq]
  change ((uniformOn univ) (T : Set (Fin B))).toReal = (T.card : ℝ) / B
  rw [uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin, ENNReal.toReal_div]
  simp

private theorem sum_integral_blockHit_le {B J : ℕ} [NeZero B] (Fail : Finset ℕ)
    (hFail : (Fail.card : ℝ) ≤ (B : ℝ) * (J + 1) / 5) :
    ∑ j : Fin J, (∫ s : Fin J → Fin B, blockHit Fail j (s j) ∂uniformOn univ) ≤
      ((J : ℝ) + 1) / 5 := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast (NeZero.pos B)
  have hcard : ∑ j : Fin J, ((blockFailureChoices (B := B) Fail j).card : ℝ) ≤ Fail.card := by
    exact_mod_cast sum_card_blockFailureChoices_le (B := B) (J := J) Fail
  simp_rw [integral_blockHit]
  rw [← Finset.sum_div]
  calc
    _ ≤ (Fail.card : ℝ) / B := div_le_div_of_nonneg_right hcard hB.le
    _ ≤ _ := (div_le_iff₀ hB).2 (by linarith only [hFail])

private theorem sum_blockHit_eq_card {B J : ℕ} (s : Fin J → Fin B) (Fail : Finset ℕ) :
    ∑ j : Fin J, blockHit Fail j (s j) =
      ((Finset.univ.filter fun j => blockPick B s j ∈ Fail).card : ℝ) := by
  unfold blockHit
  rw [Finset.sum_boole]
  congr 1
  exact congrArg Finset.card (Finset.filter_congr fun j _ => by
    simp [blockFailureChoices, blockPick])

private theorem blockPick_hoeffding_exponent {J : ℕ} (hJ : J ≠ 0) :
    -((J : ℝ) / 10) ^ 2 / (2 * ((J : ℝ) * (1 / 4))) = -(1 / 50 : ℝ) * J := by
  have h : (J : ℝ) ≠ 0 := by exact_mod_cast hJ
  field_simp
  ring

/-- Tail of the number of picks hitting a sparse failure set (pl:5134–5136): a Hoeffding bound for
independent indicators with total mean at most `(J+1)/5`. -/
theorem exists_uniformOn_blockPick_hits_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (B J : ℕ) [NeZero B] (Fail : Finset ℕ),
      (Fail.card : ℝ) ≤ (B : ℝ) * (J + 1) / 5 →
      uniformOn (Set.univ : Set (Fin J → Fin B))
          {s | (J : ℝ) / 2 ≤ ((Finset.univ.filter fun j => blockPick B s j ∈ Fail).card : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-c * J)) := by
  refine ⟨1 / 50, 1, by norm_num, one_pos, ?_⟩
  intro B J _ Fail hFail
  let μ := uniformOn (univ : Set (Fin J → Fin B))
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (uniformOn univ))
  by_cases hJ : J = 0
  · subst J
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, ENNReal.ofReal_one]
    exact prob_le_one
  let X (j : Fin J) (s : Fin J → Fin B) := blockHit Fail j (s j)
  let mean (j : Fin J) := ∫ s, X j s ∂μ
  let Y (j : Fin J) (s : Fin J → Fin B) := X j s - mean j
  have h_indep : iIndepFun Y μ := by
    change iIndepFun Y (uniformOn univ)
    rw [uniformOn_blockPick_prod]
    exact iIndepFun_pi (X := fun j k => blockHit Fail j k - mean j)
      (fun _ => (measurable_of_finite _).aemeasurable)
  have h_subG (j : Fin J) :
      HasSubgaussianMGF (Y j) ((1 / 4 : ℝ≥0)) μ := by
    have hX : AEMeasurable (X j) μ := (measurable_of_finite _).aemeasurable
    have h01 : ∀ᵐ s ∂μ, X j s ∈ Icc (0 : ℝ) 1 :=
      ae_of_all _ fun s => by
        dsimp [X, blockHit]
        split <;> exact ⟨by norm_num, by norm_num⟩
    convert hasSubgaussianMGF_of_mem_Icc hX h01 using 1
    norm_num
  have hmean : ∑ j, mean j ≤ ((J : ℝ) + 1) / 5 :=
    sum_integral_blockHit_le Fail hFail
  have hJone : (1 : ℝ) ≤ J := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hJ)
  have hsubset :
      {s | (J : ℝ) / 2 ≤ ((Finset.univ.filter fun j => blockPick B s j ∈ Fail).card : ℝ)} ⊆
        {s | (J : ℝ) / 10 ≤ ∑ j, Y j s} := by
    intro s hs
    have hh : (J : ℝ) / 2 ≤ ∑ j, X j s := by
      rw [show (∑ j, X j s) = _ from sum_blockHit_eq_card s Fail]
      exact hs
    change (J : ℝ) / 10 ≤ ∑ j, (X j s - mean j)
    rw [Finset.sum_sub_distrib]
    linarith only [hh, hmean, hJone]
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep
    (s := Finset.univ) (fun j _ => h_subG j) (ε := (J : ℝ) / 10) (by positivity)
  have hdenom : (∑ _j : Fin J, (1 / 4 : ℝ≥0)) = (J : ℝ≥0) * (1 / 4) := by
    simp [nsmul_eq_mul]
  rw [hdenom, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, blockPick_hoeffding_exponent hJ] at hbound
  calc
    _ ≤ μ {s | (J : ℝ) / 10 ≤ ∑ j, Y j s} := measure_mono hsubset
    _ ≤ ENNReal.ofReal (Real.exp (-(1 / 50 : ℝ) * J)) := by
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hbound
    _ = _ := by rw [one_mul]

end FPPCurvature
