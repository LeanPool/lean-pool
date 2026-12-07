/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CorrelatedJoiningDefs
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EntropyIncrements
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Entropy carried by finite binary predictors

The finite predictor chain rule and the uniform central-mass estimate used in the
finite-block proof of Kamae's 1973 Lemma 3.1, p. 136.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

private def boolSnocEquiv (m : ℕ) :
    (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
  (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool))

@[simp] private theorem boolSnocEquiv_apply (m : ℕ)
    (v : Fin m → Bool) (y : Bool) :
    boolSnocEquiv m (v, y) = Fin.snoc v y := by
  rfl

private theorem next_eq_zero_of_current_eq_zero
    (μ : BlockFamily Bool) (m : ℕ) (v : Fin m → Bool) (y : Bool)
    (hzero : μ.law m v = 0) :
    μ.law (m + 1) (Fin.snoc v y) = 0 := by
  have hsum := μ.prefix_consistent m v
  rw [Fintype.sum_bool] at hsum
  have hfalse := μ.nonneg (m + 1) (Fin.snoc v false)
  have htrue := μ.nonneg (m + 1) (Fin.snoc v true)
  cases y <;> linarith

private theorem predictor_true_factor
    (μ : BlockFamily Bool) (m : ℕ) (v : Fin m → Bool) :
    μ.law m v * predictor μ m v =
      μ.law (m + 1) (Fin.snoc v true) := by
  by_cases hzero : μ.law m v = 0
  · simp [predictor, hzero,
      next_eq_zero_of_current_eq_zero μ m v true hzero]
  · rw [predictor, ite_eq_right hzero]
    calc
      μ.law m v *
          (μ.law (m + 1) (Fin.snoc v true) / μ.law m v) =
          μ.law (m + 1) (Fin.snoc v true) *
            (μ.law m v / μ.law m v) := by ring
      _ = μ.law (m + 1) (Fin.snoc v true) := by
        rw [div_self hzero, mul_one]

private theorem predictor_false_factor
    (μ : BlockFamily Bool) (m : ℕ) (v : Fin m → Bool) :
    μ.law m v * (1 - predictor μ m v) =
      μ.law (m + 1) (Fin.snoc v false) := by
  have hsum := μ.prefix_consistent m v
  rw [Fintype.sum_bool] at hsum
  calc
    μ.law m v * (1 - predictor μ m v) =
        μ.law m v - μ.law m v * predictor μ m v := by ring
    _ = μ.law m v - μ.law (m + 1) (Fin.snoc v true) := by
      rw [predictor_true_factor]
    _ = μ.law (m + 1) (Fin.snoc v false) := by
      linarith

private theorem predictor_nonneg
    (μ : BlockFamily Bool) (m : ℕ) (v : Fin m → Bool) :
    0 ≤ predictor μ m v := by
  by_cases hzero : μ.law m v = 0
  · simp [predictor, hzero]
  · rw [predictor, ite_eq_right hzero]
    exact div_nonneg
      (μ.nonneg (m + 1) (Fin.snoc v true)) (μ.nonneg m v)

private theorem predictor_le_one
    (μ : BlockFamily Bool) (m : ℕ) (v : Fin m → Bool) :
    predictor μ m v ≤ 1 := by
  by_cases hzero : μ.law m v = 0
  · simp [predictor, hzero]
  · have hdenpos : 0 < μ.law m v :=
      lt_of_le_of_ne (μ.nonneg m v) (Ne.symm hzero)
    have hsum := μ.prefix_consistent m v
    rw [Fintype.sum_bool] at hsum
    have hle : μ.law (m + 1) (Fin.snoc v true) ≤ μ.law m v := by
      linarith [μ.nonneg (m + 1) (Fin.snoc v false)]
    rw [predictor, ite_eq_right hzero]
    apply (div_le_iff₀ hdenpos).2
    simpa using hle

private theorem predictor_fiber_entropy
    (μ : BlockFamily Bool) (m : ℕ) (v : Fin m → Bool) :
    (∑ y : Bool, Real.negMulLog (μ.law (m + 1) (Fin.snoc v y))) =
      Real.negMulLog (μ.law m v) +
        μ.law m v * Real.binEntropy (predictor μ m v) := by
  rw [Fintype.sum_bool, ← predictor_false_factor μ m v,
    ← predictor_true_factor μ m v, Real.negMulLog_mul, Real.negMulLog_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

private theorem sum_over_snoc (m : ℕ)
    (f : (Fin (m + 1) → Bool) → ℝ) :
    (∑ w : Fin (m + 1) → Bool, f w) =
      ∑ v : Fin m → Bool, ∑ y : Bool, f (Fin.snoc v y) := by
  classical
  calc
    (∑ w : Fin (m + 1) → Bool, f w) =
        ∑ p : (Fin m → Bool) × Bool, f (boolSnocEquiv m p) :=
      (Equiv.sum_comp (boolSnocEquiv m) f).symm
    _ = ∑ v : Fin m → Bool, ∑ y : Bool, f (Fin.snoc v y) := by
      simp only [Fintype.sum_prod_type, boolSnocEquiv_apply]

/-- The finite predictor chain rule, as used in Step 2.1 of the proof of
Kamae (1973), Lemma 3.1, p. 136. -/
theorem predictor_chain_rule (μ : BlockFamily Bool) (m : ℕ) :
    ∑ v : Fin m → Bool, μ.law m v * Real.binEntropy (predictor μ m v) =
      μ.blockEntropy (m + 1) - μ.blockEntropy m := by
  classical
  calc
    (∑ v : Fin m → Bool,
        μ.law m v * Real.binEntropy (predictor μ m v)) =
        ∑ v : Fin m → Bool,
          ((∑ y : Bool,
              Real.negMulLog (μ.law (m + 1) (Fin.snoc v y))) -
            Real.negMulLog (μ.law m v)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [predictor_fiber_entropy]
      ring
    _ = (∑ v : Fin m → Bool, ∑ y : Bool,
          Real.negMulLog (μ.law (m + 1) (Fin.snoc v y))) -
        ∑ v : Fin m → Bool, Real.negMulLog (μ.law m v) := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ w : Fin (m + 1) → Bool,
          Real.negMulLog (μ.law (m + 1) w)) -
        ∑ v : Fin m → Bool, Real.negMulLog (μ.law m v) := by
      rw [sum_over_snoc]
    _ = μ.blockEntropy (m + 1) - μ.blockEntropy m := by
      rfl

private theorem exists_binEntropy_right_window {h : ℝ} (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 → q < δ →
        Real.binEntropy q ≤ h / 2 := by
  have hcont : ContinuousAt Real.binEntropy 0 :=
    Real.binEntropy_continuous.continuousAt
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.continuousAt_iff.mp hcont) (h / 2) (by linarith)
  refine ⟨δ, hδpos, ?_⟩
  intro q hqzero hqone hqδ
  have hdist : dist q (0 : ℝ) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg hqzero] using hqδ
  have himage := hδ hdist
  have hnonneg := Real.binEntropy_nonneg hqzero hqone
  have hlt : Real.binEntropy q < h / 2 := by
    simpa [Real.dist_eq, Real.binEntropy_zero,
      abs_of_nonneg hnonneg] using himage
  exact hlt.le

/-- Binary entropy is uniformly at most `h / 2` near the two endpoints of
`[0,1]`; this is the endpoint-window step in Step 2.5 of the proof of
Kamae (1973), Lemma 3.1, p. 136. -/
theorem exists_binEntropy_endpoint_window {h : ℝ} (hh : 0 < h) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
        (q < ε ∨ 1 - ε < q) → Real.binEntropy q ≤ h / 2 := by
  obtain ⟨δ, hδpos, hsmall⟩ := exists_binEntropy_right_window hh
  let ε : ℝ := min δ (1 / 4)
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact lt_min hδpos (by norm_num)
  have hεhalf : ε < 1 / 2 := by
    calc
      ε ≤ 1 / 4 := by
        dsimp [ε]
        exact min_le_right _ _
      _ < 1 / 2 := by norm_num
  refine ⟨ε, hεpos, hεhalf, ?_⟩
  intro q hqzero hqone hout
  rcases hout with hleft | hright
  · apply hsmall q hqzero hqone
    exact lt_of_lt_of_le hleft (by
      dsimp [ε]
      exact min_le_left _ _)
  · have honezero : 0 ≤ 1 - q := by linarith
    have honeone : 1 - q ≤ 1 := by linarith
    have honeε : 1 - q < ε := by linarith
    have hbound := hsmall (1 - q) honezero honeone
      (lt_of_lt_of_le honeε (by
        dsimp [ε]
        exact min_le_left _ _))
    simpa using hbound

private noncomputable def predictorCentralMass
    (μ : BlockFamily Bool) (ε : ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → Bool,
    if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
      μ.law m v
    else 0

private theorem predictor_entropy_term_le
    (μ : BlockFamily Bool) {h ε : ℝ} (hh : 0 < h)
    (hendpoint : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (q < ε ∨ 1 - ε < q) → Real.binEntropy q ≤ h / 2)
    (m : ℕ) (v : Fin m → Bool) :
    μ.law m v * Real.binEntropy (predictor μ m v) ≤
      μ.law m v * (h / 2) + Real.log 2 *
        (if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
          μ.law m v
        else 0) := by
  have hlaw := μ.nonneg m v
  have hqzero := predictor_nonneg μ m v
  have hqone := predictor_le_one μ m v
  by_cases hcentral :
      ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε
  · have hbin := Real.binEntropy_le_log_two
      (p := predictor μ m v)
    have hhalfnonneg : 0 ≤ μ.law m v * (h / 2) :=
      mul_nonneg hlaw (by linarith)
    calc
      μ.law m v * Real.binEntropy (predictor μ m v) ≤
          μ.law m v * Real.log 2 :=
        mul_le_mul_of_nonneg_left hbin hlaw
      _ ≤ μ.law m v * (h / 2) + μ.law m v * Real.log 2 :=
        le_add_of_nonneg_left hhalfnonneg
      _ = μ.law m v * (h / 2) + Real.log 2 *
          (if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
            μ.law m v
          else 0) := by
        simp [hcentral]
        ring
  · have hout :
        predictor μ m v < ε ∨ 1 - ε < predictor μ m v := by
      by_cases hleft : ε ≤ predictor μ m v
      · right
        exact lt_of_not_ge fun hright => hcentral ⟨hleft, hright⟩
      · left
        exact lt_of_not_ge hleft
    have hbin := hendpoint (predictor μ m v) hqzero hqone hout
    calc
      μ.law m v * Real.binEntropy (predictor μ m v) ≤
          μ.law m v * (h / 2) :=
        mul_le_mul_of_nonneg_left hbin hlaw
      _ = μ.law m v * (h / 2) + Real.log 2 *
          (if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
            μ.law m v
          else 0) := by
        simp [hcentral]

private theorem predictor_entropy_sum_le
    (μ : BlockFamily Bool) {h ε : ℝ} (hh : 0 < h)
    (hendpoint : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (q < ε ∨ 1 - ε < q) → Real.binEntropy q ≤ h / 2)
    (m : ℕ) :
    (∑ v : Fin m → Bool,
      μ.law m v * Real.binEntropy (predictor μ m v)) ≤
      h / 2 + Real.log 2 * predictorCentralMass μ ε m := by
  classical
  calc
    (∑ v : Fin m → Bool,
        μ.law m v * Real.binEntropy (predictor μ m v)) ≤
        ∑ v : Fin m → Bool,
          (μ.law m v * (h / 2) + Real.log 2 *
            (if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
              μ.law m v
            else 0)) := by
      exact Finset.sum_le_sum fun v _ =>
        predictor_entropy_term_le μ hh hendpoint m v
    _ = (∑ v : Fin m → Bool, μ.law m v) * (h / 2) +
        Real.log 2 *
          (∑ v : Fin m → Bool,
            if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
              μ.law m v
            else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = h / 2 + Real.log 2 * predictorCentralMass μ ε m := by
      rw [μ.normalized m, one_mul]
      rfl

/-- Positive entropy rate forces a fixed central predictor interval carrying uniform
block mass; this is the splitting estimate in Steps 2.4–2.5 of the finite-block
proof of Kamae (1973), Lemma 3.1, p. 136. -/
theorem predictor_central_mass (μ : BlockFamily Bool)
    (hμ : 0 < μ.entropyRate) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ m : ℕ,
      μ.entropyRate / (2 * Real.log 2) ≤
        ∑ v : Fin m → Bool,
          if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
            μ.law m v
          else 0 := by
  classical
  obtain ⟨ε, hεpos, hεhalf, hendpoint⟩ :=
    exists_binEntropy_endpoint_window hμ
  refine ⟨ε, hεpos, hεhalf, ?_⟩
  intro m
  have hupper := predictor_entropy_sum_le μ hμ hendpoint m
  have hmain :
      μ.entropyRate ≤
        μ.entropyRate / 2 + Real.log 2 * predictorCentralMass μ ε m := by
    calc
      μ.entropyRate ≤
          μ.blockEntropy (m + 1) - μ.blockEntropy m :=
        entropyRate_le_increment μ m
      _ = ∑ v : Fin m → Bool,
          μ.law m v * Real.binEntropy (predictor μ m v) :=
        (predictor_chain_rule μ m).symm
      _ ≤ μ.entropyRate / 2 +
          Real.log 2 * predictorCentralMass μ ε m := hupper
  have hhalf :
      μ.entropyRate / 2 ≤ Real.log 2 * predictorCentralMass μ ε m := by
    linarith
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenpos : 0 < 2 * Real.log 2 :=
    mul_pos (by norm_num) hlogpos
  have hbound :
      μ.entropyRate / (2 * Real.log 2) ≤ predictorCentralMass μ ε m := by
    apply (div_le_iff₀ hdenpos).2
    calc
      μ.entropyRate = 2 * (μ.entropyRate / 2) := by ring
      _ ≤ 2 * (Real.log 2 * predictorCentralMass μ ε m) :=
        mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = predictorCentralMass μ ε m * (2 * Real.log 2) := by
        ring
  simpa [predictorCentralMass] using hbound


end Agafonov.Kamae1973
