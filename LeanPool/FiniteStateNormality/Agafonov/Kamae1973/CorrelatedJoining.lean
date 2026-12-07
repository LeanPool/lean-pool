/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.MarkovApproximant
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.PredictorEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Positive-entropy correlated joinings

This file completes the finite-state approximation and compactness argument in
Kamae, *Subsequences of normal sequences* (1973), Lemma 3.1, p. 136.  A
nondegenerate letter law supplies a distinguished letter, positive entropy
supplies a uniformly positive set of central predictors, and maximal coupling
turns this into a uniform one-coordinate correlation gap.  A coordinatewise
limit of the finite-state approximants preserves both marginals and the gap.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- A finite letter law that is not a point mass has a letter of probability
strictly between zero and one.  This is the nondegenerate-letter choice in
Kamae 1973, Lemma 3.1, p. 136. -/
theorem exists_letter_prob_strict {b : ℕ} (P : LetterDistribution b)
    (hP : ¬ IsPointMass P) :
    ∃ a : Fin b, 0 < P.prob a ∧ P.prob a < 1 := by
  classical
  have hpos : ∃ a : Fin b, 0 < P.prob a := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hzero : ∀ a : Fin b, P.prob a = 0 := by
      intro a
      exact le_antisymm (h a) (P.nonneg a)
    have hsumzero : (∑ a : Fin b, P.prob a) = 0 := by
      simp [hzero]
    have honezero : (1 : ℝ) = 0 := by
      rw [← P.sum_eq_one]
      exact hsumzero
    norm_num at honezero
  obtain ⟨a, ha0⟩ := hpos
  have ha1le : P.prob a ≤ 1 := P.prob_le_one a
  have ha1ne : P.prob a ≠ 1 := by
    intro ha
    exact hP ⟨a, ha⟩
  exact ⟨a, ha0, lt_of_le_of_ne ha1le ha1ne⟩

private theorem min_sub_mul_nonneg {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ min p q - p * q := by
  by_cases hqp : q ≤ p
  · rw [min_eq_right hqp]
    calc
      0 ≤ q * (1 - p) := mul_nonneg hq0 (sub_nonneg.mpr hp1)
      _ = q - p * q := by ring
  · have hpq : p ≤ q := le_of_lt (lt_of_not_ge hqp)
    rw [min_eq_left hpq]
    calc
      0 ≤ p * (1 - q) := mul_nonneg hp0 (sub_nonneg.mpr hq1)
      _ = p - p * q := by ring

private theorem min_sub_mul_lower {p q ε : ℝ}
    (hε : 0 ≤ ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : ε ≤ q) (hq1 : q ≤ 1 - ε) :
    ε * min p (1 - p) ≤ min p q - p * q := by
  by_cases hqp : q ≤ p
  · rw [min_eq_right hqp]
    calc
      ε * min p (1 - p) ≤ ε * (1 - p) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hε
      _ ≤ q * (1 - p) :=
        mul_le_mul_of_nonneg_right hq0 (sub_nonneg.mpr hp1)
      _ = q - p * q := by ring
  · have hpq : p ≤ q := le_of_lt (lt_of_not_ge hqp)
    have hεq : ε ≤ 1 - q := by linarith
    rw [min_eq_left hpq]
    calc
      ε * min p (1 - p) ≤ ε * p :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hε
      _ = p * ε := by ring
      _ ≤ p * (1 - q) :=
        mul_le_mul_of_nonneg_left hεq hp0
      _ = p - p * q := by ring

/-- The order-`m` maximal-coupling approximants have a correlation gap bounded
below by one positive constant independent of `m`.  This is the uniform-gap
estimate in Kamae 1973, Lemma 3.1, p. 136. -/
theorem approximant_uniform_gap {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (hμ : 0 < μ.entropyRate) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      P.prob aStar * μ.law 1 (fun _ => true) + δ ≤
        (approximant P aStar μ hp0 hp1 m).law 1
          (fun _ => (aStar, true)) := by
  classical
  obtain ⟨ε, hεpos, _hεhalf, hcentral⟩ :=
    predictor_central_mass μ hμ
  let coeff : ℝ :=
    ε * min (P.prob aStar) (1 - P.prob aStar)
  let rateMass : ℝ :=
    μ.entropyRate / (2 * Real.log 2)
  let δ : ℝ := coeff * rateMass
  have hpnonneg : 0 ≤ P.prob aStar := P.nonneg aStar
  have hpleone : P.prob aStar ≤ 1 := P.prob_le_one aStar
  have honep : 0 < 1 - P.prob aStar := sub_pos.mpr hp1
  have hminpos : 0 < min (P.prob aStar) (1 - P.prob aStar) :=
    lt_min hp0 honep
  have hcoeffpos : 0 < coeff := by
    dsimp [coeff]
    exact mul_pos hεpos hminpos
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenpos : 0 < 2 * Real.log 2 :=
    mul_pos (by norm_num) hlogpos
  have hratepos : 0 < rateMass := by
    dsimp [rateMass]
    exact div_pos hμ hdenpos
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact mul_pos hcoeffpos hratepos
  refine ⟨δ, hδpos, ?_⟩
  intro m
  have hpoint (v : Fin m → Bool) :
      coeff *
          (if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
            μ.law m v
          else 0) ≤
        μ.law m v *
          (min (P.prob aStar) (predictor μ m v) -
            P.prob aStar * predictor μ m v) := by
    by_cases hv : ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε
    · rw [ite_eq_left hv]
      have hscalar :
          coeff ≤ min (P.prob aStar) (predictor μ m v) -
            P.prob aStar * predictor μ m v := by
        dsimp [coeff]
        exact min_sub_mul_lower hεpos.le hpnonneg hpleone hv.1 hv.2
      calc
        coeff * μ.law m v = μ.law m v * coeff := by ring
        _ ≤ μ.law m v *
            (min (P.prob aStar) (predictor μ m v) -
              P.prob aStar * predictor μ m v) :=
          mul_le_mul_of_nonneg_left hscalar (μ.nonneg m v)
    · rw [ite_eq_right hv, mul_zero]
      exact mul_nonneg (μ.nonneg m v)
        (min_sub_mul_nonneg hpnonneg hpleone
          (predictor_nonneg μ m v) (predictor_le_one μ m v))
  have hsum :
      coeff *
          (∑ v : Fin m → Bool,
            if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
              μ.law m v
            else 0) ≤
        ∑ v : Fin m → Bool,
          μ.law m v *
            (min (P.prob aStar) (predictor μ m v) -
              P.prob aStar * predictor μ m v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hpoint v
  have hcentralBound :
      rateMass ≤
        ∑ v : Fin m → Bool,
          if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
            μ.law m v
          else 0 := by
    simpa [rateMass] using hcentral m
  have hscaled :
      δ ≤ coeff *
        (∑ v : Fin m → Bool,
          if ε ≤ predictor μ m v ∧ predictor μ m v ≤ 1 - ε then
            μ.law m v
          else 0) := by
    dsimp [δ]
    exact mul_le_mul_of_nonneg_left hcentralBound hcoeffpos.le
  have hdeltaSum :
      δ ≤ ∑ v : Fin m → Bool,
        μ.law m v *
          (min (P.prob aStar) (predictor μ m v) -
            P.prob aStar * predictor μ m v) :=
    hscaled.trans hsum
  have hgapIdentity :
      (approximant P aStar μ hp0 hp1 m).law 1
          (fun _ => (aStar, true)) -
        P.prob aStar * μ.law 1 (fun _ => true) =
      ∑ v : Fin m → Bool,
        μ.law m v *
          (min (P.prob aStar) (predictor μ m v) -
            P.prob aStar * predictor μ m v) := by
    rw [approximant_one_aStar_true P aStar μ hp0 hp1 m,
      law_one_true_eq_sum_predictor μ m]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hdeltaGap :
      δ ≤ (approximant P aStar μ hp0 hp1 m).law 1
          (fun _ => (aStar, true)) -
        P.prob aStar * μ.law 1 (fun _ => true) := by
    rw [hgapIdentity]
    exact hdeltaSum
  linarith

/-- Positive entropy yields a stationary joining of the Bernoulli letter law and
the prescribed binary block family with a strictly positive same-time
correlation gap.  This is Kamae 1973, Lemma 3.1, p. 136. -/
theorem correlatedJoining : CorrelatedJoiningStatement := by
  classical
  unfold CorrelatedJoiningStatement
  intro b P μ hP hμ
  obtain ⟨aStar, hp0, hp1⟩ := exists_letter_prob_strict P hP
  obtain ⟨δ, hδpos, hgap⟩ :=
    approximant_uniform_gap P aStar μ hp0 hp1 hμ
  obtain ⟨φ, hφ, ν, hlim⟩ :=
    BlockFamily.exists_subseq_tendsto
      (fun m => approximant P aStar μ hp0 hp1 m)
  refine ⟨aStar, δ, hδpos, ν, ?_, ?_, ?_⟩
  · intro n
    funext u
    change
      (∑ y : Fin n → Bool, ν.law n (fun i => (u i, y i))) =
        ∏ i : Fin n, P.prob (u i)
    have hsum :
        Tendsto
          (fun k : ℕ =>
            ∑ y : Fin n → Bool,
              (approximant P aStar μ hp0 hp1 (φ k)).law n
                (fun i => (u i, y i)))
          atTop
          (𝓝 (∑ y : Fin n → Bool,
            ν.law n (fun i => (u i, y i)))) := by
      simpa using
        (tendsto_finsetSum (Finset.univ : Finset (Fin n → Bool))
          (fun y _ => hlim n (fun i => (u i, y i))))
    have hproduct :
        Tendsto
          (fun k : ℕ =>
            ∑ y : Fin n → Bool,
              (approximant P aStar μ hp0 hp1 (φ k)).law n
                (fun i => (u i, y i)))
          atTop
          (𝓝 (∏ i : Fin n, P.prob (u i))) := by
      apply tendsto_nhds_of_eventually_eq
      exact Eventually.of_forall fun k => by
        simpa [BlockFamily.fst] using
          congrFun
            (approximant_fst P aStar μ hp0 hp1 (φ k) n) u
    exact tendsto_nhds_unique hsum hproduct
  · intro n
    funext y
    change
      (∑ u : Fin n → Fin b, ν.law n (fun i => (u i, y i))) =
        μ.law n y
    have hsum :
        Tendsto
          (fun k : ℕ =>
            ∑ u : Fin n → Fin b,
              (approximant P aStar μ hp0 hp1 (φ k)).law n
                (fun i => (u i, y i)))
          atTop
          (𝓝 (∑ u : Fin n → Fin b,
            ν.law n (fun i => (u i, y i)))) := by
      simpa using
        (tendsto_finsetSum (Finset.univ : Finset (Fin n → Fin b))
          (fun u _ => hlim n (fun i => (u i, y i))))
    have heventually :
        ∀ᶠ k : ℕ in atTop,
          (∑ u : Fin n → Fin b,
            (approximant P aStar μ hp0 hp1 (φ k)).law n
              (fun i => (u i, y i))) = μ.law n y := by
      refine eventually_atTop.2 ⟨n, ?_⟩
      intro k hk
      have hnk : n ≤ φ k + 1 :=
        le_trans hk (Nat.le_succ_of_le (hφ.id_le k))
      simpa [BlockFamily.snd] using
        congrFun (approximant_snd P aStar μ hp0 hp1 hnk) y
    have htarget :
        Tendsto
          (fun k : ℕ =>
            ∑ u : Fin n → Fin b,
              (approximant P aStar μ hp0 hp1 (φ k)).law n
                (fun i => (u i, y i)))
          atTop (𝓝 (μ.law n y)) :=
      tendsto_nhds_of_eventually_eq heventually
    exact tendsto_nhds_unique hsum htarget
  · exact ge_of_tendsto
      (hlim 1 (fun _ => (aStar, true)))
      (Eventually.of_forall fun k => hgap (φ k))

end

end Agafonov.Kamae1973
