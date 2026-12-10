/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanInfoTheory.Probability.NeymanPearson
public import LeanPool.LeanInfoTheory.Shannon.ChannelCodingOneShot
public import LeanPool.LeanInfoTheory.Shannon.OperationalCapacity
public import LeanPool.LeanInfoTheory.Shannon.SourceChannelSeparation
public import LeanPool.LeanInfoTheory.Shannon.SourceChannelConverse
public import LeanPool.LeanInfoTheory.Shannon.PrefixCodeLengthIid
public import LeanPool.LeanInfoTheory.Shannon.TypeClassProbability
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

open Filter MeasureTheory Set PMF.BinaryTest LeanInfoTheory.Shannon
open scoped ENNReal NNReal Topology

challenge_pair

public theorem problem_exists_likelihoodThresholdTest :
    ∀ {X : Type*} [Fintype X] (P0 P1 : PMF X) (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (c : ℝ≥0) (γ : Set.Icc (0 : ℝ) 1),
      let fStar := likelihoodThresholdTest P0 P1 c γ
      size fStar P0 = a ∧
        ∀ g : PMF.BinaryTest X, size g P0 ≤ a → power g P1 ≤ power fStar P1 :=
  PMF.BinaryTest.exists_likelihoodThresholdTest

public theorem problem_exists_blockChannelCode_errorProbability_le_of_infoDensityThreshold :
    ∀ {X : Type*} {Y : Type*} [Fintype X] [Fintype Y] {n M : ℕ}
    (q : PMF (Fin n → X)) (W : X → PMF Y) (t : ℝ) (hM : 1 ≤ M),
      ∃ c : BlockChannelCode X Y n M,
      c.encoder ∈ (PMF.iid q M).support ∧
      c = BlockChannelCode.ofAcceptanceEvent c.encoder
        (infoDensityThresholdEvent q (PMF.memorylessChannel W n) t) hM ∧
      c.errorProbability W hM ≤
        ((PMF.channelJoint q (PMF.memorylessChannel W n)).toOuterMeasure
          (infoDensityThresholdEvent q (PMF.memorylessChannel W n) t)ᶜ).toReal +
            ((M : ℝ) - 1) * Real.exp (-t) :=
  LeanInfoTheory.Shannon.exists_blockChannelCode_errorProbability_le_of_infoDensityThreshold

public theorem problem_isLUB_isAchievableRate :
    ∀ {X : Type*} {Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : X → PMF Y),
      IsLUB {R : ℝ | IsAchievableRate W R} (channelCapacity W) :=
  LeanInfoTheory.Shannon.isLUB_isAchievableRate

public theorem problem_exists_sourceChannelCode_tendsto_errorProbability_zero :
    ∀ {S : Type*} {X : Type*} {Y : Type*} [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF S) (W : X → PMF Y), entropy p < channelCapacity W →
      ∃ (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
      Tendsto (fun n => sourceChannelErrorProbability p W n (E n) (D n)) atTop (nhds 0) :=
  LeanInfoTheory.Shannon.exists_sourceChannelCode_tendsto_errorProbability_zero

public theorem problem_entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability :
    ∀ {S : Type*} {X : Type*} {Y : Type*} [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF S) (W : X → PMF Y)
    (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X))
    (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
      Tendsto (fun n => sourceChannelErrorProbability p W n (E n) (D n))
      atTop (nhds 0) →
      entropy p ≤ channelCapacity W :=
  LeanInfoTheory.Shannon.entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability

public theorem problem_optimalPrefixLength_iid_div_bounds :
    ∀ {A : Type*} [Fintype A]
    (p : PMF A) (n : ℕ), 0 < n →
      natsToBits (entropy p) ≤ optimalPrefixLength (PMF.iid p n) / (n : ℝ) ∧
      optimalPrefixLength (PMF.iid p n) / (n : ℝ) <
        natsToBits (entropy p) + 1 / (n : ℝ) :=
  LeanInfoTheory.Shannon.optimalPrefixLength_iid_div_bounds

public theorem problem_iid_toOuterMeasure_typeClass :
    ∀ {A : Type*} [Fintype A] {n : ℕ} [MeasurableSpace A] [MeasurableSingletonClass A]
      (hn : 0 < n) (t : ↥(wordTypes A n)) (p : PMF A),
      (empiricalPMF hn t).support ⊆ p.support →
      ((PMF.iid p n).toOuterMeasure (typeClass t)).toReal =
      ((typeClass t).card : ℝ) *
        Real.exp (-(n : ℝ) * (entropy (empiricalPMF hn t) +
          (InformationTheory.klDiv (empiricalPMF hn t).toMeasure p.toMeasure).toReal)) :=
  LeanInfoTheory.Shannon.iid_toOuterMeasure_typeClass
