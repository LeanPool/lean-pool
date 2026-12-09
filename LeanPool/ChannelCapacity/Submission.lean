/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ChannelCapacity.Finite
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_unique_capacity_achieving_prior_of_finite.{u_1, u_2} :
    ∀ {α : Type u_1} {β : Type u_2} [Fintype α] [MeasurableSpace α]
      [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
      [Finite β] [Nonempty α] (k : ProbabilityTheory.Kernel α β)
      [ProbabilityTheory.IsMarkovKernel k],
      ChannelCapacity.Kernel.RowMatrixFullRank k →
        ∃! p : MeasureTheory.ProbabilityMeasure α,
          ChannelCapacity.mutualInformation p k = ChannelCapacity.channelCapacity k :=
  _root_.ChannelCapacity.exists_unique_capacity_achieving_prior_of_finite
