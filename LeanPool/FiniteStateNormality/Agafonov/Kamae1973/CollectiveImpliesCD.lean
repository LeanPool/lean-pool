/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CorrelatedJoining
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.PairGenericPainting
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CollectiveContradiction
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EntropyIncrements

/-!
# Condition one implies complete determinism

A positive-entropy limit profile of the selector range yields a correlated
joining.  The finite painting theorem realizes that joining along a weighted
normal sequence, while the one-coordinate correlation gap contradicts
collectivity.  This is the contrapositive assembly in Kamae (1973), Theorem 3,
pp. 139–140.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

/-- Every strictly increasing selector satisfying Condition One has a
completely deterministic range indicator.  This is Kamae (1973), Theorem 3,
pp. 139–140. -/
theorem collectiveImpliesCD : CollectiveImpliesCDStatement := by
  unfold CollectiveImpliesCDStatement
  intro b P τ hτ hnotPointMass hcondition
  unfold ConditionFour IsCompletelyDeterministic
  intro S μ hprofile
  by_contra hzero
  have hpositive : 0 < μ.entropyRate := by
    by_contra hnotPositive
    apply hzero
    exact le_antisymm
      (le_of_not_gt hnotPositive)
      (entropyRate_nonneg μ)
  obtain ⟨aStar, δ, hδ, ν, hfst, hsnd, hcorr⟩ :=
    correlatedJoining P μ hnotPointMass hpositive
  obtain ⟨x, hxnormal, N, hNmono, hNmem, hpair⟩ :=
    exists_weightedNormal_pair_generic
      P (rangeIndicator τ) S μ ν hprofile hfst hsnd
  have hNtop : Tendsto N atTop atTop :=
    hNmono.tendsto_atTop
  have hselected :
      Tendsto
        (fun k =>
          empiricalLaw (rangeIndicator τ) (N k) 1 boolTrueWord)
        atTop (𝓝 (μ.law 1 boolTrueWord)) :=
    IsLimitProfile.tendsto_comp_of_mem
      hprofile hNtop hNmem 1 boolTrueWord
  have hpairOne :
      Tendsto
        (fun k =>
          empiricalLaw
            (fun n => (x n, rangeIndicator τ n)) (N k) 1
            (fun _ => (aStar, true)))
        atTop (𝓝 (ν.law 1 (fun _ => (aStar, true)))) :=
    hpair 1 (fun _ => (aStar, true))
  have htrueMass := positiveEntropy_binary_oneMass μ hpositive
  have hcorrTrue :
      P.prob aStar * μ.law 1 boolTrueWord + δ ≤
        ν.law 1 (fun _ => (aStar, true)) := by
    exact hcorr
  have hnotCollective : ¬ IsCollective P x τ :=
    not_isCollective_of_correlated_pair
      P τ hτ x N hNtop aStar
      (μ.law 1 boolTrueWord)
      (ν.law 1 (fun _ => (aStar, true)))
      δ htrueMass.1 hδ hselected hpairOne hcorrTrue
  exact hnotCollective (hcondition x hxnormal)

end Agafonov.Kamae1973
