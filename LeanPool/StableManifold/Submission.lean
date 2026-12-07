/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.StableManifold.Linear.Splitting
public import LeanPool.StableManifold.Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_nhds_localStableSet_localUnstableSet_eq_graph.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {f : E → E} {p : E} {W : Set E} {n : ℕ∞},
      1 ≤ n →
        W ∈ nhds p →
          ContDiffOn ℝ (↑n : WithTop ℕ∞) f W →
            f p = p →
              ContinuousLinearMap.IsInvertible (fderiv ℝ f p) →
                ContinuousLinearMap.IsHyperbolic (fderiv ℝ f p) →
                  ∃ N ∈ nhds p,
                    ∃ (hs :
                      ↥(ContinuousLinearMap.stableSubspace (fderiv ℝ f p)) →
                        ↥(ContinuousLinearMap.unstableSubspace (fderiv ℝ f p))),
                      ContDiff ℝ (↑n : WithTop ℕ∞) hs ∧
                        hs 0 = 0 ∧
                          fderiv ℝ hs 0 = 0 ∧
                            ∃ (hu :
                              ↥(ContinuousLinearMap.unstableSubspace (fderiv ℝ f p)) →
                                ↥(ContinuousLinearMap.stableSubspace (fderiv ℝ f p))),
                              ContDiff ℝ (↑n : WithTop ℕ∞) hu ∧
                                hu 0 = 0 ∧
                                  fderiv ℝ hu 0 = 0 ∧
                                    ∀ U ∈ nhds p,
                                      U ⊆ N →
                                        (∃ Vs ∈ nhds 0,
                                            Function.localStableSet f p U =
                                              (fun
                                                    (x :
                                                      ↥(ContinuousLinearMap.stableSubspace
                                                          (fderiv ℝ f p))) ↦
                                                  p + (↑x : E) + (↑(hs x) : E)) ''
                                                Vs) ∧
                                          ∃ Vu ∈ nhds 0,
                                            Function.localUnstableSet f p U =
                                              (fun
                                                    (y :
                                                      ↥(ContinuousLinearMap.unstableSubspace
                                                          (fderiv ℝ f p))) ↦
                                                  p + (↑y : E) + (↑(hu y) : E)) ''
                                                Vu :=
  _root_.Function.exists_nhds_localStableSet_localUnstableSet_eq_graph

public theorem problem_exists_nhds_localStableSet_localUnstableSet_eq_setOf.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {f : E → E} {p : E} {W : Set E} {n : ℕ∞},
      1 ≤ n →
        W ∈ nhds p →
          ContDiffOn ℝ (↑n : WithTop ℕ∞) f W →
            f p = p →
              ContinuousLinearMap.IsInvertible (fderiv ℝ f p) →
                ContinuousLinearMap.IsHyperbolic (fderiv ℝ f p) →
                  ∃ N ∈ nhds p,
                    ∀ U ⊆ N,
                      Function.localStableSet f p U = {x : E | ∀ (k : ℕ), f^[k] x ∈ U} ∧
                        Function.localUnstableSet f p U =
                          {x : E |
                            ∃ (y : ℕ → E),
                              y 0 = x ∧ ∀ (k : ℕ), y k ∈ U ∧ f (y (k + 1)) = y k} :=
  _root_.Function.exists_nhds_localStableSet_localUnstableSet_eq_setOf

public theorem problem_isCompl_stableSubspace_unstableSubspace.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {A : E →L[ℝ] E},
      A.IsHyperbolic → IsCompl A.stableSubspace A.unstableSubspace :=
  _root_.ContinuousLinearMap.isCompl_stableSubspace_unstableSubspace
