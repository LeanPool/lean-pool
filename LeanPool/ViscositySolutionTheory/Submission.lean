/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ViscositySolutionTheory.ViscositySolns.Applications.Laplace.Dirichlet
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_dirichlet_harmonic_modulus_of_uniformExteriorSphere :
    ∀ {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))},
      IsOpen U →
        Bornology.IsBounded U →
          ViscositySolns.UniformExteriorSphere U →
            ∀ (L : NNReal),
              ∃ (ϖ : ℝ → ℝ),
                Filter.Tendsto ϖ (nhdsWithin 0 (Set.Ici 0)) (nhds 0) ∧
                  ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
                    LipschitzOnWith L g (closure U) →
                      ∃ (h : EuclideanSpace ℝ (Fin d) → ℝ),
                        ContinuousOn h (closure U) ∧
                          ContDiffOn ℝ 2 h U ∧
                            (∀ x ∈ U, Laplacian.laplacian h x = 0) ∧
                              (∀ x ∈ frontier U, h x = g x) ∧
                                ∀ x₀ ∈ frontier U,
                                  ∀ x ∈ closure U, |h x - g x₀| ≤ ϖ ‖x - x₀‖ :=
  _root_.ViscositySolns.dirichlet_harmonic_modulus_of_uniformExteriorSphere
