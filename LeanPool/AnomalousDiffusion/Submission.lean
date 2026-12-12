/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AnomalousDiffusion.AVenhance.Statements.FullTheorem.AnomalousDissipationFull
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_anomalous_dissipation_full :
    ∀ (α : ℝ),
      0 < α →
        α < 1 / 3 →
          ∃ (b : ℝ → Homogenization.Vec 2 → Homogenization.Vec 2),
            AVenhance.IsHolderClass α b ∧
              AVenhance.IsContinuousIntoHolder α b ∧
                AVenhance.IsDivFree b ∧
                  ∃ (ϱ : ℝ → ℝ),
                    (∀ (r : ℝ), 0 < ϱ r ∧ ϱ r ≤ 1) ∧
                      ∃ (κseq : ℕ → ℝ),
                        (∀ (j : ℕ), 0 < κseq j) ∧
                          (∀ (j : ℕ), 4 * κseq (j + 1) < κseq j) ∧
                            Filter.Tendsto κseq Filter.atTop (nhds 0) ∧
                              ∃ (μ : ℝ) (ν : ℝ) (C : ℝ),
                                0 < μ ∧
                                  0 < ν ∧
                                    ∃ (𝒟 : Set (Homogenization.Vec 2 → ℝ)),
                                      (∀ (θ₀ : Homogenization.Vec 2 → ℝ)
                                          (Dθ₀ :
                                            Homogenization.Vec 2 → Homogenization.Vec 2),
                                          AVenhance.IsPeriodicH1With θ₀ Dθ₀ →
                                            Homogenization.MeanZeroOn AVenhance.unitCube
                                                θ₀ →
                                              ∀ (θ : ℝ → ℝ → Homogenization.Vec 2 → ℝ)
                                                (Dθ :
                                                  ℝ →
                                                    ℝ →
                                                      Homogenization.Vec 2 →
                                                        Homogenization.Vec 2),
                                                (∀ (κ : ℝ),
                                                    0 < κ →
                                                      AVenhance.IsWeakSolutionGrad b κ θ₀
                                                        (θ κ) (Dθ κ)) →
                                                  Filter.limsup
                                                      (fun (κ : ℝ) ↦
                                                        κ *
                                                          AVenhance.spaceTimeGradNormSq
                                                            (Dθ κ))
                                                      (nhdsWithin 0 (Set.Ioi 0)) ≥
                                                    ϱ
                                                          (√(AVenhance.l2NormSq θ₀) /
                                                            √(AVenhance.gradNormSq Dθ₀)) ^
                                                        2 *
                                                      AVenhance.l2NormSq θ₀) ∧
                                        (∀ (θ₀ : Homogenization.Vec 2 → ℝ)
                                            (Dθ₀ :
                                              Homogenization.Vec 2 → Homogenization.Vec 2),
                                            AVenhance.IsPeriodicH1With θ₀ Dθ₀ →
                                              Homogenization.MeanZeroOn AVenhance.unitCube
                                                  θ₀ →
                                                ∀ (κ : ℝ),
                                                  Membership.mem (γ := Set ℝ)
                                                      (⋃ (j : ℕ),
                                                        Set.Icc (κseq j / 2) (2 * κseq j))
                                                      κ →
                                                    ∀ (θ : ℝ → Homogenization.Vec 2 → ℝ),
                                                      AVenhance.IsWeakSolution b κ θ₀ θ →
                                                        AVenhance.HolderTimeL2Le μ
                                                          (C *
                                                            √(AVenhance.l2NormSq θ₀ +
                                                                AVenhance.gradNormSq Dθ₀))
                                                          θ) ∧
                                          (∀ θ₀ ∈ 𝒟,
                                              ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) θ₀ ∧
                                                AVenhance.IsZ2Periodic θ₀ ∧
                                                  Homogenization.MeanZeroOn
                                                      AVenhance.unitCube θ₀ ∧
                                                    0 < AVenhance.l2NormSq θ₀) ∧
                                            (∀ θ₀ ∈ 𝒟,
                                                ∀ (c : ℝ),
                                                  c ≠ 0 →
                                                    (fun (x : Homogenization.Vec 2) ↦
                                                        c * θ₀ x) ∈
                                                      𝒟) ∧
                                              (∀ (N : ℕ),
                                                  ∃ (n : ℕ),
                                                    N ≤ n ∧
                                                      (fun (x : Homogenization.Vec 2) ↦
                                                          Real.cos
                                                            (2 * Real.pi * (↑n : ℝ) *
                                                              x 0)) ∈
                                                        𝒟) ∧
                                                ∀ θ₀ ∈ 𝒟,
                                                  ∀ (θ : ℝ → ℝ → Homogenization.Vec 2 → ℝ),
                                                    (∀ (κ : ℝ),
                                                        0 < κ →
                                                          AVenhance.IsWeakSolution b κ θ₀
                                                            (θ κ)) →
                                                      ∃ (θ₁ : ℝ → Homogenization.Vec 2 → ℝ)
                                                        (θ₂ : ℝ → Homogenization.Vec 2 → ℝ),
                                                        AVenhance.IsTransportWeakSolution b
                                                            θ₀ θ₁ ∧
                                                          AVenhance.IsTransportWeakSolution
                                                              b θ₀ θ₂ ∧
                                                            (∀ (η : ℝ),
                                                                0 < η →
                                                                  ∀ᶠ (j : ℕ) in
                                                                    Filter.atTop,
                                                                    AVenhance.HolderTimeL2Le
                                                                      ν η
                                                                      fun (t : ℝ)
                                                                        (x :
                                                                          Homogenization.Vec
                                                                            2) ↦
                                                                      θ (κseq (2 * j) / 2) t
                                                                          x -
                                                                        θ₁ t x) ∧
                                                              (∀ (η : ℝ),
                                                                  0 < η →
                                                                    ∀ᶠ (j : ℕ) in
                                                                      Filter.atTop,
                                                                      AVenhance.HolderTimeL2Le
                                                                        ν η
                                                                        fun (t : ℝ)
                                                                          (x :
                                                                            Homogenization.Vec
                                                                              2) ↦
                                                                        θ (2 * κseq (2 * j))
                                                                            t x -
                                                                          θ₂ t x) ∧
                                                                ∃ t ∈ Set.Icc 0 1,
                                                                  AVenhance.l2NormSq
                                                                      (θ₁ t) ≠
                                                                    AVenhance.l2NormSq
                                                                      (θ₂ t) :=
  _root_.AVenhance.anomalous_dissipation_full
