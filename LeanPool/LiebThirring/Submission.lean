/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LiebThirring.Theorems.StabilityOfMatter
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_stability_of_matter :
    ∀ (q : ℕ),
      1 ≤ q →
        ∀ (Z : NNReal),
          ∃ (C : NNReal),
            0 < C ∧
              ∀ (N M : ℕ) (z : Fin M → NNReal) (R : Fin M → LiebThirring.Position)
                (ψ : LiebThirring.State N q),
                (∀ (k : Fin M), z k ≤ Z) →
                  LiebThirring.antisymmetric ψ →
                    ‖ψ‖ = 1 →
                      ∫⁻ (x : LiebThirring.Configuration N),
                          LiebThirring.attraction z R x *
                            (↑‖(↑(↑ψ :
                                            LiebThirring.Configuration
                                                N →ₘ[MeasureTheory.MeasureSpace.volume]
                                              LiebThirring.SpinAmplitudes N q) :
                                        LiebThirring.Configuration N →
                                          LiebThirring.SpinAmplitudes N q)
                                      x‖₊ :
                                ENNReal) ^
                              2 ≤
                        (LiebThirring.kineticEnergy ψ +
                              ∫⁻ (x : LiebThirring.Configuration N),
                                LiebThirring.electronRepulsion x *
                                  (↑‖(↑(↑ψ :
                                                  LiebThirring.Configuration
                                                      N →ₘ[MeasureTheory.MeasureSpace.volume]
                                                    LiebThirring.SpinAmplitudes N q) :
                                              LiebThirring.Configuration N →
                                                LiebThirring.SpinAmplitudes N q)
                                            x‖₊ :
                                      ENNReal) ^
                                    2) +
                            LiebThirring.nuclearRepulsion z R +
                          (↑C : ENNReal) * (↑(N + M) : ENNReal) :=
  _root_.LiebThirring.stability_of_matter
