/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LowWeightPauliDynamics.Pauli.LayerError
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_pauliNorm_layerStep_error_le_model_of_source_regime :
    ∀ {n : ℕ} (layers : ℕ → List (Lean4LPD.PauliString n × ℝ)) (Γ : ℕ)
      (O : Matrix (Lean4LPD.Bits n) (Lean4LPD.Bits n) ℂ) {ko kh m r : ℕ},
      0 < Γ →
        2 ≤ kh →
          (∀ (T : ℕ), Lean4LPD.PauliString.IsLayer kh (List.map Prod.fst (layers T))) →
            (∀ (T : ℕ), ∀ g ∈ layers T, IsSelfAdjoint g.1) →
              ∀ {a α t : ℝ},
                0 ≤ a →
                  (∀ (T : ℕ), ∀ g ∈ layers T, |Real.sin g.2| ≤ a) →
                    0 < α →
                      0 ≤ t →
                        a ≤ α * t / (↑r : ℝ) →
                          8 * Real.exp 1 ^ 2 *
                                    (HAdd.hAdd (α := ℝ) (↑ko : ℝ) (↑kh : ℝ) - 1) *
                                  α *
                                t ≤
                              (↑r : ℝ) →
                            Lean4LPD.Admissible (↑r : ℝ) (↑m : ℝ) (↑Γ : ℝ) →
                              1 ≤ m →
                                5 ≤ r →
                                  (∀ (p : Lean4LPD.PauliIndex n),
                                      ko < Lean4LPD.PauliString.wt p →
                                        Lean4LPD.PauliString.coeff O p = 0) →
                                    Lean4LPD.PauliString.pauliNorm
                                        (HSub.hSub (α :=
                                          Matrix (Lean4LPD.Bits n) (Lean4LPD.Bits n) ℂ)
                                          ((Lean4LPD.PauliString.layerBlockEnd layers Γ ^ r) O)
                                          (Lean4LPD.PauliString.layerStepTraj layers Γ
                                            (Lean4LPD.rungWeight ko kh (m + 1)) O r)) ≤
                                      Lean4LPD.decayBase (↑Γ : ℝ) (↑kh : ℝ) α t ^ (m + 1) *
                                          (Real.exp 1 * ((↑m : ℝ) + 1)) ^
                                            HDiv.hDiv (α := ℝ) (↑ko : ℝ) (↑(kh - 1) : ℝ) *
                                        Lean4LPD.PauliString.pauliNorm O :=
  _root_.Lean4LPD.PauliString.pauliNorm_layerStep_error_le_model_of_source_regime
