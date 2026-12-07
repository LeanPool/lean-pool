/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.VacuumBellSeparation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem_1_1 :
    ∃ (Cstar : ℝ),
      2 < Cstar ∧
        ∀ (m R L : ℝ),
          0 < m →
            0 < R →
              Cstar * R ≤ L →
                ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
                  [CompleteSpace H] (V : VacuumBellSeparation.FreeFieldVacuum m H),
                  SupSet.sSup
                      {v : ℝ |
                        ∃ (A₀ : H →L[ℂ] H) (A₁ : H →L[ℂ] H) (B₀ : H →L[ℂ] H) (B₁ :
                          H →L[ℂ] H),
                          A₀ ∈
                              VacuumBellSeparation.localAlgebra V
                                (VacuumBellSeparation.doubleCone 0 R) ∧
                            A₁ ∈
                                VacuumBellSeparation.localAlgebra V
                                  (VacuumBellSeparation.doubleCone 0 R) ∧
                              B₀ ∈
                                  VacuumBellSeparation.localAlgebra V
                                    (VacuumBellSeparation.doubleCone
                                      (0, L • VacuumBellSeparation.e₁) R) ∧
                                B₁ ∈
                                    VacuumBellSeparation.localAlgebra V
                                      (VacuumBellSeparation.doubleCone
                                        (0, L • VacuumBellSeparation.e₁) R) ∧
                                  IsSelfAdjoint A₀ ∧
                                    IsSelfAdjoint A₁ ∧
                                      IsSelfAdjoint B₀ ∧
                                        IsSelfAdjoint B₁ ∧
                                          ‖A₀‖ ≤ 1 ∧
                                            ‖A₁‖ ≤ 1 ∧
                                              ‖B₀‖ ≤ 1 ∧
                                                ‖B₁‖ ≤ 1 ∧
                                                  v =
                                                    1 / 2 *
                                                      ‖Inner.inner ℂ V.vacuum
                                                          ((A₀ * (B₀ + B₁) +
                                                                A₁ * (B₀ - B₁) :
                                                              H → H)
                                                            V.vacuum)‖} =
                    1 :=
  _root_.VacuumBellSeparation.OQP12.theorem_1_1

public theorem problem_corollary_1_2 :
    ∀ (m : ℝ),
      0 < m →
        ∀ (O₁ O₂ : Set VacuumBellSeparation.Spacetime),
          Bornology.IsBounded O₁ →
            Bornology.IsBounded O₂ →
              ∀ (a : VacuumBellSeparation.Spacetime),
                a.1 ^ 2 < ‖a.2‖ ^ 2 →
                  ∃ (T₀ : ℝ),
                    ∀ (t : ℝ),
                      T₀ ≤ t →
                        ∀ (H : Type) [NormedAddCommGroup H]
                          [InnerProductSpace ℂ H] [CompleteSpace H]
                          (V : VacuumBellSeparation.FreeFieldVacuum m H),
                          SupSet.sSup
                              {v : ℝ |
                                ∃ (A₀ : H →L[ℂ] H) (A₁ : H →L[ℂ] H) (B₀ : H →L[ℂ] H) (B₁ :
                                  H →L[ℂ] H),
                                  A₀ ∈ VacuumBellSeparation.localAlgebra V O₁ ∧
                                    A₁ ∈ VacuumBellSeparation.localAlgebra V O₁ ∧
                                      B₀ ∈
                                          VacuumBellSeparation.localAlgebra V
                                            ((fun (x : VacuumBellSeparation.Spacetime) ↦
                                                x + t • a) ''
                                              O₂) ∧
                                        B₁ ∈
                                            VacuumBellSeparation.localAlgebra V
                                              ((fun (x : VacuumBellSeparation.Spacetime) ↦
                                                  x + t • a) ''
                                                O₂) ∧
                                          IsSelfAdjoint A₀ ∧
                                            IsSelfAdjoint A₁ ∧
                                              IsSelfAdjoint B₀ ∧
                                                IsSelfAdjoint B₁ ∧
                                                  ‖A₀‖ ≤ 1 ∧
                                                    ‖A₁‖ ≤ 1 ∧
                                                      ‖B₀‖ ≤ 1 ∧
                                                        ‖B₁‖ ≤ 1 ∧
                                                          v =
                                                            1 / 2 *
                                                              ‖Inner.inner ℂ V.vacuum
                                                                  ((A₀ * (B₀ + B₁) +
                                                                        A₁ * (B₀ - B₁) :
                                                                      H → H)
                                                                    V.vacuum)‖} =
                            1 :=
  _root_.VacuumBellSeparation.OQP12.corollary_1_2

public theorem problem_no_chsh_violation_far_apart :
    ∀ (m : ℝ),
      0 < m →
        ∀ (O₁ O₂ : Set VacuumBellSeparation.Spacetime),
          Bornology.IsBounded O₁ →
            Bornology.IsBounded O₂ →
              ∀ (a : VacuumBellSeparation.Spacetime),
                a.1 ^ 2 < ‖a.2‖ ^ 2 →
                  ∃ (T₀ : ℝ),
                    ∀ (t : ℝ),
                      T₀ ≤ t →
                        ∀ (H : Type) [NormedAddCommGroup H]
                          [InnerProductSpace ℂ H] [CompleteSpace H]
                          (V : VacuumBellSeparation.FreeFieldVacuum m H)
                          (A₀ A₁ B₀ B₁ : H →L[ℂ] H),
                          A₀ ∈ VacuumBellSeparation.localAlgebra V O₁ →
                            A₁ ∈ VacuumBellSeparation.localAlgebra V O₁ →
                              B₀ ∈
                                  VacuumBellSeparation.localAlgebra V
                                    ((fun (x : VacuumBellSeparation.Spacetime) ↦
                                        x + t • a) ''
                                      O₂) →
                                B₁ ∈
                                    VacuumBellSeparation.localAlgebra V
                                      ((fun (x : VacuumBellSeparation.Spacetime) ↦
                                          x + t • a) ''
                                        O₂) →
                                  IsSelfAdjoint A₀ →
                                    IsSelfAdjoint A₁ →
                                      IsSelfAdjoint B₀ →
                                        IsSelfAdjoint B₁ →
                                          ‖A₀‖ ≤ 1 →
                                            ‖A₁‖ ≤ 1 →
                                              ‖B₀‖ ≤ 1 →
                                                ‖B₁‖ ≤ 1 →
                                                  ‖Inner.inner ℂ V.vacuum
                                                        ((A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁) :
                                                            H → H)
                                                          V.vacuum)‖ ≤
                                                    2 :=
  _root_.VacuumBellSeparation.OQP12.no_chsh_violation_far_apart

public theorem problem_no_chsh_violation_far_apart_uniform :
    ∀ (m : ℝ),
      0 < m →
        ∀ (O₁ O₂ : Set VacuumBellSeparation.Spacetime),
          Bornology.IsBounded O₁ →
            Bornology.IsBounded O₂ →
              ∃ (D : ℝ),
                ∀ (x : EuclideanSpace ℝ (Fin 3)),
                  D ≤ ‖x‖ →
                    ∀ (H : Type) [NormedAddCommGroup H]
                      [InnerProductSpace ℂ H] [CompleteSpace H]
                      (V : VacuumBellSeparation.FreeFieldVacuum m H)
                      (A₀ A₁ B₀ B₁ : H →L[ℂ] H),
                      A₀ ∈ VacuumBellSeparation.localAlgebra V O₁ →
                        A₁ ∈ VacuumBellSeparation.localAlgebra V O₁ →
                          B₀ ∈
                              VacuumBellSeparation.localAlgebra V
                                ((fun (y : VacuumBellSeparation.Spacetime) ↦ y + (0, x)) ''
                                  O₂) →
                            B₁ ∈
                                VacuumBellSeparation.localAlgebra V
                                  ((fun (y : VacuumBellSeparation.Spacetime) ↦
                                      y + (0, x)) ''
                                    O₂) →
                              IsSelfAdjoint A₀ →
                                IsSelfAdjoint A₁ →
                                  IsSelfAdjoint B₀ →
                                    IsSelfAdjoint B₁ →
                                      ‖A₀‖ ≤ 1 →
                                        ‖A₁‖ ≤ 1 →
                                          ‖B₀‖ ≤ 1 →
                                            ‖B₁‖ ≤ 1 →
                                              ‖Inner.inner ℂ V.vacuum
                                                    ((A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁) :
                                                        H → H)
                                                      V.vacuum)‖ ≤
                                                2 :=
  _root_.VacuumBellSeparation.OQP12.no_chsh_violation_far_apart_uniform

public theorem problem_freeFieldVacuum_exists :
    ∀ (m : ℝ),
      0 < m →
        ∃ (H : Type) (_x : NormedAddCommGroup H) (_x_1 : InnerProductSpace ℂ H) (_x_2 :
          CompleteSpace H), Nonempty (VacuumBellSeparation.FreeFieldVacuum m H) :=
  _root_.VacuumBellSeparation.OQP12.freeFieldVacuum_exists

public theorem problem_localAlgebra_open_nonabelian :
    ∀ (m : ℝ),
      0 < m →
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          [CompleteSpace H] (V : VacuumBellSeparation.FreeFieldVacuum m H)
          (O : Set VacuumBellSeparation.Spacetime),
          IsOpen O →
            O.Nonempty →
              ∃ A ∈ VacuumBellSeparation.localAlgebra V O,
                ∃ B ∈ VacuumBellSeparation.localAlgebra V O, A * B ≠ B * A :=
  _root_.VacuumBellSeparation.OQP12.localAlgebra_open_nonabelian
