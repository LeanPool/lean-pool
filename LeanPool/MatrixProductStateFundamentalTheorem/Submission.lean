/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.FundamentalTheorem.Sectors.AfterBlockingUnconditional
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fundamentalTheorem_equal_afterBlocking_unconditional.{u_1} :
    ∀ {α : Type u_1} [Fintype α] {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁))
      (B : MPTensor α (Fin D₂)),
      A.SameMPV₂Pos B →
        ∃ (p : ℕ),
          0 < p ∧
            ∃ (P : MPSTensor.SectorDecomposition (Fin p → α)) (Q :
              MPSTensor.SectorDecomposition (Fin p → α)),
              MPTensor.SameMPV₂Pos (Kraus.block A p) P.toTensor ∧
                MPTensor.SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
                  MPSTensor.WordTupleSpanTop P.basis 1 ∧
                    MPSTensor.WordTupleSpanTop Q.basis 1 ∧
                      (∀ (j₁ j₂ : Fin P.basisCount),
                          j₁ ≠ j₂ →
                            MPSTensor.PairTraceSeparatingAt (P.basis j₁) (P.basis j₂) 1) ∧
                        (∀ (k₁ k₂ : Fin Q.basisCount),
                            k₁ ≠ k₂ →
                              MPSTensor.PairTraceSeparatingAt (Q.basis k₁) (Q.basis k₂) 1) ∧
                          (0 < P.basisCount ↔
                              ∃ (N : ℕ), 0 < N ∧ ∃ (σ : Fin N → α), A.mpv σ ≠ 0) ∧
                            (0 < Q.basisCount ↔
                                ∃ (N : ℕ), 0 < N ∧ ∃ (σ : Fin N → α), B.mpv σ ≠ 0) ∧
                              (0 < P.basisCount →
                                  MPSTensor.IsLeftCanonicalBNTPresentation P) ∧
                                (0 < Q.basisCount →
                                    MPSTensor.IsLeftCanonicalBNTPresentation Q) ∧
                                  ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (hDim :
                                    ∀ (k : Fin Q.basisCount),
                                      P.basisDim
                                          ((β : Fin Q.basisCount → Fin P.basisCount) k) =
                                        Q.basisDim k)
                                    (τ :
                                    (k : Fin Q.basisCount) →
                                      Fin (Q.copies k) ≃
                                        Fin
                                          (P.copies
                                            ((β : Fin Q.basisCount → Fin P.basisCount) k)))
                                    (ζ : Fin Q.basisCount → ℂ) (Ublock :
                                    (k : Fin Q.basisCount) →
                                      ↥(Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ))
                                    (hTotal : P.totalDim = Q.totalDim) (U :
                                    ↥(Matrix.unitaryGroup (Fin Q.totalDim) ℂ)),
                                    (∀ (k : Fin Q.basisCount),
                                        P.copies
                                            ((β : Fin Q.basisCount → Fin P.basisCount) k) =
                                          Q.copies k) ∧
                                      (∀ (k : Fin Q.basisCount), ‖ζ k‖ = 1) ∧
                                        (∀ (k : Fin Q.basisCount) (i : Fin p → α),
                                            Q.basis k i =
                                              ζ k •
                                                (HMul.hMul (β :=
                                                    Matrix (Fin (Q.basisDim k))
                                                      (Fin (Q.basisDim k)) ℂ)
                                                    (↑(Ublock k) :
                                                      Matrix (Fin (Q.basisDim k))
                                                        (Fin (Q.basisDim k)) ℂ)
                                                    (cast (α :=
                                                        MPTensor (Fin p → α)
                                                          (Fin
                                                            (P.basisDim
                                                              ((β :
                                                                  Fin Q.basisCount →
                                                                    Fin P.basisCount)
                                                                k))))
                                                        (congr_arg.{1, max 2 (u_1 + 2)}
                                                          (β := Type u_1)
                                                          (fun (n : ℕ) ↦
                                                            MPTensor (Fin p → α) (Fin n))
                                                          (hDim k))
                                                        (P.basis
                                                          ((β :
                                                              Fin Q.basisCount →
                                                                Fin P.basisCount)
                                                            k))
                                                        i :
                                                      Matrix (Fin (Q.basisDim k))
                                                        (Fin (Q.basisDim k)) ℂ) *
                                                  (↑(Ublock k) :
                                                      Matrix (Fin (Q.basisDim k))
                                                        (Fin (Q.basisDim k))
                                                        ℂ).conjTranspose)) ∧
                                          (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
                                              Q.weight k q =
                                                (ζ k)⁻¹ *
                                                  P.weight
                                                    ((β :
                                                        Fin Q.basisCount → Fin P.basisCount)
                                                      k)
                                                    ((τ k :
                                                        Fin (Q.copies k) →
                                                          Fin
                                                            (P.copies
                                                              ((β :
                                                                  Fin Q.basisCount →
                                                                    Fin P.basisCount)
                                                                k)))
                                                      q)) ∧
                                            ∀ (i : Fin p → α),
                                              Q.toTensor i =
                                                (↑U :
                                                      Matrix (Fin Q.totalDim)
                                                        (Fin Q.totalDim) ℂ) *
                                                    cast
                                                      (congrArg (fun n => Matrix (Fin n) (Fin
                                                        n) ℂ) hTotal)
                                                      (P.toTensor i) *
                                                  (↑U :
                                                      Matrix (Fin Q.totalDim)
                                                        (Fin Q.totalDim) ℂ).conjTranspose :=
  _root_.MPSTensor.fundamentalTheorem_equal_afterBlocking_unconditional

public theorem problem_fundamentalTheorem_proportional_afterBlocking_unconditional.{u_1} :
    ∀ {α : Type u_1} [Fintype α] {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁))
      (B : MPTensor α (Fin D₂)),
      A.EventuallyNonzeroProportionalMPV₂ B →
        ∃ (p : ℕ),
          0 < p ∧
            ∃ (P : MPSTensor.SectorDecomposition (Fin p → α)) (Q :
              MPSTensor.SectorDecomposition (Fin p → α)),
              MPTensor.SameMPV₂Pos (Kraus.block A p) P.toTensor ∧
                MPTensor.SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
                  MPSTensor.WordTupleSpanTop P.basis 1 ∧
                    MPSTensor.WordTupleSpanTop Q.basis 1 ∧
                      (∀ (j₁ j₂ : Fin P.basisCount),
                          j₁ ≠ j₂ →
                            MPSTensor.PairTraceSeparatingAt (P.basis j₁) (P.basis j₂) 1) ∧
                        (∀ (k₁ k₂ : Fin Q.basisCount),
                            k₁ ≠ k₂ →
                              MPSTensor.PairTraceSeparatingAt (Q.basis k₁) (Q.basis k₂) 1) ∧
                          (0 < P.basisCount ↔
                              ∃ (N : ℕ), 0 < N ∧ ∃ (σ : Fin N → α), A.mpv σ ≠ 0) ∧
                            (0 < Q.basisCount ↔
                                ∃ (N : ℕ), 0 < N ∧ ∃ (σ : Fin N → α), B.mpv σ ≠ 0) ∧
                              (0 < P.basisCount →
                                  MPSTensor.IsLeftCanonicalBNTPresentation P) ∧
                                (0 < Q.basisCount →
                                    MPSTensor.IsLeftCanonicalBNTPresentation Q) ∧
                                  ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (hDim :
                                    ∀ (k : Fin Q.basisCount),
                                      P.basisDim
                                          ((β : Fin Q.basisCount → Fin P.basisCount) k) =
                                        Q.basisDim k)
                                    (ζ : Fin Q.basisCount → ℂ) (U :
                                    (k : Fin Q.basisCount) →
                                      ↥(Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)),
                                    (∀ (k : Fin Q.basisCount), ‖ζ k‖ = 1) ∧
                                      (∀ (k : Fin Q.basisCount) (i : Fin p → α),
                                          Q.basis k i =
                                            ζ k •
                                              (HMul.hMul (β :=
                                                  Matrix (Fin (Q.basisDim k))
                                                    (Fin (Q.basisDim k)) ℂ)
                                                  (↑(U k) :
                                                    Matrix (Fin (Q.basisDim k))
                                                      (Fin (Q.basisDim k)) ℂ)
                                                  (cast (α :=
                                                      MPTensor (Fin p → α)
                                                        (Fin
                                                          (P.basisDim
                                                            ((β :
                                                                Fin Q.basisCount →
                                                                  Fin P.basisCount)
                                                              k))))
                                                      (congr_arg.{1, max 2 (u_1 + 2)} (β :=
                                                        Type u_1)
                                                        (fun (n : ℕ) ↦
                                                          MPTensor (Fin p → α) (Fin n))
                                                        (hDim k))
                                                      (P.basis
                                                        ((β :
                                                            Fin Q.basisCount →
                                                              Fin P.basisCount)
                                                          k))
                                                      i :
                                                    Matrix (Fin (Q.basisDim k))
                                                      (Fin (Q.basisDim k)) ℂ) *
                                                (↑(U k) :
                                                    Matrix (Fin (Q.basisDim k))
                                                      (Fin (Q.basisDim k))
                                                      ℂ).conjTranspose)) ∧
                                        ∀ᶠ (N : ℕ) in Filter.atTop,
                                          ∃ (c : ℂ),
                                            c ≠ 0 ∧
                                              ∀ (k : Fin Q.basisCount),
                                                P.coeff N
                                                    ((β :
                                                        Fin Q.basisCount → Fin P.basisCount)
                                                      k) =
                                                  c * ζ k ^ N * Q.coeff N k :=
  _root_.MPSTensor.fundamentalTheorem_proportional_afterBlocking_unconditional

public theorem problem_exists_common_blockInjective_bnt_presentations_pair.{u_1} :
    ∀ {α : Type u_1} [Fintype α] {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁))
      (B : MPTensor α (Fin D₂)),
      ∃ (p : ℕ),
        0 < p ∧
          ∃ (P : MPSTensor.SectorDecomposition (Fin p → α)) (Q :
            MPSTensor.SectorDecomposition (Fin p → α)),
            MPTensor.SameMPV₂Pos (Kraus.block A p) P.toTensor ∧
              MPTensor.SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
                (∀ (j : Fin P.basisCount),
                    (P.basis j).IsNormalTensor ∧
                      (P.basis j).IsLeftCanonical ∧ Kraus.IsInjective (P.basis j)) ∧
                  (∀ (k : Fin Q.basisCount),
                      (Q.basis k).IsNormalTensor ∧
                        (Q.basis k).IsLeftCanonical ∧ Kraus.IsInjective (Q.basis k)) ∧
                    MPSTensor.HasBNTSectorData P ∧
                      MPSTensor.HasBNTSectorData Q ∧
                        MPSTensor.WordTupleSpanTop P.basis 1 ∧
                          MPSTensor.WordTupleSpanTop Q.basis 1 ∧
                            (∀ (j₁ j₂ : Fin P.basisCount),
                                j₁ ≠ j₂ →
                                  MPSTensor.PairTraceSeparatingAt (P.basis j₁) (P.basis j₂)
                                    1) ∧
                              (∀ (k₁ k₂ : Fin Q.basisCount),
                                  k₁ ≠ k₂ →
                                    MPSTensor.PairTraceSeparatingAt (Q.basis k₁)
                                      (Q.basis k₂) 1) ∧
                                (0 < P.basisCount ↔
                                    ∃ (N : ℕ), 0 < N ∧ ∃ (σ : Fin N → α), A.mpv σ ≠ 0) ∧
                                  (0 < Q.basisCount ↔
                                    ∃ (N : ℕ), 0 < N ∧ ∃ (σ : Fin N → α), B.mpv σ ≠ 0) :=
  _root_.MPSTensor.exists_common_blockInjective_bnt_presentations_pair
