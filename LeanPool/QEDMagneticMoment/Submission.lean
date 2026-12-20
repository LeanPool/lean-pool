/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- The theorem statements in this file were adapted from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Graded.LszFiveLeptonPauliLimit
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.VertexOrderFiveLeptonPauliLimit
public import LeanPool.QEDMagneticMoment.Frozen.TwoLoop.JointEnergyFirstIntegrableVertexOrderFive
public import LeanPool.QEDMagneticMoment.Frozen.TwoLoop.VertexOrderFivePauliLimit
public import LeanPool.QEDMagneticMoment.Frozen.WickModel.LszAmplitudePauliLandeFactorLimit
meta import LeanPoolLinters.Challenge

/-! # One- and two-loop electron magnetic-moment theorems -/

challenge_pair

open QED QED.WickModel
open QED.Graded
open QED.TwoLoop (a1Four jointEnergyFirstIntegrable)
open QED.Lepton (leptonFlavors a2Four)
open Matrix Complex Filter Topology MeasureTheory
open scoped ContDiff

/-- The statement of `QED.WickModel.lszAmplitude_pauli_landeFactor_limit`. -/
public theorem problem_lszAmplitude_pauli_landeFactor_limit :
    ∀ (P₀ : Params) (_ : P₀.e ≠ 0) (hm : 0 < P₀.m)
      (hM₁ : P₀.m < P₀.M₁) (hM₂ : P₀.m < P₀.M₂) (hPV₁ : 1 + P₀.c₁ + P₀.c₂ = 0)
      (hPV₂ : P₀.m ^ 2 + P₀.c₁ * P₀.M₁ ^ 2 + P₀.c₂ * P₀.M₂ ^ 2 = 0)
      (φ : ℝ → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ)
      (_ : ∃ t, 0 ≤ t ∧ φ t ≠ 0) (η : ℝ) (_ : 0 < η),
      ∃ δ > 0, ∃ R : ℝ, ∀ (mγ Λ : ℝ) (hmγ : 0 < mγ) (hΛ : 0 < Λ), mγ < δ → R < Λ →
        (∃ (d₁ d₂ dm : ℝ) (hon : IsElectronOnShell
            { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm } hm hmγ hΛ),
          IsLSZChargeNormalized { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm }
            hm hmγ hΛ hM₁ hM₂ hPV₁ hPV₂ hon ∧
          ∃ μ : ℝ, IsLSZResponseMagneticMoment
            { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm }
            hm hmγ hΛ hM₁ hM₂ hPV₁ hPV₂ hon μ) ∧
        ∀ (d₁ d₂ dm : ℝ) (hon : IsElectronOnShell
            { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm } hm hmγ hΛ),
          IsLSZChargeNormalized { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm }
            hm hmγ hΛ hM₁ hM₂ hPV₁ hPV₂ hon →
          (∀ (p' p : Fin 4 → ℝ) (hp' : Minkowski.dot p' p' = -P₀.m ^ 2)
              (hp : Minkowski.dot p p = -P₀.m ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0),
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < δ →
            (∃ F : ℂ × ℂ, IsLSZFormFactorPair
              { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm }
              hm hmγ hΛ hM₁ hM₂ hPV₁ hPV₂ hon p' p hp' hp hp0' hp0 F) ∧
            ∀ F : ℂ × ℂ, IsLSZFormFactorPair
              { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm }
              hm hmγ hΛ hM₁ hM₂ hPV₁ hPV₂ hon p' p hp' hp hp0' hp0 F →
              ‖F.2 - ((P₀.e ^ 2 / (8 * Real.pi ^ 2) : ℝ) : ℂ)‖ < η) ∧
          (∀ μ : ℝ, IsLSZResponseMagneticMoment
              { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm }
              hm hmγ hΛ hM₁ hM₂ hPV₁ hPV₂ hon μ →
            |4 * P₀.m * μ / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2))| < η) ∧
          ∃ lam₀ > 0, ∀ lam : ℝ, 0 < lam → lam < lam₀ →
            ‖4 * (P₀.m : ℂ) * lszSourceMagneticMoment
                { P₀ with mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂, δm := dm }
                hm hmγ hΛ hM₁ hM₂ hPV₁ hPV₂ hon φ lam / P₀.e
              - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2))‖ < η :=
  QED.WickModel.lszAmplitude_pauli_landeFactor_limit

/-- The statement of `QED.TwoLoop.isFormFactorPair_vertexOrderFive_pauli_limit`. -/
public theorem problem_isFormFactorPair_vertexOrderFive_pauli_limit :
    ∀ (P₀ : Params) (_ : P₀.e ≠ 0)
      (hm : 0 < P₀.m) (η : ℝ) (_ : 0 < η),
      ∃ RM : ℝ, ∀ (M₁ M₂ c₁ c₂ : ℝ) (hM₁ : P₀.m < M₁) (hM₂ : P₀.m < M₂), RM < M₁ → RM < M₂ →
        ∀ (hPV₁ : 1 + c₁ + c₂ = 0) (hPV₂ : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0),
        ∃ δ > 0, ∃ R : ℝ, ∀ (mγ Λ : ℝ) (hmγ : 0 < mγ) (hΛ : 0 < Λ), mγ < δ → R < Λ →
          (∃ d₁ d₂ dm d₃ : ℝ,
            IsElectronOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ } hm hmγ hΛ ∧
            QED.OneLoop.IsChargeNormalized P₀.e (1 + d₁) P₀.m mγ Λ hm hmγ hΛ ∧
            QED.WickModel.IsPhotonOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ } hm hM₁ hM₂ hPV₁ hPV₂) ∧
          ∀ d₁ d₂ dm d₃ : ℝ,
            IsElectronOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ } hm hmγ hΛ →
            QED.OneLoop.IsChargeNormalized P₀.e (1 + d₁) P₀.m mγ Λ hm hmγ hΛ →
            QED.WickModel.IsPhotonOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ } hm hM₁ hM₂ hPV₁ hPV₂ →
            ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
              Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
              0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
              (∃ V, QED.TwoLoop.IsVertexOrderFiveLimit
                { P₀ with
                  M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                  δm := dm, δ₃ := d₃ } p' p V) ∧
              ∀ V, QED.TwoLoop.IsVertexOrderFiveLimit
                { P₀ with
                  M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                  δm := dm, δ₃ := d₃ } p' p V →
                (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
                ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                  ‖16 * (Real.pi : ℂ) ^ 4 * F.2 / (P₀.e : ℂ) ^ 4 - (a1Four : ℂ)‖ < η :=
  QED.TwoLoop.isFormFactorPair_vertexOrderFive_pauli_limit

/-- The statement of `QED.TwoLoop.jointEnergyFirstIntegrable_vertexOrderFive`. -/
public theorem problem_jointEnergyFirstIntegrable_vertexOrderFive :
    ∀ (P : Params) (_ : 0 < P.ε)
      (_ : 1 + P.c₁ + P.c₂ = 0) (_ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
      {N : ℕ} {κ : Fin N → Wick.VertexKind} (_ : ∑ t, (κ t).order = 5)
      (C : Contraction 1 1 κ) (_ : IsOnePI C) {pOut pIn : Fin 1 → Fin 4 → ℝ}
      {kIn : Fin 1 → Fin 4 → ℝ} (_ : pOut 0 = pIn 0 + kIn 0) (αOut βIn μ : Fin 1 → Fin 4),
      jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
        (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
          regulatedAmplitude₂ P C pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ :=
  QED.TwoLoop.jointEnergyFirstIntegrable_vertexOrderFive

/-- The statement of `QED.Lepton.isFormFactorPair_vertexOrderFive_lepton_pauli_limit`. -/
public theorem problem_isFormFactorPair_vertexOrderFive_lepton_pauli_limit :
    ∀ {n : ℕ} (P₀ : Params)
      (mH : Fin n → ℝ) (_ : P₀.e ≠ 0) (hm : 0 < P₀.m) (_ : ∀ ℓ, P₀.m < mH ℓ) (η : ℝ)
      (_ : 0 < η),
      ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
        1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
        ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
          (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
          (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
        ∃ δ > 0, ∃ R : ℝ, ∀ (mγ Λ : ℝ) (hmγ : 0 < mγ) (hΛ : 0 < Λ), mγ < δ → R < Λ →
          (∃ d₁ d₂ dm d₃ : ℝ,
            IsElectronOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ } hm hmγ hΛ ∧
            QED.OneLoop.IsChargeNormalized P₀.e (1 + d₁) P₀.m mγ Λ hm hmγ hΛ ∧
            QED.Lepton.IsPhotonOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ }
              (leptonFlavors
                { P₀ with
                  M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                  δm := dm, δ₃ := d₃ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩)) ∧
          ∀ d₁ d₂ dm d₃ : ℝ,
            IsElectronOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ } hm hmγ hΛ →
            QED.OneLoop.IsChargeNormalized P₀.e (1 + d₁) P₀.m mγ Λ hm hmγ hΛ →
            QED.Lepton.IsPhotonOnShell
              { P₀ with
                M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                δm := dm, δ₃ := d₃ }
              (leptonFlavors
                { P₀ with
                  M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                  δm := dm, δ₃ := d₃ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) →
            ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
              Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
              0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
              (∃ V, QED.Lepton.IsVertexOrderFiveLimit
                { P₀ with
                  M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                  δm := dm, δ₃ := d₃ }
                (leptonFlavors
                  { P₀ with
                    M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                    δm := dm, δ₃ := d₃ }
                  fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) p' p V) ∧
              ∀ V, QED.Lepton.IsVertexOrderFiveLimit
                { P₀ with
                  M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                  δm := dm, δ₃ := d₃ }
                (leptonFlavors
                  { P₀ with
                    M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ, δ₁ := d₁, δ₂ := d₂,
                    δm := dm, δ₃ := d₃ }
                  fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) p' p V →
                (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
                ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                  ‖16 * (Real.pi : ℂ) ^ 4 * F.2 / (P₀.e : ℂ) ^ 4 -
                    ((QED.TwoLoop.a1Four + ∑ ℓ, a2Four (P₀.m / mH ℓ) : ℝ) : ℂ)‖ < η :=
  QED.Lepton.isFormFactorPair_vertexOrderFive_lepton_pauli_limit

/-- The statement of `QED.Graded.isSpinFormFactorPair_lszFive_lepton_pauli_limit`. -/
public theorem problem_isSpinFormFactorPair_lszFive_lepton_pauli_limit :
    ∀ {n : ℕ} (P₀ : Params)
      (mH : Fin n → ℝ) (_ : P₀.e ≠ 0) (_ : 0 < P₀.m) (_ : ∀ ℓ, P₀.m < mH ℓ) (η : ℝ)
      (_ : 0 < η),
      ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
        1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
        ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
          (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
          (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
        ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
          (∃ D : Counterterms (Fin 3 ⊕ Fin n × Fin 3),
            IsRenormalizedThrough
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D leptonRep 2) ∧
          ∀ D : Counterterms (Fin 3 ⊕ Fin n × Fin 3),
            IsRenormalizedThrough
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D leptonRep 2 →
            ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
              Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
              0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
              (∃ M, IsLSZAmplitudePart
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Lepton.leptonFlavors
                  { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                  fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D 5 p' p M) ∧
              ∀ M, IsLSZAmplitudePart
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Lepton.leptonFlavors
                  { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                  fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D 5 p' p M →
                (∃ F : ℂ × ℂ, IsSpinFormFactorPair P₀.e P₀.m p' p M F) ∧
                ∀ F : ℂ × ℂ, IsSpinFormFactorPair P₀.e P₀.m p' p M F →
                  ‖16 * (Real.pi : ℂ) ^ 4 * F.2 / (P₀.e : ℂ) ^ 4 -
                    ((QED.TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ) : ℝ) : ℂ)‖ < η :=
  QED.Graded.isSpinFormFactorPair_lszFive_lepton_pauli_limit
