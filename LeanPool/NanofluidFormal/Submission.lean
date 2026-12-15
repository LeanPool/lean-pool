/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NanofluidFormal.Spectrum
public import LeanPool.NanofluidFormal.Uniqueness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_prop4_spectrum :
    ∀ {F F' : ℝ → ℝ} {δ ε : ℝ},
      Nanofluid.SlowMode.Drift F F' δ →
        0 < ε →
          ∃ (μ₁ : ℝ),
            0 < μ₁ ∧
              (∃ (φ : ℝ → ℝ) (φ' : ℝ → ℝ),
                  Nanofluid.Spectral.IsEigen F ε μ₁ φ φ' ∧ ∀ (ξ : ℝ), 0 < ξ → 0 < φ ξ) ∧
                (∀ (μ : ℝ),
                    (∃ (φ : ℝ → ℝ) (φ' : ℝ → ℝ), Nanofluid.Spectral.IsEigen F ε μ φ φ') →
                      μ₁ ≤ μ) ∧
                  (∀ (M : ℝ),
                      Set.Finite (α := ℝ)
                        {μ : ℝ |
                          μ ≤ M ∧
                            ∃ (φ : ℝ → ℝ) (φ' : ℝ → ℝ),
                              Nanofluid.Spectral.IsEigen F ε μ φ φ'}) ∧
                    Set.Infinite (α := ℝ)
                        {μ : ℝ |
                          ∃ (φ : ℝ → ℝ) (φ' : ℝ → ℝ),
                            Nanofluid.Spectral.IsEigen F ε μ φ φ'} ∧
                      (∀ (M : ℝ),
                          ∃ (μ : ℝ),
                            M ≤ μ ∧
                              ∃ (φ : ℝ → ℝ) (φ' : ℝ → ℝ),
                                Nanofluid.Spectral.IsEigen F ε μ φ φ') ∧
                        (∀ (μ : ℝ) (φ φ' ψ ψ' : ℝ → ℝ),
                            Nanofluid.Spectral.IsEigen F ε μ φ φ' →
                              Nanofluid.Spectral.IsEigen F ε μ ψ ψ' →
                                ∃ (c : ℝ), ∀ t ∈ Set.Ici 0, ψ t = c * φ t) ∧
                          ∀ (μ μ' : ℝ) (φ φ' ψ ψ' : ℝ → ℝ),
                            μ < μ' →
                              Nanofluid.Spectral.IsEigen F ε μ φ φ' →
                                Nanofluid.Spectral.IsEigen F ε μ' ψ ψ' →
                                  (Nanofluid.Spectrum.zeros φ).ncard <
                                    (Nanofluid.Spectrum.zeros ψ).ncard :=
  _root_.Nanofluid.Spectrum.prop4_spectrum

public theorem problem_prop4_S0_wellposed :
    ∀ {ε μ : ℝ},
      0 < ε →
        0 ≤ μ →
          (∀ (k : ℕ), μ ≠ 2 * ((↑k : ℝ) + 1)) →
            ∃ (Hs : ℝ → ℝ) (Hs' : ℝ → ℝ),
              Nanofluid.SelectedGeneral.IsSol (fun (ξ : ℝ) ↦ ξ + 0) ε μ Hs Hs' ∧
                Hs 0 = 1 ∧
                  (Asymptotics.IsLittleO (F := ℝ) Filter.atTop Hs fun (ξ : ℝ) ↦
                      (ξ + 0) ^ (-μ)) ∧
                    (∃ (H : ℝ → ℝ → ℝ),
                        Nanofluid.Uniqueness.StartupClass (fun (ξ : ℝ) ↦ ξ + 0) ε μ H) ∧
                      (∀ (H₁ H₂ : ℝ → ℝ → ℝ),
                          Nanofluid.Uniqueness.StartupClass (fun (ξ : ℝ) ↦ ξ + 0) ε μ H₁ →
                            Nanofluid.Uniqueness.StartupClass (fun (ξ : ℝ) ↦ ξ + 0) ε μ H₂ →
                              ∀ (t : ℝ), 0 < t → ∀ (ξ : ℝ), 0 ≤ ξ → H₁ t ξ = H₂ t ξ) ∧
                        ∃ (C : ℝ) (C' : ℝ) (c : ℝ) (κ : ℝ),
                          0 < c ∧
                            κ ≠ 0 ∧
                              ∀ (H : ℝ → ℝ → ℝ),
                                Nanofluid.Uniqueness.StartupClass (fun (ξ : ℝ) ↦ ξ + 0) ε μ
                                    H →
                                  (∀ (t : ℝ),
                                      Real.log 2 / (2 * ε) ≤ t →
                                        ∀ (ξ : ℝ),
                                          0 ≤ ξ →
                                            |H t ξ - Hs ξ| ≤
                                              C * ξ * Real.exp (-(2 * ε - ε * μ) * t)) ∧
                                    (∀ (t : ℝ),
                                        Real.log 2 / (2 * ε) ≤ t →
                                          MeasureTheory.IntegrableOn (ε := ℝ) (mα :=
                                              Real.measurableSpace)
                                              (fun (ξ : ℝ) ↦
                                                Nanofluid.Spectral.rho (fun (ξ : ℝ) ↦ ξ + 0)
                                                    ε ξ *
                                                  (H t ξ - Hs ξ) ^ 2)
                                              (Set.Ioi 0)
                                              MeasureTheory.MeasureSpace.volume ∧
                                            (@MeasureTheory.integral _ _ _ _
                                                MeasureTheory.MeasureSpace.toMeasurableSpace
                                                (MeasureTheory.Measure.restrict
                                                  MeasureTheory.MeasureSpace.volume
                                                  (Set.Ioi 0))
                                                fun (ξ : ℝ) ↦
                                                Nanofluid.Spectral.rho (fun (ξ : ℝ) ↦ ξ + 0)
                                                    ε ξ *
                                                  (H t ξ - Hs ξ) ^ 2) ≤
                                              C' * Real.exp (-(2 * (2 * ε - ε * μ)) * t)) ∧
                                      (∀ᶠ (t : ℝ) in Filter.atTop,
                                          c * Real.exp (-(2 * (2 * ε - ε * μ)) * t) ≤
                                            @MeasureTheory.integral _ _ _ _
                                              MeasureTheory.MeasureSpace.toMeasurableSpace
                                              (MeasureTheory.Measure.restrict
                                                MeasureTheory.MeasureSpace.volume
                                                (Set.Ioi 0))
                                              fun (ξ : ℝ) ↦
                                              Nanofluid.Spectral.rho (fun (ξ : ℝ) ↦ ξ + 0) ε
                                                  ξ *
                                                (H t ξ - Hs ξ) ^ 2) ∧
                                        ∀ (ξ : ℝ),
                                          0 < ξ →
                                            Filter.Tendsto
                                              (fun (t : ℝ) ↦
                                                Real.exp ((2 * ε - ε * μ) * t) *
                                                  (H t ξ - Hs ξ))
                                              Filter.atTop
                                              (nhds (κ * (ξ * Real.exp (-(ε / 2 * ξ ^ 2))))) :=
  _root_.Nanofluid.Uniqueness.prop4_S0_wellposed
