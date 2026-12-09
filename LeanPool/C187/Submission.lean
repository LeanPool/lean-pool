/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C187.C187TheoremOne
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremOne_additive_or_two_domains :
    ∀ {N M : ℕ} {ωx ωy : ℝ},
      2 ≤ N →
        2 ≤ M →
          0 < ωx →
            (↑(Max.max N M - 1) : ℝ) * ωx < ωy →
              ∀ {w : C187.PassB.KatoPlane → ℝ},
                AEMeasurable (_m := MeasureTheory.MeasureSpace.toMeasurableSpace) w
                    MeasureTheory.MeasureSpace.volume →
                  (∀ᵐ (z : C187.PassB.KatoPlane), w (-z) = w z) →
                    Filter.Tendsto (C187.PassB.planarKato w) (nhdsWithin 0 (Set.Ioi 0))
                        (nhds 0) →
                      ∃ (rep : ℝ → C187.PassB.Configuration N M → ℝ),
                        rep 0 = C187.PassB.zeroCouplingWavefunction ωx ωy ∧
                          Nat.card (C187.NodalDomains (rep 0)) = N.factorial * M.factorial ∧
                            ∃ (gStar : ℝ),
                              0 < gStar ∧
                                ∀ (g : ℝ),
                                  |g| < gStar →
                                    (∃ (E : ℝ) (ψ : ↥(C187.PassB.ConfigurationL2 N M)),
                                        Continuous (rep g) ∧
                                          rep g =ᵐ[MeasureTheory.MeasureSpace.volume]
                                              (↑(↑ψ :
                                                    C187.PassB.Configuration N
                                                        M →ₘ[MeasureTheory.MeasureSpace.volume]
                                                      ℝ) :
                                                C187.PassB.Configuration N M → ℝ) ∧
                                            C187.PassB.IsGappedPhysicalGroundState ωx ωy g w
                                              E ψ) ∧
                                      (g ≠ 0 →
                                        (C187.PassB.TrapAxisAdditive w →
                                            Nat.card (C187.NodalDomains (rep g)) =
                                              N.factorial * M.factorial) ∧
                                          (¬C187.PassB.TrapAxisAdditive w →
                                            Nat.card (C187.NodalDomains (rep g)) = 2)) :=
  _root_.C187.PassB.theoremOne_additive_or_two_domains
