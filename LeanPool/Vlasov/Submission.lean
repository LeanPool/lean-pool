/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Vlasov.Basic
public import LeanPool.Vlasov.OT.WellPosedness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_vlasovWellPosedness :
    ∀ {d : ℕ} [NeZero d] (W : Vlasov.PhysSpace d → ℝ) [Vlasov.AssW W]
      (gradW : Vlasov.PhysSpace d → Vlasov.PhysSpace d),
      (∀ (x : Vlasov.PhysSpace d), gradW x = gradient W x) →
        ∀ (L : NNReal),
          LipschitzWith L gradW →
            ∀ (f₀ : MeasureTheory.Measure (Vlasov.PhaseSpace d)),
              Vlasov.HasFiniteFirstMoment f₀ →
                ∃ (f : ℝ → MeasureTheory.Measure (Vlasov.PhaseSpace d)),
                  f 0 = f₀ ∧
                    (∀ t ∈ Set.Ici 0, Vlasov.HasFiniteFirstMoment (f t)) ∧
                      (∀ (T_target : ℝ),
                          0 < T_target →
                            Vlasov.IsLagrangianVlasovSolutionOn gradW f T_target) ∧
                        ∀ (g : Vlasov.PhaseSpace d → ℝ),
                          Continuous g →
                            Bornology.IsBounded (Set.range g) →
                              ContinuousOn (Y := ℝ)
                                (fun (t : ℝ) ↦ ∫ (z : Vlasov.PhaseSpace d), g z ∂f t)
                                (Set.Ici 0) :=
  _root_.Vlasov.vlasovWellPosedness

public theorem problem_dobrushin :
    ∀ {d : ℕ} (W : Vlasov.PhysSpace d → ℝ) [_hW : Vlasov.AssW W]
      (gradW : Vlasov.PhysSpace d → Vlasov.PhysSpace d),
      (∀ (x : Vlasov.PhysSpace d), gradW x = gradient W x) →
        ∀ (L : NNReal),
          LipschitzWith L gradW →
            ∀ (f g : ℝ → MeasureTheory.Measure (Vlasov.PhaseSpace d)),
              Vlasov.IsLagrangianVlasovSolution gradW f →
                Vlasov.IsLagrangianVlasovSolution gradW g →
                  (∀ (t : ℝ), Vlasov.HasFiniteFirstMoment (f t)) →
                    (∀ (t : ℝ), Vlasov.HasFiniteFirstMoment (g t)) →
                      ∃ (C : ℝ),
                        0 < C ∧
                          ∀ (t : ℝ),
                            0 ≤ t →
                              Vlasov.wasserstein1 (f t) (g t) ≤
                                ENNReal.ofReal (Real.exp (C * t)) *
                                  Vlasov.wasserstein1 (f 0) (g 0) :=
  _root_.Vlasov.dobrushin

public theorem problem_meanFieldLimit :
    ∀ {d : ℕ} (W : Vlasov.PhysSpace d → ℝ)
      (gradW : Vlasov.PhysSpace d → Vlasov.PhysSpace d),
      (∀ (x : Vlasov.PhysSpace d), gradW x = gradient W x) →
        ∀ (L : NNReal),
          LipschitzWith L gradW →
            ∀ (f₀ : MeasureTheory.Measure (Vlasov.PhaseSpace d)),
              Vlasov.HasFiniteFirstMoment f₀ →
                ∀ (f : ℝ → MeasureTheory.Measure (Vlasov.PhaseSpace d)),
                  Vlasov.IsLagrangianVlasovSolution gradW f →
                    f 0 = f₀ →
                      ∀ (X V : (N : ℕ) → ℝ → Fin N → Vlasov.PhysSpace d),
                        (∀ (N : ℕ), Vlasov.IsNewtonSolution N gradW (X N) (V N)) →
                          Filter.Tendsto
                              (fun (N : ℕ) ↦
                                Vlasov.wasserstein1
                                  (Vlasov.empiricalMeasure N (X N 0) (V N 0)) f₀)
                              Filter.atTop (nhds 0) →
                            ∀ (C : ℝ),
                              0 < C →
                                (∀ (N : ℕ),
                                    Vlasov.DobrushinStabilityEstimate
                                      (Vlasov.empiricalMeasureCurve N (X N) (V N)) f C) →
                                  ∀ (T : ℝ),
                                    0 < T →
                                      Filter.Tendsto
                                        (fun (N : ℕ) ↦
                                          ⨆ t ∈ Set.Icc 0 T,
                                            Vlasov.wasserstein1
                                              (Vlasov.empiricalMeasureCurve N (X N) (V N) t)
                                              (f t))
                                        Filter.atTop (nhds 0) :=
  _root_.Vlasov.meanFieldLimit
