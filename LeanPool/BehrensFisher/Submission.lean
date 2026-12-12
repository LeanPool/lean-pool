/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BehrensFisher.Main
public import LeanPool.BehrensFisher.Measurability
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_plugin_inequality_measurable.{u_1, u_2} :
    ∀ {ι : Type u_1} [Fintype ι] {Ω : Type u_2} [MeasurableSpace Ω]
      {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {N : ℝ → ℝ},
      BehrensFisher.PosHom N →
        ∀ {X S : ι → Ω → ℝ},
          (∀ (i : ι), Measurable (X i)) →
            (∀ (i : ι), Measurable (S i)) →
              (∀ᵐ (ω : Ω) ∂P, ∀ (i : ι), 0 < S i ω) →
                ProbabilityTheory.IndepFun.{u_2, u_1, u_1} (β := ι → ℝ) (γ := ι → ℝ)
                    (fun (ω : Ω) (i : ι) ↦ X i ω) (fun (ω : Ω) (i : ι) ↦ S i ω) P →
                  ∀ {w : ι → ℝ},
                    BehrensFisher.Concentration N
                        (MeasureTheory.Measure.map (fun (ω : Ω) (i : ι) ↦ X i ω) P) w →
                      ∀ (ε : ℝ) (d : (ι → ℝ) → ℝ),
                        Measurable d →
                          (∀ (s : ι → ℝ),
                              (∀ (i : ι), 0 < s i) →
                                ENNReal.ofReal (1 - ε) ≤
                                  (P : Set Ω → ENNReal)
                                    {ω : Ω | N (∑ i : ι, s i * (X i ω / S i ω)) ≤ d s}) →
                            MeasurableSet.{u_2} (α := Ω)
                                {ω : Ω | N (∑ i : ι, X i ω) ≤ d fun (i : ι) ↦ S i ω} ∧
                              ENNReal.ofReal (1 - ε) ≤
                                (P : Set Ω → ENNReal)
                                  {ω : Ω | N (∑ i : ι, X i ω) ≤ d fun (i : ι) ↦ S i ω} :=
  _root_.BehrensFisher.plugin_inequality_measurable

public theorem problem_behrensFisher_interval_samples.{u_1, u_2} :
    ∀ {ι : Type u_1} [Fintype ι] {Ω : Type u_2} [MeasurableSpace Ω]
      {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {n : ι → ℕ}
      {μ : ι → ℝ} {σ : ι → NNReal} {Y : (i : ι) → Ω → Fin (n i) → ℝ},
      (∀ (i : ι), 2 ≤ n i) →
        (∀ (i : ι), σ i ≠ 0) →
          ∀ (a : ι → ℝ),
            (∀ (i : ι), Measurable (Y i)) →
              ProbabilityTheory.iIndepFun (β := fun (x : ι) ↦ Fin (n x) → ℝ) Y P →
                (∀ (i : ι),
                    ProbabilityTheory.HasLaw (m𝓧 :=
                      MeasurableSpace.pi (X := fun (_a : Fin (n i)) ↦ ℝ)) (Y i)
                      (MeasureTheory.Measure.pi (α := fun (_a : Fin (n i)) ↦ ℝ)
                        fun (_x : Fin (n i)) ↦
                        ProbabilityTheory.gaussianReal (μ i) (σ i ^ 2))
                      P) →
                  ∀ (ε : ℝ),
                    0 < ε →
                      MeasurableSet.{u_2} (α := Ω)
                          {ω : Ω |
                            ∑ i : ι, a i * μ i ∈
                              Set.Icc
                                (∑ i : ι, a i * ProbabilityTheory.sampleMean (Y i ω) -
                                  BehrensFisher.fiducialHalfWidth (fun (i : ι) ↦ n i - 1) ε
                                    fun (i : ι) ↦
                                    |a i| * √(ProbabilityTheory.sampleVariance (Y i ω)) /
                                      √(↑(n i) : ℝ))
                                (∑ i : ι, a i * ProbabilityTheory.sampleMean (Y i ω) +
                                  BehrensFisher.fiducialHalfWidth (fun (i : ι) ↦ n i - 1) ε
                                    fun (i : ι) ↦
                                    |a i| * √(ProbabilityTheory.sampleVariance (Y i ω)) /
                                      √(↑(n i) : ℝ))} ∧
                        ENNReal.ofReal (1 - ε) ≤
                          (P : Set Ω → ENNReal)
                            {ω : Ω |
                              ∑ i : ι, a i * μ i ∈
                                Set.Icc
                                  (∑ i : ι, a i * ProbabilityTheory.sampleMean (Y i ω) -
                                    BehrensFisher.fiducialHalfWidth (fun (i : ι) ↦ n i - 1)
                                      ε fun (i : ι) ↦
                                      |a i| * √(ProbabilityTheory.sampleVariance (Y i ω)) /
                                        √(↑(n i) : ℝ))
                                  (∑ i : ι, a i * ProbabilityTheory.sampleMean (Y i ω) +
                                    BehrensFisher.fiducialHalfWidth (fun (i : ι) ↦ n i - 1)
                                      ε fun (i : ι) ↦
                                      |a i| * √(ProbabilityTheory.sampleVariance (Y i ω)) /
                                        √(↑(n i) : ℝ))} :=
  _root_.BehrensFisher.behrensFisher_interval_samples

public theorem problem_behrensFisher_lowerBound_samples.{u_1, u_2} :
    ∀ {ι : Type u_1} [Fintype ι] {Ω : Type u_2} [MeasurableSpace Ω]
      {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {n : ι → ℕ}
      {μ : ι → ℝ} {σ : ι → NNReal} {Y : (i : ι) → Ω → Fin (n i) → ℝ},
      (∀ (i : ι), 2 ≤ n i) →
        (∀ (i : ι), σ i ≠ 0) →
          ∀ (a : ι → ℝ),
            (∀ (i : ι), Measurable (Y i)) →
              ProbabilityTheory.iIndepFun (β := fun (x : ι) ↦ Fin (n x) → ℝ) Y P →
                (∀ (i : ι),
                    ProbabilityTheory.HasLaw (m𝓧 :=
                      MeasurableSpace.pi (X := fun (_a : Fin (n i)) ↦ ℝ)) (Y i)
                      (MeasureTheory.Measure.pi (α := fun (_a : Fin (n i)) ↦ ℝ)
                        fun (_x : Fin (n i)) ↦
                        ProbabilityTheory.gaussianReal (μ i) (σ i ^ 2))
                      P) →
                  ∀ (ε : ℝ),
                    0 < ε →
                      MeasurableSet.{u_2} (α := Ω)
                          {ω : Ω |
                            ∑ i : ι, a i * μ i ∈
                              Set.Ici
                                (∑ i : ι, a i * ProbabilityTheory.sampleMean (Y i ω) -
                                  BehrensFisher.fiducialUpperWidth (fun (i : ι) ↦ n i - 1) ε
                                    fun (i : ι) ↦
                                    |a i| * √(ProbabilityTheory.sampleVariance (Y i ω)) /
                                      √(↑(n i) : ℝ))} ∧
                        ENNReal.ofReal (1 - ε) ≤
                          (P : Set Ω → ENNReal)
                            {ω : Ω |
                              ∑ i : ι, a i * μ i ∈
                                Set.Ici
                                  (∑ i : ι, a i * ProbabilityTheory.sampleMean (Y i ω) -
                                    BehrensFisher.fiducialUpperWidth (fun (i : ι) ↦ n i - 1)
                                      ε fun (i : ι) ↦
                                      |a i| * √(ProbabilityTheory.sampleVariance (Y i ω)) /
                                        √(↑(n i) : ℝ))} :=
  _root_.BehrensFisher.behrensFisher_lowerBound_samples
