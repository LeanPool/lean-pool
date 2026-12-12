/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ElboimSly.Frozen.Theorems.ExistsUniqueTrajectories
public import LeanPool.ElboimSly.Frozen.Theorems.IndMain
public import LeanPool.ElboimSly.Frozen.Theorems.InterchangePiBijective
public import LeanPool.ElboimSly.Frozen.Theorems.PoissonKmtCoupling
public import LeanPool.ElboimSly.Frozen.Theorems.RootR1
public import LeanPool.ElboimSly.Frozen.Theorems.RootR2
public import LeanPool.ElboimSly.Frozen.Theorems.X1ThetaCoupling
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_root_R2.{u} :
    ∀ (d : ℕ),
      5 ≤ d →
        ∃ (β₀ : ℝ),
          0 < β₀ ∧
            ∀ (β : ℝ),
              β₀ ≤ β →
                ∀ [Fact (0 < β)] (Ω : Type u) [MeasurableSpace Ω]
                  (P : MeasureTheory.Measure Ω)
                  (N : Ω → MeasureTheory.Measure (ElboimSly.RingSpace d β)),
                  ElboimSly.IsPoissonPointProcess N (ElboimSly.ringIntensity d β) P →
                    ∀ᵐ (ω : Ω) ∂P, N ω ∈ ElboimSly.infEvent d β :=
  _root_.ElboimSly.root_R2

public theorem problem_root_R1.{u} :
    ∀ (d : ℕ),
      5 ≤ d →
        ∃ (β₀ : ℝ),
          0 < β₀ ∧
            ∀ (β : ℝ),
              β₀ ≤ β →
                ∀ [Fact (0 < β)] (Ω : Type u) [MeasurableSpace Ω]
                  (P : MeasureTheory.Measure Ω)
                  (N : Ω → MeasureTheory.Measure (ElboimSly.RingSpace d β)),
                  ElboimSly.IsPoissonPointProcess N (ElboimSly.ringIntensity d β) P →
                    (P : Set Ω → ENNReal) {ω : Ω | N ω ∈ ElboimSly.finZeroEvent d β} <
                      ENNReal.ofReal (2 / β) :=
  _root_.ElboimSly.root_R1

public theorem problem_ind_main :
    ∀ (d : ℕ),
      5 ≤ d →
        ∃ (β₀ : ℝ) (n₀ : ℕ),
          10 ≤ n₀ ∧
            ∀ (β : ℝ) [Fact (0 < β)],
              β₀ ≤ β →
                ∀ (n : ℕ), n₀ ≤ n → ∀ (t₀ : ℝ), 1 < t₀ → t₀ ≤ 4 → ElboimSly.IndHyp d β n t₀ :=
  _root_.ElboimSly.ind_main

public theorem problem_existsUnique_trajectories :
    ∀ {d : ℕ} {β : ℝ} [Fact (0 < β)] (ν : MeasureTheory.Measure (ElboimSly.RingSpace d β)),
      ElboimSly.Good ν →
        (∀ (x : Fin d → ℤ) (a : ℝ),
            ∃! γ : NNReal → Fin d → ℤ, ElboimSly.IsForwardTrajectory ν x a γ) ∧
          ∀ (y : Fin d → ℤ) (b : ℝ),
            ∃! η : NNReal → Fin d → ℤ, ElboimSly.IsBackwardTrajectory ν y b η :=
  _root_.ElboimSly.existsUnique_trajectories

public theorem problem_interchangePi_bijective :
    ∀ {d : ℕ} {β : ℝ} [Fact (0 < β)]
      (ν : MeasureTheory.Measure (ElboimSly.RingSpace d β)),
      ElboimSly.Good ν → ∀ (s : NNReal), Function.Bijective (ElboimSly.interchangePi ν s) :=
  _root_.ElboimSly.interchangePi_bijective

public theorem problem_poisson_kmt_coupling :
    ∃ (C : ℝ) (K : ℝ) (lam : ℝ),
      0 < C ∧
        0 < K ∧
          0 < lam ∧
            ∀ (N : ℕ),
              ∃ (Q : MeasureTheory.Measure ((Fin N → ℝ) × (Fin N → ℝ))),
                MeasureTheory.IsProbabilityMeasure Q ∧
                  Eq (α := MeasureTheory.Measure (Fin N → ℝ))
                      (MeasureTheory.Measure.map Prod.fst Q)
                      (MeasureTheory.Measure.pi (α := fun (_x : Fin N) ↦ ℝ) fun (_x : Fin N) ↦
                        MeasureTheory.Measure.map Nat.cast
                          (ProbabilityTheory.poissonMeasure 1)) ∧
                    Eq (α := MeasureTheory.Measure (Fin N → ℝ))
                        (MeasureTheory.Measure.map Prod.snd Q)
                        (MeasureTheory.Measure.pi (α := fun (_x : Fin N) ↦ ℝ)
                          fun (_x : Fin N) ↦ ProbabilityTheory.gaussianReal 0 1) ∧
                      ∀ (x : ℝ),
                        0 ≤ x →
                          Q.real
                              {p : (Fin N → ℝ) × (Fin N → ℝ) |
                                ∃ (j : Fin N),
                                  C * Real.log (↑N : ℝ) + x ≤
                                    |∑ i : Fin N with i ≤ j, (p.1 i - 1 - p.2 i)|} ≤
                            K * Real.exp (-lam * x) :=
  _root_.ElboimSly.poisson_kmt_coupling

public theorem problem_x1theta_coupling :
    ∀ (d : ℕ),
      1 ≤ d →
        ∃ (ℓ₀ : ℕ),
          ∀ (ℓ : ℕ),
            ℓ₀ ≤ ℓ →
              ∀ (M : ℝ),
                1 ≤ M →
                  M ≤ Real.log (↑ℓ : ℝ) ^ 3 →
                    ∀ (μ : MeasureTheory.Measure (Fin d → ℝ)),
                      MeasureTheory.IsProbabilityMeasure μ →
                        (μ : Set (Fin d → ℝ) → ENNReal) {x : Fin d → ℝ | ‖x‖ ≤ M} = 1 →
                          (∀ (ε : Fin d → ℝ),
                              (∀ (k : Fin d), ε k = 1 ∨ ε k = -1) →
                                MeasureTheory.Measure.map (fun (x : Fin d → ℝ) ↦ ε * x) μ =
                                  μ) →
                            (∀ (k : Fin d), ∫ (x : Fin d → ℝ), x k ^ 2 ∂μ = 1) →
                              ∃ (Q :
                                MeasureTheory.Measure
                                  ((Fin ℓ → Fin d → ℝ) × (Fin ℓ → Fin d → ℝ))),
                                MeasureTheory.IsProbabilityMeasure Q ∧
                                  Eq (α := MeasureTheory.Measure (Fin ℓ → Fin d → ℝ))
                                      (MeasureTheory.Measure.map Prod.fst Q)
                                      (MeasureTheory.Measure.pi (α := fun (_x : Fin ℓ) ↦
                                        Fin d → ℝ) fun (_x : Fin ℓ) ↦ μ) ∧
                                    Eq (α := MeasureTheory.Measure (Fin ℓ → Fin d → ℝ))
                                        (MeasureTheory.Measure.map Prod.snd Q)
                                        (MeasureTheory.Measure.pi (α := fun (_x : Fin ℓ) ↦
                                          Fin d → ℝ) fun (_x : Fin ℓ) ↦
                                          MeasureTheory.Measure.pi (α := fun (_x : Fin d) ↦
                                            ℝ) fun (_x : Fin d) ↦
                                            ProbabilityTheory.gaussianReal 0 1) ∧
                                      Q.real
                                          {p : (Fin ℓ → Fin d → ℝ) × (Fin ℓ → Fin d → ℝ) |
                                            ∃ (j : Fin ℓ),
                                              (↑ℓ : ℝ) ^ (1 / 4 : ℝ) *
                                                  Real.log (↑ℓ : ℝ) ^ 12 ≤
                                                Norm.norm (E := Fin d → ℝ)
                                                  (∑ i : Fin ℓ with i ≤ j,
                                                    (p.1 i - p.2 i))} ≤
                                        Real.exp (-Real.log (↑ℓ : ℝ) ^ 3) :=
  _root_.ElboimSly.x1theta_coupling
