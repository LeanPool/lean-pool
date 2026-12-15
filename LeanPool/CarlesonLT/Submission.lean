/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CarlesonLT.Theorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_anisotropic_carleson :
    ∀ {n : ℕ} (α : Fin n → ℕ),
      (∀ (i : Fin n), 1 ≤ α i) →
        0 < n →
          ∀ (ν₀ : ℕ),
            3 * ∑ i : Fin n, α i + 2 ≤ ν₀ →
              ∃ C,
                0 < C ∧
                  ∀ (m : EuclideanSpace ℝ (Fin n) → ℂ),
                    CarlesonLT.MultiplierClass α ν₀ m →
                      ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ),
                        CarlesonLT.weakL2Norm MeasureTheory.MeasureSpace.volume
                            (CarlesonLT.carlesonOperator m (⇑f : EuclideanSpace ℝ (Fin n) → ℂ)) ≤
                          ENNReal.ofReal C * CarlesonLT.multiplierNorm α ν₀ m *
                            @MeasureTheory.eLpNorm (EuclideanSpace ℝ (Fin n)) ℂ _ _
                              MeasureTheory.MeasureSpace.toMeasurableSpace
                              (⇑f : EuclideanSpace ℝ (Fin n) → ℂ) 2
                              MeasureTheory.MeasureSpace.volume :=
  _root_.CarlesonLT.anisotropic_carleson

public theorem problem_classical_carleson :
    ∀ (f : ℝ → ℂ),
      Function.Periodic f (2 * Real.pi) →
        MeasureTheory.MemLp (m0 := MeasureTheory.MeasureSpace.toMeasurableSpace) f 2
            (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
              (Set.Ico 0 (2 * Real.pi))) →
          ∀ᵐ (x : ℝ),
            Filter.Tendsto (fun (N : ℕ) ↦ CarlesonLT.fourierPartialSum f N x) Filter.atTop
              (nhds (f x)) :=
  _root_.CarlesonLT.classical_carleson
