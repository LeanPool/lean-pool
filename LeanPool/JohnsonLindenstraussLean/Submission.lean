/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.JohnsonLindenstraussLean.EndToEnd
public import LeanPool.JohnsonLindenstraussLean.Lemma
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_johnson_lindenstrauss.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {ε C : ℝ} (r : Fin n → Fin n → Ω → ℝ)
      (D : Fin n → Fin n → ℝ),
      (∀ (a b : Fin n), a ≠ b → μ.real {ω : Ω | ε * D a b ≤ |r a b ω - D a b|} ≤ C) →
        0 ≤ C →
          HPow.hPow (α := ℝ) (↑n : ℝ) 2 * C < 1 →
            ∃ (ω : Ω), ∀ (a b : Fin n), a ≠ b → |r a b ω - D a b| < ε * D a b :=
  _root_.JL.johnson_lindenstrauss

public theorem problem_johnson_lindenstrauss_pointset :
    ∀ {m d k : ℕ},
      0 < k →
        ∀ (p : Fin m → EuclideanSpace ℝ (Fin d)) {ε : ℝ},
          0 < ε →
            ε < 1 →
              (∀ (a b : Fin m), a ≠ b → p a ≠ p b) →
                4 * Real.log (2 * HPow.hPow (α := ℝ) (↑m : ℝ) 2) <
                    (ε ^ 2 - ε ^ 3) * (↑k : ℝ) →
                  ∃ (A : Fin k → Fin d → ℝ),
                    ∀ (a b : Fin m),
                      a ≠ b →
                        |∑ i : Fin k,
                                JL.jlMap k d A (fun (j : Fin d) ↦ (p a - p b).ofLp j) i ^
                                  2 -
                              ‖p a - p b‖ ^ 2| <
                          ε * ‖p a - p b‖ ^ 2 :=
  _root_.JL.johnson_lindenstrauss_pointset
