/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Cutfast.CutoffRadius
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_cutoff_wassersteinSq :
    ∀ {α r ε : ℝ},
      0 < α →
        α ≠ 1 / 2 →
          0 < r →
            0 < ε →
              (ε < 1 →
                  Filter.Tendsto (β := ENNReal)
                    (fun (d : ℕ) ↦
                      ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                        Cutfast.wassersteinSq
                          (Cutfast.densityMeasure
                            (Cutfast.solution d (Cutfast.exponentOfAlpha α d) x₀
                              ((1 - ε) * (Max.max 1 α / 2) * Real.log (↑d : ℝ))))
                          (Cutfast.densityMeasure
                            (Cutfast.equilibrium d (Cutfast.exponentOfAlpha α d))))
                    Filter.atTop (nhds ⊤)) ∧
                Filter.Tendsto
                  (fun (d : ℕ) ↦
                    ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                      Cutfast.wassersteinSq
                        (Cutfast.densityMeasure
                          (Cutfast.solution d (Cutfast.exponentOfAlpha α d) x₀
                            ((1 + ε) * (Max.max 1 α / 2) * Real.log (↑d : ℝ))))
                        (Cutfast.densityMeasure
                          (Cutfast.equilibrium d (Cutfast.exponentOfAlpha α d))))
                  Filter.atTop (nhds 0) :=
  _root_.Cutfast.cutoff_wassersteinSq

public theorem problem_cutoff_relEntropy :
    ∀ {α r ε : ℝ},
      0 < α →
        α ≠ 1 / 2 →
          0 < r →
            0 < ε →
              (∀ᶠ (d : ℕ) in Filter.atTop,
                  ∀ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                    ∀ t > 0,
                      @MeasureTheory.Integrable _ _ _ _
                        (WithLp.measurableSpace 2 ((i : Fin d) → (fun (_x : Fin d) ↦ ℝ) i))
                        (Cutfast.relEntropyDensity (Cutfast.exponentOfAlpha α d)
                          (Cutfast.solution d (Cutfast.exponentOfAlpha α d) x₀ t)
                          (Cutfast.equilibrium d (Cutfast.exponentOfAlpha α d)))
                        MeasureTheory.MeasureSpace.volume) ∧
                (ε < 1 →
                    Filter.Tendsto (β := EReal)
                      (fun (d : ℕ) ↦
                        ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                          (↑(Cutfast.relEntropy (Cutfast.exponentOfAlpha α d)
                                (Cutfast.solution d (Cutfast.exponentOfAlpha α d) x₀
                                  ((1 - ε) * (Max.max 1 α / 2) * Real.log (↑d : ℝ)))
                                (Cutfast.equilibrium d (Cutfast.exponentOfAlpha α d))) :
                            EReal))
                      Filter.atTop (nhds ⊤)) ∧
                  Filter.Tendsto
                    (fun (d : ℕ) ↦
                      ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                        (↑(Cutfast.relEntropy (Cutfast.exponentOfAlpha α d)
                              (Cutfast.solution d (Cutfast.exponentOfAlpha α d) x₀
                                ((1 + ε) * (Max.max 1 α / 2) * Real.log (↑d : ℝ)))
                              (Cutfast.equilibrium d (Cutfast.exponentOfAlpha α d))) :
                          EReal))
                    Filter.atTop (nhds 0) :=
  _root_.Cutfast.cutoff_relEntropy

public theorem problem_cutoff_fisherInfo :
    ∀ {α r ε : ℝ},
      0 < α →
        α ≠ 1 / 2 →
          0 < r →
            0 < ε →
              (ε < 1 →
                  Filter.Tendsto (β := ENNReal)
                    (fun (d : ℕ) ↦
                      ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                        Cutfast.fisherInfo (Cutfast.exponentOfAlpha α d)
                          (Cutfast.solution d (Cutfast.exponentOfAlpha α d) x₀
                            ((1 - ε) * (Max.max 1 α / 2) * Real.log (↑d : ℝ))))
                    Filter.atTop (nhds ⊤)) ∧
                Filter.Tendsto
                  (fun (d : ℕ) ↦
                    ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                      Cutfast.fisherInfo (Cutfast.exponentOfAlpha α d)
                        (Cutfast.solution d (Cutfast.exponentOfAlpha α d) x₀
                          ((1 + ε) * (Max.max 1 α / 2) * Real.log (↑d : ℝ))))
                  Filter.atTop (nhds 0) :=
  _root_.Cutfast.cutoff_fisherInfo

public theorem problem_cutoff_fixedExponent_wassersteinSq :
    ∀ {m r ε : ℝ},
      1 < m →
        0 < r →
          0 < ε →
            (ε < 1 →
                Filter.Tendsto (β := ENNReal)
                  (fun (d : ℕ) ↦
                    ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                      Cutfast.wassersteinSq
                        (Cutfast.densityMeasure
                          (Cutfast.solution d m x₀ ((1 - ε) / 2 * Real.log (↑d : ℝ))))
                        (Cutfast.densityMeasure (Cutfast.equilibrium d m)))
                  Filter.atTop (nhds ⊤)) ∧
              Filter.Tendsto
                (fun (d : ℕ) ↦
                  ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                    Cutfast.wassersteinSq
                      (Cutfast.densityMeasure
                        (Cutfast.solution d m x₀ ((1 + ε) / 2 * Real.log (↑d : ℝ))))
                      (Cutfast.densityMeasure (Cutfast.equilibrium d m)))
                Filter.atTop (nhds 0) :=
  _root_.Cutfast.cutoff_fixedExponent_wassersteinSq

public theorem problem_cutoff_fixedExponent_relEntropy :
    ∀ {m r ε : ℝ},
      1 < m →
        0 < r →
          0 < ε →
            (∀ᶠ (d : ℕ) in Filter.atTop,
                ∀ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                  ∀ t > 0,
                    @MeasureTheory.Integrable _ _ _ _
                      (WithLp.measurableSpace 2 ((i : Fin d) → (fun (_x : Fin d) ↦ ℝ) i))
                      (Cutfast.relEntropyDensity m (Cutfast.solution d m x₀ t)
                        (Cutfast.equilibrium d m))
                      MeasureTheory.MeasureSpace.volume) ∧
              (ε < 1 →
                  Filter.Tendsto (β := EReal)
                    (fun (d : ℕ) ↦
                      ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                        (↑(Cutfast.relEntropy m
                              (Cutfast.solution d m x₀ ((1 - ε) / 2 * Real.log (↑d : ℝ)))
                              (Cutfast.equilibrium d m)) :
                          EReal))
                    Filter.atTop (nhds ⊤)) ∧
                Filter.Tendsto
                  (fun (d : ℕ) ↦
                    ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                      (↑(Cutfast.relEntropy m
                            (Cutfast.solution d m x₀ ((1 + ε) / 2 * Real.log (↑d : ℝ)))
                            (Cutfast.equilibrium d m)) :
                        EReal))
                  Filter.atTop (nhds 0) :=
  _root_.Cutfast.cutoff_fixedExponent_relEntropy

public theorem problem_cutoff_fixedExponent_fisherInfo :
    ∀ {m r ε : ℝ},
      1 < m →
        0 < r →
          0 < ε →
            (ε < 1 →
                Filter.Tendsto (β := ENNReal)
                  (fun (d : ℕ) ↦
                    ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                      Cutfast.fisherInfo m
                        (Cutfast.solution d m x₀ ((1 - ε) / 2 * Real.log (↑d : ℝ))))
                  Filter.atTop (nhds ⊤)) ∧
              Filter.Tendsto
                (fun (d : ℕ) ↦
                  ⨆ x₀ ∈ Metric.closedBall 0 (r * √(↑d : ℝ)),
                    Cutfast.fisherInfo m
                      (Cutfast.solution d m x₀ ((1 + ε) / 2 * Real.log (↑d : ℝ))))
                Filter.atTop (nhds 0) :=
  _root_.Cutfast.cutoff_fixedExponent_fisherInfo
