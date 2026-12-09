/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C185WholeSquare.Paper
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fixed_pair_whole_square :
    ∀ (P : C185General.Pair),
      C185General.submatch P →
        ∀ {s : ℕ → ℝ} {B : NNReal},
          (∀ (N : ℕ), 0 < s N) →
            Filter.Tendsto s Filter.atTop (nhds 0) →
              Filter.Tendsto (fun (N : ℕ) ↦ (↑N : ℝ) * s N ^ 2) Filter.atTop
                  (nhds (↑B : ℝ)) →
                (∀ (N : ℕ) (v : Bool),
                    C185CutScan.fiberPush (C185CutScan.collared P)
                        (C185Square.fullMass N (P v).μ (s N)) =
                      C185CutScan.scanLaw P N v (s N)) ∧
                  (∀ (v : Bool),
                      Filter.Tendsto
                        (fun (N : ℕ) ↦
                          C185Poisson.tv (C185CutScan.scanLaw P N v (s N))
                            (C185Poisson.pois (C185Interior.shapeRate P B v)))
                        Filter.atTop (nhds 0)) ∧
                    (∃ (R : (N : ℕ) → (C185Interior.Labels P → ℕ) → C185Multi.Field N → ℝ),
                        (∀ (N : ℕ), C185Fine.Rows (R N)) ∧
                          Filter.Tendsto
                              (fun (N : ℕ) ↦
                                Max.max
                                  (C185Poisson.tv
                                    (C185Square.fullMass N (P Bool.false).μ (s N))
                                    (C185Fine.runK
                                      (C185Poisson.pois
                                        (C185Interior.shapeRate P B Bool.false))
                                      (R N)))
                                  (C185Poisson.tv
                                    (C185Square.fullMass N (P Bool.true).μ (s N))
                                    (C185Fine.runK
                                      (C185Poisson.pois
                                        (C185Interior.shapeRate P B Bool.true))
                                      (R N))))
                              Filter.atTop (nhds 0) ∧
                            Filter.Tendsto
                              (fun (N : ℕ) ↦
                                Max.max
                                  (C185Poisson.tv
                                    (C185Square.fullMass N (P Bool.false).μ (s N))
                                    (C185Fine.runK
                                      (C185CutScan.scanLaw P N Bool.false (s N)) (R N)))
                                  (C185Poisson.tv
                                    (C185Square.fullMass N (P Bool.true).μ (s N))
                                    (C185Fine.runK (C185CutScan.scanLaw P N Bool.true (s N))
                                      (R N))))
                              Filter.atTop (nhds 0)) ∧
                      Filter.Tendsto
                        (fun (N : ℕ) ↦
                          C185Poisson.tv (C185Square.fullMass N (P Bool.false).μ (s N))
                            (C185Square.fullMass N (P Bool.true).μ (s N)))
                        Filter.atTop
                        (nhds
                          (C185Poisson.tv
                            (C185Poisson.pois (C185Interior.shapeRate P B Bool.false))
                            (C185Poisson.pois (C185Interior.shapeRate P B Bool.true)))) :=
  _root_.C185HeadlineReview.fixed_pair_whole_square
