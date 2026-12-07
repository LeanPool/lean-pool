/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C173.C173TheoremOne
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_complete_law_identification.{u_1, u_2} :
    ∀ {Ω : Type u_1} {Ω' : Type u_2} [MeasurableSpace Ω]
      [MeasurableSpace Ω'] {μ : MeasureTheory.Measure Ω}
      {ν : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.IsProbabilityMeasure ν] {n m : ℕ},
      0 < n →
        0 < m →
          ∀ {g h : Fin n → ℝ} {g' h' : Fin m → ℝ} {K : Fin n → Fin n → ℝ}
            {K' : Fin m → Fin m → ℝ} {T T' a b : ℝ},
            (∀ (i : Fin n), 0 < g i) →
              (∀ (i : Fin m), 0 < g' i) →
                (∀ (i j : Fin n), K i j = K j i) →
                  (∀ (i j : Fin m), K' i j = K' j i) →
                    0 < T →
                      0 < T' →
                        0 ≤ a →
                          a < b →
                            ∀ (P : C173.GibbsQuarticPath μ K g h T)
                              (Q : C173.GibbsQuarticPath ν K' g' h' T'),
                              P.InitialNoiseIndependent →
                                Q.InitialNoiseIndependent →
                                  (C173.StationaryObservation μ fun (t : ℝ) (w : Ω) ↦
                                      C173.ObservedWords.scalarReadout (P.state t w)) →
                                    (C173.StationaryObservation ν fun (t : ℝ) (w : Ω') ↦
                                        C173.ObservedWords.scalarReadout (Q.state t w)) →
                                      (C173.ObservedWords.SameFiniteLawsOn μ ν
                                          (fun (t : ℝ) (w : Ω) ↦
                                            C173.ObservedWords.scalarReadout (P.state t w))
                                          (fun (t : ℝ) (w : Ω') ↦
                                            C173.ObservedWords.scalarReadout (Q.state t w))
                                          (Set.Icc a b) ↔
                                        n = m ∧
                                          T = T' ∧
                                            ∃ (e : Fin n ≃ Fin m),
                                              (∀ (i : Fin n),
                                                  g' ((e : Fin n → Fin m) i) = g i) ∧
                                                (∀ (i j : Fin n),
                                                    K' ((e : Fin n → Fin m) i)
                                                        ((e : Fin n → Fin m) j) =
                                                      K i j) ∧
                                                  ∀ (i : Fin n),
                                                    h' ((e : Fin n → Fin m) i) = h i) :=
  _root_.C173.complete_law_identification
