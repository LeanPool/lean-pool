/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C182DirectionalRank.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_dependent_measured_matching_rate :
    ∀ {D m k : ℕ} (a : ℝ),
      0 < a →
        ∀ (u : C182FiniteTag.Tags m k),
          (∀ (i : Fin m), ‖u i‖ = 1) →
            ∀ (Ω : Fin m → Set (C182TriadOp.Site (D + 2))),
              (∀ (i : Fin m), IsOpen (Ω i)) →
                (∀ (i : Fin m), Bornology.IsBounded (Ω i)) →
                  (∀ (i : Fin m), (Ω i).Nonempty) →
                    (∀ (i : Fin m),
                        (MeasureTheory.MeasureSpace.volume :
                              Set (C182TriadOp.Site (D + 2)) → ENNReal)
                            (frontier (Ω i)) =
                          0) →
                      (Pairwise fun (i j : Fin m) ↦
                          ∃ (δ : ℝ), 0 < δ ∧ ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ Dist.dist x y) →
                        (∃ (x : C182TriadOp.Site (D + 2)) (ν : C182TriadOp.Site (D + 2)),
                            ‖ν‖ = 1 ∧
                              ¬LinearIndependent ℂ (M := EuclideanSpace ℂ (Fin k))
                                  fun
                                    (i :
                                      ↥(C182FiniteTag.actualLineVisible Finset.univ Ω x
                                          ν)) ↦
                                  u i.val.val) →
                          have S : Finset (Fin m) := Finset.univ;
                          have A := Metric.ball 0 a;
                          ∃ (c : ℝ) (C : ℝ),
                            0 < c ∧
                              0 < C ∧
                                ∀ᶠ (R : ℝ) in Filter.atTop,
                                  ∃ (P :
                                    MeasureTheory.Measure
                                      (C182Joint.Config
                                        (C182FiniteTag.ProbePoint (D + 2) S))),
                                    MeasureTheory.IsProbabilityMeasure P ∧
                                      (∀ U ⊆ S,
                                          0 < C182FiniteTag.commonMaskedHole P U ∧
                                            C182FiniteTag.commonMaskedHole P U =
                                              ∑' (n : ℕ),
                                                (-1) ^ n *
                                                  C182FiniteTag.modeCoefficient u U Ω A R
                                                    n) ∧
                                        c * R ^ (D + 3) ≤
                                            C182FiniteTag.commonMaskedExcess P ∧
                                          C182FiniteTag.commonMaskedExcess P ≤
                                            C * R ^ (D + 3) :=
  _root_.C182DirectionalRankRegistry.dependent_measured_matching_rate

public theorem problem_visible_independent_measured_ceiling :
    ∀ {D m k : ℕ} (a : ℝ),
      0 < a →
        ∀ (u : C182FiniteTag.Tags m k),
          (∀ (i : Fin m), ‖u i‖ = 1) →
            ∀ (Ω : Fin m → Set (C182TriadOp.Site (D + 2))),
              (∀ (i : Fin m), IsOpen (Ω i)) →
                (∀ (i : Fin m), Bornology.IsBounded (Ω i)) →
                  (∀ (i : Fin m), (Ω i).Nonempty) →
                    (∀ (i : Fin m),
                        (MeasureTheory.MeasureSpace.volume :
                              Set (C182TriadOp.Site (D + 2)) → ENNReal)
                            (frontier (Ω i)) =
                          0) →
                      (Pairwise fun (i j : Fin m) ↦
                          ∃ (δ : ℝ), 0 < δ ∧ ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ Dist.dist x y) →
                        (∀ (x v : C182TriadOp.Site (D + 2)),
                            ‖v‖ = 1 →
                              LinearIndependent ℂ (M := EuclideanSpace ℂ (Fin k))
                                fun
                                  (i :
                                    ↥(C182FiniteTag.actualLineVisible Finset.univ Ω x v)) ↦
                                u i.val.val) →
                          have S : Finset (Fin m) := Finset.univ;
                          have A := Metric.ball 0 a;
                          ∃ (C : ℝ),
                            0 ≤ C ∧
                              ∀ᶠ (R : ℝ) in Filter.atTop,
                                ∃ (P :
                                  MeasureTheory.Measure
                                    (C182Joint.Config
                                      (C182FiniteTag.ProbePoint (D + 2) S))),
                                  MeasureTheory.IsProbabilityMeasure P ∧
                                    (∀ U ⊆ S,
                                        0 < C182FiniteTag.commonMaskedHole P U ∧
                                          C182FiniteTag.commonMaskedHole P U =
                                            ∑' (n : ℕ),
                                              (-1) ^ n *
                                                C182FiniteTag.modeCoefficient u U Ω A R n) ∧
                                      0 ≤ C182FiniteTag.commonMaskedExcess P ∧
                                        C182FiniteTag.commonMaskedExcess P ≤
                                          C * R ^ (D + 2) * Real.log R :=
  _root_.C182DirectionalRankRegistry.visible_independent_measured_ceiling

public theorem problem_actual_proper_phase_masks_at_positive_radius :
    ∀ {d : ℕ},
      0 < d →
        ∀ (z z' : ℂ),
          ‖z‖ = 1 →
            ‖z'‖ = 1 →
              ∀ (Ω : Fin 3 → Set (C182TriadOp.Site d)) (A : Set (C182TriadOp.Site d)),
                (∀ (i : Fin 3), MeasurableSet (Ω i)) →
                  (∀ (i : Fin 3), Bornology.IsBounded (Ω i)) →
                    (Pairwise fun (i j : Fin 3) ↦ Disjoint (Ω i) (Ω j)) →
                      Ne (α := ENNReal)
                          ((MeasureTheory.MeasureSpace.volume :
                                Set (C182TriadOp.Site d) → ENNReal)
                              A :
                            ENNReal)
                          (⊤ : ENNReal) →
                        MeasurableSet A →
                          Bornology.IsBounded A →
                            ∀ (R : ℝ),
                              0 < R →
                                have S : Finset (Fin 3) := Finset.univ;
                                ∃ (P :
                                  MeasureTheory.Measure
                                    (C182Joint.Config (C182FiniteTag.ProbePoint d S)))
                                  (Q :
                                  MeasureTheory.Measure
                                    (C182Joint.Config (C182FiniteTag.ProbePoint d S))),
                                  MeasureTheory.IsProbabilityMeasure P ∧
                                    MeasureTheory.IsProbabilityMeasure Q ∧
                                      (∀ U ⊆ S,
                                          0 < C182FiniteTag.commonMaskedHole P U ∧
                                            C182FiniteTag.commonMaskedHole P U =
                                              ∑' (n : ℕ),
                                                (-1) ^ n *
                                                  C182FiniteTag.modeCoefficient
                                                    (U22V.unitPhaseTag z) U Ω A R n) ∧
                                        (∀ U ⊆ S,
                                            0 < C182FiniteTag.commonMaskedHole Q U ∧
                                              C182FiniteTag.commonMaskedHole Q U =
                                                ∑' (n : ℕ),
                                                  (-1) ^ n *
                                                    C182FiniteTag.modeCoefficient
                                                      (U22V.unitPhaseTag z') U Ω A R n) ∧
                                          ∀ (U : Finset (Fin 3)),
                                            U ≠ S →
                                              C182FiniteTag.commonMaskedHole P U =
                                                C182FiniteTag.commonMaskedHole Q U :=
  _root_.C182DirectionalRankRegistry.actual_proper_phase_masks_at_positive_radius

public theorem problem_actual_round_phase_uniform_crossover :
    ∀ {D : ℕ} (a : ℝ),
      0 < a →
        ∀ (Ω : Fin 3 → Set (C182TriadOp.Site (D + 2))),
          (∀ (i : Fin 3), IsOpen (Ω i)) →
            (∀ (i : Fin 3), Bornology.IsBounded (Ω i)) →
              (Pairwise fun (i j : Fin 3) ↦ Disjoint (Ω i) (Ω j)) →
                ∀ (x nu : C182TriadOp.Site (D + 2)),
                  ‖nu‖ = 1 →
                    (∀ (i : Fin 3), ∃ (r : ℝ), x + r • nu ∈ Ω i) →
                      have A := Metric.ball 0 a;
                      have S : Finset (Fin 3) := Finset.univ;
                      ∃ (c : ℝ) (C : ℝ),
                        0 < c ∧
                          0 < C ∧
                            ∀ᶠ (R : ℝ) in Filter.atTop,
                              ∀ (z : ℂ),
                                ‖z‖ = 1 →
                                  ∃ (q : ℂ),
                                    ‖q‖ = 1 ∧
                                      1 / 2 ≤ q.re ∧
                                        z = -q ^ 3 ∧
                                          ∃ (P :
                                            MeasureTheory.Measure
                                              (C182Joint.Config
                                                (C182FiniteTag.ProbePoint (D + 2) S))),
                                            MeasureTheory.IsProbabilityMeasure P ∧
                                              (∀ U ⊆ S,
                                                  0 < C182FiniteTag.commonMaskedHole P U ∧
                                                    C182FiniteTag.commonMaskedHole P U =
                                                      ∑' (n : ℕ),
                                                        (-1) ^ n *
                                                          C182FiniteTag.modeCoefficient
                                                            (U22V.unitPhaseTag z) U Ω A R
                                                            n) ∧
                                                c * R ^ (D + 2) *
                                                      C182FiniteTag.nativePhaseEnvelope R
                                                        (1 - q.re) ≤
                                                    C182FiniteTag.commonMaskedExcess P ∧
                                                  C182FiniteTag.commonMaskedExcess P ≤
                                                    C * R ^ (D + 2) *
                                                      C182FiniteTag.nativePhaseEnvelope R
                                                        (1 - q.re) :=
  _root_.C182DirectionalRankRegistry.actual_round_phase_uniform_crossover

public theorem problem_actual_round_signed_endpoint_contrast :
    ∀ {D : ℕ} (a : ℝ),
      0 < a →
        ∀ (Ω : Fin 3 → Set (C182TriadOp.Site (D + 2))),
          (∀ (i : Fin 3), IsOpen (Ω i)) →
            (∀ (i : Fin 3), Bornology.IsBounded (Ω i)) →
              (Pairwise fun (i j : Fin 3) ↦ Disjoint (Ω i) (Ω j)) →
                ∀ (x nu : C182TriadOp.Site (D + 2)),
                  ‖nu‖ = 1 →
                    (∀ (i : Fin 3), ∃ (r : ℝ), x + r • nu ∈ Ω i) →
                      have A := Metric.ball 0 a;
                      let S : Finset (Fin 3) := Finset.univ;
                      ∃ (c : ℝ) (C : ℝ),
                        0 < c ∧
                          0 < C ∧
                            ∀ᶠ (R : ℝ) in Filter.atTop,
                              ∃ (P :
                                MeasureTheory.Measure
                                  (C182Joint.Config (C182FiniteTag.ProbePoint (D + 2) S)))
                                (Q :
                                MeasureTheory.Measure
                                  (C182Joint.Config (C182FiniteTag.ProbePoint (D + 2) S))),
                                MeasureTheory.IsProbabilityMeasure P ∧
                                  MeasureTheory.IsProbabilityMeasure Q ∧
                                    (∀ (U : Finset (Fin 3)),
                                        0 < C182FiniteTag.commonMaskedHole P U ∧
                                          C182FiniteTag.commonMaskedHole P U =
                                            ∑' (n : ℕ),
                                              (-1) ^ n *
                                                C182FiniteTag.modeCoefficient
                                                  (U22V.unitPhaseTag (-1)) U Ω A R n) ∧
                                      (∀ (U : Finset (Fin 3)),
                                          0 < C182FiniteTag.commonMaskedHole Q U ∧
                                            C182FiniteTag.commonMaskedHole Q U =
                                              ∑' (n : ℕ),
                                                (-1) ^ n *
                                                  C182FiniteTag.modeCoefficient
                                                    (U22V.unitPhaseTag 1) U Ω A R n) ∧
                                        (∀ (U : Finset (Fin 3)),
                                            U ≠ S →
                                              C182FiniteTag.commonMaskedHole P U =
                                                C182FiniteTag.commonMaskedHole Q U) ∧
                                          C182FiniteTag.nativePhaseJ3 P -
                                                C182FiniteTag.nativePhaseJ3 Q =
                                              Real.log
                                                (C182FiniteTag.commonMaskedHole Q S /
                                                  C182FiniteTag.commonMaskedHole P S) ∧
                                            c * R ^ (D + 3) ≤
                                                Real.log
                                                  (C182FiniteTag.commonMaskedHole Q S /
                                                    C182FiniteTag.commonMaskedHole P S) ∧
                                              Real.log
                                                    (C182FiniteTag.commonMaskedHole Q S /
                                                      C182FiniteTag.commonMaskedHole P S) ≤
                                                  C * R ^ (D + 3) ∧
                                                c * R ^ (D + 3) ≤
                                                    C182FiniteTag.nativePhaseJ3 P ∧
                                                  C182FiniteTag.nativePhaseJ3 P ≤
                                                      C * R ^ (D + 3) ∧
                                                    |C182FiniteTag.nativePhaseJ3 Q| ≤
                                                      C * R ^ (D + 2) :=
  _root_.C182DirectionalRankRegistry.actual_round_signed_endpoint_contrast

public theorem problem_actual_round_no_transversal_phase_ceiling :
    ∀ {D : ℕ} (a : ℝ),
      0 < a →
        ∀ (Ω : Fin 3 → Set (C182TriadOp.Site (D + 2))),
          (∀ (i : Fin 3), IsOpen (Ω i)) →
            (∀ (i : Fin 3), Bornology.IsBounded (Ω i)) →
              (Pairwise fun (i j : Fin 3) ↦ Disjoint (Ω i) (Ω j)) →
                (∀ (x nu : C182TriadOp.Site (D + 2)),
                    ‖nu‖ = 1 → ¬∀ (i : Fin 3), ∃ (r : ℝ), x + r • nu ∈ Ω i) →
                  have A := Metric.ball 0 a;
                  have S : Finset (Fin 3) := Finset.univ;
                  ∃ (C : ℝ),
                    0 ≤ C ∧
                      ∀ᶠ (R : ℝ) in Filter.atTop,
                        ∀ (z : ℂ),
                          ‖z‖ = 1 →
                            ∃ (P :
                              MeasureTheory.Measure
                                (C182Joint.Config (C182FiniteTag.ProbePoint (D + 2) S))),
                              MeasureTheory.IsProbabilityMeasure P ∧
                                (∀ U ⊆ S,
                                    0 < C182FiniteTag.commonMaskedHole P U ∧
                                      C182FiniteTag.commonMaskedHole P U =
                                        ∑' (n : ℕ),
                                          (-1) ^ n *
                                            C182FiniteTag.modeCoefficient
                                              (U22V.unitPhaseTag z) U Ω A R n) ∧
                                  0 ≤ C182FiniteTag.commonMaskedExcess P ∧
                                    C182FiniteTag.commonMaskedExcess P ≤
                                      C * R ^ (D + 2) * Real.log R :=
  _root_.C182DirectionalRankRegistry.actual_round_no_transversal_phase_ceiling
