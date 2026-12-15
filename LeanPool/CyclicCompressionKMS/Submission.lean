/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CyclicCompressionKMS.SolutionQualitative
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_approximate_reachable_iff :
    ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] {A : Type} [Fintype A] {d : ℕ}
      [CompactSpace G] [LocallyConnectedSpace G]
      (US : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ)),
      Continuous (X := G) (Y := ↥(Matrix.unitaryGroup (Fin d) ℂ))
          (⇑US : G → ↥(Matrix.unitaryGroup (Fin d) ℂ)) →
        ∀
          (UT :
            G →*
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _)),
          Continuous (X := G) (Y :=
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _))
              ⇑UT →
            ∀ (ρ : C126Qualitative.Op (Fin d)),
              0 < d →
                C126Qualitative.Density ρ →
                  ∀ (σ : C126Qualitative.Op A),
                    C126Qualitative.Density σ →
                      (@C126Qualitative.ApproxReachable _ _ _ _ _ _ _ _
                          (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ σ ↔
                        @C126Qualitative.IdentityCriterion _ _ _ _ _ _ _ _ _
                          (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ σ) :=
  _root_.C126Qualitative.approximate_reachable_iff

public theorem problem_positiveDefinite_exact_reachable_iff :
    ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] {A : Type} [Fintype A] {d : ℕ}
      [CompactSpace G] [LocallyConnectedSpace G]
      (US : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ)),
      Continuous (X := G) (Y := ↥(Matrix.unitaryGroup (Fin d) ℂ))
          (⇑US : G → ↥(Matrix.unitaryGroup (Fin d) ℂ)) →
        ∀
          (UT :
            G →*
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _)),
          Continuous (X := G) (Y :=
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _))
              ⇑UT →
            ∀ (ρ : C126Qualitative.Op (Fin d)),
              0 < d →
                C126Qualitative.Density ρ →
                  ∀ (σ : C126Qualitative.Op A),
                    C126Qualitative.Density σ →
                      @Matrix.PosDef _ _ _ Complex.partialOrder _ σ →
                        (@C126Qualitative.ExactReachable _ _ _ _ _ _ _ _
                            (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ σ ↔
                          @C126Qualitative.IdentityCriterion _ _ _ _ _ _ _ _ _
                            (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ σ) :=
  _root_.C126Qualitative.positiveDefinite_exact_reachable_iff

public theorem problem_approximate_separable_small_correlation :
    ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] {A : Type} [Fintype A] {d : ℕ}
      [CompactSpace G] [LocallyConnectedSpace G]
      (US : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ)),
      Continuous (X := G) (Y := ↥(Matrix.unitaryGroup (Fin d) ℂ))
          (⇑US : G → ↥(Matrix.unitaryGroup (Fin d) ℂ)) →
        ∀
          (UT :
            G →*
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _)),
          Continuous (X := G) (Y :=
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _))
              ⇑UT →
            ∀ (ρ : C126Qualitative.Op (Fin d)),
              0 < d →
                C126Qualitative.Density ρ →
                  ∀ (σ : C126Qualitative.Op A),
                    C126Qualitative.Density σ →
                      @C126Qualitative.IdentityCriterion _ _ _ _ _ _ _ _ _
                          (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ σ →
                        ∀ (ε δ : ℝ),
                          0 < ε →
                            0 < δ →
                              @C126Qualitative.HasProtocol _ _ _ _ _ _ _ _
                                (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ
                                fun (x : Type) (_x_1 : Fintype x) (_x_2 : DecidableEq x)
                                  (τ : C126Qualitative.Op x)
                                  (ω : C126Qualitative.Op (A × x)) ↦
                                C126Qualitative.Density ω ∧
                                  C126Qualitative.Separable ω ∧
                                    C126Qualitative.traceDistance
                                          (C126Qualitative.targetMarginal ω) σ <
                                        ε ∧
                                      C126Qualitative.traceDistance ω
                                          (Matrix.kroneckerMap (fun (x1 x2 : ℂ) ↦ x1 * x2)
                                            (C126Qualitative.targetMarginal ω) τ) <
                                        δ :=
  _root_.C126Qualitative.approximate_separable_small_correlation

public theorem problem_positiveDefinite_exact_separable_small_information :
    ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] {A : Type} [Fintype A] {d : ℕ}
      [CompactSpace G] [LocallyConnectedSpace G]
      (US : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ)),
      Continuous (X := G) (Y := ↥(Matrix.unitaryGroup (Fin d) ℂ))
          (⇑US : G → ↥(Matrix.unitaryGroup (Fin d) ℂ)) →
        ∀
          (UT :
            G →*
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _)),
          Continuous (X := G) (Y :=
              ↥(@Matrix.unitaryGroup A (fun (a b : A) ↦ Classical.propDecidable (a = b)) _ ℂ
                  _ _))
              ⇑UT →
            ∀ (ρ : C126Qualitative.Op (Fin d)),
              0 < d →
                C126Qualitative.Density ρ →
                  ∀ (σ : C126Qualitative.Op A),
                    C126Qualitative.Density σ →
                      @Matrix.PosDef _ _ _ Complex.partialOrder _ σ →
                        @C126Qualitative.IdentityCriterion _ _ _ _ _ _ _ _ _
                            (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ σ →
                          ∀ (δ η : ℝ),
                            0 < δ →
                              0 < η →
                                @C126Qualitative.HasProtocol _ _ _ _ _ _ _ _
                                  (fun (a b : A) ↦ Classical.propDecidable (a = b)) US UT ρ
                                  fun (x : Type) (_x_1 : Fintype x) (_x_2 : DecidableEq x)
                                    (τ : C126Qualitative.Op x)
                                    (ω : C126Qualitative.Op (A × x)) ↦
                                  C126Qualitative.Density ω ∧
                                    C126Qualitative.targetMarginal ω = σ ∧
                                      C126Qualitative.Separable ω ∧
                                        C126Qualitative.traceDistance ω
                                              (Matrix.kroneckerMap
                                                (fun (x1 x2 : ℂ) ↦ x1 * x2) σ τ) <
                                            δ ∧
                                          0 ≤ C126Qualitative.mutualInformation ω ∧
                                            C126Qualitative.mutualInformation ω < η :=
  _root_.C126Qualitative.positiveDefinite_exact_separable_small_information
