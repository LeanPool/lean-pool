/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C145.C145DRE8JointOriginalGraph
public import LeanPool.C145.C145DRE8PhysicalStability
public import LeanPool.C145.C145DRE8SliceRigidity
public import LeanPool.C145.C145GraphSpectralRealization
public import LeanPool.C145.C145N6OriginalGraph
public import LeanPool.C145.C145PaperActualResponse
public import LeanPool.C145.C145PaperStability
public import LeanPool.C145.RootedSixIdentification
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_selected_response_theoremA_graph :
    ∀ {m n : ℕ} {T : ℝ} (hT : 0 < T) (μ : ℝ) (hμ : 0 < μ)
      (W0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (W1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs0 : W0.IsSymm) (hs1 : W1.IsSymm)
      (hn0 : ∀ (v u : Fin (m + 1)), 0 ≤ W0 v u) (hn1 : ∀ (v u : Fin (n + 1)), 0 ≤ W1 v u)
      (hc0 : (C145.WeightedGraph.supportGraph W0 hs0).Connected)
      (hc1 : (C145.WeightedGraph.supportGraph W1 hs1).Connected)
      (b0 : C145.ActualResponse.State m) (b1 : C145.ActualResponse.State n)
      (hcyc0 :
        C145.CyclicSpectral.KrylovCyclic (C145.GraphSpectralRealization.generator μ W0) b0)
      (hcyc1 :
        C145.CyclicSpectral.KrylovCyclic (C145.GraphSpectralRealization.generator μ W1) b1)
      (ell u : ℝ),
      ell < u →
        u < 2 * ell →
          C145DRE8.NonGroundDecayBand μ W0 ell u →
            ∀ (delta : ℝ),
             0 < delta →
              (∀ (j k : Fin (m + 1)), j ≠ k → delta ^ 2 ≤ (b0 j - b0 k) ^ 2) →
               C145DRE8.sourceQChebyshevSq b0 ell u delta < 1 →
                C145.PaperActualResponse.TerminalJetsAgree hT b0
                  (C145.PaperActualResponse.selectedResponse hT μ hμ W0 hs0 hn0 hc0 b0
                   hcyc0)
                  b1
                  (C145.PaperActualResponse.selectedResponse hT μ hμ W1 hs1 hn1 hc1 b1
                   hcyc1) →
                 m = n ∧
                  ∃ (π : Fin (m + 1) ≃ Fin (n + 1)),
                   (∀ (v u : Fin (m + 1)),
                     C145.GraphSpectralRealization.generator μ W1
                       ((π : Fin (m + 1) → Fin (n + 1)) v)
                       ((π : Fin (m + 1) → Fin (n + 1)) u) =
                      C145.GraphSpectralRealization.generator μ W0 v u) ∧
                    (∀ (v : Fin (m + 1)),
                      b1 ((π : Fin (m + 1) → Fin (n + 1)) v) = b0 v) ∧
                     ∀ (v u : Fin (m + 1)),
                      C145.WeightedGraph.laplacian W1
                        ((π : Fin (m + 1) → Fin (n + 1)) v)
                        ((π : Fin (m + 1) → Fin (n + 1)) u) =
                       C145.WeightedGraph.laplacian W0 v u :=
  _root_.C145.PaperActualResponse.selected_response_theoremA_graph

public theorem problem_literal_N6_original_graph_identification :
    ∀ {n : ℕ} {T : ℝ} (hT : 0 < T) (W1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (hs1 : W1.IsSymm),
      (∀ (v u : Fin (n + 1)), 0 ≤ W1 v u) →
        (C145.WeightedGraph.supportGraph W1 hs1).Connected →
          ∀ (b1 : C145.ActualResponse.State n),
            C145.CyclicSpectral.KrylovCyclic (C145.GraphSpectralRealization.generator 1 W1)
              b1 →
             ∀ (R0 : C145.ActualResponse.Input T → C145.ActualResponse.Path 5 T)
              (R1 : C145.ActualResponse.Input T → C145.ActualResponse.Path n T),
              C145.GraphSpectralRealization.IsGraphResponse hT 1 C145N6Frame.edgeWeight
                C145N6Frame.port R0 →
               C145.GraphSpectralRealization.IsGraphResponse hT 1 W1 b1 R1 →
                ContinuousAt R0 0 →
                 ContinuousAt R1 0 →
                  (∀ (g : ℝ → ℝ)
                    (hg : C145.ObservedKernelRecovery.SmoothTemporalTest T g),
                    C145.ActualResponse.rawFirst C145N6Frame.port R0
                      (C145.ActualResponse.restrictInput T g
                       (ContDiff.continuous hg.left))
                      (C145.ActualResponse.endTime T hT) =
                     C145.ActualResponse.rawFirst b1 R1
                      (C145.ActualResponse.restrictInput T g
                       (ContDiff.continuous hg.left))
                      (C145.ActualResponse.endTime T hT)) →
                   (∀ (g h : ℝ → ℝ)
                     (hg : C145.ObservedKernelRecovery.SmoothTemporalTest T g)
                     (hh : C145.ObservedKernelRecovery.SmoothTemporalTest T h),
                     C145.ActualResponse.rawMixed C145N6Frame.port R0
                       (C145.ActualResponse.restrictInput T g
                        (ContDiff.continuous hg.left))
                       (C145.ActualResponse.restrictInput T h
                        (ContDiff.continuous hh.left))
                       (C145.ActualResponse.endTime T hT) =
                      C145.ActualResponse.rawMixed b1 R1
                       (C145.ActualResponse.restrictInput T g
                        (ContDiff.continuous hg.left))
                       (C145.ActualResponse.restrictInput T h
                        (ContDiff.continuous hh.left))
                       (C145.ActualResponse.endTime T hT)) →
                    5 = n ∧
                     ∃ (π : Fin 6 ≃ Fin (n + 1)),
                      (∀ (v u : Fin 6),
                        C145.GraphSpectralRealization.generator 1 W1
                          ((π : Fin 6 → Fin (n + 1)) v)
                          ((π : Fin 6 → Fin (n + 1)) u) =
                         C145.GraphSpectralRealization.generator 1
                          C145N6Frame.edgeWeight v u) ∧
                       (∀ (v : Fin 6),
                         b1 ((π : Fin 6 → Fin (n + 1)) v) =
                          C145N6Frame.port v) ∧
                        (∀ (v u : Fin 6),
                          C145.WeightedGraph.laplacian W1
                            ((π : Fin 6 → Fin (n + 1)) v)
                            ((π : Fin 6 → Fin (n + 1)) u) =
                           C145.WeightedGraph.laplacian
                            C145N6Frame.edgeWeight v u) ∧
                         ((∀ (v : Fin (n + 1)), W1 v v = 0) →
                          ∀ (v u : Fin 6),
                           W1 ((π : Fin 6 → Fin (n + 1)) v)
                             ((π : Fin 6 → Fin (n + 1)) u) =
                            C145N6Frame.edgeWeight v u) :=
  _root_.C145N6Frame.literal_N6_original_graph_identification

public theorem problem_ordinary_C2_jets_determine_small_graph :
    ∀ {m n : ℕ} {T : ℝ} (hT : 0 < T) (μ : ℝ),
      0 < μ →
        ∀ (W0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (W1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs0 : W0.IsSymm) (hs1 : W1.IsSymm),
          (∀ (v u : Fin (m + 1)), 0 ≤ W0 v u) →
            (∀ (v u : Fin (n + 1)), 0 ≤ W1 v u) →
             (C145.WeightedGraph.supportGraph W0 hs0).Connected →
              (C145.WeightedGraph.supportGraph W1 hs1).Connected →
               ∀ (b0 : C145.ActualResponse.State m) (b1 : C145.ActualResponse.State n),
                C145.CyclicSpectral.KrylovCyclic
                  (C145.GraphSpectralRealization.generator μ W0) b0 →
                 C145.CyclicSpectral.KrylovCyclic
                   (C145.GraphSpectralRealization.generator μ W1) b1 →
                  m ≤ 4 →
                   ∀
                    (R0 :
                     C145.ActualResponse.Input T → C145.ActualResponse.Path m T)
                    (R1 :
                     C145.ActualResponse.Input T → C145.ActualResponse.Path n T),
                    C145.GraphSpectralRealization.IsGraphResponse hT μ W0 b0 R0 →
                     C145.GraphSpectralRealization.IsGraphResponse hT μ W1 b1 R1 →
                      ContDiffAt ℝ 2 R0 0 →
                       ContDiffAt ℝ 2 R1 0 →
                        (∀ (g : ℝ → ℝ)
                          (hg :
                           C145.ObservedKernelRecovery.SmoothTemporalTest T
                            g),
                          C145.ActualResponse.rawFirst b0 R0
                            (C145.ActualResponse.restrictInput T g
                             (ContDiff.continuous hg.left))
                            (C145.ActualResponse.endTime T hT) =
                           C145.ActualResponse.rawFirst b1 R1
                            (C145.ActualResponse.restrictInput T g
                             (ContDiff.continuous hg.left))
                            (C145.ActualResponse.endTime T hT)) →
                         (∀ (g h : ℝ → ℝ)
                           (hg :
                            C145.ObservedKernelRecovery.SmoothTemporalTest T
                             g)
                           (hh :
                            C145.ObservedKernelRecovery.SmoothTemporalTest T
                             h),
                           C145.ActualResponse.rawMixed b0 R0
                             (C145.ActualResponse.restrictInput T g
                              (ContDiff.continuous hg.left))
                             (C145.ActualResponse.restrictInput T h
                              (ContDiff.continuous hh.left))
                             (C145.ActualResponse.endTime T hT) =
                            C145.ActualResponse.rawMixed b1 R1
                             (C145.ActualResponse.restrictInput T g
                              (ContDiff.continuous hg.left))
                             (C145.ActualResponse.restrictInput T h
                              (ContDiff.continuous hh.left))
                             (C145.ActualResponse.endTime T hT)) →
                          ∃ (S0 :
                           C145.GraphSpectralRealization.OrientedRealization
                            μ W0 b0)
                           (S1 :
                           C145.GraphSpectralRealization.OrientedRealization
                            μ W1 b1)
                           (e : Fin (m + 1) ≃ Fin (n + 1)),
                           m = n ∧
                            (e : Fin (m + 1) → Fin (n + 1)) 0 = 0 ∧
                             (∀ (i : Fin (m + 1)),
                               S1.rates
                                 ((e : Fin (m + 1) → Fin (n + 1)) i) =
                                S0.rates i) ∧
                              (∀ (i : Fin (m + 1)),
                                C145.Pulse.modalOverlap S1.Q b1
                                  ((e : Fin (m + 1) → Fin (n + 1))
                                   i) =
                                 C145.Pulse.modalOverlap S0.Q b0 i) ∧
                               S0.c = S1.c ∧
                                Eq (α := ℝ) (∑ v : Fin (m + 1), b0 v)
                                  (∑ v : Fin (n + 1), b1 v) ∧
                                 ∃ (π : Fin (m + 1) ≃ Fin (n + 1)),
                                  (∀ (v i : Fin (m + 1)),
                                    S1.Q
                                      ((π :
                                        Fin (m + 1) →
                                         Fin (n + 1))
                                       v)
                                      ((e :
                                        Fin (m + 1) →
                                         Fin (n + 1))
                                       i) =
                                     S0.Q v i) ∧
                                   (∀ (v u : Fin (m + 1)),
                                     C145.GraphSpectralRealization.generator
                                       μ W1
                                       ((π :
                                         Fin (m + 1) →
                                          Fin (n + 1))
                                        v)
                                       ((π :
                                         Fin (m + 1) →
                                          Fin (n + 1))
                                        u) =
                                      C145.GraphSpectralRealization.generator
                                       μ W0 v u) ∧
                                    (∀ (v : Fin (m + 1)),
                                      b1
                                        ((π :
                                          Fin (m + 1) →
                                           Fin (n + 1))
                                         v) =
                                       b0 v) ∧
                                     ∀ (v u : Fin (m + 1)),
                                      C145.WeightedGraph.laplacian
                                        W1
                                        ((π :
                                          Fin (m + 1) →
                                           Fin (n + 1))
                                         v)
                                        ((π :
                                          Fin (m + 1) →
                                           Fin (n + 1))
                                         u) =
                                       C145.WeightedGraph.laplacian
                                        W0 v u :=
  _root_.C145.GraphSpectralRealization.ordinary_C2_jets_determine_small_graph

public theorem problem_ordinary_C2_jets_determine_theoremC_graph :
    ∀ {m n : ℕ} {T : ℝ} (hT : 0 < T) (μ : ℝ) (hμ : 0 < μ)
      (W0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (W1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs0 : W0.IsSymm) (hs1 : W1.IsSymm)
      (hn0 : ∀ (v u : Fin (m + 1)), 0 ≤ W0 v u),
      (∀ (v u : Fin (n + 1)), 0 ≤ W1 v u) →
        ∀ (hc0 : (C145.WeightedGraph.supportGraph W0 hs0).Connected),
          (C145.WeightedGraph.supportGraph W1 hs1).Connected →
            ∀ (b0 : C145.ActualResponse.State m) (b1 : C145.ActualResponse.State n)
             (hcyc0 :
              C145.CyclicSpectral.KrylovCyclic
               (C145.GraphSpectralRealization.generator μ W0) b0),
             C145.CyclicSpectral.KrylovCyclic
               (C145.GraphSpectralRealization.generator μ W1) b1 →
              ∀ (ell u : ℝ),
               ell < u →
                u < 2 * ell →
                 C145DRE8.NonGroundDecayBand μ W0 ell u →
                  ∀ (delta : ℝ),
                   0 < delta →
                    (∀ (j k : Fin (m + 1)),
                      j ≠ k →
                       delta ^ 2 ≤
                        C145DRE8.signatureSq
                         (C145DRE8.physicalKrylov
                          (C145.GraphSpectralRealization.generator μ W0) b0
                          ell (u - ell))
                         j k) →
                     ((↑(m + 1) : ℝ) + 2) *
                        C145DRE8.originalSourceJointBetaSq μ hμ W0 hs0 hn0 hc0
                         b0 hcyc0 ell u <
                       delta ^ 2 →
                      ∀
                       (R0 :
                        C145.ActualResponse.Input T →
                         C145.ActualResponse.Path m T)
                       (R1 :
                        C145.ActualResponse.Input T →
                         C145.ActualResponse.Path n T),
                       C145.GraphSpectralRealization.IsGraphResponse hT μ W0 b0
                         R0 →
                        C145.GraphSpectralRealization.IsGraphResponse hT μ W1 b1
                          R1 →
                         ContDiffAt ℝ 2 R0 0 →
                          ContDiffAt ℝ 2 R1 0 →
                           (∀ (g : ℝ → ℝ)
                             (hg :
                              C145.ObservedKernelRecovery.SmoothTemporalTest
                               T g),
                             C145.ActualResponse.rawFirst b0 R0
                               (C145.ActualResponse.restrictInput T g
                                (ContDiff.continuous hg.left))
                               (C145.ActualResponse.endTime T hT) =
                              C145.ActualResponse.rawFirst b1 R1
                               (C145.ActualResponse.restrictInput T g
                                (ContDiff.continuous hg.left))
                               (C145.ActualResponse.endTime T hT)) →
                            (∀ (g h : ℝ → ℝ)
                              (hg :
                               C145.ObservedKernelRecovery.SmoothTemporalTest
                                T g)
                              (hh :
                               C145.ObservedKernelRecovery.SmoothTemporalTest
                                T h),
                              C145.ActualResponse.rawMixed b0 R0
                                (C145.ActualResponse.restrictInput T g
                                 (ContDiff.continuous hg.left))
                                (C145.ActualResponse.restrictInput T h
                                 (ContDiff.continuous hh.left))
                                (C145.ActualResponse.endTime T hT) =
                               C145.ActualResponse.rawMixed b1 R1
                                (C145.ActualResponse.restrictInput T g
                                 (ContDiff.continuous hg.left))
                                (C145.ActualResponse.restrictInput T h
                                 (ContDiff.continuous hh.left))
                                (C145.ActualResponse.endTime T hT)) →
                             ∃ (S0 :
                              C145.GraphSpectralRealization.OrientedRealization
                               μ W0 b0)
                              (S1 :
                              C145.GraphSpectralRealization.OrientedRealization
                               μ W1 b1)
                              (e : Fin (m + 1) ≃ Fin (n + 1)),
                              m = n ∧
                               (e : Fin (m + 1) → Fin (n + 1)) 0 = 0 ∧
                                (∀ (i : Fin (m + 1)),
                                  S1.rates
                                    ((e : Fin (m + 1) → Fin (n + 1))
                                     i) =
                                   S0.rates i) ∧
                                 (∀ (i : Fin (m + 1)),
                                   C145.Pulse.modalOverlap S1.Q b1
                                     ((e :
                                       Fin (m + 1) → Fin (n + 1))
                                      i) =
                                    C145.Pulse.modalOverlap S0.Q b0
                                     i) ∧
                                  S0.c = S1.c ∧
                                   Eq (α := ℝ)
                                     (∑ v : Fin (m + 1), b0 v)
                                     (∑ v : Fin (n + 1), b1 v) ∧
                                    ∃ (π :
                                     Fin (m + 1) ≃ Fin (n + 1)),
                                     (∀ (v i : Fin (m + 1)),
                                       S1.Q
                                         ((π :
                                           Fin (m + 1) →
                                            Fin (n + 1))
                                          v)
                                         ((e :
                                           Fin (m + 1) →
                                            Fin (n + 1))
                                          i) =
                                        S0.Q v i) ∧
                                      (∀ (v u : Fin (m + 1)),
                                        C145.GraphSpectralRealization.generator
                                          μ W1
                                          ((π :
                                            Fin (m + 1) →
                                             Fin (n + 1))
                                           v)
                                          ((π :
                                            Fin (m + 1) →
                                             Fin (n + 1))
                                           u) =
                                         C145.GraphSpectralRealization.generator
                                          μ W0 v u) ∧
                                       (∀ (v : Fin (m + 1)),
                                         b1
                                           ((π :
                                             Fin (m + 1) →
                                              Fin (n + 1))
                                            v) =
                                          b0 v) ∧
                                        ∀ (v u : Fin (m + 1)),
                                         C145.WeightedGraph.laplacian
                                           W1
                                           ((π :
                                             Fin (m + 1) →
                                              Fin (n + 1))
                                            v)
                                           ((π :
                                             Fin (m + 1) →
                                              Fin (n + 1))
                                            u) =
                                          C145.WeightedGraph.laplacian
                                           W0 v u :=
  _root_.C145DRE8.ordinary_C2_jets_determine_theoremC_graph

public theorem problem_physical_slice_rigidity.{u_1, u_2} :
    ∀ {ι : Type u_1} [Fintype ι] [DecidableEq ι] {ρ : Type u_2}
      [Fintype ρ] (Q : Matrix ι ι ℝ),
      Q.transpose * Q = 1 →
        (∀ (i : ι), ∑ v : ι, Q i v = 1) →
          ∀ (h : ρ → ι → ℝ) (δ : ℝ),
            (∀ (j k : ι), j ≠ k → δ ^ 2 ≤ C145DRE8.signatureSq h j k) →
             δ ^ 2 * C145DRE8.tensorSq (C145DRE8.physicalDifference Q) ≤
              ((↑(Fintype.card ι) : ℝ) + 2) *
               C145DRE8.sliceSq (C145DRE8.physicalDifference Q) h :=
  _root_.C145DRE8.physical_slice_rigidity

public theorem problem_ker_physicalGridMap :
    ∀ {n : ℕ} (a rates : Fin (n + 1) → ℝ),
      (∀ (i : Fin (n + 1)), 0 < rates i) →
        ∀ (sNodes tNodes : Fin (2 * (n + 1) - 1) → ℝ),
          Function.Injective sNodes →
            Function.Injective tNodes →
             (∀ (i : Fin (2 * (n + 1) - 1)), 0 < sNodes i) →
              (∀ (i : Fin (2 * (n + 1) - 1)), 0 < tNodes i) →
               (C145DRE8.physicalGridMap a rates sNodes tNodes).ker =
                C145DRE8.physicalH2Kernel a rates :=
  _root_.C145DRE8.ker_physicalGridMap

public theorem problem_paper_fixed_calibration_stability.{u_1} :
    ∀ {n : ℕ} {ρ : Type u_1} [Fintype ρ],
      3 ≤ n + 1 →
        ∀ (U V : Fin (n + 1) → Fin (n + 1) → ℝ) (c : ℝ),
          C145PhysicalFrame.ColumnOrthonormal U →
            C145PhysicalFrame.ColumnOrthonormal V →
             (∀ (v : Fin (n + 1)), U v 0 = c) →
              (∀ (v : Fin (n + 1)), V v 0 = c) →
               ∀ (b b' rates : Fin (n + 1) → ℝ),
                (∀ (i : Fin (n + 1)), 0 < C145.Pulse.modalOverlap U b i) →
                 C145.Pulse.modalOverlap V b' = C145.Pulse.modalOverlap U b →
                  (∀ (i : Fin (n + 1)), 0 < rates i) →
                   ∀ (sNodes tNodes : Fin (2 * (n + 1) - 1) → ℝ),
                    Function.Injective sNodes →
                     Function.Injective tNodes →
                      (∀ (i : Fin (2 * (n + 1) - 1)), 0 < sNodes i) →
                       (∀ (i : Fin (2 * (n + 1) - 1)), 0 < tNodes i) →
                        ∀ (h : ρ → Fin (n + 1) → ℝ) (delta beta : ℝ),
                         0 < delta →
                          0 ≤ beta →
                           (∀ (j k : Fin (n + 1)),
                             j ≠ k →
                              delta ^ 2 ≤ C145DRE8.signatureSq h j k) →
                            √((↑(n + 1) : ℝ) + 2) * beta / delta < 1 →
                             (∀
                               k ∈
                                C145DRE8.physicalH2Kernel
                                 (C145.Pulse.modalOverlap U b) rates,
                               Norm.norm.{u_1} (E :=
                                 EuclideanSpace ℝ
                                  (ρ × Fin (n + 1) × Fin (n + 1)))
                                 ((C145DRE8.physicalSliceBundle
                                     fun (r : ρ) ↦
                                     C145.Pulse.modalOverlap U
                                      (h r) :
                                    ↥(C145DRE8.physicalDifferenceSpace
                                       n) →
                                     EuclideanSpace ℝ
                                      (ρ ×
                                       Fin (n + 1) ×
                                        Fin (n + 1)))
                                   k :
                                  EuclideanSpace ℝ
                                   (ρ × Fin (n + 1) × Fin (n + 1))) ≤
                                beta * ‖k‖) →
                              ∃ (sigma : ℝ) (u :
                               ↥(C145DRE8.physicalH2Kernel
                                  (C145.Pulse.modalOverlap U b)
                                  rates)ᗮ),
                               0 < sigma ∧
                                ‖u‖ = 1 ∧
                                 Norm.norm (E :=
                                    EuclideanSpace ℝ
                                     (Fin (2 * (n + 1) - 1) ×
                                      Fin (2 * (n + 1) - 1)))
                                    ((C145DRE8.physicalGridMap
                                        (C145.Pulse.modalOverlap
                                         U b)
                                        rates sNodes tNodes :
                                       ↥(C145DRE8.physicalDifferenceSpace
                                          n) →
                                        EuclideanSpace ℝ
                                         (Fin
                                           (2 * (n + 1) -
                                            1) ×
                                          Fin
                                           (2 * (n + 1) -
                                            1)))
                                      (↑u :
                                       ↥(C145DRE8.physicalDifferenceSpace
                                         n)) :
                                     EuclideanSpace ℝ
                                      (Fin (2 * (n + 1) - 1) ×
                                       Fin (2 * (n + 1) - 1))) =
                                   sigma ∧
                                  (∀
                                    (v :
                                     ↥(C145DRE8.physicalH2Kernel
                                        (C145.Pulse.modalOverlap
                                         U b)
                                        rates)ᗮ),
                                    ‖v‖ = 1 →
                                     sigma ≤
                                      Norm.norm (E :=
                                       EuclideanSpace ℝ
                                        (Fin (2 * (n + 1) - 1) ×
                                         Fin
                                          (2 * (n + 1) - 1)))
                                       ((C145DRE8.physicalGridMap
                                           (C145.Pulse.modalOverlap
                                            U b)
                                           rates sNodes
                                           tNodes :
                                          ↥(C145DRE8.physicalDifferenceSpace
                                             n) →
                                           EuclideanSpace ℝ
                                            (Fin
                                              (2 *
                                                (n +
                                                 1) -
                                               1) ×
                                             Fin
                                              (2 *
                                                (n +
                                                 1) -
                                               1)))
                                         (↑v :
                                          ↥(C145DRE8.physicalDifferenceSpace
                                            n)) :
                                        EuclideanSpace ℝ
                                         (Fin
                                           (2 * (n + 1) -
                                            1) ×
                                          Fin
                                           (2 * (n + 1) -
                                            1)))) ∧
                                   (∀
                                     r ∈
                                      (C145DRE8.physicalH2Kernel
                                        (C145.Pulse.modalOverlap
                                         U b)
                                        rates)ᗮ,
                                     sigma * ‖r‖ ≤
                                      Norm.norm (E :=
                                       EuclideanSpace ℝ
                                        (Fin (2 * (n + 1) - 1) ×
                                         Fin
                                          (2 * (n + 1) - 1)))
                                       ((C145DRE8.physicalGridMap
                                           (C145.Pulse.modalOverlap
                                            U b)
                                           rates sNodes
                                           tNodes :
                                          ↥(C145DRE8.physicalDifferenceSpace
                                             n) →
                                           EuclideanSpace ℝ
                                            (Fin
                                              (2 *
                                                (n +
                                                 1) -
                                               1) ×
                                             Fin
                                              (2 *
                                                (n +
                                                 1) -
                                               1)))
                                         r :
                                        EuclideanSpace ℝ
                                         (Fin
                                           (2 * (n + 1) -
                                            1) ×
                                          Fin
                                           (2 * (n + 1) -
                                            1)))) ∧
                                    √(C145DRE8.tensorSq
                                       (C145PhysicalFrame.C V -
                                        C145PhysicalFrame.C
                                         U)) ≤
                                     √((↑(n + 1) : ℝ) + 2) *
                                        C145DRE8.signatureNorm
                                         h /
                                       (delta *
                                         (1 -
                                          √((↑(n + 1) : ℝ) +
                                              2) *
                                            beta /
                                           delta) *
                                        sigma) *
                                      ‖C145DRE8.paperH2SampleDifference
                                        U V b b' rates sNodes
                                        tNodes‖ :=
  _root_.C145DRE8.paper_fixed_calibration_stability

public theorem problem_rootedSourceIdentification :
    ∀ {m n : ℕ} {T : ℝ} (hT : 0 < T) (μ : ℝ),
      0 < μ →
        ∀ (W0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (W1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs0 : W0.IsSymm) (hs1 : W1.IsSymm),
          (∀ (v u : Fin (m + 1)), 0 ≤ W0 v u) →
            (∀ (v u : Fin (n + 1)), 0 ≤ W1 v u) →
             (C145.WeightedGraph.supportGraph W0 hs0).Connected →
              (C145.WeightedGraph.supportGraph W1 hs1).Connected →
               ∀ (b0 : C145.ActualResponse.State m) (b1 : C145.ActualResponse.State n),
                C145.CyclicSpectral.KrylovCyclic
                  (C145.GraphSpectralRealization.generator μ W0) b0 →
                 C145.CyclicSpectral.KrylovCyclic
                   (C145.GraphSpectralRealization.generator μ W1) b1 →
                  m ≤ 5 →
                   ∀ (σ : ℝ),
                    σ = 1 ∨ σ = -1 →
                     ∀ (r : Fin (m + 1)),
                      (∀ (v : Fin (m + 1)), b0 v = if v = r then σ else 0) →
                       ∑ v : Fin (n + 1), b1 v ^ 2 = 1 →
                        (∃ (R0 :
                          C145.ActualResponse.Input T →
                           C145.ActualResponse.Path m T),
                          C145.GraphSpectralRealization.IsGraphResponse hT μ
                            W0 b0 R0 ∧
                           ContDiffAt ℝ 2 R0 0) ∧
                         (∃ (R1 :
                           C145.ActualResponse.Input T →
                            C145.ActualResponse.Path n T),
                           C145.GraphSpectralRealization.IsGraphResponse hT μ
                             W1 b1 R1 ∧
                            ContDiffAt ℝ 2 R1 0) ∧
                          ∀
                           (R0 :
                            C145.ActualResponse.Input T →
                             C145.ActualResponse.Path m T)
                           (R1 :
                            C145.ActualResponse.Input T →
                             C145.ActualResponse.Path n T),
                           C145.GraphSpectralRealization.IsGraphResponse hT μ
                             W0 b0 R0 →
                            C145.GraphSpectralRealization.IsGraphResponse hT
                              μ W1 b1 R1 →
                             ContDiffAt ℝ 2 R0 0 →
                              ContDiffAt ℝ 2 R1 0 →
                               C145.PaperActualResponse.TerminalJetsAgree
                                 hT b0 R0 b1 R1 →
                                m = n ∧
                                 ∃ (π : Fin (m + 1) ≃ Fin (n + 1)),
                                  (∀ (v u : Fin (m + 1)),
                                    C145.GraphSpectralRealization.generator
                                      μ W1
                                      ((π :
                                        Fin (m + 1) →
                                         Fin (n + 1))
                                       v)
                                      ((π :
                                        Fin (m + 1) →
                                         Fin (n + 1))
                                       u) =
                                     C145.GraphSpectralRealization.generator
                                      μ W0 v u) ∧
                                   (∀ (v : Fin (m + 1)),
                                     b1
                                       ((π :
                                         Fin (m + 1) →
                                          Fin (n + 1))
                                        v) =
                                      b0 v) ∧
                                    ∀ (v u : Fin (m + 1)),
                                     C145.WeightedGraph.laplacian
                                       W1
                                       ((π :
                                         Fin (m + 1) →
                                          Fin (n + 1))
                                        v)
                                       ((π :
                                         Fin (m + 1) →
                                          Fin (n + 1))
                                        u) =
                                      C145.WeightedGraph.laplacian
                                       W0 v u :=
  _root_.C145.RootedSix.rootedSourceIdentification
