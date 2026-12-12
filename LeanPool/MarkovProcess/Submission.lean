/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MarkovProcess.MarkovProcess.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_existsUnique_continuousProcess.{u_1} :
    ∀ {alpha : Type u_1} [MetricSpace alpha] [CompleteSpace alpha]
      [MeasurableSpace alpha] [BorelSpace alpha]
      [SecondCountableTopology alpha] [Nonempty alpha]
      (P : MarkovProcess.SubMarkovKernelSemigroup alpha),
      P.IsConservative →
        ∀ [LocallyCompactSpace alpha],
          P.IsFellerKernelSemigroup →
            ∀ {p q : ℝ} {M : NNReal},
              P.HasKolmogorovMoments p q M →
                ∃! Q : ProbabilityTheory.Kernel alpha (MarkovProcess.ContinuousPath alpha),
                  ProbabilityTheory.IsMarkovKernel Q ∧
                    ∀ (I : Finset NNReal),
                      Q.map (MarkovProcess.ContinuousPath.finsetEvaluation I) =
                        P.finiteSetKernel I :=
  _root_.MarkovProcess.existsUnique_continuousProcess
