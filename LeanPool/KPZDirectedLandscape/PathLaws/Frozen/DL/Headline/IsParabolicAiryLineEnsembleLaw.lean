/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior

/-! # Is parabolic airy line ensemble law -/

@[expose] public section

open Filter MeasureTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL.Draft

/-- The parabolic Airy line ensemble law defined through finite rescaled Brownian ensembles. -/
def IsParabolicAiryLineEnsembleLaw (P : ProbabilityMeasure LineEnsemble) : Prop :=
  ∃ Q : ℕ → ProbabilityMeasure LineEnsemble,
    (∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) ∧
    Tendsto Q atTop (𝓝 P)

end PathLaws.DL.Draft

end
