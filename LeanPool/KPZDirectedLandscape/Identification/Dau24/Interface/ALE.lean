/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsParabolicAiryLineEnsembleLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedRectangleReadout
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedPathLimit

/-! # DAU-ALE: the package hypotheses of a parabolic Airy line ensemble

The package's Airy-line-ensemble theorems (`melon_limit_topBlock_gibbs`, the DV tail and modulus
bounds) take as hypotheses, for a law `P` on `LineEnsemble`: the padded melon sequence `Q`
(`hpad`), the weak convergence `Q → P` (`hQ`), strict ordering of the lines a.s. (`hstrict`), and
the convergence of the ordered rectangle laws (`hrect`). All four follow from
`IsParabolicAiryLineEnsembleLaw P`: `hpad`, `hQ` by definition, `hrect` from
`orderedRectangleLaw_tendsto_of_padded_limit`, and `hstrict` from
`rescaledMelon_actual_ordered_padded_path_limit` and uniqueness of weak limits. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace KPZIdentification.Dau24.Interface

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs

/-- **DAU-ALE.** A parabolic Airy line-ensemble law satisfies the four package hypotheses
`hpad`, `hQ`, `hstrict`, `hrect`. -/
theorem ale_package_hyps {P : ProbabilityMeasure LineEnsemble}
    (hP : IsParabolicAiryLineEnsembleLaw P) :
    ∃ Q : ℕ → ProbabilityMeasure LineEnsemble,
      (∀ n, (Q n : Measure LineEnsemble) =
        (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
          (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0)) ∧
      Tendsto Q atTop (𝓝 P) ∧
      (∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ, StrictAnti (fun i : ℕ => L i t)) ∧
      ∀ (k q N : ℕ) (y : Fin k → ℝ), StrictMono y →
        ∀ (rank : Fin k → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw y rank hN) atTop
            (𝓝 (P.map (fun L (i : Fin (k * q)) =>
              L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                (y (finProdFinEquiv.symm i).1)))) := by
  obtain ⟨Q, hpad, hQ⟩ := hP
  obtain ⟨P', hP', hstrict', -⟩ := rescaledMelon_actual_ordered_padded_path_limit Q hpad
  have hPP : P = P' := tendsto_nhds_unique hQ hP'
  subst hPP
  exact ⟨Q, hpad, hQ, hstrict', fun k q N y _ rank hN =>
    orderedRectangleLaw_tendsto_of_padded_limit Q hpad P hQ y rank hN⟩

end KPZIdentification.Dau24.Interface

end
