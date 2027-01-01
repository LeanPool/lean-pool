/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicEdgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetSeamExcessWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineAiryGaussianIncrement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMetricLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualOnePointTail

/-! # Headline dyadic edge law wired -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `L:mod-sk` and `P:mod-land`: apply `airySheet_actual_dyadic_edge_bounds_of_deps` to the
actual sheet laws. -/
theorem airySheet_actual_dyadic_edge_bounds
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P) :
    (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B : CompactModulusDyadicBox,
    ∃ (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b ∧
      ∃ A : DyadicLandscape → ℝ, Measurable A ∧ (∀ f, 0 ≤ A f) ∧
        (∀ᵐ f ∂(P).toMeasure, (∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily (B) (K) i n),
    compactEdgeIncrement (B) (K) (hK) i n e (f) ≤
      (A (f)) * (compactEdgeMesh (B) (K) i e.val.1 n) ^
        (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
        ((n : ℝ) + 1) ^
          (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2)))) ∧
        ∀ m : ℝ, 0 < m → (P).toMeasure.real {f | m < A f} ≤
          C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2))) := by
  exact airySheet_actual_dyadic_edge_bounds_of_deps
    (airySheet_actual_metric_law_of_deps airySheet_actual_exists_and_tendsto)
    airy_actual_gaussian_increment_tail
    (airySheet_actual_symmetries_of_deps airySheet_brownian_environment_exists
      airySheet_actual_exists_and_tendsto) airySheet_actual_seam_excess_tail L hL σ hσ P hP

end PathLaws.DL
