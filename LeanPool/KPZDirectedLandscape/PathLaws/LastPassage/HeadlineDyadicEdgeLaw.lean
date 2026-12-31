/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCompactEdgeRandomConstant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMetricLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualOnePointTail

/-! # Headline dyadic edge law -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `L:mod-sk` and `P:mod-land`, conditional on
`airySheet_actual_metric_law` (DL-PROVE-DOV-SHEET-ACTUAL-METRIC-LAW),
`airy_actual_gaussian_increment_tail` (DL-PROVE-HL-GAUSSIAN),
`airySheet_actual_symmetries` (DL-PROVE-HL-SYMMETRIES), and
`airySheet_actual_seam_excess_tail` (DL-PROVE-HL-SEAM-EXCESS). -/
theorem airySheet_actual_dyadic_edge_bounds_of_deps
    (h_airySheet_actual_metric_law :
      ∀ (L : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 L) →
      ∀ (σ : ProbabilityMeasure Sheet), IsAirySheetLaw L σ →
      IsDyadicSheetCompositionLaw σ ∧
      ∀ (a b : ℝ), 0 < a → 0 < b →
        let μ := (σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b))
        μ.map airySheetRealSeamComposition = σ.toMeasure.map (scaleField (a + b)) ∧
        ∀ᵐ q ∂μ,
          (∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
            ∃ w ∈ Icc (-(N : ℝ)) (N : ℝ),
              airySheetRealSeamComposition q p = q.1 (p.1, w) + q.2 (w, p.2)) ∧
          (∀ x y v : ℝ, q.1 (x, v) + q.2 (v, y) ≤ airySheetRealSeamComposition q (x, y)) ∧
          ∃ left right : ℝ × ℝ → ℝ, Monotone left ∧ Monotone right ∧ ∀ p,
            IsLeast (sheetSeamMaximizers q.1 q.2 p) (left p) ∧
            IsGreatest (sheetSeamMaximizers q.1 q.2 p) (right p))
    (h_airy_actual_gaussian_increment_tail :
      ∀ (L : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 L) →
      ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
        L.toMeasure.real {F | m * Real.sqrt s <
          |(F 0 t + t^2) - (F 0 (t+s) + (t+s)^2)|} ≤
          c * Real.exp (-a * m^2))
    (h_airySheet_actual_symmetries :
      ∀ (L : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 L) →
      ∀ (σ : ProbabilityMeasure Sheet), IsAirySheetLaw L σ →
      (∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure) ∧
      σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (h_airySheet_actual_seam_excess_tail :
      ∀ (L : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 L) →
      ∀ (σ : ProbabilityMeasure Sheet), IsAirySheetLaw L σ →
      ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
        ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
          let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
            (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
          (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
          ∀ m : ℝ, 0 < m →
            ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
              airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
              c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B : CompactModulusDyadicBox,
    ∃ (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b ∧
      ∃ A : DyadicLandscape → ℝ, Measurable A ∧ (∀ f, 0 ≤ A f) ∧
        (∀ᵐ f ∂P.toMeasure, ∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n),
          compactEdgeIncrement B K hK i n e f ≤
            A f * (compactEdgeMesh B K i e.val.1 n) ^
              (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
              ((n : ℝ) + 1) ^
                (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2))) ∧
        ∀ m : ℝ, 0 < m → P.toMeasure.real {f | m < A f} ≤
          C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2)) := by
  -- The ordered rectangle limit identifies the unit one-point tail at the supplied line law.
  obtain ⟨L', hL', _, hrect⟩ := rescaledMelon_actual_ordered_padded_path_limit paddedLaw (fun _
    => rfl)
  have hLL' : L = L' := tendsto_nhds_unique hL hL'
  subst L'
  obtain ⟨C, d, hC, hd, htail⟩ := airySheet_absolute_tail L hrect σ hσ
  have hunit : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
    refine ⟨2 * C, d, by positivity, hd, ?_⟩
    intro m hm
    simpa using htail 0 0 m hm
  -- The general edge theorem uses the same supplied dyadic law and its common witnesses.
  exact compactEdge_random_constant L σ hσ (h_airySheet_actual_metric_law L hL σ hσ).1
    hσ.1 (h_airySheet_actual_symmetries L hL σ hσ).1
    (h_airySheet_actual_symmetries L hL σ hσ).2
    (h_airy_actual_gaussian_increment_tail L hL) hunit
    (h_airySheet_actual_seam_excess_tail L hL σ hσ) P hP

end PathLaws.DL
