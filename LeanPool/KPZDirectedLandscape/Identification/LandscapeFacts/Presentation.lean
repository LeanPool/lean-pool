/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AirySheetInputs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicProjectiveFamily
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMetricLaw
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitativeWired
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeExistence
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicEdgeLawWired
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicExtensionWired
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineLandscapeZeroDecayWired
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineLandscapeDistantSeam
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawFromDyadicExtension

/-! # Every directed-landscape law is the continuous extension of the dyadic landscape

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.3 and the paragraph after Lemma 10.4: the
dyadic landscape (conditions I–III on dyadic times) has a unique continuous extension to `R⁴↑`,
and by uniqueness (DOV Theorem 10.9, `continuumLandscapeLawInterface_unique`) this extension is
the directed landscape. For a law `P` with `IsDirectedLandscapeLaw P` we record the dyadic law
`Pd`, its measurable extension `G` with `P = Pd.map G`, and the uniform box bounds of DOV
Proposition 10.6 / `P:zero-decay` for `P`. These are the inputs of the shape theorem and the
two-point tails. -/

public section

open Filter MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- DOV Lemma 10.3 and Theorem 10.9: a directed-landscape law is the pushforward of the dyadic
landscape law of its Airy sheet under a measurable extension that agrees with every dyadic slab. -/
theorem exists_dyadicPresentation {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∃ (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (L : ProbabilityMeasure LineEnsemble)
      (Pd : ProbabilityMeasure DyadicLandscape)
      (G : DyadicLandscape → C(DirectedLandscapeDomain, ℝ)),
      Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 L) ∧
      IsAirySheet σ ∧ IsAirySheetLaw L σ ∧ IsDyadicSheetCompositionLaw σ ∧
      IsContinuumLandscapeLaw σ P ∧ IsDyadicLandscapeLaw σ Pd ∧ Measurable G ∧
      (∀ᵐ f ∂Pd.toMeasure, ∀ I : DyadicInterval,
        continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I) ∧
      P = Pd.map G := by
  obtain ⟨σ, hσ, hlaw⟩ := hP
  obtain ⟨L, _, hL, hσL⟩ := exists_lineEnsemble_of_isAirySheet hσ
  have hc := (airySheet_actual_metric_law_of_deps airySheet_actual_exists_and_tendsto
    L hL σ hσL).1
  obtain ⟨Pd, hPd, _⟩ := existsUnique_dyadicLandscapeLaw σ hc
  have he := airySheet_actual_dyadic_edge_bounds L hL σ hσL Pd hPd
  obtain ⟨G, hG, hAgree⟩ := exists_continuumDyadicExtension_of_edge_bounds Pd he
  have hbox := continuumDyadicExtension_zero_decay L hL σ hσL Pd hPd G hG hAgree he
  have hdecay := continuumLandscape_ae_distant_seam_of_box (Pd.map G) hbox
  have hlawG := (continuumLandscapeLaw_of_dyadicExtension σ Pd hPd G hG hAgree hdecay).1
  exact ⟨σ, L, Pd, G, hL, hσ, hσL, hc, hlaw, hPd, hG, hAgree,
    continuumLandscapeLawInterface_unique σ P (Pd.map G) hlaw hlawG⟩

/-- DOV Proposition 10.6 / `P:zero-decay` (uniform box bound): for every `b ≥ 2` there is a
random constant `H` with tail `A b¹² e^{-a m^{3/2}}` such that, almost surely, for all
`u = (x, s; y, t)` with `‖u‖ ≤ b`,
`|L(u) + (x - y)²/(t - s)| ≤ H (t - s)^{1/3} log^{4/3}(4b/(t - s))`. -/
theorem landscape_box_bound {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ b : ℝ, 2 ≤ b → ∃ H : C(DirectedLandscapeDomain, ℝ) → ℝ, Measurable H ∧
        (∀ g, 0 ≤ H g) ∧
        (∀ m : ℝ, 0 < m → P.toMeasure.real {g | m < H g} ≤
          A * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
        (∀ᵐ g ∂P.toMeasure, ∀ p : DirectedLandscapeDomain, ‖p.val‖ ≤ b →
          |g p + (p.val 0 - p.val 1) ^ 2 / (p.val 3 - p.val 2)| ≤
            H g * (p.val 3 - p.val 2) ^ ((1 : ℝ) / 3) *
              (Real.log (4 * b / (p.val 3 - p.val 2))) ^ ((4 : ℝ) / 3)) := by
  obtain ⟨σ, L, Pd, G, hL, _, hσL, _, _, hPd, hG, hAgree, rfl⟩ := exists_dyadicPresentation hP
  have he := airySheet_actual_dyadic_edge_bounds L hL σ hσL Pd hPd
  exact continuumDyadicExtension_zero_decay L hL σ hσL Pd hPd G hG hAgree he

end KPZIdentification.LandscapeFacts

end
