/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetErrorsAsymptoticallySmall
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetLawOfScale
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheetMetricComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicClippedMeshChaining
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualOnePointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySeamExcessTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitative
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMetricLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumCompactModulusScalar
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCompactEdgeRandomConstant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCoreUniformContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeGlobalParabolicBound
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawFromDyadicExtension
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeExistence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetIdentification
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumZeroDecayUniformBox
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopLongIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ObservationTrajectoryLift

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicEdgeLawWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicExtensionWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineLandscapeZeroDecayWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineLandscapeDistantSeam

import Mathlib.Tactic

/-! # Directed landscape exists unique -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory
open PathLaws PathLaws.BrownianBridgeGibbs PathLaws.DL PathLaws.DL.Draft

noncomputable section

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}
local notation "Field" => C(X, ℝ)
local notation "δ[" p "]" => (p.1 3 - p.1 2)
local notation "Center[" g "," p "]" => (g p + (p.1 0 - p.1 1)^2 / δ[p])

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

local notation "Trajectory[" w "]" =>
  (fun j : ℕ => Nat.casesOn j w.1 (fun n => preliminaryAirySheet (w.2 n)))

namespace PathLaws.DL

/-- DOV `L:landscape-S` and `T:landscape-r4`, assuming the environment
from DL-PROVE-HL-ENV, actual existence and metric law from
DL-PROVE-DOV-SHEET-ACTUAL-EXISTENCE-QUANTITATIVE and
DL-PROVE-DOV-SHEET-ACTUAL-METRIC-LAW (the settled DOV-chain interface),
edge bounds from DL-PROVE-HL-EDGE-LAW, extension from DL-PROVE-HL-DYADIC-EXTENSION,
zero decay from DL-PROVE-HL-ZERO-DECAY, and distant seam from DL-PROVE-HL-DISTANT-SEAM. -/
theorem directedLandscape_exists_unique_provider_of_deps
    (h_airySheet_brownian_environment_exists : ∃ β : ProbabilityMeasure SheetBrownianEnvironment,
      (∀ j : ℤ, IsTwoSidedBrownianReal
        (fun B : SheetBrownianEnvironment => B j) β.toMeasure) ∧
      iIndepFun (fun (j : ℤ) (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (h_airySheet_actual_exists_and_tendsto :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment),
      (∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure) →
      iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure →
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
        ∃ σ : ProbabilityMeasure Sheet, IsAirySheetLaw P σ ∧
          (∀ τ : ProbabilityMeasure Sheet, IsAirySheetLaw P τ → τ = σ) ∧
          Tendsto (fun n : ℕ => ProbabilityMeasure.map β
            (fun B => preliminaryAirySheet (sheetBrownianRows n B))) atTop (𝓝 σ))
    (h_airySheet_actual_metric_law : ∀ (P : ProbabilityMeasure LineEnsemble)
    (_hP : Tendsto paddedLaw atTop (𝓝 P)) (σ : ProbabilityMeasure Sheet)
    (_hσ : IsAirySheetLaw P σ),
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
    (h_airySheet_actual_dyadic_edge_bounds : ∀ (L : ProbabilityMeasure LineEnsemble) (_hL : Tendsto
      paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (_hσ : IsAirySheetLaw L σ)
    (P : ProbabilityMeasure DyadicLandscape) (_hP : IsDyadicLandscapeLaw σ P),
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
          C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2))))
    (h_exists_continuumDyadicExtension_of_edge_bounds : ∀ (P : ProbabilityMeasure DyadicLandscape)
      (_hEdges : (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B : CompactModulusDyadicBox,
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
          C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2)))),
    ∃ G : DyadicLandscape → Field, Measurable G ∧
      ∀ᵐ f ∂P.toMeasure, (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val I.val.2.val
          I.property (G f)
        = (f) I))
    (h_continuumDyadicExtension_zero_decay : ∀ (L : ProbabilityMeasure LineEnsemble) (_hL : Tendsto
      paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (_hσ : IsAirySheetLaw L σ)
    (P : ProbabilityMeasure DyadicLandscape) (_hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → Field) (_hG : Measurable G)
    (_hAgree : ∀ᵐ f ∂P.toMeasure, (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val
        I.val.2.val I.property
      (G f) = (f) I)) (_hEdges : (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B : CompactModulusDyadicBox,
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
          C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2)))),
    (∃ A a : ℝ, 0 < A ∧ 0 < a ∧
    ∀ b : ℝ, 2 ≤ b → ∃ H : Field → ℝ, Measurable H ∧ (∀ g, 0 ≤ H g) ∧
      (∀ m : ℝ, 0 < m → ((P.map G)).toMeasure.real {g | m < H g} ≤
        A * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
      (∀ᵐ g ∂((P.map G)).toMeasure, ∀ p : X, ‖p.val‖ ≤ b →
        |Center[g,p]| ≤ H g * δ[p] ^ ((1 : ℝ) / 3) *
          (Real.log (4 * b / δ[p])) ^ ((4 : ℝ) / 3))))
    (h_continuumLandscape_ae_distant_seam_of_box : ∀ (ν : ProbabilityMeasure Field) (_hbox : (∃ A a
      : ℝ, 0 < A ∧ 0 < a ∧
    ∀ b : ℝ, 2 ≤ b → ∃ H : Field → ℝ, Measurable H ∧ (∀ g, 0 ≤ H g) ∧
      (∀ m : ℝ, 0 < m → (ν).toMeasure.real {g | m < H g} ≤
        A * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
      (∀ᵐ g ∂(ν).toMeasure, ∀ p : X, ‖p.val‖ ≤ b →
        |Center[g,p]| ≤ H g * δ[p] ^ ((1 : ℝ) / 3) *
          (Real.log (4 * b / δ[p])) ^ ((4 : ℝ) / 3)))),
    ∀ᵐ g ∂ν.toMeasure, ∀ (R a b A : ℝ), ∃ Z : ℝ,
      ∀ (x z t u : ℝ), |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b →
      ∀ htu : t < u, g ⟨![x,z,t,u],htu⟩ ≤ A ∧ g ⟨![z,x,t,u],htu⟩ ≤ A)
    : ∃! P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P := by
  obtain ⟨β, hB, hind⟩ := h_airySheet_brownian_environment_exists
  -- Construct the actual sheet from the Brownian environment and its coupling.
  obtain ⟨L, hL, _⟩ := rescaledMelon_actual_padded_path_limit paddedLaw (fun _ => rfl)
  obtain ⟨σ, hσ, _, _⟩ := h_airySheet_actual_exists_and_tendsto β hB hind L hL
  -- The projective dyadic law and every subsequent bound use this same sheet.
  have hc := (h_airySheet_actual_metric_law L hL σ hσ).1
  obtain ⟨P, hP, _⟩ := existsUnique_dyadicLandscapeLaw σ hc
  have he := h_airySheet_actual_dyadic_edge_bounds L hL σ hσ P hP
  obtain ⟨G, hG, hAgree⟩ := h_exists_continuumDyadicExtension_of_edge_bounds P he
  have hbox := h_continuumDyadicExtension_zero_decay L hL σ hσ P hP G hG hAgree he
  have hdecay := h_continuumLandscape_ae_distant_seam_of_box (P.map G) hbox
  have hlaw := (continuumLandscapeLaw_of_dyadicExtension σ P hP G hG hAgree hdecay).1
  refine ⟨P.map G, ⟨σ, (isAirySheet_iff_actual L hL σ).2 hσ, hlaw⟩, ?_⟩
  -- Sheet uniqueness identifies the competitor before path-law uniqueness.
  intro Q ⟨τ, hτ, hQ⟩
  have hτσ : τ = σ := airySheetLaw_unique paddedLaw (fun _ => rfl) L hL τ σ
    ((isAirySheet_iff_actual L hL τ).1 hτ) hσ
  subst τ
  exact continuumLandscapeLawInterface_unique σ Q (P.map G) hQ hlaw

/-- DOV `L:landscape-S` and `T:landscape-r4`: apply
`directedLandscape_exists_unique_provider_of_deps` to the actual sheet and extension laws. -/
theorem directedLandscape_exists_unique_provider :
    ∃! P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P := by
  exact directedLandscape_exists_unique_provider_of_deps
    airySheet_brownian_environment_exists airySheet_actual_exists_and_tendsto
    (airySheet_actual_metric_law_of_deps airySheet_actual_exists_and_tendsto)
    airySheet_actual_dyadic_edge_bounds exists_continuumDyadicExtension_of_edge_bounds
    continuumDyadicExtension_zero_decay continuumLandscape_ae_distant_seam_of_box

end PathLaws.DL

end
