/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KPZDirectedLandscape
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Filter MeasureTheory ProbabilityTheory Set
open KPZDirectedLandscape KPZDirectedLandscape.Airy KPZDirectedLandscape.KPZFixedPoint
open KPZIdentification PathLaws.DL.Draft

open scoped ENNReal NNReal Topology

public theorem problem_law_identification :
    ∀ (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)),
      IsDirectedLandscapeLaw P → ∀ μ : FieldLaw, IsDLLaw μ ↔ μ = dovFieldLaw P :=
  _root_.KPZIdentification.isDLLaw_iff_eq_dovFieldLaw

public theorem problem_geodesic :
    ∀ {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)},
      IsDirectedLandscapeLaw P → ∀ (x y : ℝ) {s t : ℝ} (hst : s < t),
      ∀ᵐ K ∂(dovFieldLaw P : Measure KPZDirectedLandscape.Field), ∃ π : ℝ → ℝ,
        ContinuousOn π (Icc s t) ∧ π s = x ∧ π t = y ∧
          ∀ (r : ℝ) (hr : r ∈ Ioo s t) (z : ℝ),
            fieldAt K s t hst x y = fieldAt K s r hr.1 x z + fieldAt K r t hr.2 z y ↔ z = π r :=
  _root_.KPZIdentification.Geodesics.ae_exists_unique_geodesic

public theorem problem_airy_sheet :
    ∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ ∧
      (∀ τ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet τ → τ = σ) ∧
      ∃ π : ProbabilityMeasure AirySheetCouplingSpace,
        π.map Prod.fst = σ ∧
        (∀ n, (∀ i : Fin (n + 1),
          PathLaws.IsTwoSidedBrownianReal (fun w => w.2 n i) π.toMeasure) ∧
          iIndepFun (fun (i : Fin (n + 1)) w => w.2 n i) π.toMeasure) ∧
        (∀ᵐ w ∂π.toMeasure, ∀ n,
          airySheetCouplingIdentity (w.2 n) w.1 (PathLaws.DL.preliminaryAirySheet (w.2 n) - w.1)) ∧
        AirySheetErrorsAsymptoticallySmall π.toMeasure
          (fun n w => PathLaws.DL.preliminaryAirySheet (w.2 n) - w.1) :=
  _root_.PathLaws.DL.Draft.airySheet_exists_unique_and_coupling

public theorem problem_airy_sheet_composition :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : ProbabilityMeasure Ω) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)),
      IsAirySheet σ → ∀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
      (S T : Ω → C(ℝ × ℝ, ℝ)), Measurable S → Measurable T →
      μ.toMeasure.map S = airySheetLawOfScale σ s hs →
      μ.toMeasure.map T = airySheetLawOfScale σ t ht →
      IndepFun S T μ.toMeasure →
      ∃ (r : ℝ) (hr : 0 < r), r ^ 3 = s ^ 3 + t ^ 3 ∧
        ∃ Q : Ω → C(ℝ × ℝ, ℝ), Measurable Q ∧
          μ.toMeasure.map Q = airySheetLawOfScale σ r hr ∧
          ∀ᵐ ω ∂μ.toMeasure, IsAirySheetMetricComposition (S ω) (T ω) (Q ω) :=
  _root_.PathLaws.DL.Draft.airySheet_metricComposition

public theorem problem_directed_landscape :
    ∃! P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P :=
  _root_.PathLaws.DL.Draft.directedLandscape_exists_unique

public theorem problem_finite_wedge :
    ∀ {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive) (ξ : Fin m → ℝ)
      (hξ : StrictMono ξ) (b : Fin m → ℝ),
      Tendsto (fun ε : TASEP.Positive =>
        TASEP.packedCdf (packedWedge h) ε r (fun i => ξ i - h.sites.max' h.nonempty) b)
        positiveAtZero (𝓝 (mqrCdf h r ξ hξ b)) :=
  _root_.KPZDirectedLandscape.KPZFixedPoint.tendsto_packedCdf_mqrCdf

public theorem problem_tracy_widom :
    ∀ (r : Ioi (0 : ℝ)) (b : ℝ),
      mqrCdf zeroWedge r (fun _ : Fin 1 => 0) strictMono_zeroObservation (fun _ => b) =
        tracyWidomGUE (b * r.val ^ (-(1 / 3) : ℝ)) :=
  _root_.KPZDirectedLandscape.Airy.mqrCdf_zeroWedge_eq_tracyWidomGUE
