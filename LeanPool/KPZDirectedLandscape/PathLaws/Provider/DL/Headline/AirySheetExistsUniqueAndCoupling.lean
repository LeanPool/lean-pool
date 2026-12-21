/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetErrorsAsymptoticallySmall
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitative
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineBrownianEnvironment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetPassageIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetIdentification
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetTrajectoryLift
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetErrorTransfer

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualCouplingWired

/-! # Airy sheet exists unique and coupling -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open PathLaws PathLaws.BrownianBridgeGibbs PathLaws.DL.Draft

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
local notation "Trajectory[" w "]" =>
  (fun j : ℕ => Nat.casesOn j w.1 (fun n => preliminaryAirySheet (w.2 n)))
local notation "preliminaryLaw(" law ")" => (fun n : ℕ =>
  ProbabilityMeasure.map law (fun B => preliminaryAirySheet (sheetBrownianRows n B)))

/-- DOV `P:uniq-sheet` and `T:airy-sheet`, the settled `DL-PROVE-DOV-SHEET-ACTUAL-COUPLING` interface
`airySheetLaw_of_preliminary_subseq` is the sole hypothesis; the five
headline producers are called directly. -/
theorem airySheet_exists_unique_and_coupling_of_deps
    (h_airySheetLaw_of_preliminary_subseq : ∀ (β : ProbabilityMeasure SheetBrownianEnvironment),
      (∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure) →
      iIndepFun (fun (j : ℤ) (B : SheetBrownianEnvironment) => B j) β.toMeasure →
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (σ : ProbabilityMeasure Sheet),
      Tendsto (fun n => preliminaryLaw(β) (φ n)) atTop (𝓝 σ) → IsAirySheetLaw P σ) :
    ∃ σ : ProbabilityMeasure Sheet, IsAirySheet σ ∧
      (∀ τ : ProbabilityMeasure Sheet, IsAirySheet τ → τ = σ) ∧
      ∃ π : ProbabilityMeasure AirySheetCouplingSpace,
        π.map Prod.fst = σ ∧
        (∀ n, (∀ i : Fin (n + 1),
          IsTwoSidedBrownianReal (fun w => w.2 n i) π.toMeasure) ∧
          iIndepFun (fun (i : Fin (n + 1)) w => w.2 n i) π.toMeasure) ∧
        (∀ᵐ w ∂π.toMeasure, ∀ n,
          airySheetCouplingIdentity (w.2 n) w.1 (preliminaryAirySheet (w.2 n) - w.1)) ∧
        AirySheetErrorsAsymptoticallySmall π.toMeasure
          (fun n w => preliminaryAirySheet (w.2 n) - w.1) := by
  classical
  -- Choose one environment and its quantitative limiting trajectory.
  obtain ⟨β, hB, hind⟩ := airySheet_brownian_environment_exists
  obtain ⟨P, σ, hP, hσ, huniq, _, ρ, hρ0, hρn, hρK⟩ :=
    airySheet_actual_exists_quantitative_of_deps β hB hind (h_airySheetLaw_of_preliminary_subseq β
      hB hind)
  obtain ⟨π, hπ, hπn⟩ := airySheet_lift_size_trajectory β ρ hρn
  refine ⟨σ, (isAirySheet_iff_actual P hP σ).2 hσ, ?_, π, ?_, ?_, ?_,
    airySheet_coupled_errors_of_trajectory π ρ hπ hρK⟩
  · intro τ hτ
    exact huniq τ ((isAirySheet_iff_actual P hP τ).1 hτ)
  · -- Read time zero from the same lifted trajectory.
    have hm : Measurable (fun (w : AirySheetCouplingSpace) (j : ℕ) =>
      Nat.casesOn (motive := fun _ => Sheet) j w.1 (fun n => preliminaryAirySheet (w.2 n))) := by
      apply Measurable.of_eval
      intro j
      cases j with
      | zero => exact measurable_fst
      | succ n =>
        exact continuous_preliminaryAirySheet.measurable.comp
          ((measurable_pi_apply n).comp measurable_snd)
    apply ProbabilityMeasure.toMeasure_injective
    have he := congrArg (fun μ : ProbabilityMeasure (ℕ → Sheet) => μ.map (fun u => u 0)) hπ
    have hh := congrArg ProbabilityMeasure.toMeasure (he.trans hρ0)
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply 0) hm,
      Function.comp_def] at hh
    exact hh
  · intro n
    -- Pull Brownian rows and independence through the common size marginal.
    have hinj : Function.Injective (fun i : Fin (n + 1) => -(i.val : ℤ)) := by
      intro i j hij
      apply Fin.ext
      exact_mod_cast (neg_injective hij)
    have hi := hind.precomp hinj
    have hmπ : Measurable (fun w : AirySheetCouplingSpace => w.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    have hmβ : Measurable (sheetBrownianRows n) := (continuous_sheetBrownianRows n).measurable
    have hlaw : π.toMeasure.map (fun w => w.2 n) = β.toMeasure.map (sheetBrownianRows n) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure (hπn
        n)
    have hcoord (i : Fin (n + 1)) :
        π.toMeasure.map (fun w => w.2 n i) =
          β.toMeasure.map (fun B => B (-(i.val : ℤ))) := by
      have he := congrArg (fun μ : Measure (RowProfiles n) => μ.map (fun f => f i)) hlaw
      simpa only [Measure.map_map (measurable_pi_apply i) hmπ,
        Measure.map_map (measurable_pi_apply i) hmβ, Function.comp_def, sheetBrownianRows] using he
    constructor
    · intro i
      apply (hB (-(i.val : ℤ))).of_identDistrib
      exact ⟨(measurable_pi_apply _).aemeasurable,
        ((measurable_pi_apply i).comp hmπ).aemeasurable, (hcoord i).symm⟩
    · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
        ((measurable_pi_apply i).comp hmπ).aemeasurable)).2
      have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin (n + 1) =>
        (measurable_pi_apply (-(i.val : ℤ))).aemeasurable)).1 hi
      change β.toMeasure.map (sheetBrownianRows n) = _ at he
      change π.toMeasure.map (fun w => w.2 n) =
        Measure.pi (fun i => π.toMeasure.map (fun w => w.2 n i))
      rw [hlaw, he]
      congr 1
      funext i
      exact (hcoord i).symm
  · exact Filter.Eventually.of_forall (fun w n => airySheet_literal_passage_identity (w.2 n) w.1)

/-- DOV `P:uniq-sheet` and `T:airy-sheet`: apply `airySheet_exists_unique_and_coupling_of_deps` to the actual coupling law. -/
theorem airySheet_exists_unique_and_coupling_provider :
    ∃ σ : ProbabilityMeasure Sheet, IsAirySheet σ ∧
      (∀ τ : ProbabilityMeasure Sheet, IsAirySheet τ → τ = σ) ∧
      ∃ π : ProbabilityMeasure AirySheetCouplingSpace,
        π.map Prod.fst = σ ∧
        (∀ n, (∀ i : Fin (n + 1),
          IsTwoSidedBrownianReal (fun w => w.2 n i) π.toMeasure) ∧
          iIndepFun (fun (i : Fin (n + 1)) w => w.2 n i) π.toMeasure) ∧
        (∀ᵐ w ∂π.toMeasure, ∀ n,
          airySheetCouplingIdentity (w.2 n) w.1 (preliminaryAirySheet (w.2 n) - w.1)) ∧
        AirySheetErrorsAsymptoticallySmall π.toMeasure
          (fun n w => preliminaryAirySheet (w.2 n) - w.1) := by
  exact airySheet_exists_unique_and_coupling_of_deps airySheetLaw_of_preliminary_subseq

end PathLaws.DL
