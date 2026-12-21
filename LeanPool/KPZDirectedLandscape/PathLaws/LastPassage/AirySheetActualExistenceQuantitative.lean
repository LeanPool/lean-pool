/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawUniqueness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetFullTightnessCoupling

/-! # Airy sheet actual existence quantitative -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
local notation "preliminaryLaw(" law ")" => (fun n : ℕ =>
  ProbabilityMeasure.map law (fun B => preliminaryAirySheet (sheetBrownianRows n B)))

/-- DOV `T:airy-sheet` and `P:uniq-sheet`: the literal preliminary laws converge
to the unique sheet law for the prescribed line limit. This assumes
`airySheetLaw_of_preliminary_subseq` from DL-PROVE-DOV-SHEET-ACTUAL-COUPLING. -/
theorem airySheet_actual_exists_and_tendsto_of_deps
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (h_airySheetLaw_of_preliminary_subseq :
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (σ : ProbabilityMeasure Sheet),
      Tendsto (fun n => preliminaryLaw(β) (φ n)) atTop (𝓝 σ) → IsAirySheetLaw P σ)
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P)) :
    ∃ σ : ProbabilityMeasure Sheet, IsAirySheetLaw P σ ∧
      (∀ τ : ProbabilityMeasure Sheet, IsAirySheetLaw P τ → τ = σ) ∧
      Tendsto preliminaryLaw(β) atTop (𝓝 σ) := by
  classical
  -- Identify the tight preliminary laws with the literal Brownian readout.
  obtain ⟨Q, hQ, ht, ⟨φ, hφ, σ, hσ⟩, _⟩ :=
    preliminary_sheet_plane_tightness_and_stationary_limits β.toMeasure
      (fun j B => B j) hB hind
  have heq (n : ℕ) : Q n = preliminaryLaw(β) n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hQ n, ProbabilityMeasure.toMeasure_map]
    rfl
  have hσ' : Tendsto (fun n => preliminaryLaw(β) (φ n)) atTop (𝓝 σ) := by
    simpa only [← heq] using hσ
  have hlaw : IsAirySheetLaw P σ := h_airySheetLaw_of_preliminary_subseq P hP φ hφ σ hσ'
  have huniq (τ : ProbabilityMeasure Sheet) (hτ : IsAirySheetLaw P τ) : τ = σ := by
    apply airySheetLaw_unique paddedLaw (fun _ => rfl) P hP τ σ hτ hlaw
  refine ⟨σ, hlaw, huniq, ?_⟩
  -- Tightness makes the weak closure of the preliminary laws compact.
  have hc : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht
  have hfull : Tendsto Q atTop (𝓝 σ) := by
    apply tendsto_nhds.mpr
    intro U hU hσU
    by_contra hn
    -- Failure of convergence gives a subsequence in the closed complement of U.
    have hf : ∃ᶠ n in atTop, Q n ∉ U := not_eventually.mp hn
    obtain ⟨ψ, hψ, hψU⟩ := extraction_of_frequently_atTop hf
    obtain ⟨τ, _, χ, hχ, hlim⟩ := hc.tendsto_subseq
      (fun n => subset_closure (mem_range_self (ψ n)))
    have hlim' : Tendsto (fun n => preliminaryLaw(β) ((ψ ∘ χ) n)) atTop (𝓝 τ) := by
      simpa only [Function.comp_def, ← heq] using hlim
    have hτ : IsAirySheetLaw P τ :=
      h_airySheetLaw_of_preliminary_subseq P hP (ψ ∘ χ) (hψ.comp hχ) τ hlim'
    -- The complement contains the limit τ, but uniqueness identifies τ with σ in U.
    have hτU : τ ∈ Uᶜ := hU.isClosed_compl.mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun n => hψU (χ n))
    exact hτU ((huniq τ hτ).symm ▸ hσU)
  simpa only [← heq] using hfull

/-- DOV `T:airy-sheet` and `E:super-exp`: the actual sheet limit and all literal
preliminary sheets admit one coupling for the compact exponential estimates. This assumes
`airySheetLaw_of_preliminary_subseq` from DL-PROVE-DOV-SHEET-ACTUAL-COUPLING. -/
theorem airySheet_actual_exists_quantitative_of_deps
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (h_airySheetLaw_of_preliminary_subseq :
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (σ : ProbabilityMeasure Sheet),
      Tendsto (fun n => preliminaryLaw(β) (φ n)) atTop (𝓝 σ) → IsAirySheetLaw P σ) :
    ∃ (P : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure Sheet),
      Tendsto paddedLaw atTop (𝓝 P) ∧ IsAirySheetLaw P σ ∧
      (∀ τ : ProbabilityMeasure Sheet, IsAirySheetLaw P τ → τ = σ) ∧
      Tendsto preliminaryLaw(β) atTop (𝓝 σ) ∧
      ∃ ρ : ProbabilityMeasure (ℕ → Sheet),
        ρ.map (fun u => u 0) = σ ∧
        (∀ n, ρ.map (fun u => u (n + 1)) = preliminaryLaw(β) n) ∧
        ∀ (K : Set (ℝ × ℝ)) (hK : IsCompact K),
          let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
          let e : C(K, ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
          ∃ a : ℝ, 1 < a ∧
            (∀ᶠ n : ℕ in atTop,
              Integrable (fun u => a ^ (‖(u (n + 1) - u 0).comp e‖ ^ ((3 : ℝ) / 2))) ρ.toMeasure) ∧
            Tendsto (fun n => ∫ u, a ^ (‖(u (n + 1) - u 0).comp e‖ ^ ((3 : ℝ) / 2))
              ∂ρ.toMeasure) atTop (𝓝 1) := by
  classical
  -- Select one actual padded line limit and the unique sheet law for it.
  obtain ⟨P, hP, _⟩ := rescaledMelon_actual_padded_path_limit paddedLaw (fun _ => rfl)
  obtain ⟨σ, hσ, huniq, hlim⟩ :=
    airySheet_actual_exists_and_tendsto_of_deps β hB hind h_airySheetLaw_of_preliminary_subseq P hP
  -- The prescribed tightness theorem supplies a single trajectory for all compacts.
  obtain ⟨Q, hQ, _, hcouple⟩ :=
    preliminary_sheet_tightness_and_exponential_coupled_limits β.toMeasure (fun j B => B j) hB hind
  have heq (n : ℕ) : Q n = preliminaryLaw(β) n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hQ n, ProbabilityMeasure.toMeasure_map]
    rfl
  have hQlim : Tendsto (fun n => Q (id n)) atTop (𝓝 σ) := by
    simpa only [id_eq, heq] using hlim
  obtain ⟨ρ, hρ, hρ0, hρn, hρK⟩ := hcouple id strictMono_id σ hQlim
  let ν : ProbabilityMeasure (ℕ → Sheet) := ⟨ρ, hρ⟩
  refine ⟨P, σ, hP, hσ, huniq, hlim, ν, ?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact hρ0
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ← heq n]
    exact hρn n
  · intro K hK inst e
    obtain ⟨a, ha, hconv⟩ := hρK K hK
    refine ⟨a, ha, ?_, hconv⟩
    -- A nonintegrable Bochner integral is zero; convergence to one excludes it eventually.
    have hpos := (tendsto_order.1 hconv).1 0 (by norm_num)
    filter_upwards [hpos] with n hn
    by_contra hnot
    have hz := integral_undef hnot
    change (∫ u, a ^ (‖(u (n + 1) - u 0).comp e‖ ^ ((3 : ℝ) / 2)) ∂ρ) = 0 at hz
    exact (ne_of_gt hn) hz

end PathLaws.DL
