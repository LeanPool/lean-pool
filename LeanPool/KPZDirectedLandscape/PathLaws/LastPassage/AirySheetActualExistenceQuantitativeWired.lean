/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitative
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualCouplingWired

/-! # Airy sheet actual existence quantitative wired -/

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

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
  β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `T:airy-sheet` and `P:uniq-sheet`: the actual prescribed line limit has
a unique Airy sheet law, and the literal preliminary laws converge to it. -/
theorem airySheet_actual_exists_and_tendsto
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P)) :
    ∃ σ : ProbabilityMeasure Sheet, IsAirySheetLaw P σ ∧
      (∀ τ : ProbabilityMeasure Sheet, IsAirySheetLaw P τ → τ = σ) ∧
      Tendsto preliminaryLaw(β) atTop (𝓝 σ) := by
  exact airySheet_actual_exists_and_tendsto_of_deps β hB hind
    (airySheetLaw_of_preliminary_subseq β hB hind) P hP

include hB hind in
/-- DOV `T:airy-sheet` and `E:super-exp`: the actual line and sheet limits
admit one trajectory with the compact exponential estimates. -/
theorem airySheet_actual_exists_quantitative :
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
  exact airySheet_actual_exists_quantitative_of_deps β hB hind
    (airySheetLaw_of_preliminary_subseq β hB hind)

end PathLaws.DL
