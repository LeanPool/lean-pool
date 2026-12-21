/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpTightnessWired

/-! # Airy sheet brownian joint limit wired -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

/-- DOV `L:sheet-lem` joint extraction, using the merged marginal tightness
theorem `PathLaws.LastPassage.sheet_melon_jump_marginal_tight`. -/
theorem sheetBrownianJointLaw_exists_subseq
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (P : ProbabilityMeasure LineEnsemble)
    (hP : Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 P))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : Tendsto (fun n => β.map (fun B => preliminaryAirySheet (sheetBrownianRows (φ n) B)))
      atTop (𝓝 σ)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Q : ProbabilityMeasure SheetJointSpace,
      Tendsto (fun n => β.map (sheetBrownianJointReadout (φ (ψ n)))) atTop (𝓝 Q) ∧
      Q.map Prod.fst = σ ∧ Q.map (fun q => q.2.1) = P := by
  exact sheetBrownianJointLaw_exists_subseq_of_deps β hB hind
    (fun a => PathLaws.LastPassage.sheet_melon_jump_marginal_tight β hB hind a)
    P hP φ hφ σ hσ

end PathLaws.DL
