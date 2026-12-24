/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetMelonObservations
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon

/-! # Airy sheet brownian joint readout -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

open PathLaws.BrownianBridgeGibbs

/-- The common two-sided path environment in the product-law step before DOV L:sheet-lem. -/
abbrev SheetBrownianEnvironment := ℤ → C(ℝ, ℝ)

/-- The finite bottom-to-top rows of the common environment, DOV §8. -/
def sheetBrownianRows (n : ℕ) (B : SheetBrownianEnvironment) : RowProfiles n :=
  fun i => B (-(i.val : ℤ))

/-- The exact reversed forward-path Pitman melon used in `preliminaryAirySheet_increment_eq_melon`.
-/
noncomputable def sheetBrownianMelon (n : ℕ) (B : SheetBrownianEnvironment) :
    Fin (n + 1) → NonnegativePath :=
  pitmanCanonicalAction (fun i => forwardIncrementHalfPath 0 (sheetBrownianRows n B i.rev))

/-- The rescaled finite melon, extended by zero after rank `n`, in DOV before L:sheet-lem. -/
noncomputable def sheetBrownianEnsemble (n : ℕ) (B : SheetBrownianEnvironment) : LineEnsemble :=
  fun i => if h : i < n + 1 then
    rescaledBrownianMelonRow ⟨n + 1, Nat.succ_pos n⟩ (sheetBrownianMelon n B ⟨i, h⟩)
  else 0

/-- The finite valid rows read back literally, by `rescaledBrownianMelonRow` (DOV T:airy-line). -/
theorem sheetBrownianEnsemble_valid (n : ℕ) (B : SheetBrownianEnvironment) (i : Fin (n + 1)) :
    sheetBrownianEnsemble n B i.val =
      rescaledBrownianMelonRow ⟨n + 1, Nat.succ_pos n⟩ (sheetBrownianMelon n B i) := by
  simp [sheetBrownianEnsemble, i.isLt]

/-- The selected environment rows vary continuously, by coordinate evaluation (DOV §8). -/
theorem continuous_sheetBrownianRows (n : ℕ) : Continuous (sheetBrownianRows n) := by
  -- Each finite row is one fixed environment coordinate.
  exact continuous_pi fun i => continuous_apply (-(i.val : ℤ))

/-- The common melon varies continuously, by `continuous_pitmanCanonicalAction` and
`continuous_forwardIncrementHalfPath`. -/
theorem continuous_sheetBrownianMelon (n : ℕ) : Continuous (sheetBrownianMelon n) := by
  -- Take the forward half-path of each reversed selected row, then apply Pitman.
  apply continuous_pitmanCanonicalAction.comp
  exact continuous_pi fun i => (continuous_forwardIncrementHalfPath 0).comp
    ((continuous_apply i.rev).comp (continuous_sheetBrownianRows n))

/-- The extended rescaled ensemble is measurable, by `continuous_rescaledBrownianMelonRow`. -/
theorem measurable_sheetBrownianEnsemble (n : ℕ) : Measurable (sheetBrownianEnsemble n) := by
  -- Valid coordinates are continuous; absent coordinates are constant.
  apply Measurable.of_eval
  intro i
  by_cases h : i < n + 1
  · simpa [sheetBrownianEnsemble, h, Function.comp_def] using
      ((continuous_rescaledBrownianMelonRow ⟨n + 1, Nat.succ_pos n⟩).comp
        ((continuous_apply ⟨i, h⟩).comp (continuous_sheetBrownianMelon n))).measurable
  · simp [sheetBrownianEnsemble, h]

/-- The four literal readouts on one environment in the product-law step before DOV L:sheet-lem. -/
noncomputable def sheetBrownianJointReadout (n : ℕ) (B : SheetBrownianEnvironment) : SheetJointSpace
  :=
  (preliminaryAirySheet (sheetBrownianRows n B), sheetBrownianEnsemble n B,
    (fun a => sheetMelonJumpReadout n (sheetBrownianMelon n B) a),
    (fun a => sheetMelonMeetingReadout n (sheetBrownianMelon n B) a))

/-- The joint readout is measurable, by `measurable_sheetMelonReadouts` and the continuous field
map. -/
theorem measurable_sheetBrownianJointReadout (n : ℕ) : Measurable (sheetBrownianJointReadout n)
  := by
  -- Assemble the sheet, the rescaled rows, and the two readouts of the same melon.
  exact ((continuous_preliminaryAirySheet.comp (continuous_sheetBrownianRows n)).measurable).prodMk
    ((measurable_sheetBrownianEnsemble n).prodMk
      ((measurable_sheetMelonReadouts n).comp (continuous_sheetBrownianMelon n).measurable))

/-- The common-environment pushforward has the four exact marginals of `sheetJointLaw_projections`.
-/
theorem sheetBrownianJointReadout_projections (n : ℕ) (P : ProbabilityMeasure
  SheetBrownianEnvironment) :
    (P.map (sheetBrownianJointReadout n)).map Prod.fst =
      P.map (fun B => preliminaryAirySheet (sheetBrownianRows n B)) ∧
    (P.map (sheetBrownianJointReadout n)).map (fun q => q.2.1) = P.map (sheetBrownianEnsemble n) ∧
    (P.map (sheetBrownianJointReadout n)).map (fun q => q.2.2.1) =
      P.map (fun B a => sheetMelonJumpReadout n (sheetBrownianMelon n B) a) ∧
    (P.map (sheetBrownianJointReadout n)).map (fun q => q.2.2.2) =
      P.map (fun B a => sheetMelonMeetingReadout n (sheetBrownianMelon n B) a) := by
  -- Project the single pushforward using the accepted four-coordinate law identity.
  have hm := (measurable_sheetMelonReadouts n).comp (continuous_sheetBrownianMelon n).measurable
  exact sheetJointLaw_projections P _ _ _ _
    ((continuous_preliminaryAirySheet.comp (continuous_sheetBrownianRows n)).measurable)
    (measurable_sheetBrownianEnsemble n) hm.fst hm.snd

/-- The raw sheet increment and all melon readouts use the same transformed rows, by
`preliminaryAirySheet_increment_eq_melon`. -/
theorem sheetBrownianJointReadout_increment (n : ℕ) (B : SheetBrownianEnvironment)
    (x y z : ℝ) (hx : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x)
    (hy : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y)
    (hz : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ z) :
    (sheetBrownianJointReadout n B).1 (x, z) - (sheetBrownianJointReadout n B).1 (x, y) =
      airySheetFiniteIncrement ⟨n + 1, Nat.succ_pos n⟩ (sheetBrownianMelon n B)
        (airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x) y z hx hy hz := by
  -- Apply the full-row Pitman preservation identity to these actual samples.
  exact preliminaryAirySheet_increment_eq_melon (sheetBrownianRows n B) x y z hx hy hz

/-- The valid-row restriction has the rescaled melon law when the actual reversed
forward restrictions are independent Wiener paths, by `hasLaw_rescaledBrownianMelon`. -/
theorem hasLaw_sheetBrownianEnsemble_valid {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (B : Ω → SheetBrownianEnvironment)
    (hX : ∀ i : Fin (↑(⟨n + 1, Nat.succ_pos n⟩ : ℕ+)), HasLaw
      (fun ω => forwardIncrementHalfPath 0 (sheetBrownianRows n (B ω) i.rev))
      (standardWienerPathLaw : Measure NonnegativePath) P)
    (hind : iIndepFun (fun (i : Fin (↑(⟨n + 1, Nat.succ_pos n⟩ : ℕ+))) ω =>
      forwardIncrementHalfPath 0 (sheetBrownianRows n (B ω) i.rev)) P) :
    HasLaw (fun (ω : Ω) (i : Fin (↑(⟨n + 1, Nat.succ_pos n⟩ : ℕ+))) => sheetBrownianEnsemble n (B ω)
      i.val)
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure P := by
  -- Restrict the padded ensemble to valid rows and transfer the Wiener product law.
  have heq : (fun (ω : Ω) (i : Fin (n + 1)) => sheetBrownianEnsemble n (B ω) i.val) =
      (fun ω i => rescaledBrownianMelonRow ⟨n + 1, Nat.succ_pos n⟩
        (sheetBrownianMelon n (B ω) i)) := by
    funext ω i
    exact sheetBrownianEnsemble_valid n (B ω) i
  rw [heq]
  exact hasLaw_rescaledBrownianMelon P ⟨n + 1, Nat.succ_pos n⟩
    (fun i ω => forwardIncrementHalfPath 0 (sheetBrownianRows n (B ω) i.rev)) hX hind

end PathLaws.DL
