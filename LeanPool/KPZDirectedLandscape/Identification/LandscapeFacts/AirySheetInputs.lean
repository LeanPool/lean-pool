/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetTerminalShift
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetReflectionLaw
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetSymmetries
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineBrownianEnvironment
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitativeWired

/-! # Airy-sheet inputs for the directed-landscape symmetries

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 9.1 ("Airy sheet facts") and the proof of
Lemma 10.2, which needs "symmetries and rescaling properties of the Airy sheet". For every law
`σ` with `IsAirySheet σ` we extract, from the package's proved theorems, the three unit-sheet
symmetries: diagonal stationarity `S(x + a, y + a) =d S(x, y)`, the terminal shift
(`terminalShiftFiniteField 1 1 a`), and the reflection `S(x, y) =d S(-y, -x)`. We also identify
the line-ensemble law of `IsParabolicAiryLineEnsembleLaw` as the limit of the padded melon laws. -/

public section

open Filter MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The defining sequence of `IsParabolicAiryLineEnsembleLaw` is the padded melon sequence, so a
parabolic Airy line-ensemble law is the limit of the padded melon laws. -/
theorem tendsto_padded_of_isParabolicAiryLineEnsembleLaw {L : ProbabilityMeasure LineEnsemble}
    (hL : IsParabolicAiryLineEnsembleLaw L) :
    Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 L) := by
  obtain ⟨Q, hQ, hlim⟩ := hL
  have hseq : Q = fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0) := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [ProbabilityMeasure.toMeasure_map] using hQ n
  exact hseq ▸ hlim

/-- Every Airy sheet comes with a parabolic Airy line-ensemble law, given as the padded melon
limit, to which it is coupled in the sense of `IsAirySheetLaw`. -/
theorem exists_lineEnsemble_of_isAirySheet {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    (hσ : IsAirySheet σ) :
    ∃ L : ProbabilityMeasure LineEnsemble, IsParabolicAiryLineEnsembleLaw L ∧
      Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 L) ∧
      IsAirySheetLaw L σ := by
  obtain ⟨L, hL, hσL⟩ := hσ
  exact ⟨L, hL, tendsto_padded_of_isParabolicAiryLineEnsembleLaw hL, hσL⟩

/-- Diagonal stationarity of an Airy sheet (DOV Lemma 9.1): `S(x + a, y + a) =d S(x, y)`. -/
theorem isAirySheet_diagonalShift {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} (hσ : IsAirySheet σ)
    (a : ℝ) : σ.toMeasure.map (airySheet_diagonalShift a) = σ.toMeasure := by
  obtain ⟨_, _, hσL⟩ := hσ
  exact hσL.1 a

/-- Terminal-shift and reflection symmetries of an Airy sheet (DOV Lemma 9.1), from
`airySheet_actual_symmetries_of_deps` with its two inputs discharged by the package. -/
theorem isAirySheet_terminalShift_reflection {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    (hσ : IsAirySheet σ) :
    (∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure) ∧
    σ.toMeasure.map airySheetReflection = σ.toMeasure := by
  obtain ⟨L, _, hL, hσL⟩ := exists_lineEnsemble_of_isAirySheet hσ
  exact airySheet_actual_symmetries_of_deps airySheet_brownian_environment_exists
    airySheet_actual_exists_and_tendsto L hL σ hσL

/-- Terminal-shift symmetry of an Airy sheet. -/
theorem isAirySheet_terminalShift {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} (hσ : IsAirySheet σ)
    (a : ℝ) : σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure :=
  (isAirySheet_terminalShift_reflection hσ).1 a

/-- Reflection symmetry of an Airy sheet: `S(x, y) =d S(-y, -x)`. -/
theorem isAirySheet_reflection {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} (hσ : IsAirySheet σ) :
    σ.toMeasure.map airySheetReflection = σ.toMeasure :=
  (isAirySheet_terminalShift_reflection hσ).2

end KPZIdentification.LandscapeFacts

end
