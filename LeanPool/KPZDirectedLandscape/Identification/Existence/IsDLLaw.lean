/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Existence.IncrementIndependent
import LeanPool.KPZDirectedLandscape.Identification.Existence.MetricComposition
import LeanPool.KPZDirectedLandscape.Identification.Existence.SlabStationarity

/-!
# EX: the transported DOV law is a directed-landscape law, given statement M

The three clauses of `IsDLLaw (dovFieldLaw P)`:
* increments are independent (EX1, DOV Definition 1.4 (i));
* metric composition holds (EX2, DOV Definition 1.4 (iii));
* the marginal clause at every starting time `s` (EX3). By time stationarity of DOV's slab
  laws (DOV Definition 1.4 (ii)) the marginal event between times `s < t` has the probability
  of the same event between times `0` and `t - s`, which is statement M (`MarginalFact P`).
-/

public section

open MeasureTheory

namespace KPZIdentification.Existence

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft KPZIdentification.Transport

/-- Under `dovFieldLaw P` the marginal event between times `s < t` has the probability of the
same event between times `0` and `t - s`. -/
theorem dovFieldLaw_evolveWedge_event_eq_zero
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) {m : ℕ} (h : FiniteWedge) {s t : ℝ} (hst : s < t)
    (ξ b : Fin m → ℝ) :
    (dovFieldLaw P : Measure Field).real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      (dovFieldLaw P : Measure Field).real
        {K | ∀ i, evolveWedge K h 0 (t - s) (sub_pos.mpr hst) (ξ i) ≤ b i} := by
  rw [dovFieldLaw_evolveWedge_event, dovFieldLaw_evolveWedge_event,
    map_continuumLandscapeSlab_eq_zero hσP hst]

/-- Statement M through the unit-sheet law: the wedge readout of the unit sheet scaled to
duration `r` has MQR's distribution function. -/
theorem marginalFact_iff_sheet
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) :
    MarginalFact P ↔
      ∀ (r : ℝ) (hr : 0 < r) (h : FiniteWedge) (m : ℕ+) (ξ : Fin (m : ℕ) → ℝ)
        (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
        ((σ : Measure C(ℝ × ℝ, ℝ)).map (continuumLandscapeScaleSheet r hr)).real
            (wedgeSheetEvent h ξ b) =
          mqrCdf h ⟨r, hr⟩ ξ hξ b := by
  rw [marginalFact_iff_slab]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [hσP.1 0 r hr, continuumLandscapeScaleSheet_congr (sub_zero r) (sub_pos.mpr hr) hr]

/-- **EX3**, from the three clauses of DOV's Definition 1.4 and statement M. -/
theorem dovFieldLaw_marginal_of_marginalFact
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) (hM : MarginalFact P) :
    ∀ (s t : ℝ) (hst : s < t) (h : FiniteWedge) (m : ℕ+)
      (ξ : Fin (m : ℕ) → ℝ) (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
      (dovFieldLaw P : Measure Field).real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
        mqrCdf h ⟨t - s, sub_pos.mpr hst⟩ ξ hξ b := by
  intro s t hst h m ξ hξ b
  rw [dovFieldLaw_evolveWedge_event_eq_zero hσP h hst ξ b]
  exact hM (t - s) (sub_pos.mpr hst) h m ξ hξ b

/-- **EX**, from the three clauses of DOV's Definition 1.4 with any unit-sheet law, and
statement M. -/
theorem isDLLaw_dovFieldLaw_of_isContinuumLandscapeLaw_of_marginalFact
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) (hM : MarginalFact P) : IsDLLaw (dovFieldLaw P) :=
  ⟨increment_independent_dovFieldLaw_of_isContinuumLandscapeLaw hσP,
    metric_composition_dovFieldLaw_of_isContinuumLandscapeLaw hσP,
    dovFieldLaw_marginal_of_marginalFact hσP hM⟩

/-- **EX (conditional on M).** If the Dauvergne–Ortmann–Virág law satisfies statement M, its
transport to the field space is a directed-landscape law in the host's sense. Statement M is
proved in `Existence/Assembly/Main.lean` (route NQR/BLPP). -/
theorem isDLLaw_dovFieldLaw_of_marginalFact
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) : IsDLLaw (dovFieldLaw P) := by
  obtain ⟨_, _, hσP⟩ := hP
  exact isDLLaw_dovFieldLaw_of_isContinuumLandscapeLaw_of_marginalFact hσP hM

/-- Conversely, statement M is the marginal clause of `IsDLLaw` at starting time `0`. -/
theorem marginalFact_of_isDLLaw_dovFieldLaw
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (h : IsDLLaw (dovFieldLaw P)) :
    MarginalFact P := by
  intro r hr w m ξ hξ b
  have := h.2.2 0 r hr w m ξ hξ b
  simp only [sub_zero] at this
  exact this

/-- For a DOV landscape law, `IsDLLaw (dovFieldLaw P)` is equivalent to statement M. -/
theorem isDLLaw_dovFieldLaw_iff_marginalFact
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) :
    IsDLLaw (dovFieldLaw P) ↔ MarginalFact P :=
  ⟨marginalFact_of_isDLLaw_dovFieldLaw P, isDLLaw_dovFieldLaw_of_marginalFact P hP⟩

end KPZIdentification.Existence

end
