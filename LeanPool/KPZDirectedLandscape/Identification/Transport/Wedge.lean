/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

/-!
# Finite-wedge readouts: host `evolveWedge` and DOV maxima over sites

`evolveWedge K h s t hst y` is a finite maximum over the wedge sites of `h(x) + K(x, s; y, t)`.
It only depends on the host slice `fieldSlab s t hst K`; this file names the readout of a
spatial sheet, `wedgeSheetMax`, shows it is continuous, and writes the marginal events of
`IsDLLaw` as preimages of closed sets of sheets. For a transported landscape the readout is
the maximum over sites of `h(x) + g(continuumMetricPoint x y s t)`.
-/

public section

open MeasureTheory

namespace KPZIdentification.Transport

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft

/-- The finite-wedge readout of a spatial sheet: `max_{x ∈ sites} h(x) + f(x, y)`. -/
@[expose] noncomputable def wedgeSheetMax (h : FiniteWedge) (f : C(ℝ × ℝ, ℝ)) (y : ℝ) :
    ℝ :=
  h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
    (fun x => h.height x + f (x, y))

/-- `evolveWedge` is the wedge readout of the host slice. -/
theorem evolveWedge_eq_wedgeSheetMax (K : Field) (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (y : ℝ) : evolveWedge K h s t hst y = wedgeSheetMax h (fieldSlab s t hst K) y :=
  rfl

/-- **Wedge dictionary.** `evolveWedge` of a transported landscape is the wedge readout of
DOV's slab. -/
theorem evolveWedge_dovToField (g : C(DirectedLandscapeDomain, ℝ)) (h : FiniteWedge)
    (s t : ℝ) (hst : s < t) (y : ℝ) :
    evolveWedge (dovToField g) h s t hst y = wedgeSheetMax h (continuumLandscapeSlab s t hst g) y :=
  rfl

/-- `evolveWedge` of a transported landscape as a maximum over sites of DOV values. -/
theorem evolveWedge_dovToField_eq_sup' (g : C(DirectedLandscapeDomain, ℝ)) (h : FiniteWedge)
    (s t : ℝ) (hst : s < t) (y : ℝ) :
    evolveWedge (dovToField g) h s t hst y =
      h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
        (fun x => h.height x + g (continuumMetricPoint x y s t hst)) :=
  rfl

/-- Each site contributes a lower bound to the wedge readout. -/
theorem le_wedgeSheetMax (h : FiniteWedge) (f : C(ℝ × ℝ, ℝ)) (y : ℝ) (x : h.sites) :
    h.height x + f (x, y) ≤ wedgeSheetMax h f y :=
  Finset.le_sup' (fun x : h.sites => h.height x + f (x, y)) (Finset.mem_attach _ x)

/-- The wedge readout is attained at some site. -/
theorem exists_eq_wedgeSheetMax (h : FiniteWedge) (f : C(ℝ × ℝ, ℝ)) (y : ℝ) :
    ∃ x : h.sites, h.height x + f (x, y) = wedgeSheetMax h f y := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
    (fun x : h.sites => h.height x + f (x, y))
  exact ⟨x, hx.symm⟩

theorem wedgeSheetMax_le_iff (h : FiniteWedge) (f : C(ℝ × ℝ, ℝ)) (y c : ℝ) :
    wedgeSheetMax h f y ≤ c ↔ ∀ x : h.sites, h.height x + f (x, y) ≤ c := by
  simp only [wedgeSheetMax, Finset.sup'_le_iff, Finset.mem_attach, true_implies]

/-- The wedge readout at a fixed endpoint is continuous in the sheet. -/
theorem continuous_wedgeSheetMax (h : FiniteWedge) (y : ℝ) :
    Continuous fun f : C(ℝ × ℝ, ℝ) => wedgeSheetMax h f y := by
  unfold wedgeSheetMax
  refine Continuous.finset_sup'_apply _ fun x _ => ?_
  exact continuous_const.add (continuous_eval_const _)

theorem measurable_wedgeSheetMax (h : FiniteWedge) (y : ℝ) :
    Measurable fun f : C(ℝ × ℝ, ℝ) => wedgeSheetMax h f y :=
  (continuous_wedgeSheetMax h y).measurable

/-- The sheets whose wedge readouts at `ξ i` are at most `b i`, for every `i`. -/
@[expose] def wedgeSheetEvent {m : ℕ} (h : FiniteWedge) (ξ b : Fin m → ℝ) :
    Set C(ℝ × ℝ, ℝ) :=
  {f | ∀ i, wedgeSheetMax h f (ξ i) ≤ b i}

theorem isClosed_wedgeSheetEvent {m : ℕ} (h : FiniteWedge) (ξ b : Fin m → ℝ) :
    IsClosed (wedgeSheetEvent h ξ b) := by
  have : wedgeSheetEvent h ξ b =
      ⋂ i, (fun f => wedgeSheetMax h f (ξ i)) ⁻¹' Set.Iic (b i) := by
    ext f
    simp [wedgeSheetEvent]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Iic.preimage (continuous_wedgeSheetMax h (ξ i))

theorem measurableSet_wedgeSheetEvent {m : ℕ} (h : FiniteWedge) (ξ b : Fin m → ℝ) :
    MeasurableSet (wedgeSheetEvent h ξ b) :=
  (isClosed_wedgeSheetEvent h ξ b).measurableSet

/-- The marginal event of `IsDLLaw` is the preimage of a sheet event under the host slice. -/
theorem evolveWedge_event_eq_preimage {m : ℕ} (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (ξ b : Fin m → ℝ) :
    {K : Field | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      fieldSlab s t hst ⁻¹' wedgeSheetEvent h ξ b :=
  rfl

theorem measurableSet_evolveWedge_event {m : ℕ} (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (ξ b : Fin m → ℝ) :
    MeasurableSet {K : Field | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} :=
  (measurableSet_wedgeSheetEvent h ξ b).preimage (measurable_fieldSlab s t hst)

/-- The marginal event of `IsDLLaw`, pulled back to DOV landscapes, is the preimage of the same
sheet event under DOV's slab. -/
theorem dovToField_preimage_evolveWedge_event {m : ℕ} (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (ξ b : Fin m → ℝ) :
    dovToField ⁻¹' {K : Field | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      continuumLandscapeSlab s t hst ⁻¹' wedgeSheetEvent h ξ b :=
  rfl

/-- The probability of a marginal event under `dovFieldLaw P` is the probability of the sheet
event under the law of DOV's slab. -/
theorem dovFieldLaw_evolveWedge_event {m : ℕ}
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (h : FiniteWedge) (s t : ℝ)
    (hst : s < t) (ξ b : Fin m → ℝ) :
    (dovFieldLaw P : Measure Field).real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
      ((P : Measure C(DirectedLandscapeDomain, ℝ)).map (continuumLandscapeSlab s t hst)).real
        (wedgeSheetEvent h ξ b) := by
  rw [dovFieldLaw_real, dovToField_preimage_evolveWedge_event, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_continuumLandscapeSlab s t hst)
      (measurableSet_wedgeSheetEvent h ξ b)]

end KPZIdentification.Transport

end
