/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Lattice

/-!
# Sum-separable threshold events of one slab (A-K4 node U2, core)

For times `s < t`, sets of starting points `D` and endpoints `E`, and real functions `h`, `β`,
the *sum-separable threshold event* is
`{K | ∀ x ∈ D, ∀ y ∈ E, h x + K(x, s; y, t) ≤ β y}`.
For finite `D` this is the event that the finite wedge with sites `D` and heights `h`,
evolved from time `s` to time `t`, is at most `β` on `E`; reading the same event with the roles
of `h` and `β` exchanged, it is also the event that the *backward* evolution of the wedge
with sites `E` and heights `-β` is at most `-h` on `D`. This is how the single-time
finite-wedge clause of `IsDLLaw` supplies the backward marginals that Dauvergne–Zhang
(arXiv:2412.13032, Lemma 3.2 and Proposition 3.1 (17)) obtain from skew-time reversibility.

Main results: two laws satisfying `IsDLLaw` give every such event the same probability, for
finite `D`, `E` and (by monotone limits) for countable `D`, `E`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZIdentification.DZ

open KPZDirectedLandscape

/-- The sum-separable threshold event `{K | ∀ x ∈ D, ∀ y ∈ E, h x + K(x, s; y, t) ≤ β y}`. -/
@[expose] def sepEvent (s t : ℝ) (hst : s < t) (D E : Set ℝ) (h β : ℝ → ℝ) : Set Field :=
  {K | ∀ x ∈ D, ∀ y ∈ E, h x + fieldAt K s t hst x y ≤ β y}

theorem isClosed_sepEvent (s t : ℝ) (hst : s < t) (D E : Set ℝ) (h β : ℝ → ℝ) :
    IsClosed (sepEvent s t hst D E h β) := by
  have : sepEvent s t hst D E h β =
      ⋂ x ∈ D, ⋂ y ∈ E, {K : Field | h x + fieldAt K s t hst x y ≤ β y} := by
    ext K
    simp [sepEvent]
  rw [this]
  refine isClosed_biInter fun x _ => isClosed_biInter fun y _ => ?_
  exact isClosed_le (continuous_const.add (continuous_eval_const _)) continuous_const

theorem measurableSet_sepEvent (s t : ℝ) (hst : s < t) (D E : Set ℝ) (h β : ℝ → ℝ) :
    MeasurableSet (sepEvent s t hst D E h β) :=
  (isClosed_sepEvent s t hst D E h β).measurableSet

@[simp] theorem sepEvent_empty_left (s t : ℝ) (hst : s < t) (E : Set ℝ) (h β : ℝ → ℝ) :
    sepEvent s t hst ∅ E h β = univ := by
  ext K
  simp [sepEvent]

@[simp] theorem sepEvent_empty_right (s t : ℝ) (hst : s < t) (D : Set ℝ) (h β : ℝ → ℝ) :
    sepEvent s t hst D ∅ h β = univ := by
  ext K
  simp [sepEvent]

/-- `evolveWedge` is at most `c` exactly when every site contributes at most `c`. -/
theorem evolveWedge_le_iff (K : Field) (w : FiniteWedge) (s t : ℝ) (hst : s < t) (y c : ℝ) :
    evolveWedge K w s t hst y ≤ c ↔ ∀ x : w.sites, w.height x + fieldAt K s t hst x y ≤ c := by
  unfold evolveWedge
  simp only [Finset.sup'_le_iff, Finset.mem_attach, true_implies]

/-- **Finite sum-separable events.** Two laws satisfying `IsDLLaw` give the same probability to
every finite sum-separable threshold event: it is the marginal event of the finite wedge with
sites `D` and heights `h`, read at the increasing enumeration of `E` with thresholds `β`. -/
theorem measureReal_sepEvent_eq_of_finite {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    {s t : ℝ} (hst : s < t) {D E : Set ℝ} (hD : D.Finite) (hE : E.Finite) (h β : ℝ → ℝ) :
    (μ : Measure Field).real (sepEvent s t hst D E h β) =
      (ν : Measure Field).real (sepEvent s t hst D E h β) := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp
  let w : FiniteWedge := ⟨hD.toFinset, hD.toFinset_nonempty.mpr hDne, fun x => h x⟩
  let m : ℕ+ := ⟨hE.toFinset.card, Finset.card_pos.mpr (hE.toFinset_nonempty.mpr hEne)⟩
  let ξ : Fin (m : ℕ) ↪o ℝ := hE.toFinset.orderEmbOfFin rfl
  have hrange : range ξ = (hE.toFinset : Set ℝ) := Finset.range_orderEmbOfFin _ _
  have hset : sepEvent s t hst D E h β =
      {K | ∀ i, evolveWedge K w s t hst (ξ i) ≤ β (ξ i)} := by
    ext K
    simp only [sepEvent, mem_ofPred_eq, evolveWedge_le_iff]
    constructor
    · intro hK i x
      have hx : (x : ℝ) ∈ D := hD.mem_toFinset.mp x.property
      have hy : ξ i ∈ E := by
        have : ξ i ∈ range ξ := mem_range_self i
        rw [hrange] at this
        exact hE.mem_toFinset.mp this
      exact hK x hx (ξ i) hy
    · intro hK x hx y hy
      have hyr : y ∈ range ξ := by
        rw [hrange]
        exact hE.mem_toFinset.mpr hy
      obtain ⟨i, rfl⟩ := hyr
      exact hK i ⟨x, hD.mem_toFinset.mpr hx⟩
  rw [hset, hμ.2.2 s t hst w m ξ ξ.strictMono _, hν.2.2 s t hst w m ξ ξ.strictMono _]

/-- A countable sum-separable event is the decreasing intersection of the events of the
finite initial segments of enumerations of `D` and `E`. -/
theorem sepEvent_range_eq_iInter (s t : ℝ) (hst : s < t) (f g : ℕ → ℝ) (h β : ℝ → ℝ) :
    sepEvent s t hst (range f) (range g) h β =
      ⋂ n : ℕ, sepEvent s t hst (f '' Iio n) (g '' Iio n) h β := by
  ext K
  simp only [sepEvent, mem_iInter, mem_ofPred_eq, forall_mem_range, mem_image, mem_Iio,
    forall_exists_index, and_imp]
  constructor
  · rintro hK n x i - rfl y j - rfl
    exact hK i j
  · intro hK i j
    exact hK (max i j + 1) _ i (by omega) rfl _ j (by omega) rfl

theorem antitone_sepEvent_image_Iio (s t : ℝ) (hst : s < t) (f g : ℕ → ℝ) (h β : ℝ → ℝ) :
    Antitone fun n : ℕ => sepEvent s t hst (f '' Iio n) (g '' Iio n) h β := by
  intro n n' hnn' K hK x hx y hy
  exact hK x (image_mono (Iio_subset_Iio hnn') hx) y (image_mono (Iio_subset_Iio hnn') hy)

/-- **Countable sum-separable events (monotone limits).** Two laws satisfying `IsDLLaw` give
the same probability to every sum-separable threshold event with countable `D` and `E`. -/
theorem measureReal_sepEvent_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    {s t : ℝ} (hst : s < t) {D E : Set ℝ} (hD : D.Countable) (hE : E.Countable) (h β : ℝ → ℝ) :
    (μ : Measure Field).real (sepEvent s t hst D E h β) =
      (ν : Measure Field).real (sepEvent s t hst D E h β) := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp
  obtain ⟨f, rfl⟩ := hD.exists_eq_range hDne
  obtain ⟨g, rfl⟩ := hE.exists_eq_range hEne
  set S : ℕ → Set Field := fun n => sepEvent s t hst (f '' Iio n) (g '' Iio n) h β
  have hlim (ρ : FieldLaw) :
      Tendsto (fun n => (ρ : Measure Field) (S n)) atTop (𝓝 ((ρ : Measure Field) (⋂ n, S n))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_sepEvent _ _ _ _ _ _ _).nullMeasurableSet)
      (antitone_sepEvent_image_Iio s t hst f g h β) ⟨0, measure_ne_top _ _⟩
  have heq : ∀ n, (μ : Measure Field) (S n) = (ν : Measure Field) (S n) := fun n =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (measureReal_sepEvent_eq_of_finite hμ hν hst ((finite_Iio n).image f)
        ((finite_Iio n).image g) h β)
  rw [sepEvent_range_eq_iInter, measureReal_def, measureReal_def]
  congr 1
  refine tendsto_nhds_unique (hlim μ) ?_
  simpa only [heq] using hlim ν

end KPZIdentification.DZ

end
