/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldColumn
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.SepEvent

import LeanPool.KPZDirectedLandscape.Identification.Transport.OrthantLaw
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Forward, backward, row and column profiles have the same laws (A-K4 node U2)

For two laws `μ`, `ν` satisfying `IsDLLaw` and times `s < t`:

* the forward finite-wedge profile `y ↦ max_{x ∈ sites} h(x) + K(x, s; y, t)`
  (`evolveWedgeProfile`, DZ's `f ◇ K_{s,t}`),
* the backward finite-wedge profile `x ↦ max_{y ∈ sites} K(x, s; y, t) + g(y)`
  (`bwdWedgeProfile`, DZ's `K_{s,t} ◇ g`),
* the rows `y ↦ K(x, s; y, t)` (`fieldRow`) and the columns `x ↦ K(x, s; y, t)` (`fieldColumn`)

have the same laws as random elements of `C(ℝ, ℝ)` under `μ` and `ν`
(Dauvergne–Zhang arXiv:2412.13032, Proposition 3.1 (17) for finite wedges; Lemma 3.2).
All four reduce to the sum-separable events of `SepEvent.lean`; repeated evaluation points
are merged by `fiberMin`.
-/

public section

open MeasureTheory Set Filter

namespace KPZIdentification.DZ

open KPZDirectedLandscape

/-- The smallest threshold `b i` among the indices with `a i = y`. -/
@[expose] noncomputable def fiberMin {ι : Type*} (a b : ι → ℝ) (y : ℝ) : ℝ :=
  ⨅ i : {i : ι // a i = y}, b i

theorem fiberMin_le {ι : Type*} [Finite ι] (a b : ι → ℝ) (i : ι) : fiberMin a b (a i) ≤ b i :=
  ciInf_le (Set.finite_range _).bddBelow (⟨i, rfl⟩ : {j : ι // a j = a i})

theorem exists_eq_fiberMin {ι : Type*} [Finite ι] (a b : ι → ℝ) (i : ι) :
    ∃ j, a j = a i ∧ b j = fiberMin a b (a i) := by
  have : Nonempty {j : ι // a j = a i} := ⟨⟨i, rfl⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : {j : ι // a j = a i} => b j)
  exact ⟨j, j.property, hj⟩

/-- Merging repeated evaluation points: thresholds at the same point are replaced by their
minimum. -/
theorem forall_iff_fiberMin {ι : Type*} [Finite ι] (a b : ι → ℝ) (P : ℝ → ℝ → Prop)
    (hP : ∀ y c c', c ≤ c' → P y c → P y c') :
    (∀ i, P (a i) (b i)) ↔ ∀ y ∈ range a, P y (fiberMin a b y) := by
  constructor
  · rintro hab _ ⟨i, rfl⟩
    obtain ⟨j, hj, hjb⟩ := exists_eq_fiberMin a b i
    rw [← hjb, ← hj]
    exact hab j
  · intro h i
    exact hP _ _ _ (fiberMin_le a b i) (h (a i) (mem_range_self i))

/-- A law of a random continuous function `ℝ → ℝ` is determined by its joint distribution
functions at finitely many points. -/
theorem map_eq_of_cdf_eq {μ ν : FieldLaw} {F : Field → C(ℝ, ℝ)} (hF : Measurable F)
    (h : ∀ (m : ℕ) (a b : Fin m → ℝ),
      (μ : Measure Field).real {K | ∀ i, F K (a i) ≤ b i} =
        (ν : Measure Field).real {K | ∀ i, F K (a i) ≤ b i}) :
    (μ : Measure Field).map F = (ν : Measure Field).map F := by
  have hset (m : ℕ) (a b : Fin m → ℝ) : MeasurableSet {f : C(ℝ, ℝ) | ∀ i, f (a i) ≤ b i} := by
    have : {f : C(ℝ, ℝ) | ∀ i, f (a i) ≤ b i} = ⋂ i, {f : C(ℝ, ℝ) | f (a i) ≤ b i} := by
      ext f
      simp
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le (continuous_eval_const _)
      continuous_const).measurableSet
  have hlaw : μ.map F = ν.map F := by
    refine Transport.fieldLaw_eq_of_cdf_eq_on_dense (D := univ) dense_univ fun m a b => ?_
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [map_measureReal_apply hF (hset m (fun i => a i) b),
      map_measureReal_apply hF (hset m (fun i => a i) b)]
    exact h m (fun i => a i) b
  simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hlaw

/-- **Forward reduction.** A random continuous function whose value at `y` is at most `c`
exactly when `h x + K(x, s; y, t) ≤ c` for every `x` in a finite set has the same law under
two `IsDLLaw` laws. -/
theorem map_eq_of_forward {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) {F : Field → C(ℝ, ℝ)} (hF : Measurable F) {D : Set ℝ} (hD : D.Finite)
    (h : ℝ → ℝ) (hFD : ∀ K y c, F K y ≤ c ↔ ∀ x ∈ D, h x + fieldAt K s t hst x y ≤ c) :
    (μ : Measure Field).map F = (ν : Measure Field).map F := by
  refine map_eq_of_cdf_eq hF fun m a b => ?_
  have hset : {K : Field | ∀ i, F K (a i) ≤ b i} = sepEvent s t hst D (range a) h (fiberMin a b)
    := by
    ext K
    rw [mem_ofPred_eq, forall_iff_fiberMin a b (fun y c => F K y ≤ c)
      (fun _ _ _ hc hy => hy.trans hc)]
    simp only [sepEvent, mem_ofPred_eq, hFD]
    exact ⟨fun hK x hx y hy => hK y hy x hx, fun hK y hy x hx => hK x hx y hy⟩
  rw [hset]
  exact measureReal_sepEvent_eq_of_finite hμ hν hst hD (finite_range a) _ _

/-- **Backward reduction.** A random continuous function whose value at `x` is at most `c`
exactly when `K(x, s; y, t) + g y ≤ c` for every `y` in a finite set has the same law under
two `IsDLLaw` laws. -/
theorem map_eq_of_backward {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) {F : Field → C(ℝ, ℝ)} (hF : Measurable F) {E : Set ℝ} (hE : E.Finite)
    (g : ℝ → ℝ) (hFE : ∀ K x c, F K x ≤ c ↔ ∀ y ∈ E, fieldAt K s t hst x y + g y ≤ c) :
    (μ : Measure Field).map F = (ν : Measure Field).map F := by
  refine map_eq_of_cdf_eq hF fun m a b => ?_
  have hset : {K : Field | ∀ i, F K (a i) ≤ b i} =
      sepEvent s t hst (range a) E (fun x => -fiberMin a b x) (fun y => -g y) := by
    ext K
    rw [mem_ofPred_eq, forall_iff_fiberMin a b (fun x c => F K x ≤ c)
      (fun _ _ _ hc hy => hy.trans hc)]
    simp only [sepEvent, mem_ofPred_eq, hFE]
    refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
    constructor <;> intro H <;> linarith
  rw [hset]
  exact measureReal_sepEvent_eq_of_finite hμ hν hst (finite_range a) hE _ _

/-- The heights of a finite wedge as a function on `ℝ` (zero off the sites). -/
@[expose] noncomputable def wedgeHeight (w : FiniteWedge) (x : ℝ) : ℝ :=
  if hx : x ∈ w.sites then w.height ⟨x, hx⟩ else 0

theorem wedgeHeight_coe (w : FiniteWedge) (x : w.sites) : wedgeHeight w x = w.height x := by
  simp [wedgeHeight, x.property]

/-- The backward finite-wedge profile `x ↦ max_{y ∈ sites} K(x, s; y, t) + g(y)`, DZ's
`K_{s,t} ◇ g` for a finite wedge `g`. -/
@[expose] noncomputable def bwdWedgeProfile (g : FiniteWedge) (s t : ℝ) (hst : s < t)
    (K : Field) : C(ℝ, ℝ) :=
  ⟨fun x => g.sites.attach.sup' (Finset.attach_nonempty_iff.mpr g.nonempty)
      (fun y => fieldAt K s t hst x y + g.height y), by
    refine Continuous.finset_sup'_apply _ fun y _ => ?_
    exact (fieldColumn s t hst y K).continuous.add continuous_const⟩

theorem bwdWedgeProfile_le_iff (g : FiniteWedge) (s t : ℝ) (hst : s < t) (K : Field)
    (x c : ℝ) :
    bwdWedgeProfile g s t hst K x ≤ c ↔
      ∀ y ∈ (g.sites : Set ℝ), fieldAt K s t hst x y + wedgeHeight g y ≤ c := by
  change g.sites.attach.sup' (Finset.attach_nonempty_iff.mpr g.nonempty)
    (fun y => fieldAt K s t hst x y + g.height y) ≤ c ↔ _
  simp only [Finset.sup'_le_iff, Finset.mem_attach, true_implies]
  constructor
  · intro H y hy
    simpa [wedgeHeight, Finset.mem_coe.mp hy] using H ⟨y, hy⟩
  · intro H y
    simpa [wedgeHeight_coe] using H y y.property

theorem measurable_bwdWedgeProfile (g : FiniteWedge) (s t : ℝ) (hst : s < t) :
    Measurable (bwdWedgeProfile g s t hst) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  refine Continuous.measurable ?_
  change Continuous fun K : Field => g.sites.attach.sup' (Finset.attach_nonempty_iff.mpr g.nonempty)
    (fun y => fieldAt K s t hst x y + g.height y)
  refine Continuous.finset_sup'_apply _ fun y _ => ?_
  exact (continuous_eval_const _).add continuous_const

theorem measurable_evolveWedgeProfile (w : FiniteWedge) (s t : ℝ) (hst : s < t) :
    Measurable (evolveWedgeProfile w s t hst) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun y => ?_
  refine Continuous.measurable ?_
  change Continuous fun K : Field => w.sites.attach.sup' (Finset.attach_nonempty_iff.mpr w.nonempty)
    (fun x => w.height x + fieldAt K s t hst x y)
  exact Continuous.finset_sup'_apply _ fun x _ => continuous_const.add (continuous_eval_const _)

theorem measurable_fieldRow (s t : ℝ) (hst : s < t) (x : ℝ) : Measurable (fieldRow s t hst x) :=
  (ContinuousMap.continuous_precomp _).measurable

theorem measurable_fieldColumn (s t : ℝ) (hst : s < t) (y : ℝ) :
    Measurable (fieldColumn s t hst y) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- **Forward finite-wedge profiles (DZ (17), `f ◇ K_{s,t} =d f ◇ L_{s,t}`).** -/
theorem map_evolveWedgeProfile_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (w : FiniteWedge) {s t : ℝ} (hst : s < t) :
    (μ : Measure Field).map (evolveWedgeProfile w s t hst) =
      (ν : Measure Field).map (evolveWedgeProfile w s t hst) := by
  refine map_eq_of_forward hμ hν hst (measurable_evolveWedgeProfile w s t hst)
    w.sites.finite_toSet (wedgeHeight w) fun K y c => ?_
  change evolveWedge K w s t hst y ≤ c ↔ _
  rw [evolveWedge_le_iff]
  constructor
  · intro H x hx
    simpa [wedgeHeight, Finset.mem_coe.mp hx] using H ⟨x, hx⟩
  · intro H x
    simpa [wedgeHeight_coe] using H x x.property

/-- **Backward finite-wedge profiles (DZ (17), `K_{s,t} ◇ g =d L_{s,t} ◇ g`).** -/
theorem map_bwdWedgeProfile_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (g : FiniteWedge) {s t : ℝ} (hst : s < t) :
    (μ : Measure Field).map (bwdWedgeProfile g s t hst) =
      (ν : Measure Field).map (bwdWedgeProfile g s t hst) :=
  map_eq_of_backward hμ hν hst (measurable_bwdWedgeProfile g s t hst) g.sites.finite_toSet
    (wedgeHeight g) (bwdWedgeProfile_le_iff g s t hst)

/-- **Rows.** `y ↦ K(x, s; y, t)` has the same law under two `IsDLLaw` laws. -/
theorem map_fieldRow_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) (x : ℝ) :
    (μ : Measure Field).map (fieldRow s t hst x) = (ν : Measure Field).map (fieldRow s t hst x) :=
  map_eq_of_forward hμ hν hst (measurable_fieldRow s t hst x) (finite_singleton x) (fun _ => 0)
    fun K y c => by simp [fieldRow, fieldAt]

/-- **Columns.** `x ↦ K(x, s; y, t)` has the same law under two `IsDLLaw` laws. -/
theorem map_fieldColumn_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) (y : ℝ) :
    (μ : Measure Field).map (fieldColumn s t hst y) =
      (ν : Measure Field).map (fieldColumn s t hst y) :=
  map_eq_of_backward hμ hν hst (measurable_fieldColumn s t hst y) (finite_singleton y)
    (fun _ => 0) fun K x c => by simp [fieldColumn, fieldAt]

end KPZIdentification.DZ

end
