/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.ProfileFail

import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.SupComp
import LeanPool.KPZDirectedLandscape.Identification.Existence.IsDLLaw

/-!
# One copy of the triple `(R, L, M)`

* the joint laws of the outer data `X = ((R, L_{0,s}), M_{t,1})` with the middle slabs
  (`map_outer_midM`, `map_outer_midL`);
* `M_s` and `M_t` as suprema over the middle slab (`ae_interpVec_start`, `ae_interpVec_end`), with
  the locality of `interpVec` in the fields;
* the failure probability of the sheet events, the profiles being random (`sheet_fail_triple_le`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZDirectedLandscape.Brownian KPZIdentification.Transport
  KPZIdentification.Existence PathLaws.DL.Draft

variable {k : ℕ}

/-- `M_s` depends on `L` only through the slab `L_{0,s}`. -/
theorem interpVec_congr_start {y : Fin k → ℝ} {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    {R : Fin k → C(ℝ, ℝ)} {L L' M : Field} (h : fieldSlab 0 s h0 L = fieldSlab 0 s h0 L') :
    interpVec y s (R, L, M) = interpVec y s (R, L', M) := by
  funext i
  simp only [interpVec, interpValue, dite_eq_left h0, dite_eq_left h1]
  refine iSup_congr fun p => ?_
  have := DFunLike.congr_fun h p
  simp only [fieldSlab_apply] at this
  rw [this]

/-- `M_t` depends on `M` only through the slab `M_{t,1}`. -/
theorem interpVec_congr_end {y : Fin k → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    {R : Fin k → C(ℝ, ℝ)} {L M M' : Field} (h : fieldSlab t 1 h1 M = fieldSlab t 1 h1 M') :
    interpVec y t (R, L, M) = interpVec y t (R, L, M') := by
  funext i
  simp only [interpVec, interpValue, dite_eq_left h0, dite_eq_left h1]
  refine iSup_congr fun p => ?_
  have := DFunLike.congr_fun h (p.2, y i)
  simp only [fieldSlab_apply] at this
  rw [this]

variable {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} {μ : FieldLaw} {a : Fin k → ℝ}
  {s t : ℝ}

/-- The law of the outer data `((R, L_{0,s}), M_{t,1})`. -/
@[expose] noncomputable def outerLaw (a : Fin k → ℝ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (μ : FieldLaw) (h0 : 0 < s)
    (ht : t < 1) : Measure (((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) :=
  ((horizonLaw a).prod ((dovFieldLaw P : Measure Field).map (fieldSlab 0 s h0))).prod
    ((μ : Measure Field).map (fieldSlab t 1 ht))

instance (h0 : 0 < s) (ht : t < 1) : IsProbabilityMeasure (outerLaw a P μ h0 ht) := by
  unfold outerLaw; infer_instance

theorem measurable_outer_midM (h0 : 0 < s) (hst : s < t) (ht : t < 1) :
    Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field =>
      (outerData h0 ht ω, fieldSlab s t hst ω.2.2) :=
  (measurable_outerData h0 ht).prodMk
    ((measurable_fieldSlab s t hst).comp (measurable_snd.comp measurable_snd))

theorem measurable_outer_midL (h0 : 0 < s) (hst : s < t) (ht : t < 1) :
    Measurable fun ω : (Fin k → C(ℝ, ℝ)) × Field × Field =>
      (outerData h0 ht ω, fieldSlab s t hst ω.2.1) :=
  (measurable_outerData h0 ht).prodMk
    ((measurable_fieldSlab s t hst).comp (measurable_fst.comp measurable_snd))

theorem map_outer_midM (hμ : IsDLLaw μ) (h0 : 0 < s) (hst : s < t) (ht : t < 1) :
    (tripleLaw a P μ).map (fun ω => (outerData h0 ht ω, fieldSlab s t hst ω.2.2)) =
      (outerLaw a P μ h0 ht).prod ((μ : Measure Field).map (fieldSlab s t hst)) := by
  have hslab := measurable_fieldSlab s t hst
  have hmid : (μ : Measure Field).map (fun K => (fieldSlab t 1 ht K, fieldSlab s t hst K)) =
      ((μ : Measure Field).map (fieldSlab t 1 ht)).prod
        ((μ : Measure Field).map (fieldSlab s t hst)) := by
    have h1 := congrArg (Measure.map Prod.swap) (map_slab_pair hμ hst ht)
    rw [Measure.map_map measurable_swap (hslab.prodMk (measurable_fieldSlab t 1 ht)),
      Measure.prod_swap] at h1
    exact h1
  exact map_rearrange_third (measurable_fieldSlab 0 s h0) (measurable_fieldSlab t 1 ht) hslab hmid

theorem map_outer_midL (hν : IsDLLaw (dovFieldLaw P)) (h0 : 0 < s) (hst : s < t) (ht : t < 1) :
    (tripleLaw a P μ).map (fun ω => (outerData h0 ht ω, fieldSlab s t hst ω.2.1)) =
      (outerLaw a P μ h0 ht).prod ((dovFieldLaw P : Measure Field).map (fieldSlab s t hst)) :=
  map_rearrange_second (measurable_fieldSlab 0 s h0) (measurable_fieldSlab t 1 ht)
    (measurable_fieldSlab s t hst) (map_slab_pair hν h0 hst)

theorem map_outer (hμ : IsDLLaw μ) (h0 : 0 < s) (hst : s < t) (ht : t < 1) :
    (tripleLaw a P μ).map (outerData h0 ht) = outerLaw a P μ h0 ht := by
  have h1 := congrArg (Measure.map Prod.fst) (map_outer_midM (a := a) (P := P) hμ h0 hst ht)
  rw [Measure.map_map measurable_fst (measurable_outer_midM h0 hst ht), Measure.map_fst_prod,
    measure_univ, one_smul] at h1
  exact h1

/-- `Hc` is the continuous version of the profiles `R_i ◇ L_{0,s}` in the configuration `ω`. -/
@[expose] def IsProfile (Hc : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → Fin k → C(ℝ, ℝ)) (h0 : 0 < s)
    (ω : (Fin k → C(ℝ, ℝ)) × Field × Field) : Prop :=
  ∀ i z, Hc (ω.1, fieldSlab 0 s h0 ω.2.1) i z = compFromZero (ω.1 i) ω.2.1 h0 z ∧
    IsLUB (range fun x => ω.1 i x + fieldSlab 0 s h0 ω.2.1 (x, z))
      (compFromZero (ω.1 i) ω.2.1 h0 z)

variable {Hc : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → Fin k → C(ℝ, ℝ)} {y : Fin k → ℝ}

theorem ae_isProfile (hμ : IsDLLaw μ) (h0 : 0 < s) (hst : s < t) (ht : t < 1)
    (hHc : ∀ᵐ p ∂((horizonLaw a).prod ((dovFieldLaw P : Measure Field).map (fieldSlab 0 s h0))),
      ∀ i z, Hc p i z = leftComp (p.1 i) p.2 z ∧
        IsLUB (range fun x => p.1 i x + p.2 (x, z)) (leftComp (p.1 i) p.2 z)) :
    ∀ᵐ ω ∂(tripleLaw a P μ), IsProfile Hc h0 ω := by
  have h1 : ∀ᵐ x ∂(outerLaw a P μ h0 ht), ∀ i z, Hc x.1 i z = leftComp (x.1.1 i) x.1.2 z ∧
      IsLUB (range fun x' => x.1.1 i x' + x.1.2 (x', z)) (leftComp (x.1.1 i) x.1.2 z) :=
    Measure.quasiMeasurePreserving_fst.ae hHc
  rw [← map_outer hμ h0 hst ht] at h1
  exact ae_of_ae_map (measurable_outerData h0 ht).aemeasurable h1

/-- `M_s(y_i)` is a supremum over the middle slab of `M`. -/
theorem ae_interpVec_start (hμ : IsDLLaw μ) (h0 : 0 < s) (hst : s < t) (ht : t < 1)
    (hprof : ∀ᵐ ω ∂(tripleLaw a P μ), IsProfile Hc h0 ω) :
    ∀ᵐ ω ∂(tripleLaw a P μ), ∀ i, interpVec y s ω i =
      midSup (Hc (outerData h0 ht ω).1 i) (colProfiles y (outerData h0 ht ω).2 i)
        (fieldSlab s t hst ω.2.2) := by
  have h1 := hμ.2.1
  unfold metric_composition at h1
  rw [← tripleLaw_map_snd_snd (a := a) (P := P) (μ := μ)] at h1
  have h2 := ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable h1
  filter_upwards [hprof, h2] with ω h3 h4 i
  have e : (⇑(Hc (outerData h0 ht ω).1 i) : ℝ → ℝ) = compFromZero (ω.1 i) ω.2.1 h0 :=
    funext fun z => (h3 i z).1
  rw [e]
  exact interpValue_eq_midSup_start h0 hst ht (fun x => (h3 i x).2)
    fun x => h4 s t 1 x (y i) hst ht

/-- `M_t(y_i)` is a supremum over the middle slab of `L`. -/
theorem ae_interpVec_end (hν : IsDLLaw (dovFieldLaw P)) (h0 : 0 < s) (hst : s < t) (ht : t < 1)
    (hprof : ∀ᵐ ω ∂(tripleLaw a P μ), IsProfile Hc h0 ω) :
    ∀ᵐ ω ∂(tripleLaw a P μ), ∀ i, interpVec y t ω i =
      midSup (Hc (outerData h0 ht ω).1 i) (colProfiles y (outerData h0 ht ω).2 i)
        (fieldSlab s t hst ω.2.1) := by
  have h1 := hν.2.1
  unfold metric_composition at h1
  rw [← tripleLaw_map_snd_fst (a := a) (P := P) (μ := μ)] at h1
  have h2 := ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable h1
  filter_upwards [hprof, h2] with ω h3 h4 i
  have e : (⇑(Hc (outerData h0 ht ω).1 i) : ℝ → ℝ) = compFromZero (ω.1 i) ω.2.1 h0 :=
    funext fun z => (h3 i z).1
  rw [e]
  exact interpValue_eq_midSup_end h0 hst ht (fun x => (h3 i x).2)
    fun x z => h4 0 s t x z h0 hst

/-- The sheet events, for the random profiles and the independent middle slab of a pre-landscape. -/
theorem sheet_fail_triple_le {σ : FieldLaw} (hσ : IsDLLaw σ) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {ℓ c A θ τ : ℝ} (hs : ScaleOK ℓ c A θ y)
    (hlog : Real.log (c ^ 3) = -ℓ) (h0 : 0 < s) (hst : s < t) (ht : t < 1) (hr : t - s = c ^ 3)
    (hHm : Measurable Hc) {Z : (Fin k → C(ℝ, ℝ)) × Field × Field → C(ℝ × ℝ, ℝ)}
    (hZ : Measurable Z) (hlaw : (tripleLaw a P μ).map (fun ω => (outerData h0 ht ω, Z ω)) =
      (outerLaw a P μ h0 ht).prod ((σ : Measure Field).map (fieldSlab s t hst)))
    {b : ℝ≥0∞} (hb : outerLaw a P μ h0 ht
      {x | ¬ProfileGood ℓ c A τ y (Hc x.1) (colProfiles y x.2)} ≤ b) :
    tripleLaw a P μ {ω | ¬SheetAll ℓ c (Hc (outerData h0 ht ω).1)
      (colProfiles y (outerData h0 ht ω).2) (Z ω)} ≤
      b + (k + 1) * ((gridN ℓ c + 2) * (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K}) := by
  have hE := measurableSet_sheetAll ℓ c
    (H := fun x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) => Hc x.1)
    (V := fun x => colProfiles y x.2) (hHm.comp measurable_fst)
    ((measurable_colProfiles y).comp measurable_snd)
  refine (Measure.le_map_apply ((measurable_outerData h0 ht).prodMk hZ).aemeasurable
    {p | ¬SheetAll ℓ c (Hc p.1.1) (colProfiles y p.1.2) p.2}).trans ?_
  rw [hlaw]
  exact (prod_le_compl_add hE.compl
    (G := {x | ProfileGood ℓ c A τ y (Hc x.1) (colProfiles y x.2)}) fun x hx =>
      sheetAll_fail_le hσ hP hM hs hx hlog hst h0.le ht.le hr).trans (add_le_add hb le_rfl)

end KPZIdentification.DZ.Coupling

end
