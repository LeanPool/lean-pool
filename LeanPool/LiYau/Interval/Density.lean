/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Dirichlet

/-! # Local form elements and Borel versions of the interval carré du champ -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace LiYau.Interval
noncomputable section

instance full_support : (volume : Measure X).IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨x,hx⟩
  rw [unitInterval.volume_apply]
  let V := projIcc (0:ℝ) 1 zero_le_one ⁻¹' U
  have hv : IsOpen V := ho.preimage continuous_projIcc
  have h : (x:ℝ) ∈ V := by change projIcc _ _ _ _ ∈ U; rw [projIcc_of_mem _ x.property]; exact hx
  have hm : (x:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact x.property
  have hn := mem_closure_iff.mp hm V hv h
  apply ne_of_gt
  refine lt_of_lt_of_le ((hv.inter isOpen_Ioo).measure_pos volume hn) (measure_mono ?_)
  rintro y ⟨hy,hy'⟩
  refine ⟨projIcc 0 1 zero_le_one y,hy,?_⟩
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hy')]

/-- Agreement almost everywhere with a form-domain function on an open patch. -/
def OnPatch (U : Set X) (f : X → ℝ) : Prop :=
  ∃ u : F, ⇑(form.j u) =ᵐ[volume.restrict U] f

/-- The region where local form representatives exist. -/
def good (f : X → ℝ) : Set X := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ OnPatch U f}

/-- The local form-domain predicate for functions restricted to U. -/
def localForm (U : Set X) (f : X → ℝ) := U ⊆ good f

variable {U V : Set X} {f g : X → ℝ} {x : X}

lemma good_open (f : X → ℝ) : IsOpen (good f) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨U,ho,hx,h⟩
  exact mem_of_superset (ho.mem_nhds hx) fun y hy => ⟨U,ho,hy,h⟩

lemma OnPatch.mono (h : OnPatch U f) (hv : V ⊆ U) : OnPatch V f := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,ae_restrict_of_ae_restrict_of_subset hv hu⟩

lemma OnPatch.lin (h : OnPatch U f) (h' : OnPatch U g) (a b : ℝ) :
    OnPatch U (fun x => a*f x + b*g x) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  refine ⟨a • u + b • v,?_⟩
  rw [map_add,map_smul,map_smul]
  filter_upwards [hu,hv,ae_restrict_of_ae (Lp.coeFn_add (a • form.j u) (b • form.j v)),
    ae_restrict_of_ae (Lp.coeFn_smul a (form.j u)),ae_restrict_of_ae (Lp.coeFn_smul b (form.j v))]
    with y hy hy' he ha hb
  rw [he,Pi.add_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hy,hy']

lemma OnPatch.const (U : Set X) (c : ℝ) : OnPatch U (fun _ => c) :=
  ⟨classical _ _ (fun x => hasDerivAt_const x c) continuous_const,
    ae_restrict_of_ae (classical_value _ _ (fun x => hasDerivAt_const x c) continuous_const)⟩

lemma OnPatch.add_const (h : OnPatch U f) (c : ℝ) : OnPatch U (fun x => f x + c) := by
  simpa only [one_mul] using h.lin (OnPatch.const U c) 1 1

lemma OnPatch.cont (h : OnPatch U f) :
    ∃ p : X → ℝ, Continuous p ∧ p =ᵐ[volume.restrict U] f := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨p,hp,he,_⟩ := representative u
  exact ⟨_,acContinuous hp,EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae he)) hu⟩

/-- A continuous representative near a point of the interval. -/
def ContinuousGerm (f : X → ℝ) (x : X) (p : X → ℝ) : Prop :=
  Continuous p ∧ ∃ V, IsOpen V ∧ x ∈ V ∧ p =ᵐ[volume.restrict V] f

/-- The value of a continuous local representative, or zero if none exists. -/
def precise (f : X → ℝ) (x : X) : ℝ := by
  classical
  exact if h : ∃ p, ContinuousGerm f x p then h.choose x else 0

lemma precise_eq (ho : IsOpen U) (hg : Continuous g) (he : g =ᵐ[volume.restrict U] f) :
    EqOn (precise f) g U := by
  intro x hx
  have h : ∃ p, ContinuousGerm f x p := ⟨g,hg,U,ho,hx,he⟩
  rw [precise,dite_eq_left h]
  obtain ⟨hc,V,hv,hx',hp⟩ := h.choose_spec
  have hi := hv.inter ho
  have hh : h.choose =ᵐ[volume.restrict (V ∩ U)] g :=
    EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hp)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right he.symm)
  exact Measure.eqOn_of_ae_eq hh hc.continuousOn hg.continuousOn
    (by rw [hi.interior_eq]; exact subset_closure) ⟨hx',hx⟩

/-- Extend the precise representative to the real line by projecting to the interval. -/
def ext (f : X → ℝ) (t : ℝ) := precise f (projIcc 0 1 zero_le_one t)

/-- Differentiate the precise representative within the interval. -/
def slopeD (f : X → ℝ) : X → ℝ :=
  (good f).indicator (fun x => deriv (ext f) x)

/-- The squared spatial slope, giving the interval energy density. -/
def gamma (f : X → ℝ) (x : X) := slopeD f x ^ 2
/-- The product of spatial slopes, giving the polarized interval energy density. -/
def cross (f g : X → ℝ) (x : X) := slopeD f x * slopeD g x

lemma slopeD_meas (f : X → ℝ) : Measurable (slopeD f) :=
  ((measurable_deriv _).comp measurable_subtype_coe).indicator (good_open f).measurableSet

lemma slopeD_eq (ho : IsOpen U) (hx : x ∈ U) (he : f =ᵐ[volume.restrict U] g) :
    slopeD f x = slopeD g x := by
  have step {a b : X → ℝ} (hab : a =ᵐ[volume.restrict U] b) (ha : x ∈ good a) :
      x ∈ good b ∧ slopeD a x = slopeD b x := by
    obtain ⟨V,hv,hx',⟨u,hu⟩⟩ := ha
    have hi := hv.inter ho
    have h1 : ⇑(form.j u) =ᵐ[volume.restrict (V ∩ U)] a :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hu
    have h2 := h1.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_right hab)
    have hm : x ∈ V ∩ U := ⟨hx',hx⟩
    have hb : x ∈ good b := ⟨_,hi,hm,u,h2⟩
    refine ⟨hb,?_⟩
    rw [slopeD,slopeD,indicator_of_mem (show x ∈ good a from ⟨_,hi,hm,u,h1⟩),indicator_of_mem hb]
    apply Filter.EventuallyEq.deriv_eq
    obtain ⟨p,hp,ep⟩ := OnPatch.cont (show OnPatch (V ∩ U) a from ⟨u,h1⟩)
    have hq := ep.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_right hab)
    have H := (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt (x := (x:ℝ))
    filter_upwards [H.preimage_mem_nhds (hi.mem_nhds (by
      rw [projIcc_of_mem _ x.property]
      exact hm))]
      with t ht
    exact (precise_eq hi hp ep ht).trans (precise_eq hi hp hq ht).symm
  by_cases ha : x ∈ good f
  · exact (step he ha).2
  have hb : x ∉ good g := fun h => ha (step he.symm h).1
  simp [slopeD,ha,hb]

lemma slopeD_add_const (f : X → ℝ) (c : ℝ) (x : X) :
    slopeD (fun z => f z + c) x = slopeD f x := by
  by_cases h : x ∈ good f
  · obtain ⟨U,ho,hx,hf⟩ := h
    obtain ⟨p,hp,he⟩ := hf.cont
    have hc : (fun z => p z + c) =ᵐ[volume.restrict U] (fun z => f z + c) :=
      he.mono fun _ hz => congrArg (· + c) hz
    rw [slopeD,slopeD,indicator_of_mem (show x ∈ good (fun z => f z + c) from
      ⟨_,ho,hx,hf.add_const c⟩),indicator_of_mem (show x ∈ good f from ⟨_,ho,hx,hf⟩),
      ← deriv_add_const (f := ext f) c]
    apply Filter.EventuallyEq.deriv_eq
    have H := (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt (x := (x:ℝ))
    filter_upwards [H.preimage_mem_nhds (ho.mem_nhds (by
      rw [projIcc_of_mem _ x.property]
      exact hx))]
      with t ht
    exact (precise_eq ho (hp.add continuous_const) hc ht).trans
      (congrArg (· + c) (precise_eq ho hp he ht)).symm
  have hn : x ∉ good (fun z => f z + c) := by
    rintro ⟨U,ho,hx,hf⟩
    exact h ⟨_,ho,hx,by simpa using hf.add_const (-c)⟩
  simp [slopeD,h,hn]

lemma cross_cs (f g : X → ℝ) (x : X) :
    |cross f g x| ≤ Real.sqrt (gamma f x) * Real.sqrt (gamma g x) := by
  simp [cross,gamma,abs_mul,Real.sqrt_sq_eq_abs]

end
end LiYau.Interval
