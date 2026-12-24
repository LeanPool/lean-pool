/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Local weak heat equation (Definition `def:weak-solution`)

F carries the form norm. The data used here are the continuous inclusion in
L² and the bounded bilinear energy pairing. These definitions work even for
forms without the Markov property. Strong locality is isolated below.

We quantify over compact time windows inside I and relatively compact open
patches inside U. The local F-valued representative is extended by zero
outside the time window if necessary. Tests are supported in its interior.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace LiYau

/-- A form domain with a continuous map into `L²` and a continuous energy pairing. -/
structure FormData {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The `L²` representative of an element of the form domain. -/
  j : F →L[ℝ] Lp ℝ 2 μ
  /-- The continuous real bilinear energy pairing on the form domain. -/
  energy : F →L[ℝ] F →L[ℝ] ℝ

namespace FormData

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (D : FormData μ F)

/-- Pairing with φ in L², as a continuous functional on the form domain. -/
noncomputable def mass (φ : F) : F →L[ℝ] ℝ := (innerSL ℝ (D.j φ)).comp D.j

lemma mass_eq (φ f : F) : D.mass φ f = ∫ x, D.j f x * D.j φ x ∂μ := by
  change inner ℝ (D.j φ) (D.j f) = _
  rw [L2.inner_def]
  simp [RCLike.inner_apply]

/-- Equality in space holds a.e. for almost every time in the window. -/
def Lift (u : ℝ → X → ℝ) (J : Set ℝ) (O : Set X) (f : ℝ → F) : Prop :=
  MemLp f 2 volume ∧ ∀ᵐ s ∂(volume : Measure ℝ), s ∈ J →
    ∀ᵐ x ∂μ, x ∈ O → D.j (f s) x = u s x

variable [TopologicalSpace X]

/-- A form-domain test function supported almost everywhere on a compact subset of `O`. -/
def Test (O : Set X) (φ : F) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ O ∧ ∀ᵐ x ∂μ, x ∉ K → D.j φ x = 0

/-- Only the zero-constant case of strong locality is needed for independence. -/
def Local : Prop :=
  ∀ O : Set X, IsOpen O → ∀ φ : F, D.Test O φ → ∀ f : F,
    (∀ᵐ x ∂μ, x ∈ O → D.j f x = 0) → D.energy f φ = 0

/-- The integrated identity on one patch. The sign corresponds to
E(f,φ) = −⟨Lf,φ⟩. -/
def Equation (J : Set ℝ) (O : Set X) (f : ℝ → F) : Prop :=
  ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → tsupport ζ ⊆ interior J →
    ∀ φ : F, D.Test O φ →
    (∫ s, deriv ζ s * D.mass φ (f s)) = ∫ s, ζ s * D.energy (f s) φ

/-- A measurable weak heat solution with a local form-domain lift on each compact patch. -/
def Weak (I : Set ℝ) (U : Set X) (u : ℝ → X → ℝ) : Prop :=
  Measurable ((I ×ˢ U).indicator (fun q : ℝ × X => u q.1 q.2)) ∧
  ∀ J : Set ℝ, IsCompact J → OrdConnected J → J ⊆ I →
    ∀ O : Set X, IsOpen O → IsCompact (closure O) → closure O ⊆ U →
      ∃ f, D.Lift u J O f ∧ D.Equation J O f

variable {D} {u : ℝ → X → ℝ} {J I : Set ℝ} {O U : Set X} {f g : ℝ → F}

lemma mass_congr {φ a b : F} (hφ : D.Test O φ)
    (h : ∀ᵐ x ∂μ, x ∈ O → D.j a x = D.j b x) : D.mass φ a = D.mass φ b := by
  obtain ⟨K,_,hk,hz⟩ := hφ
  rw [mass_eq,mass_eq]
  apply integral_congr_ae
  filter_upwards [h,hz] with x hx hx'
  by_cases hK : x ∈ K
  · rw [hx (hk hK)]
  simp [hx' hK]

lemma energy_congr (hl : D.Local) (ho : IsOpen O) {φ a b : F} (hφ : D.Test O φ)
    (h : ∀ᵐ x ∂μ, x ∈ O → D.j a x = D.j b x) : D.energy a φ = D.energy b φ := by
  have hh := hl O ho φ hφ (a-b) (by
    rw [map_sub]
    filter_upwards [h,Lp.coeFn_sub (D.j a) (D.j b)] with x hx he
    intro hxO
    rw [he,Pi.sub_apply,hx hxO,sub_self])
  rw [map_sub] at hh
  exact sub_eq_zero.mp hh

/-- Any local representative gives exactly the same weak equation. -/
lemma Equation.changeLift (he : D.Equation J O f) (hl : D.Local) (ho : IsOpen O)
    (hf : D.Lift u J O f) (hg : D.Lift u J O g) : D.Equation J O g := by
  intro ζ hζ hs φ hφ
  have ha : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ J →
      ∀ᵐ x ∂μ, x ∈ O → D.j (g s) x = D.j (f s) x := by
    filter_upwards [hf.2,hg.2] with s h1 h2
    intro hj
    filter_upwards [h1 hj,h2 hj] with x h3 h4
    exact fun hx => (h4 hx).trans (h3 hx).symm
  refine Eq.trans (integral_congr_ae ?_) ((he ζ hζ hs φ hφ).trans (integral_congr_ae ?_))
  · filter_upwards [ha] with s h
    by_cases hj : s ∈ J
    · rw [mass_congr hφ (h hj)]
    have hz : deriv ζ s = 0 := by
      by_contra hn
      exact hj (interior_subset (hs (tsupport_deriv_subset (subset_closure hn))))
    simp [hz]
  · filter_upwards [ha] with s h
    by_cases hj : s ∈ J
    · rw [energy_congr hl ho hφ (h hj)]
    have hz : ζ s = 0 := by
      by_contra hn
      exact hj (interior_subset (hs (subset_closure hn)))
    simp [hz]

lemma Weak.restrict [OpensMeasurableSpace X] (hu : D.Weak I U u)
    {I' : Set ℝ} {U' : Set X} (hi : IsOpen I') (ho : IsOpen U') (hi' : I' ⊆ I)
    (ho' : U' ⊆ U) : D.Weak I' U' u := by
  constructor
  · have hh := hu.1.indicator (hi.prod ho).measurableSet
    rwa [indicator_indicator,inter_eq_left.mpr (prod_mono hi' ho')] at hh
  · exact fun J hc hj hJ O hO hk hU => hu.2 J hc hj (hJ.trans hi') O hO hk (hU.trans ho')

lemma Weak.translate (hu : D.Weak I U u) (a : ℝ) :
    D.Weak ((fun t => a+t) ⁻¹' I) U (fun t => u (a+t)) := by
  constructor
  · have hh := hu.1.comp (show Measurable (fun q : ℝ × X => (a+q.1,q.2)) by fun_prop)
    convert hh using 1
    ext q
    simp only [Function.comp_apply,indicator]
    split_ifs with h h' h' <;> first | rfl | exact False.elim (h' h) | exact False.elim (h h')
  intro K hk hconn hK V hv hvc hvU
  let e := Homeomorph.addLeft a
  obtain ⟨w,hw,he⟩ := hu.2 (e '' K) (hk.image e.continuous)
    (hconn.isPreconnected.image e e.continuous.continuousOn).ordConnected
    (image_subset_iff.mpr hK) V hv hvc hvU
  have mp := measurePreserving_add_left (volume : Measure ℝ) a
  refine ⟨fun t => w (a+t),⟨hw.1.comp_measurePreserving mp,?_⟩,?_⟩
  · filter_upwards [mp.quasiMeasurePreserving.ae hw.2] with s h
    exact fun hs => h (mem_image_of_mem e hs)
  intro ζ hζ hs φ hφ
  have hζ' : ContDiff ℝ ∞ (fun t => ζ (t-a)) := hζ.comp (by fun_prop)
  have hs' : tsupport (fun t => ζ (t-a)) ⊆ interior (e '' K) := by
    rw [← e.image_interior]
    intro t ht
    have hh := tsupport_comp_subset_preimage ζ
      (show Continuous (fun t => t-a) by fun_prop) ht
    exact ⟨t-a,hs hh,show a+(t-a) = t by ring⟩
  have hh := he _ hζ' hs' φ hφ
  rw [← integral_add_left_eq_self _ a,← integral_add_left_eq_self
    (fun s => ζ (s-a) * D.energy (w s) φ) a] at hh
  simpa only [deriv_comp_sub_const,add_sub_cancel_left] using hh

/-- Positivity is an almost-everywhere condition, even on a closed cylinder. -/
def Positive (μ : Measure X) (K : Set (ℝ × X)) (v : ℝ → X → ℝ) : Prop :=
  ∀ᵐ q ∂((volume : Measure ℝ).prod μ), q ∈ K → 0 < v q.1 q.2

omit [TopologicalSpace X] in
lemma Positive.translate [SFinite μ] {K : Set (ℝ × X)} (h : Positive μ K u) (a : ℝ) :
    Positive μ ((fun q : ℝ × X => (a+q.1,q.2)) ⁻¹' K) (fun t => u (a+t)) :=
  ((measurePreserving_add_left (volume : Measure ℝ) a).prod
    (MeasurePreserving.id μ)).quasiMeasurePreserving.ae h

end FormData
end LiYau
