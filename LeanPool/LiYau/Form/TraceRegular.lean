/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PotentialRegular

/-! # A single regular representative on the entire strip -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
variable [Nonempty X] {I : Set ℝ} {T : ℝ}

omit [Nonempty X] [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [μ.Regular] [CompleteSpace F] [SecondCountableTopology X] in
theorem PositiveTrace.agrees {ν : Measure X} (q : PositiveTrace μ p I v ν)
    (hi : IsOpen I) (hw : D.Weak I univ v) :
    ∀ᵐ r ∂((volume : Measure ℝ).prod μ).restrict (I ×ˢ univ),
      v r.1 r.2 = ∫ y, p r.1 r.2 y ∂ν := by
  classical
  let W := I ×ˢ (univ : Set X)
  let f := W.indicator (fun r => v r.1 r.2)
  let g := W.indicator (fun r => ∫ y, p r.1 r.2 y ∂ν)
  have a : Measurable f := hw.1
  have b : Measurable g := by
    convert q.2.2.2.2.measurable_piecewise (g := fun _ => 0)
      continuousOn_const (hi.measurableSet.prod MeasurableSet.univ) using 1
    ext x
    simp [g,W,indicator,piecewise]
  have E : f =ᵐ[(volume : Measure ℝ).prod μ] g := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun a b)).mpr
    filter_upwards [q.2.2.1] with t ht
    by_cases h : t ∈ I
    · filter_upwards [ht h] with x hx
      simp [f,g,W,h,hx]
    · filter_upwards with x
      simp [f,g,W,h]
  apply (ae_restrict_iff' (hi.measurableSet.prod MeasurableSet.univ)).mpr
  filter_upwards [E] with r hr h
  exact (indicator_of_mem h _).symm.trans (hr.trans (indicator_of_mem h _))

include K m

theorem regular_positive (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t)
    (hw : D.Weak I univ v) (hu : Positive μ (I ×ˢ univ) v) :
    ∃ w : ℕ → ℝ → X → ℝ,
      (∀ᵐ r ∂((volume : Measure ℝ).prod μ).restrict (I ×ˢ univ), v r.1 r.2 = w 0 r.1 r.2) ∧
      (∀ t ∈ I, ∀ x, 0 < w 0 t x) ∧
      (∀ k, D.RegularOn I univ (w k) (w (k+1))) ∧
      ∀ T > 0, Ioo 0 T ⊆ I → h.SolutionLY d T A Λ δ v (w 0) := by
  let : ProperSpace X := h.intrinsic_proper d m
  obtain ⟨ν,q,_⟩ := K.positive_trace h d m hA hΛ hδ L hi hc h0 hp hw hu
  let : ν.Regular := q.1
  have E : potentialJet p ν 0 = fun t x => ∫ y, p t x y ∂ν := by
    ext t x
    simp [potentialJet]
  refine ⟨potentialJet p ν,?_,?_,K.potential_regular h d m hA hΛ hδ L hi hc h0 hp
    (ν := ν) (fun t ht x => (q.2.2.2.1 t ht x).1),?_⟩
  · rw [E]
    exact q.agrees hi hw
  · rw [E]
    exact fun t ht x => (q.2.2.2.1 t ht x).2
  · intro T _ j
    rw [E]
    exact K.trace_LY h d m hA hΛ hδ L ⟨q.1,q.2.1,q.2.2.1.mono fun _ e ht => e (j ht),
      fun t ht => q.2.2.2.1 t (j ht),q.2.2.2.2.mono (prod_mono j (Subset.refl _))⟩

theorem positive_weak_forever_LY (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hw : D.Weak (Ioi 0) univ v)
    (hu : Positive μ (Ioi 0 ×ˢ univ) v) :
    ∃ w, ∀ T > 0, h.SolutionLY d T A Λ δ v w := by
  obtain ⟨w,_,_,_,e⟩ := K.regular_positive (I := Ioi 0) h d m hA hΛ hδ L isOpen_Ioi ordConnected_Ioi
    self_mem_nhdsWithin (fun _ ht => ht) hw hu
  exact ⟨w 0,fun T hT => e T hT Ioo_subset_Ioi_self⟩
end Kernel
end
end LiYau.FormData.IsDirichlet
