/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Transfer
public import LeanPool.LiYau.Form.Version
public import LeanPool.LiYau.Form.Evolution

/-! # Representation and Li–Yau with the representative constructed by weak PHI -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] [Nonempty X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : LinkKernel X)
  {D : FormData G.μ F} {A Λ δ T r₀ C : ℝ} {u : ℝ → X → ℝ}
  (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
  (hc : FormData.Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
  (hr : D.AcceptsRegular G.S) (hphi : D.WeakPHI r₀ C) (hr₀ : 0 < r₀) (hC : 0 < C)

include hA hΛ hδ hLY hc hd hr hphi hr₀ hC

/-- Equation representation and Proposition positive for one continuous
version constructed from the integrated equation and weak PHI. -/
theorem form_LY_of_weakPHI (hw : D.PositiveWeak T u) (hT : 0 < T) :
    ∃ v : ℝ → X → ℝ, D.Weak (Ioo 0 T) univ v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x) ∧
      (∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ Ioo 0 T, ∀ x,
        Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν) ∧
      ∃ w : ℝ → X → ℝ,
        ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
        ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (v t x)) ∧
          ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  obtain ⟨v,hv,hcv,he,hp⟩ := hw.1.positive_version hd hphi hr₀ hC isOpen_Ioo isOpen_univ hw.2
  have pos : ∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x := fun t ht x => hp (t,x) ⟨ht,mem_univ _⟩
  exact ⟨v,hv,he,hcv,pos,
    G.representation_from_form hA hΛ hδ hLY hc hd hr hw.1 hcv pos he hT,
    G.positive_LY_from_form hA hΛ hδ hLY hc hd hr hw.1 hcv pos he hT⟩

/-- A single initial measure for the entire positive time axis. -/
theorem form_representation_forever_of_weakPHI (hw : D.Weak (Ioi 0) univ u)
    (hp : FormData.Positive G.μ (Ioi 0 ×ˢ univ) u) :
    ∃ v : ℝ → X → ℝ, D.Weak (Ioi 0) univ v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioi 0 ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      (∀ t > 0, ∀ x, 0 < v t x) ∧
      ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t > 0, ∀ x,
        Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  obtain ⟨v,hv,hcv,he,hpos⟩ := hw.positive_version hd hphi hr₀ hC isOpen_Ioi isOpen_univ hp
  have pos : ∀ t > 0, ∀ x, 0 < v t x := fun t ht x => hpos (t,x) ⟨ht,mem_univ _⟩
  exact ⟨v,hv,he,hcv,pos,
    G.representation_from_form_forever hA hΛ hδ hLY hc hd hr hw hcv pos he⟩



omit hphi hr₀ hC
variable (hel : D.EllipticContinuity)
include hel

omit [Nonempty X] in
/-- Derive the weak comparison input from kernel LY and spatial elliptic continuity. -/
theorem form_weakPHI_of_LY : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ D.WeakPHI r C := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  obtain ⟨r,C,_,hr0,_,hC,_,hphi,_⟩ := G.i_to_PHI_PE one_pos
    ⟨A+Λ,δ,by linarith,hδ,G.toHeatKernelSpace.LY_mono hLY (by linarith) (by norm_num; linarith)⟩
  exact ⟨r,C,hr0,by linarith,FormData.weakPHI_of_regular hc hd hel hr hphi⟩

theorem form_LY_of_elliptic (hw : D.PositiveWeak T u) (hT : 0 < T) :
    ∃ v : ℝ → X → ℝ, D.Weak (Ioo 0 T) univ v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x) ∧
      (∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ Ioo 0 T, ∀ x,
        Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν) ∧
      ∃ w : ℝ → X → ℝ,
        ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
        ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (v t x)) ∧
          ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  obtain ⟨_,_,hr₀,hC,hphi⟩ := G.form_weakPHI_of_LY hA hΛ hδ hLY hc hd hr hel
  exact G.form_LY_of_weakPHI hA hΛ hδ hLY hc hd hr hphi hr₀ hC hw hT

theorem form_representation_forever_of_elliptic (hw : D.Weak (Ioi 0) univ u)
    (hp : FormData.Positive G.μ (Ioi 0 ×ˢ univ) u) :
    ∃ v : ℝ → X → ℝ, D.Weak (Ioi 0) univ v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioi 0 ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      (∀ t > 0, ∀ x, 0 < v t x) ∧
      ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t > 0, ∀ x,
        Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν := by
  obtain ⟨_,_,hr₀,hC,hphi⟩ := G.form_weakPHI_of_LY hA hΛ hδ hLY hc hd hr hel
  exact G.form_representation_forever_of_weakPHI hA hΛ hδ hLY hc hd hr hphi hr₀ hC hw hp

end LiYau.LinkKernel
