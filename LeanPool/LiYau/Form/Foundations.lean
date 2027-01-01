/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelContinuity
public import LeanPool.LiYau.Form.Representation
public import LeanPool.LiYau.Form.Identity

/-! # Weak solutions from the integrated equation under kernel Li–Yau

The form and kernel interfaces are identified explicitly. Neither a
regularity result for weak solutions nor a weak-solution predicate is input.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : LinkKernel X)
  {D : FormData G.μ F} {A Λ δ T : ℝ} {u : ℝ → X → ℝ}
  (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
  (hc : FormData.Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
  (hr : D.AcceptsRegular G.S)
  (hp : D.AcceptsPoisson G.S)

include hA hΛ hδ hLY hc hd hr hp

theorem weakPHI_from_form : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ D.WeakPHI r C :=
  G.form_weakPHI_of_LY hA hΛ hδ hLY hc hd hr (G.elliptic_of_LY hA hΛ hδ hLY hc hp)

theorem cylinder_version_from_form {s R : ℝ} {z : X} (hw : D.Cylinder s z R u) :
    ∃ v : ℝ → X → ℝ,
      (∀ᵐ p ∂((volume : Measure ℝ).prod G.μ).restrict (ocyl s z R), v p.1 p.2 = u p.1 p.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s z R) ∧
      ∀ q ∈ ocyl s z R, 0 < v q.1 q.2 := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  obtain ⟨_,_,hr₀,hC,hphi⟩ := G.weakPHI_from_form hA hΛ hδ hLY hc hd hr hp
  exact hw.version hd hphi hr₀ hC

variable [Nonempty X]

/-- One positive continuous solution, initial measure and time derivative. -/
theorem weak_foundations (hw : D.PositiveWeak T u) (hT : 0 < T) :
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
          ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t :=
  G.form_LY_of_elliptic hA hΛ hδ hLY hc hd hr (G.elliptic_of_LY hA hΛ hδ hLY hc hp) hw hT

/-- A common initial measure and the Li–Yau estimate at every positive time. -/
theorem weak_foundations_forever (hw : D.Weak (Ioi 0) univ u)
    (hu : FormData.Positive G.μ (Ioi 0 ×ˢ univ) u) :
    ∃ v : ℝ → X → ℝ, D.Weak (Ioi 0) univ v ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioi 0 ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      (∀ t ∈ Ioi 0, ∀ x, 0 < v t x) ∧
      (∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ Ioi 0, ∀ x,
        Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν) ∧
      ∃ w : ℝ → X → ℝ,
        ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioi 0 ×ˢ univ) ∧
        (∀ t ∈ Ioi 0, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
        ∀ t ∈ Ioi 0, G.Floc univ (fun x => Real.log (v t x)) ∧
          ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  obtain ⟨v,hv,he,hcv,hpos,ν,hν,hne,hrep⟩ :=
    G.form_representation_forever_of_elliptic hA hΛ hδ hLY hc hd hr
      (G.elliptic_of_LY hA hΛ hδ hLY hc hp) hw hu
  obtain ⟨hθ,hθ4,hθA⟩ := thetaA_spec hA
  have hint (T : ℝ) : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (G.p t x) ν :=
    fun t ht x => (hrep t ht.1 x).1
  have hreg (T : ℝ) := G.toEntropyKernel.positive_regular hA hΛ hδ hθ hθ4 hθA hLY ν (hint T)
  refine ⟨v,hv,he,hcv,hpos,⟨ν,hν,hne,hrep⟩,fun t x => ∫ z, G.p' t x z ∂ν,?_,?_,?_⟩
  · intro q hq
    exact ((hreg (q.1+1)).2.1.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show q ∈ Ioo 0 (q.1+1) ×ˢ univ from ⟨⟨hq.1,by linarith⟩,hq.2⟩))).continuousWithinAt
  · intro t ht x
    apply ((hreg (t+1)).2.2 t ⟨ht,by linarith⟩ x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hrep s hs x).2
  intro t ht
  rw [show v t = fun x => ∫ z, G.p t x z ∂ν from funext fun x => (hrep t ht x).2]
  exact G.toEntropyKernel.positive_LY_of_rep hA hΛ hδ hθ hθ4 hθA hLY ν hne
    (hint (t+1)) t ⟨ht,by linarith⟩

end LiYau.LinkKernel
