/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Caloric
public import LeanPool.LiYau.Weak.Evolution
public import LeanPool.LiYau.TheoremCFinal

/-!
# Evolution and representation from the integrated equation

The proof needs a continuous positive version and the identification of
regular solutions. It does not use a WeakSolData instance, measurability
of the energy densities on space-time, or an assumed approximation theorem.
-/

@[expose] public section

open MeasureTheory Set Metric

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : LinkKernel X)
  {D : FormData G.μ F} {A Λ δ T : ℝ} {u v : ℝ → X → ℝ}
  (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
  (hc : FormData.Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
  (hr : D.AcceptsRegular G.S) (hw : D.Weak (Ioo 0 T) univ u)
  (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ))
  (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x)
  (he : ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
    u q.1 q.2 = v q.1 q.2)

include hA hΛ hδ hLY hc hd hr hw hv hp he

theorem form_evolution (a d : ℝ) (ha : 0 < a) (hd' : 0 < d) (hb : a + d < T) (x : X) :
    v (a+d) x = ∫ y, G.p d x y * v a y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  obtain ⟨r,C,_,hr0,_,hC,_,hphi,_⟩ := G.i_to_PHI_PE one_pos
    ⟨A+Λ,δ,by linarith,hδ,G.toHeatKernelSpace.LY_mono hLY (by linarith) (by norm_num; linarith)⟩
  refine G.weak_evolution_of_approx hA hΛ hδ hLY (hw.approx hc hd hr hv he) hp ?_
    hphi hC hr0 a d ha hd' hb x
  intro s hs _
  have hs' : Ioo 0 (T-s) ⊆ (fun t => s+t) ⁻¹' Ioo 0 T := by
    intro t ht
    exact ⟨add_pos hs ht.1,by dsimp; linarith [ht.2]⟩
  apply ((hw.translate s).restrict isOpen_Ioo isOpen_univ hs' Subset.rfl).approx hc hd hr
  · exact hv.comp (f := fun q : ℝ × X => (s+q.1,q.2)) (by fun_prop)
      fun _ h => ⟨hs' h.1,h.2⟩
  · have hh := ((measurePreserving_add_left (volume : Measure ℝ) s).prod
      (MeasurePreserving.id G.μ)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' (isOpen_Ioo.prod isOpen_univ).measurableSet).mp he)
    rw [ae_restrict_iff' (isOpen_Ioo.prod isOpen_univ).measurableSet]
    filter_upwards [hh] with q h
    exact fun hq => h ⟨hs' hq.1,hq.2⟩

variable [Nonempty X]

theorem representation_from_form (hT : 0 < T) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ Ioo 0 T, ∀ x,
      Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν :=
  G.toEntropyKernel.representation_of_evolution hA hΛ hδ hLY hT hp hv
    (G.form_evolution hA hΛ hδ hLY hc hd hr hw hv hp he)

/-- Proposition `positive` for the supplied continuous representative. -/
theorem positive_LY_from_form (hT : 0 < T) :
    ∃ w : ℝ → X → ℝ,
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
      ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (v t x)) ∧
        ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  obtain ⟨ν,_,hne,hrep⟩ := G.representation_from_form hA hΛ hδ hLY hc hd hr hw hv hp he hT
  have hi : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (G.p t x) ν := fun t ht x => (hrep t ht x).1
  obtain ⟨hθ,hθ4,hθA⟩ := thetaA_spec hA
  obtain ⟨_,hcont,hder⟩ := G.toEntropyKernel.positive_regular hA hΛ hδ hθ hθ4 hθA hLY ν hi
  refine ⟨fun t x => ∫ z, G.p' t x z ∂ν,hcont,?_,?_⟩
  · intro t ht x
    apply (hder t ht x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hrep s hs x).2
  · intro t ht
    rw [show v t = fun x => ∫ z, G.p t x z ∂ν from funext fun x => (hrep t ht x).2]
    exact G.toEntropyKernel.positive_LY_of_rep hA hΛ hδ hθ hθ4 hθA hLY ν hne hi t ht

omit hw hv hp he in
/-- One initial measure for the whole positive time axis. -/
theorem representation_from_form_forever (hu : D.Weak (Ioi 0) univ u)
    (hcv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioi 0 ×ˢ univ))
    (hpos : ∀ t > 0, ∀ x, 0 < v t x)
    (heq : ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioi 0 ×ˢ univ),
      u q.1 q.2 = v q.1 q.2) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t > 0, ∀ x,
      Integrable (G.p t x) ν ∧ v t x = ∫ z, G.p t x z ∂ν := by
  refine G.toEntropyKernel.representation_of_moments hA hΛ hδ hLY (I := Ioi 0)
    self_mem_nhdsWithin (fun t ht => ⟨ht,t+1,add_pos (show 0 < t from ht) one_pos,by linarith⟩)
    (u := v) hpos ?_ ?_
  · intro t ht
    have hh : Continuous (v t) := hcv.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨ht,mem_univ z⟩)
    exact hh.measurable
  intro t ht x
  have hsub : Ioo 0 (t+1) ×ˢ (univ : Set X) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono Ioo_subset_Ioi_self Subset.rfl
  have hh : ∀ s ∈ Ioo 0 (t+1), ∀ z, 0 < v s z := fun s h => hpos s h.1
  have hev := G.form_evolution hA hΛ hδ hLY hc hd hr
    (hu.restrict isOpen_Ioo isOpen_univ Ioo_subset_Ioi_self Subset.rfl) (hcv.mono hsub) hh
    (ae_restrict_of_ae_restrict_of_subset hsub heq)
  exact G.toEntropyKernel.moments_of_evolution hh (hcv.mono hsub) hev t ⟨ht,by linarith⟩ x

end LiYau.LinkKernel
