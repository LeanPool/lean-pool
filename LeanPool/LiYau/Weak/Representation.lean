/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weak.Evolution
public import LeanPool.LiYau.Weak.Version
public import LeanPool.LiYau.TheoremCFinal

/-!
# Proposition `positive` from local weak solutions

The global weak predicate tests the given solution on translated interior
cylinders. PHI gives continuous representatives. Comparison gives evolution
between positive times, from which we construct a common initial measure.
-/

@[expose] public section

open MeasureTheory Set

namespace LiYau.LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] [Nonempty X]
  (G : LinkKernel X) {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
  (hLY : G.LY A Λ δ) {W : SolClass.WeakSolData G.S}

include hA hΛ hδ hLY

/-- Step 1 of Proposition `positive` for the local weak-solution interface.
The initial measure is regular and may have infinite total mass. -/
theorem weak_representation {T : ℝ} (hT : 0 < T) {u : ℝ → X → ℝ} (hu : W.OnStrip T u) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ (∀ t ∈ Ioo 0 T, ∀ x, Integrable (G.p t x) ν) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = ∫ z, G.p q.1 q.2 z ∂ν := by
  obtain ⟨r,C,_,hr,_,hC,_,hphi,_⟩ := G.i_to_PHI_PE one_pos
    ⟨A+Λ,δ,by linarith,hδ,G.toHeatKernelSpace.LY_mono hLY (by linarith) (by norm_num; linarith)⟩
  obtain ⟨v,hp,he,hshift⟩ := G.strip_version hu hphi hr
  have hv : W.LocalVersion T v := by simpa using hshift 0 le_rfl
  have hev := G.weak_evolution hA hΛ hδ hLY hv hp (fun s hs _ => hshift s hs.le) hphi hC hr
  obtain ⟨ν,hreg,hne,hrep⟩ := G.toEntropyKernel.representation_of_evolution
    hA hΛ hδ hLY hT hp hv.1 hev
  refine ⟨ν,hreg,hne,fun t ht x => (hrep t ht x).1,?_⟩
  filter_upwards [he,ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq hmem
  exact hq.symm.trans (hrep _ hmem.1 _).2

/-- Supply the older abstract representation interface for this weak
predicate. One fixed admissible Li–Yau estimate suffices on the space. -/
def stripRep (W : SolClass.WeakSolData G.S) (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) : PosSolRep G.toHeatKernelSpace where
  PosSol := W.OnStrip
  rep := by
    intro _ _ _ _ _ _ hT hu
    obtain ⟨ν,_,hne,hi,he⟩ := G.weak_representation hA hΛ hδ hLY hT hu
    exact ⟨ν,hne,hi,he⟩

/-- Proposition `positive`, including the representation step. -/
theorem positive_LY_strip {T : ℝ} (hT : 0 < T) {u : ℝ → X → ℝ} (hu : W.OnStrip T u) :
    ∃ v w : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
      ∀ t ∈ Ioo 0 T, G.Floc univ (fun x => Real.log (v t x)) ∧
        ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  obtain ⟨hθ,hθ4,hθA⟩ := thetaA_spec hA
  exact G.toEntropyKernel.positive_LY_weak (G.stripRep W hA hΛ hδ hLY)
    hA hΛ hδ hθ hθ4 hθA hLY hT hu

/-- The infinite time horizon uses a single measure, obtained by testing
one continuous representative against kernels at every positive time. -/
theorem weak_representation_forever {u : ℝ → X → ℝ} (hu : ∀ T > 0, W.OnStrip T u) :
    ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ (∀ t > 0, ∀ x, Integrable (G.p t x) ν) ∧
      ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioi 0 ×ˢ univ),
        u q.1 q.2 = ∫ z, G.p q.1 q.2 z ∂ν := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  obtain ⟨r,C,_,hr,_,hC,_,hphi,_⟩ := G.i_to_PHI_PE one_pos
    ⟨A+Λ,δ,by linarith,hδ,G.toHeatKernelSpace.LY_mono hLY (by linarith) (by norm_num; linarith)⟩
  let U : Set (ℝ × X) := Ioi 0 ×ˢ univ
  let m := (volume : Measure ℝ).prod G.μ
  have h (i : U) : ∃ V : Set (ℝ × X), i.val ∈ V ∧ V ⊆ U ∧ IsOpen V ∧
      ∃ g : ℝ × X → ℝ, ContinuousOn g V ∧ (∀ y ∈ V, 0 < g y) ∧
      g =ᵐ[m.restrict V] (fun q => u q.1 q.2) := by
    have ht : 0 < i.val.1 := i.property.1
    obtain ⟨w,hp,he,hv⟩ := G.strip_version (hu (i.val.1+1) (by positivity)) hphi hr
    have hw : W.LocalVersion (i.val.1+1) w := by simpa using hv 0 le_rfl
    exact ⟨Ioo 0 (i.val.1+1) ×ˢ univ,⟨⟨ht,by linarith⟩,mem_univ _⟩,
      prod_mono Ioo_subset_Ioi_self Subset.rfl,isOpen_Ioo.prod isOpen_univ,
      fun q => w q.1 q.2,hw.1,fun q hq => hp _ hq.1 _,he⟩
  obtain ⟨v,hc,hp,he⟩ := glue_versions h
  let w := fun t x => v (t,x)
  have hw (t : ℝ) (ht : 0 < t) (x : X) : 0 < w t x := hp _ ⟨ht,mem_univ x⟩
  have hm (t : ℝ) (ht : 0 < t) : Continuous (w t) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht,mem_univ z⟩)
  have hrp := G.toEntropyKernel.representation_of_moments hA hΛ hδ hLY (I := Ioi 0)
    self_mem_nhdsWithin (fun t ht => ⟨ht,t+1,add_pos (show 0 < t from ht) one_pos,by linarith⟩)
    (u := w) hw (fun t ht => (hm t ht).measurable)
  suffices hh : ∃ ν : Measure X, ν.Regular ∧ ν ≠ 0 ∧ ∀ t ∈ Ioi 0, ∀ x,
      Integrable (G.p t x) ν ∧ w t x = ∫ z, G.p t x z ∂ν by
    obtain ⟨ν,hreg,hne,hrep⟩ := hh
    refine ⟨ν,hreg,hne,fun t ht x => (hrep t ht x).1,?_⟩
    filter_upwards [he,ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq hmem
    exact hq.symm.trans (hrep _ hmem.1 _).2
  apply hrp
  intro t ht x
  have ht' : 0 < t := ht
  have hsub : Ioo 0 (t+1) ×ˢ (univ : Set X) ⊆ U := prod_mono Ioo_subset_Ioi_self Subset.rfl
  have hs := G.shift_version (hu (t+1) (by positivity)) (hc.mono hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub he)
  have hv : W.LocalVersion (t+1) w := by simpa [w] using hs 0 le_rfl
  have hp' : ∀ s ∈ Ioo 0 (t+1), ∀ z, 0 < w s z := fun s h => hw s h.1
  have hev := G.weak_evolution hA hΛ hδ hLY hv hp' (fun s h _ => hs s h.le) hphi hC hr
  exact G.toEntropyKernel.moments_of_evolution hp' hv.1 hev t ⟨ht',by linarith⟩ x

/-- Proposition `positive` on the entire positive time axis. -/
theorem positive_LY_forever {u : ℝ → X → ℝ} (hu : ∀ T > 0, W.OnStrip T u) :
    ∃ v w : ℝ → X → ℝ,
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioi 0 ×ˢ univ),
        u q.1 q.2 = v q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × X => w q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      (∀ t ∈ Ioi 0, ∀ x, HasDerivAt (fun s => v s x) (w t x) t) ∧
      ∀ t ∈ Ioi 0, G.Floc univ (fun x => Real.log (v t x)) ∧
        ∀ᵐ y ∂G.μ, G.Γ (fun x => Real.log (v t x)) y ≤ δ * (w t y / v t y) + Λ + A / t := by
  obtain ⟨ν,_,hne,hi,he⟩ := G.weak_representation_forever hA hΛ hδ hLY hu
  obtain ⟨hθ,hθ4,hθA⟩ := thetaA_spec hA
  have hint (T : ℝ) : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (G.p t x) ν :=
    fun t ht => hi t ht.1
  have hreg (T : ℝ) := G.toEntropyKernel.positive_regular hA hΛ hδ hθ hθ4 hθA hLY ν (hint T)
  refine ⟨fun t x => ∫ z, G.p t x z ∂ν, fun t x => ∫ z, G.p' t x z ∂ν, he, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ((hreg (q.1+1)).1.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show q ∈ Ioo 0 (q.1+1) ×ˢ univ from ⟨⟨hq.1,by linarith⟩,hq.2⟩))).continuousWithinAt
  · intro q hq
    exact ((hreg (q.1+1)).2.1.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show q ∈ Ioo 0 (q.1+1) ×ˢ univ from ⟨⟨hq.1,by linarith⟩,hq.2⟩))).continuousWithinAt
  · exact fun t ht => (hreg (t+1)).2.2 t ⟨ht,by linarith⟩
  · exact fun t ht => G.toEntropyKernel.positive_LY_of_rep hA hΛ hδ hθ hθ4 hθA hLY ν hne
      (hint (t+1)) t ⟨ht,by linarith⟩

end LiYau.LinkKernel
