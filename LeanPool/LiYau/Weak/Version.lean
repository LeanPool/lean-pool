/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weak.Growth

/-! # Gluing continuous versions on translated cylinders -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel

lemma glue_versions {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [μ.IsOpenPosMeasure]
    {U : Set Y} {f : Y → ℝ}
    (h : ∀ i : U, ∃ V : Set Y, i.val ∈ V ∧ V ⊆ U ∧ IsOpen V ∧
      ∃ g : Y → ℝ, ContinuousOn g V ∧ (∀ y ∈ V, 0 < g y) ∧ g =ᵐ[μ.restrict V] f) :
    ∃ g : Y → ℝ, ContinuousOn g U ∧ (∀ y ∈ U, 0 < g y) ∧ g =ᵐ[μ.restrict U] f := by
  classical
  choose V hv hsub ho g hc hp he using h
  let v := fun y => if hy : y ∈ U then g ⟨y,hy⟩ y else 0
  have heq (i : U) : EqOn v (g i) (V i) := by
    intro y hy
    let j : U := ⟨y,hsub i hy⟩
    have hh : g j =ᵐ[μ.restrict (V j ∩ V i)] g i :=
      EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (he j) :
        g j =ᵐ[μ.restrict (V j ∩ V i)] f)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (he i).symm)
    unfold v
    rw [dite_eq_left (hsub i hy)]
    exact Measure.eqOn_of_ae_eq hh ((hc j).mono inter_subset_left) ((hc i).mono inter_subset_right)
      (by rw [((ho j).inter (ho i)).interior_eq]; exact subset_closure) ⟨hv j,hy⟩
  refine ⟨v,continuousOn_of_locally_continuousOn ?_,?_,?_⟩
  · intro y hy
    let i : U := ⟨y,hy⟩
    exact ⟨V i,ho i,hv i,((hc i).congr (heq i)).mono inter_subset_right⟩
  · intro y hy
    rw [heq ⟨y,hy⟩ (hv ⟨y,hy⟩)]
    exact hp _ _ (hv ⟨y,hy⟩)
  · obtain ⟨J,hJ,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
    have hh : U ⊆ ⋃ i ∈ J, V i := by
      rw [hcover]
      exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hv ⟨y,hy⟩⟩
    refine ae_restrict_of_ae_restrict_of_subset hh ((ae_restrict_biUnion_iff V hJ _).mpr ?_)
    intro i _
    filter_upwards [ae_restrict_mem (ho i).measurableSet, he i] with y hy hy'
    exact (heq i hy).trans hy'

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (G : LinkKernel X)
  {W : SolClass.WeakSolData G.S} {u : ℝ → X → ℝ} {T r0 C : ℝ}

lemma shift_version (hu : W.OnStrip T u) {v : ℝ × X → ℝ}
    (hc : ContinuousOn v (Ioo 0 T ×ˢ univ))
    (he : v =ᵐ[((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ)]
      (fun q => u q.1 q.2)) :
    ∀ a : ℝ, 0 ≤ a → W.LocalVersion (T-a) (fun τ z => v (a+τ,z)) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  intro a ha
  constructor
  · exact hc.comp (f := fun q : ℝ × X => (a+q.1,q.2)) (by fun_prop)
      fun q hq => ⟨⟨by dsimp; linarith [hq.1.1],by dsimp; linarith [hq.1.2]⟩,mem_univ _⟩
  intro s z R hr hs hs'
  refine ⟨_,hu a ha s z R hr hs (by linarith),?_⟩
  rw [G.S_μ,ocyl,ae_restrict_iff' (isOpen_Ioo.prod isOpen_ball).measurableSet]
  have openStrip : IsOpen (Ioo 0 T ×ˢ (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hh := ((measurePreserving_add_left (volume : Measure ℝ) a).prod
    (MeasurePreserving.id G.μ)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' openStrip.measurableSet).mp he)
  filter_upwards [hh] with q hq
  intro hmem
  apply hq
  exact ⟨⟨by dsimp; linarith [hmem.1.1],by dsimp; linarith [hmem.1.2]⟩,mem_univ _⟩

/-- The global representative also satisfies the local version predicate
in coordinates starting at any interior time. -/
lemma strip_version (hu : W.OnStrip T u) (hphi : G.S.PHI r0 C) (hr0 : 0 < r0) :
    ∃ v : ℝ → X → ℝ, (∀ t ∈ Ioo 0 T, ∀ z, 0 < v t z) ∧
      (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (Ioo 0 T ×ˢ univ), v q.1 q.2 = u q.1 q.2) ∧
      ∀ a : ℝ, 0 ≤ a → W.LocalVersion (T-a) (fun τ => v (a+τ)) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  let U : Set (ℝ × X) := Ioo 0 T ×ˢ univ
  let m := (volume : Measure ℝ).prod G.μ
  have h (i : U) : ∃ V : Set (ℝ × X), i.val ∈ V ∧ V ⊆ U ∧ IsOpen V ∧
      ∃ g : ℝ × X → ℝ, ContinuousOn g V ∧ (∀ y ∈ V, 0 < g y) ∧
      g =ᵐ[m.restrict V] (fun q => u q.1 q.2) := by
    rcases i with ⟨⟨t,z⟩,hi⟩
    obtain ⟨ht,ht'⟩ : 0 < t ∧ t < T := hi.1
    let R := Real.sqrt (min t (T-t))
    have hr : 0 < R := Real.sqrt_pos.mpr (lt_min ht (by linarith))
    have hh : R^2 = min t (T-t) := Real.sq_sqrt (le_min ht.le (by linarith))
    let s := t+R^2/2
    have hs : 0 < s-R^2 := by unfold s; linarith [min_le_left t (T-t)]
    have hs' : s < T := by unfold s; linarith [min_le_right t (T-t)]
    obtain ⟨v,he,hc,hp⟩ := W.version hphi hr0 hr (hu 0 le_rfl s z R hr hs (by linarith))
    rw [G.S_μ] at he
    refine ⟨ocyl s z R,⟨⟨?_,?_⟩,mem_ball_self hr⟩,
      prod_mono (Ioo_subset_Ioo hs.le hs'.le) (subset_univ _),isOpen_Ioo.prod isOpen_ball,
      fun q => v q.1 q.2,hc,hp,?_⟩
    · change s-R^2 < t; unfold s; nlinarith
    · change t < s; unfold s; nlinarith
    · simp only [zero_add] at he; exact he
  obtain ⟨v,hc,hp,he⟩ := glue_versions h
  refine ⟨fun t z => v (t,z),fun t ht z => hp _ ⟨ht,mem_univ z⟩,he,?_⟩
  exact G.shift_version hu hc he

end LinkKernel

end LiYau
