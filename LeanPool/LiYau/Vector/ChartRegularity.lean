/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartEquation

/-! # Gluing smooth representatives and reducing parabolic regularity to Euclidean space -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ]
local notation "τ" => (volume : Measure ℝ)
local notation "Ω" => (Measure.prod τ μ)
local notation "Λ" => (Measure.prod τ ν)
local notation "S₀" => (Set.prod (univ : Set ℝ) e.source)
local notation "T₀" => (Set.prod (univ : Set ℝ) e.target)
local notation "J" => 𝓘(ℝ,E)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "P" => ModelWithCorners.prod S I
local notation "Q" => ModelWithCorners.prod S J
variable {ι : Type*} [Fintype ι] {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E}
  {A : ι → X → ℝ} {w : ℝ → E → ℝ} {v u : ℝ → X → ℝ} {T : ℝ}


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [IsManifold I ∞ X] in
theorem smooth_glue [μ.IsOpenPosMeasure]
    (l : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ v : ℝ → X → ℝ,
      v.uncurry =ᵐ[(Ω).restrict (Ioo 0 T ×ˢ U)] u.uncurry ∧
      ∀ z ∈ Ioo 0 T ×ˢ U, ContMDiffAt P S ∞ v.uncurry z) :
    ∃ v : ℝ → X → ℝ, (∀ᵐ z ∂Ω, z.1 ∈ Ioo 0 T → v z.1 z.2 = u z.1 z.2) ∧
      ∀ z ∈ Ioo 0 T ×ˢ (univ : Set X), ContMDiffAt P S ∞ v.uncurry z := by
  choose U o j g m c using l
  let D := fun x => Ioo 0 T ×ˢ U x
  have O (x) : IsOpen (D x) := isOpen_Ioo.prod (o x)
  have C (x) : ContinuousOn (g x).uncurry (D x) :=
    fun z i => (c x z i).continuousAt.continuousWithinAt
  let v := fun t x => g x t x
  have e (x) : EqOn v.uncurry (g x).uncurry (D x) := by
    intro z b
    have d : (g z.2).uncurry =ᵐ[(Ω).restrict (D z.2 ∩ D x)] (g x).uncurry :=
      EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (m z.2) :
        (g z.2).uncurry =ᵐ[(Ω).restrict (D z.2 ∩ D x)] u.uncurry)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (m x).symm)
    exact Measure.eqOn_of_ae_eq d ((C _).mono inter_subset_left) ((C x).mono inter_subset_right)
      (by rw [((O z.2).inter (O x)).interior_eq]; exact subset_closure) ⟨⟨b.1,j z.2⟩,b⟩
  refine ⟨v,?_,?_⟩
  · obtain ⟨J',p,s⟩ := TopologicalSpace.isOpen_iUnion_countable D O
    have a : v.uncurry =ᵐ[(Ω).restrict (⋃ x ∈ J', D x)] u.uncurry := by
      apply (ae_restrict_biUnion_iff D p _).mpr
      intro x _
      filter_upwards [ae_restrict_mem (O x).measurableSet,m x] with z i k
      exact (e x i).trans k
    unfold Filter.EventuallyEq at a
    rw [s,ae_restrict_iff' (isOpen_iUnion O).measurableSet] at a
    exact a.mono fun z k b => k (mem_iUnion.mpr ⟨z.2,b,j z.2⟩)
  intro z b
  have i : z ∈ D z.2 := ⟨b.1,j z.2⟩
  exact (c z.2 z i).congr_of_eventuallyEq (((O z.2).eventually_mem i).mono fun _ m => e z.2 m)

variable [μ.IsOpenPosMeasure] [Nontrivial E]

theorem SmoothDensity.of_charts (h : SmoothDensity I μ ν)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (g : ∀ (e : OpenPartialHomeomorph X E) (Y : ι → Field 𝓘(ℝ, E) E),
      DensityChart I μ ν e (fun _ => 1) → ChartFields V Y e →
      ∀ T > 0, ∀ w, ChartEquation ν Y T e.target w →
        ∃ v : ℝ → E → ℝ,
          (∀ᵐ z ∂Λ, z ∈ Ioo 0 T ×ˢ e.target → v z.1 z.2 = w z.1 z.2) ∧
          ∀ z ∈ Ioo 0 T ×ˢ e.target, ContMDiffAt Q S ∞ v.uncurry z) :
    Hypoelliptic μ V A := by
  intro T t u p
  apply smooth_glue
  intro x
  obtain ⟨F,H',l⟩ := h.volume_chart x
  obtain ⟨e,Y,d,i,a⟩ := H'.fields l V
  obtain ⟨w,m,c⟩ := g e Y d a T t _ (d.equation a b p)
  refine ⟨e.source,e.open_source,i,fun t y => w t (e y),?_,?_⟩
  · have l := d.chart_fwd.quasiMeasurePreserving.ae (ae_restrict_of_ae m)
    unfold Filter.EventuallyEq
    rw [ae_restrict_iff' (isOpen_Ioo.prod e.open_source).measurableSet]
    have ms : MeasurableSet (Set.prod (univ : Set ℝ) e.source) :=
      (isOpen_univ.prod e.open_source).measurableSet
    rw [ae_restrict_iff' ms] at l
    filter_upwards [l] with z k j
    have q := k ⟨mem_univ _,j.2⟩
    rw [chartFwd_eq j.2] at q
    simpa [e.left_inv j.2] using! q ⟨j.1,e.map_source j.2⟩
  intro z j
  have f : ContMDiffAt P Q ∞ (fun z : ℝ × X => (z.1,e z.2)) z :=
    contMDiffAt_fst.prodMk ((d.forward _ j.2).comp _ contMDiffAt_snd)
  exact (c _ ⟨j.1,e.map_source j.2⟩).comp _ f

theorem SmoothDensity.hypoelliptic (h : SmoothDensity I μ ν)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (r : ∀ x, BracketRank V x) (g : HormanderInput ν ι) : Hypoelliptic μ V A := by
  apply h.of_charts b
  intro e Y d a
  have rank (z) (j : z ∈ e.target) : BracketRank Y z := by
    have k := d.rank a (e.map_target j) (r _)
    rwa [e.right_inv j] at k
  exact g Y e.target e.open_target rank

end
end LiYau.VectorForm
