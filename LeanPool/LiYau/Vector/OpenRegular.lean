/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Linear
public import LeanPool.LiYau.Vector.OpenChart
public import LeanPool.LiYau.Vector.WeakConverse

/-! # Local regularity from the integrated weak heat equation -/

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



variable [μ.IsOpenPosMeasure] [Nontrivial E] {U : Set X} {L : Set ℝ}

variable (h : SmoothDensity I μ ν)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (o : IsOpen U) (l : ∀ x ∈ U, BracketRank V x)
include h b o l

theorem SmoothDensity.smooth_on (d : IsOpen L) (p : (form μ V).Weak L U u) :
    ∃ v : ℝ → X → ℝ, (∀ᵐ z ∂Ω, z ∈ L ×ˢ U → v z.1 z.2 = u z.1 z.2) ∧
      ∀ z ∈ L ×ˢ U, ContMDiffAt P S ∞ v.uncurry z := by
  apply open_glue
  intro z i
  obtain ⟨a,c,j,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.mem_nhds i.1)
  have f : Ioo (0:ℝ) (c-a) ⊆ (fun t => a+t) ⁻¹' L := by
    intro t ht
    apply k
    simp only [mem_Ioo] at ht ⊢
    constructor <;> linarith
  have t := sub_pos.mpr (j.1.trans j.2)
  have s := (p.translate a).restrict isOpen_Ioo o f Subset.rfl
  obtain ⟨w,e,g⟩ := h.regular_on b o l t (weak_distributional_on (fun i => (b i).2) o t s)
  refine ⟨Ioo a c ×ˢ U,isOpen_Ioo.prod o,⟨j,i.2⟩,prod_mono_left k,fun r x => w (r-a) x,?_,?_⟩
  · have m := ((measurePreserving_sub_right τ a).prod
      (MeasurePreserving.id μ)).quasiMeasurePreserving.ae e
    unfold Filter.EventuallyEq
    rw [ae_restrict_iff' (isOpen_Ioo.prod o).measurableSet]
    filter_upwards [m] with y q r
    have d := q ⟨⟨sub_pos.mpr r.1.1,sub_lt_sub_right r.1.2 a⟩,r.2⟩
    change w (y.1-a) y.2 = u (a+(y.1-a)) y.2 at d
    rwa [add_sub_cancel] at d
  intro y r
  have d : ContMDiffAt P P ∞ (fun w : ℝ × X => (w.1-a,w.2)) y :=
    (contMDiffAt_fst.sub contMDiffAt_const).prodMk contMDiffAt_snd
  exact (g (y.1-a,y.2) ⟨⟨sub_pos.mpr r.1.1,sub_lt_sub_right r.1.2 a⟩,r.2⟩).comp y
    (f:=fun w : ℝ × X => (w.1-a,w.2)) d


theorem SmoothDensity.caloric_on (d : IsOpen L) (p : (form μ V).Weak L U u) :
    ∃ v : ℝ → X → ℝ, (∀ᵐ z ∂Ω, z ∈ L ×ˢ U → v z.1 z.2 = u z.1 z.2) ∧
      Caloric V A v (L ×ˢ U) ∧ ∀ w : ℝ → X → ℝ,
      (∀ᵐ z ∂Ω, z ∈ L ×ˢ U → w z.1 z.2 = u z.1 z.2) →
      ContinuousOn w.uncurry (L ×ˢ U) → EqOn w.uncurry v.uncurry (L ×ˢ U) := by
  classical
  obtain ⟨v,e,c⟩ := h.smooth_on b o l d p
  have g : ContinuousOn v.uncurry (L ×ˢ U) := fun z i =>
    (c z i).continuousAt.continuousWithinAt
  have m := (d.prod o).measurableSet
  refine ⟨v,e,(caloric_iff (fun i => (b i).2) d o).mpr ⟨p.congr ?_ ?_,?_⟩,?_⟩
  · convert g.measurable_piecewise (continuousOn_const (c:=(0:ℝ))) m using 1
    ext z
    by_cases i : z ∈ L ×ˢ U <;> simp [Set.piecewise,i,Function.uncurry]
  · exact e.mono fun _ i j => (i j).symm
  · intro s i y j
    filter_upwards [(d.prod o).mem_nhds (show (s,y) ∈ L ×ˢ U from ⟨i,j⟩)] with z k
    exact c z k
  intro w r q
  have a : w.uncurry =ᵐ[(Ω).restrict (L ×ˢ U)] v.uncurry := by
    rw [Filter.EventuallyEq,ae_restrict_iff' m]
    filter_upwards [e,r] with z i j k
    exact (j k).trans (i k).symm
  exact Measure.eqOn_of_ae_eq a q g (by rw [(d.prod o).interior_eq];exact subset_closure)

end
end LiYau.VectorForm
