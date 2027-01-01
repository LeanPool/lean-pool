/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SpaceTimeBump
public import LeanPool.LiYau.Vector.WeakEquation
public import LeanPool.LiYau.Form.Strip

/-! # Classical solutions satisfy the Dirichlet-form weak equation on open patches -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
variable {J L : Set ℝ} {O U : Set X} (B : ∀ i, Adjoint μ (V i) (A i))
include B
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem Caloric.lift (h : Caloric V A u D) (k : IsCompact J)
    (b : IsCompact (closure O)) (i : J ×ˢ closure O ⊆ D) :
    ∃ a : ℝ → Space μ V, ContDiff ℝ ∞ a ∧
      (∀ t ∈ J, ∀ᵐ y ∂μ, y ∈ O → (form μ V).j (a t) y = u t y) ∧
      (form μ V).Equation J O a := by
  obtain ⟨w,K,c,j,z,e,r⟩ := h.extend (k.prod b) i
  obtain ⟨a,l,d⟩ := form_path μ V c j z
  refine ⟨a,l,?_,form_equation B c j z l d k (fun s hs y hy => r (s,y) ⟨hs,subset_closure hy⟩)⟩
  intro t ht
  filter_upwards [d t] with y hy m
  exact hy.trans (e (show (t,y) ∈ J ×ˢ closure O from ⟨ht,subset_closure m⟩))

theorem Caloric.weak (h : Caloric V A u (L ×ˢ U)) (o : IsOpen L) (j : IsOpen U) :
    (form μ V).Weak L U u := by
  classical
  constructor
  · convert h.continuous.measurable_piecewise (continuousOn_const (c:=(0:ℝ)))
      (o.prod j).measurableSet using 1
    ext q
    by_cases i : q ∈ L ×ˢ U <;> simp [Set.piecewise,i,Function.uncurry]
  intro J k _ i O _ b r
  obtain ⟨a,l,d,e⟩ := h.lift B k b (Set.prod_mono i r)
  refine ⟨J.indicator a,⟨?_,?_⟩,e.indicator_window Subset.rfl Subset.rfl⟩
  · apply (memLp_indicator_iff_restrict (μ := (volume : Measure ℝ))
      k.measurableSet.nullMeasurableSet).mpr
    have : IsFiniteMeasure (volume.restrict J) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
    obtain ⟨C,m⟩ := k.exists_bound_of_continuousOn l.continuous.continuousOn
    let : SecondCountableTopologyEither ℝ (Space μ V) := ⟨Or.inl inferInstance⟩
    exact MemLp.of_bound l.continuous.aestronglyMeasurable C
      ((ae_restrict_mem k.measurableSet).mono m)
  exact Eventually.of_forall fun t ht => by rw [indicator_of_mem ht]; exact d t ht

theorem Caloric.positive {T : ℝ} (h : Caloric V A u (Ioo 0 T ×ˢ univ))
    (p : ∀ t ∈ Ioo 0 T, ∀ y, 0 < u t y) : (form μ V).PositiveWeak T u :=
  ⟨h.weak B isOpen_Ioo isOpen_univ,Eventually.of_forall fun _ i => p _ i.1 _⟩

end VectorForm
end
end LiYau
