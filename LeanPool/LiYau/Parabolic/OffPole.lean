/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Pole

/-! # Smooth extension through the initial face away from the pole -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}
variable (b : ∀ x, BracketRank Y x) (m : SlabMass ν p) (e : Pole ν Y p) (h : SmoothKernel 𝓘(ℝ, X) p)
include b m e h

omit b m e h [ν.IsAddHaarMeasure] [BorelSpace X] in
theorem Pole.weak (a : Pole ν Y p) {x : X} (i : (0, x) ∉ K) :
    Localizer.Weak K Λ (causal p x) temporal (spatial Y) (correction Y) := by
  intro f
  rw [a x K f,image_eq_zero_of_notMem_tsupport (mt (fun u => f.tsupport_subset u) i),neg_zero]

theorem off_pole (x : X) (o : IsOpen O) (i : (0, x) ∉ O) :
    ∀ z ∈ O, ContDiffAt ℝ ∞ (causal p x) z := by
  have a : ∀ L : TopologicalSpace.Compacts (D), (L : Set (D)) ⊆ O →
      IntegrableOn (causal p x) L Λ ∧ Localizer.Weak L Λ (causal p x) temporal
        (spatial Y) (correction Y) ∧ Rank temporal (spatial Y) L := by
    intro L j
    refine ⟨?_,e.weak (mt (@j _) i),rank fun z _ => b _⟩
    obtain ⟨r,l⟩ := (L.isCompact.image continuous_fst).isBounded.subset_closedBall (0:ℝ)
    apply (m x (-|r|) |r| (by linarith [abs_nonneg r])).1.mono_set
    intro z hz
    have t := l (show z.1 ∈ Prod.fst '' (L:Set (D)) from ⟨_,hz,rfl⟩)
    rw [mem_closedBall,Real.dist_eq,sub_zero] at t
    exact ⟨abs_le.mp (t.trans (le_abs_self _)),mem_univ _⟩
  obtain ⟨g,l,c⟩ := Localizer.regularity o a
  have d : ContinuousOn g O := fun z j => (c z j).continuousAt.continuousWithinAt
  have t {U : Set (D)} (u : IsOpen U) (j : U ⊆ O) (r : ContinuousOn (causal p x) U) :
      EqOn (causal p x) g U :=
    Measure.eqOn_of_ae_eq (μ:=Λ) (l.filter_mono (ae_mono (Measure.restrict_mono j le_rfl)))
      r (d.mono j) (by rw [u.interior_eq]; exact subset_closure)
  have f : EqOn (causal p x) g (O ∩ Ioi 0 ×ˢ univ) := by
    apply t (o.inter (isOpen_Ioi.prod isOpen_univ)) inter_subset_left
    exact (show ContinuousOn (fun z : D => p z.1 x z.2) (O ∩ Ioi 0 ×ˢ univ) from fun z hz =>
      (h.rows x z.1 hz.2.1 z.2).self_of_nhds.continuousAt.continuousWithinAt).congr
        fun z hz => ite_eq_left hz.2.1
  have n : EqOn (causal p x) g (O ∩ Iio 0 ×ˢ univ) := by
    apply t (o.inter (isOpen_Iio.prod isOpen_univ)) inter_subset_left
    exact (continuousOn_const (c:=(0:ℝ))).congr fun z hz =>
      ite_eq_right (not_lt.mpr (le_of_lt hz.2.1))
  have A : EqOn (causal p x) g O := by
    rintro ⟨s,y⟩ j
    by_cases v : 0 < s
    · exact f ⟨j,v,trivial⟩
    have w : Tendsto (fun u : ℝ => (u,y)) (𝓝[<] s) (𝓝 (s,y)) :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    rw [causal,ite_eq_right v]
    apply tendsto_nhds_unique (f:=fun u => g (u,y)) _ ((c _ j).continuousAt.tendsto.comp w)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,w.eventually (o.mem_nhds j)] with u hu j'
    have r := lt_of_lt_of_le (show u < s from hu) (le_of_not_gt v)
    exact (ite_eq_right r.not_gt).symm.trans (n ⟨j',r,trivial⟩)
  exact fun z j => (c z j).congr_of_eventuallyEq (A.eventuallyEq_of_mem (o.mem_nhds j))

end
end LiYau.VectorForm.Parabolic
