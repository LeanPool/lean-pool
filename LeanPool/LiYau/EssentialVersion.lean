/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Order.Lattice

/-! # Continuous representatives from vanishing essential oscillation -/

@[expose] public section

open MeasureTheory Set Filter Metric Topology

namespace LiYau

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {m : Measure Y} [m.IsOpenPosMeasure]

private lemma short_interval {a b ε x y : ℝ} (h : b - a < ε)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : dist x y < ε := by
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- At each point take the limit along neighborhoods ignoring null sets.
Second countability gives one exceptional set for the resulting version. -/
theorem continuous_of_essential_oscillation {U : Set Y} {f : Y → ℝ}
    (h : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ a b : ℝ, b-a < ε ∧ ∀ᵐ y ∂m, y ∈ V → f y ∈ Icc a b) :
    ∃ g : Y → ℝ, ContinuousOn g U ∧ f =ᵐ[m.restrict U] g := by
  have hn (x : Y) : (𝓝 x ⊓ ae m).NeBot := by
    refine inf_neBot_iff.mpr fun s hs t ht => ?_
    by_contra he
    have hz : m s = 0 := measure_mono_null (show s ⊆ tᶜ from
      fun y hy hyt => he ⟨y,hy,hyt⟩) (ae_iff.mp (show ∀ᵐ y ∂m, y ∈ t from ht))
    exact (m.measure_pos_of_mem_nhds hs).ne' hz
  have bound (x : Y) {V : Set Y} (hv : IsOpen V) (hx : x ∈ V)
      {a b : ℝ} (ha : ∀ᵐ y ∂m, y ∈ V → f y ∈ Icc a b) :
      ∀ᶠ y in 𝓝 x ⊓ ae m, f y ∈ Icc a b := by
    filter_upwards [mem_of_superset (inter_mem_inf (hv.mem_nhds hx) ha)
      (Subset.refl _)] with y hy
    exact hy.2 hy.1
  have lim (x : Y) : ∃ z : ℝ, x ∈ U → Tendsto f (𝓝 x ⊓ ae m) (𝓝 z) := by
    by_cases hx : x ∈ U
    · have := hn x
      suffices Cauchy (map f (𝓝 x ⊓ ae m)) by
        obtain ⟨z,hz⟩ := cauchy_map_iff_exists_tendsto.mp this
        exact ⟨z,fun _ => hz⟩
      refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
      obtain ⟨V,hv,hxv,_,a,b,hab,ha⟩ := h x hx ε he
      exact ⟨Icc a b,bound x hv hxv ha,fun _ hu _ hw => short_interval hab hu hw⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose g hg using lim
  have localBound (x : Y) (hx : x ∈ U) (ε : ℝ) (he : 0 < ε) :
      ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, dist (g y) (g x) < ε) ∧
        ∀ᵐ y ∂m.restrict V, dist (f y) (g y) < ε := by
    obtain ⟨V,hv,hxv,hs,a,b,hab,ha⟩ := h x hx ε he
    have hb (y : Y) (hy : y ∈ V) : g y ∈ Icc a b := by
      have := hn y
      exact isClosed_Icc.mem_of_tendsto (hg y (hs hy)) (bound y hv hy ha)
    refine ⟨V,hv,hxv,fun y hy => short_interval hab (hb y hy) (hb x hxv),?_⟩
    exact (ae_restrict_iff' hv.measurableSet).mpr
      (ha.mono fun y hy h' => short_interval hab (hy h') (hb y h'))
  refine ⟨g,fun x hx => Metric.continuousWithinAt_iff.mpr fun ε he => ?_,?_⟩
  · obtain ⟨V,hv,hxv,hg',_⟩ := localBound x hx ε he
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hv x hxv
    exact ⟨r,hr,fun y _ hy => hg' y (hs hy)⟩
  have close (ε : ℝ) (he : 0 < ε) : ∀ᵐ y ∂m.restrict U, dist (f y) (g y) < ε := by
    choose V hv hxv _ ha using fun x : U => localBound x x.property ε he
    obtain ⟨t,ht,heq⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
    have hs : U ⊆ ⋃ i ∈ t, V i := by
      rw [heq]
      exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hxv ⟨y,hy⟩⟩
    exact ae_restrict_of_ae_restrict_of_subset hs
      ((ae_restrict_biUnion_iff V ht _).mpr fun i _ => ha i)
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => close (1/((n:ℝ)+1)) (by positivity))] with y hy
  by_contra hne
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
  exact (hy n).not_ge hn'.le

end LiYau
