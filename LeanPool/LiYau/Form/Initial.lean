/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Global

/-! # Strong L² initial values of finite-energy orbits -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {I : Set ℝ} {u : ℝ → X → ℝ}
  {v : ℝ → Lp ℝ 2 μ} {a : Lp ℝ 2 μ} {s t : ℝ}

namespace Orbit

theorem dist_sq (p : h.Orbit I u v) (hs : s ∈ I) (ht : t ∈ I) (i : s ≤ t) :
    dist (v s) (v t)^2 ≤ ‖v s‖^2 - ‖v t‖^2 := by
  let r := (t-s)/2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr i) (by norm_num)
  have e : v t = h.heat r (h.heat r (v s)) := by
    rw [← h.heat_add hr hr,show r+r = t-s from add_halves _]
    exact p.orbit s hs t ht i
  have l := pow_le_pow_left₀ (norm_nonneg _) (h.heat_contract r (h.heat r (v s))) 2
  rw [dist_eq_norm,norm_sub_sq_real,e,← h.heat_symm hr,real_inner_self_eq_norm_sq]
  linarith

theorem antitone (p : h.Orbit I u v) : AntitoneOn (fun t => ‖v t‖^2) I := by
  intro s hs t ht i
  exact sub_nonneg.mp ((sq_nonneg _).trans (p.dist_sq hs ht i))

theorem bounded_limit (p : h.Orbit I u v) (hp : ∀ t ∈ I, 0 < t)
    (hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (b : BddAbove ((fun t => ‖v t‖ ^ 2) '' I)) :
    ∃ a : Lp ℝ 2 μ, Tendsto v (𝓝[>] 0) (𝓝 a) := by
  let M := sSup ((fun t => ‖v t‖^2) '' I)
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨s,hs⟩ := hi.exists
  obtain ⟨_,⟨t,ht,rfl⟩,j⟩ := exists_lt_of_lt_csSup (Nonempty.image (fun r => ‖v r‖^2)
    (show I.Nonempty from ⟨s,hs⟩)) (sub_lt_self M (sq_pos_of_pos he))
  have a : I ∩ Iio t ∈ 𝓝[>] (0:ℝ) :=
    inter_mem hi ((gt_mem_nhds (hp _ ht)).filter_mono nhdsWithin_le_nhds)
  have k (r q : ℝ) (i : r ∈ I ∩ Iio t) (l : q ∈ I ∩ Iio t) (m : r ≤ q) :
      dist (v r) (v q) < ε := by
    have e : ‖v r‖^2 ≤ M := le_csSup b ⟨r,i.1,rfl⟩
    have z : ‖v t‖^2 ≤ ‖v q‖^2 := p.antitone l.1 ht (le_of_lt l.2)
    apply (sq_lt_sq₀ dist_nonneg he.le).mp
    linarith [p.dist_sq i.1 l.1 m]
  refine ⟨v '' (I ∩ Iio t),image_mem_map a,?_⟩
  rintro _ ⟨r,i,rfl⟩ _ ⟨q,l,rfl⟩
  rcases le_total r q with m|m
  · exact k r q i l m
  rw [dist_comm]
  exact k q r l i m

theorem from_initial (p : h.Orbit I u v) (hi : IsOpen I) (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I)
    (l : Tendsto v (𝓝[>] 0) (𝓝 a)) (ht : t ∈ I) (j : 0 ≤ t) : v t = h.heat t a := by
  have e : Tendsto (fun s => s+t) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    have q : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using q.add_const t
  have w : Continuous (h.heat t) := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun x y => by simpa using h.heat_dist t x y)).continuous
  apply tendsto_nhds_unique_of_eventuallyEq
    ((p.cont.continuousAt (hi.mem_nhds ht)).tendsto.comp e) ((w.tendsto a).comp l)
  filter_upwards [h0,e.eventually (hi.mem_nhds ht)] with s hs hst
  simpa using p.orbit s hs (s+t) hst (le_add_of_nonneg_right j)

end Orbit
end
end LiYau.FormData.IsDirichlet
