/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B229.WindowChart
public import Mathlib.Order.Interval.Set.Infinite

/-! Two directions of the canonical local J1 characterization. A
continuity-window condition, not a single fixed restriction, gives
exactly the topology of the compressed metric. -/

@[expose] public section
namespace U12B229
open Set Filter U12B176 U12B206
open scoped Topology
noncomputable section




theorem weight_atTop : Tendsto weight atTop (𝓝 0) := by
  have r : Tendsto χ atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  unfold weight
  simpa only [abs_neg,sub_self,abs_of_pos (show
    (0:ℝ)<Real.pi/2 by positivity)] using (tendsto_const_nhds.sub r.abs :
    Tendsto (fun t : ℝ => Real.pi/2-|χ t|) atTop (𝓝 (Real.pi/2-|Real.pi/2|)))

theorem weight_atBot : Tendsto weight atBot (𝓝 0) := by
  have r : Tendsto χ atBot (𝓝 (-(Real.pi/2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  unfold weight
  simpa only [abs_neg,sub_self,abs_of_pos (show
    (0:ℝ)<Real.pi/2 by positivity)] using (tendsto_const_nhds.sub r.abs :
    Tendsto (fun t : ℝ => Real.pi/2-|χ t|) atBot (𝓝 (Real.pi/2-|- (Real.pi/2)|)))

theorem no_break_between (f : Film) {a b : ℝ} (ab : a < b) :
    ∃ x∈Ioo a b,f∉breakAt x := by
  by_contra! n
  have h : Ioo a b⊆allJumps f a b := fun x hx=>⟨⟨hx.1,hx.2.le⟩,n x hx⟩
  exact (Ioo_infinite ab) ((allJumps_finite f a b).subset h)

theorem small_tails (f : Film) {δ : ℝ} (dp : 0 < δ) :
    ∃ a b,a<b ∧ f∉breakAt a ∧ f∉breakAt b ∧ ∀ t ∉ Icc a b,weight t<δ := by
  obtain ⟨A,hA⟩:=eventually_atBot.mp (weight_atBot.eventually (Iio_mem_nhds dp))
  obtain ⟨B,hB⟩:=eventually_atTop.mp (weight_atTop.eventually (Iio_mem_nhds dp))
  let x : ℝ := min A 0
  let y : ℝ := max B 0
  obtain ⟨a,am,af⟩:=no_break_between f (show x-1<x by linarith)
  obtain ⟨b,bm,bf⟩:=no_break_between f (show y<y+1 by linarith)
  have alo : a<0 := am.2.trans_le (min_le_right ..)
  have bup : 0<b := (le_max_right ..).trans_lt bm.1
  refine ⟨a,b,alo.trans bup,af,bf,fun t ht=>?_⟩
  by_cases u : t<a
  · exact hA t (u.le.trans (am.2.le.trans (min_le_left ..)))
  · have v : b<t := lt_of_not_ge (fun l=>ht ⟨le_of_not_gt u,l⟩)
    exact hB t ((le_max_left ..).trans (bm.1.le.trans v.le))

theorem shade_diff_same_color {f g : Film} {s t : ℝ} (m : g.val s = f.val t) :
    |shade g s - shade f t| ≤ |χ s - χ t| := by
  cases h : f.val t <;>
    simp only [shade, m, h, Bool.false_eq_true, reduceIte, sub_self, abs_zero, abs_nonneg]
  exact weight_diff ..

theorem shade_diff_fixed_time (f g : Film) (t : ℝ) :
    |shade g t-shade f t|≤weight t := by
  cases h : f.val t <;> cases j : g.val t <;>
    simp [shade,h,j,abs_of_pos (weight_pos t),(weight_pos t).le]

theorem window_to_metric (f : Film) {δ : ℝ} (dp : 0 < δ) :
    ∃ a b ε,a<b ∧ 0<ε ∧ f∉breakAt a ∧ f∉breakAt b ∧
      ∀ g∈windowMatch f a b ε,nativeDist f g<δ := by
  obtain ⟨a,b,ab,ha,hb,hwt⟩:=small_tails f (show 0<δ/2 by positivity)
  have u := isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_arctan.continuousOn
    (s:=Icc a b)
  obtain ⟨ε,ep,e⟩:=Metric.uniformContinuousOn_iff.mp u (δ/2) (by positivity)
  refine ⟨a,b,ε,ab,ep,ha,hb,fun g ⟨c,matchC⟩=>?_⟩
  obtain ⟨C,inside,outside⟩:=extendClock ab.le c
  refine (nativeDist_le_clock f g C).trans_lt ((clockSize_le (d:=δ/2) ?_).trans_lt (by linarith))
  intro t
  by_cases h : t∈Icc a b
  · have E := inside ⟨t,h⟩
    change C t=(c ⟨t,h⟩:ℝ) at E
    obtain ⟨Δ,hcol⟩:= matchC ⟨t,h⟩
    have hc : |χ (C t)-χ t|<δ/2 := by
      rw [E]
      exact (by
        simpa only [Real.dist_eq] using e (c ⟨t,h⟩) (c
          ⟨t,h⟩).property t h (by simpa only [Real.dist_eq] using Δ))
    have hgt : g.val (C t)=f.val t := E.symm ▸ hcol
    exact max_le hc.le ((shade_diff_same_color hgt).trans hc.le)
  · have o := outside t h
    unfold clockError
    rw [o,sub_self,abs_zero]
    exact max_le (by positivity) ((shade_diff_fixed_time f g t).trans (hwt t h).le)

/-- Topology induced on Boolean films by the native time-change metric. -/
@[instance_reducible]
def nativeTopology : TopologicalSpace Film :=
  nativeMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Use the native time-change distance when treating Boolean films as a metric space. -/
local instance : MetricSpace Film := nativeMetric
/-- Use the topology induced by the native film metric in this section. -/
local instance : TopologicalSpace Film := nativeTopology

theorem native_clock_chart : LocalClockChart nativeTopology := by
  intro f a b ε ab ep ha hb
  obtain ⟨δ,dp,D⟩:=metric_to_window ab ep ha hb
  exact Metric.mem_nhds_iff.mpr ⟨δ,dp,fun g hg=> D g ((nativeDist_comm g f) ▸ hg)⟩

/-- The native metric neighborhoods are exactly the canonical local
J1 windows whose endpoints are continuity times of the center film.
This equivalence holds for arbitrary convergence filters. -/
theorem native_canonical_J1 {α : Type*} {L : Filter α} (x : α → Film) (f : Film) :
    Tendsto x L (𝓝 f) ↔ ∀ a b ε,a<b → 0<ε → f∉breakAt a → f∉breakAt b →
      ∀ᶠ i in L,x i∈windowMatch f a b ε := by
  constructor
  · intro h a b ε ab ep ha hb
    exact h.eventually (native_clock_chart f a b ε ab ep ha hb)
  · intro h
    refine Metric.tendsto_nhds.mpr fun δ dp=>?_
    obtain ⟨a,b,ε,ab,ep,ha,hb,sub⟩:=window_to_metric f dp
    exact (h a b ε ab ep ha hb).mono fun i hi => by
      change nativeDist (x i) f<δ
      rw [nativeDist_comm]
      exact sub _ hi

end
end U12B229
