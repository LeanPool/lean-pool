/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Tri
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Bases

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Convex.PathConnected

/-! # Almost all points near a point

"Almost all" points are the points of a residual set, that is, of a set that contains a countable
intersection of dense open sets. Almost all points lie off a given line, and by Baire's theorem
every nonempty open set contains a point of a residual set.

`Gm z` stands for almost all points near `z`, `GmL a b z` for almost all points near `z` and left of
`a → b`. `LC f O`: near every point of `O`, the function `f` is constant on almost all points.

`ccw_perp` adapts the squared-norm argument of `dense_ccw` in `Rooms/Limit.lean` from the earlier
orthogonal-polygon formalization credited in `formalization.yaml`. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

/-- almost all points of the plane -/
abbrev Al : Filter Pt := residual Pt

/-- near `z`, almost all points -/
abbrev Gm (z : Pt) : Filter Pt := 𝓝 z ⊓ Al

/-- near `z` and left of `a → b`, almost all points -/
abbrev GmL (a b z : Pt) : Filter Pt := 𝓝[{y | 0 < ccw a b y}] z ⊓ Al

/-- `f` is constant near every point of `O` (on almost all points) -/
def LC {α : Type*} (f : Pt → α) (O : Set Pt) : Prop := ∀ z ∈ O, ∃ a, ∀ᶠ y in Gm z, f y = a

theorem ccw_perp {p q : Pt} (h : p ≠ q) : ∃ r, 0 < ccw p q r := by
  refine ⟨(p.1 - (q.2 - p.2), p.2 + (q.1 - p.1)), ?_⟩
  have : ccw p q (p.1 - (q.2 - p.2), p.2 + (q.1 - p.1)) = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    simp only [ccw]; ring
  rw [this]
  by_contra h1
  have h2 : q.1 - p.1 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  have h3 : q.2 - p.2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  exact h (Prod.ext (by linarith) (by linarith))

/-- almost all points lie off a given line -/
theorem ae_off {p q : Pt} (h : p ≠ q) : ∀ᶠ x in Al, ccw p q x ≠ 0 := by
  refine residual_of_dense_open (isOpen_ne_fun (continuous_ccw p q) continuous_const) ?_
  intro x
  by_cases hx : ccw p q x = 0
  swap
  · exact subset_closure hx
  obtain ⟨r, hr⟩ := ccw_perp h
  have hf : Tendsto (fun t : ℝ => (1 - t) • x + t • r) (𝓝[>] 0) (𝓝 x) := by
    have : ContinuousAt (fun t : ℝ => (1 - t) • x + t • r) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : (0 : ℝ) < t := ht
  change ccw p q _ ≠ 0
  rw [ccw_combo _ _ _ _ (by ring), hx]
  have := mul_pos ht hr
  linarith

theorem ae_vert (a : ℝ) : ∀ᶠ x : Pt in Al, a ≠ x.1 := by
  filter_upwards [ae_off (p := (a, 0)) (q := (a, 1)) (by simp)] with x hx e
  apply hx; simp only [ccw]; rw [← e]; ring

theorem ae_ne (z : Pt) : ∀ᶠ x : Pt in Al, x ≠ z := by
  filter_upwards [ae_vert z.1] with x hx e
  exact hx (by rw [e])

theorem ae_gm {q : Pt → Prop} (h : ∀ᶠ x in Al, q x) (z : Pt) : ∀ᶠ y in Gm z, q y :=
  h.filter_mono inf_le_right

theorem nhds_gm {q : Pt → Prop} {z : Pt} (h : ∀ᶠ y in 𝓝 z, q y) : ∀ᶠ y in Gm z, q y :=
  h.filter_mono inf_le_left

theorem gmL_le (a b z : Pt) : GmL a b z ≤ Gm z := inf_le_inf_right _ nhdsWithin_le_nhds

theorem gmL_left (a b z : Pt) : ∀ᶠ y in GmL a b z, 0 < ccw a b y :=
  (eventually_mem_nhdsWithin (s := {y | 0 < ccw a b y})).filter_mono inf_le_left

theorem nebot_aux {F : Filter Pt} (h : ∀ s ∈ F, ∃ U ⊆ s, IsOpen U ∧ U.Nonempty) :
    (F ⊓ Al).NeBot := by
  rw [Filter.inf_neBot_iff]
  intro s hs t ht
  obtain ⟨U, hU, ho, hne⟩ := h s hs
  have hd : Dense {x : Pt | x ∈ t} := dense_of_mem_residual ht
  obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty U ho hne
  exact ⟨x, hU hx, hx'⟩

instance gm_neBot (z : Pt) : (Gm z).NeBot := by
  refine nebot_aux fun s hs => ?_
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.1 hs
  exact ⟨U, hU, ho, z, hz⟩

theorem gmL_neBot {a b z : Pt} (h : a ≠ b) (hz : 0 ≤ ccw a b z) : (GmL a b z).NeBot := by
  refine nebot_aux fun s hs => ?_
  obtain ⟨U, ho, hz', hU⟩ := mem_nhdsWithin.1 hs
  refine ⟨U ∩ {y | 0 < ccw a b y}, hU, ho.inter (isOpen_lt continuous_const (continuous_ccw a b)),
    ?_⟩
  obtain ⟨r, hr⟩ := ccw_perp h
  -- go from `z` toward `r`
  have hc : Tendsto (fun t : ℝ => (1 - t) • z + t • r) (𝓝[>] 0) (𝓝 z) := by
    have : ContinuousAt (fun t : ℝ => (1 - t) • z + t • r) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  obtain ⟨t, h2, h3, h4⟩ := ((hc.eventually (ho.mem_nhds hz')).and (h1.and
    self_mem_nhdsWithin)).exists
  refine ⟨_, h2, ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [ccw_combo _ _ _ _ (by ring)]
  have h4 : (0 : ℝ) < t := h4
  have := mul_pos h4 hr
  have := mul_nonneg (sub_pos.2 h3).le hz
  linarith

theorem gm_split {a b : Pt} (h : a ≠ b) (z : Pt) : Gm z = GmL a b z ⊔ GmL b a z := by
  apply le_antisymm
  · intro s hs
    rw [mem_sup] at hs
    obtain ⟨u, hu, t1, ht1, hs1⟩ := mem_inf_iff.1 hs.1
    obtain ⟨v, hv, t2, ht2, hs2⟩ := mem_inf_iff.1 hs.2
    obtain ⟨U, U0, hUz, hU⟩ := mem_nhdsWithin.1 hu
    obtain ⟨V, V0, hVz, hV⟩ := mem_nhdsWithin.1 hv
    have h1 : ∀ᶠ y in Gm z, y ∈ U ∧ y ∈ V := nhds_gm ((U0.eventually_mem hUz).and
      (V0.eventually_mem hVz))
    have h2 : ∀ᶠ y in Gm z, ccw a b y ≠ 0 ∧ y ∈ t1 ∧ y ∈ t2 := by
      refine ae_gm ?_ z
      filter_upwards [ae_off h, ht1, ht2] with y h3 h4 h5 using ⟨h3, h4, h5⟩
    filter_upwards [h1, h2] with y ⟨h3, h4⟩ ⟨h5, h6, h7⟩
    rcases lt_or_gt_of_ne h5 with h8 | h8
    · rw [hs2]
      exact ⟨hV ⟨h4, by simp only [Set.mem_ofPred_eq]; rw [ccw_swap]; linarith⟩, h7⟩
    · rw [hs1]
      exact ⟨hU ⟨h3, h8⟩, h6⟩
  · exact sup_le (gmL_le _ _ _) (gmL_le _ _ _)

/-- what holds for almost all points near `z` holds for almost all points near `z'`, for every `z'`
close to `z` -/
theorem gm_spread {q : Pt → Prop} {z : Pt} (h : ∀ᶠ y in Gm z, q y) :
    ∀ᶠ z' in 𝓝 z, ∀ᶠ y in Gm z', q y := by
  obtain ⟨u, hu, t, ht, h1⟩ := mem_inf_iff.1 h
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.1 hu
  filter_upwards [ho.mem_nhds hz] with z' hz'
  have h2 : {y | q y} = u ∩ t := h1
  change {y | q y} ∈ Gm z'
  rw [h2]
  exact inter_mem (mem_inf_of_left (mem_of_superset (ho.mem_nhds hz') hU)) (mem_inf_of_right ht)

theorem gm_unique {α : Type*} {f : Pt → α} {F : Filter Pt} [F.NeBot] {a b : α}
    (h1 : ∀ᶠ y in F, f y = a) (h2 : ∀ᶠ y in F, f y = b) : a = b := by
  obtain ⟨y, h3, h4⟩ := (h1.and h2).exists
  exact h3.symm.trans h4

theorem LC.mono {α : Type*} {f : Pt → α} {O O' : Set Pt} (h : LC f O) (h' : O' ⊆ O) : LC f O' :=
  fun z hz => h z (h' hz)

/-- A function that is constant near every point of a connected set has the same value near all of
them. -/
theorem LC.const {α : Type*} {f : Pt → α} {O : Set Pt} (h : LC f O) (hO : IsPreconnected O)
    (hne : O.Nonempty) : ∃ a, ∀ z ∈ O, ∀ᶠ y in Gm z, f y = a := by
  choose g hg using h
  let G : O → α := fun z => g z.val z.property
  have h1 : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨z, hz⟩
    have h2 := gm_spread (hg z hz)
    have h3 : Tendsto (Subtype.val : O → Pt) (𝓝 ⟨z, hz⟩) (𝓝 z) := continuous_subtypeVal.tendsto _
    filter_upwards [h3.eventually h2] with ⟨w, hw⟩ h4
    exact gm_unique (hg w hw) h4
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hO
  obtain ⟨z0, h0⟩ := hne
  refine ⟨G ⟨z0, h0⟩, fun z hz => ?_⟩
  rw [← h1.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z0, h0⟩]
  exact hg z hz

/-- what holds almost everywhere near every point of `O` holds for almost all points of `O` -/
theorem ae_on {O : Set Pt} {q : Pt → Prop} (h : ∀ z ∈ O, ∀ᶠ y in Gm z, q y) :
    ∀ᶠ y in Al, y ∈ O → q y := by
  have h1 : ∀ z ∈ O, ∃ U ∈ 𝓝[O] z, ∀ᶠ y in Al, y ∈ U → q y := by
    intro z hz
    obtain ⟨u, hu, t, ht, h2⟩ := mem_inf_iff.1 (h z hz)
    refine ⟨u, mem_nhdsWithin_of_mem_nhds hu, ?_⟩
    filter_upwards [ht] with y h3 h4
    have : y ∈ {y | q y} := by rw [h2]; exact ⟨h4, h3⟩
    exact this
  choose! U hU hq using h1
  obtain ⟨S, hS0, hS, hS'⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  have h2 : ∀ᶠ y in Al, ∀ z ∈ S, y ∈ U z → q y :=
    (eventually_countable_ball hS).2 fun z hz => hq z (hS0 hz)
  filter_upwards [h2] with y h4 h5
  obtain ⟨z, hz, h7⟩ := Set.mem_iUnion₂.1 (hS' h5)
  exact h4 z hz h7

/-- a function that is constant near every point of a connected set has one value at almost all
points of it -/
theorem LC.on {α : Type*} {f : Pt → α} {O : Set Pt} (h : LC f O) (hO : IsPreconnected O)
    (hne : O.Nonempty) : ∃ a, ∀ᶠ y in Al, y ∈ O → f y = a := by
  obtain ⟨a, ha⟩ := h.const hO hne
  exact ⟨a, ae_on ha⟩

/-- if a property holds for almost all points near every point outside a finite set, it holds for
almost all points -/
theorem ae_of_gm {F : Set Pt} (hF : F.Finite) {q : Pt → Prop} (h : ∀ z ∉ F, ∀ᶠ y in Gm z, q y) :
    ∀ᶠ y in Al, q y := by
  have h3 : ∀ᶠ y in Al, ∀ z ∈ F, y ≠ z := (eventually_countable_ball hF.countable).2 fun z _ =>
    ae_ne z
  filter_upwards [ae_on (O := Fᶜ) h, h3] with y h4 h5
  exact h4 fun h8 => h5 y h8 rfl

theorem ae_iff_gm {q : Pt → Prop} : (∀ᶠ y in Al, q y) ↔ ∀ z, ∀ᶠ y in Gm z, q y :=
  ⟨fun h z => ae_gm h z, fun h => ae_of_gm Set.finite_empty fun z _ => h z⟩

theorem exists_gm {U : Set Pt} (hU : IsOpen U) (hne : U.Nonempty) {q : Pt → Prop}
    (h : ∀ᶠ y in Al, q y) : ∃ y ∈ U, q y :=
  (dense_of_mem_residual h).inter_open_nonempty U hU hne

/-- near `a` there are points of the open segment `a b` -/
theorem near_end {a b : Pt} {U : Set Pt} (hU : U ∈ 𝓝 a) : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧
    s • a + t • b ∈ U := by
  have hf : Tendsto (fun t : ℝ => (1 - t) • a + t • b) (𝓝[>] 0) (𝓝 a) := by
    have : ContinuousAt (fun t : ℝ => (1 - t) • a + t • b) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  obtain ⟨t, h2, h3, h4⟩ := ((hf.eventually_mem hU).and (h1.and self_mem_nhdsWithin)).exists
  exact ⟨1 - t, t, sub_pos.2 h3, h4, by ring, h2⟩

/-- the plane without finitely many points is connected -/
theorem conn_compl {F : Set Pt} (hF : F.Finite) : IsPreconnected Fᶜ := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have h1 : ∀ x : Pt, x ∉ F → ∀ᶠ o in Al, ∀ f ∈ F, f ∉ segment ℝ x o := by
    intro x hx
    refine (eventually_countable_ball hF.countable).2 fun f hf => ?_
    have hne : x ≠ f := fun e => hx (e ▸ hf)
    filter_upwards [ae_off hne] with o ho h2
    apply ho
    have := ccw_seg h2
    rw [ccw_rot', ccw_swap, ← neg_eq_zero, ← this]
    simp only [ccw]; ring
  have : (Al : Filter Pt).NeBot := by
    have := gm_neBot x
    exact Filter.NeBot.mono this inf_le_right
  obtain ⟨o, h2, h3⟩ := ((h1 x hx).and (h1 y hy)).exists
  refine ⟨segment ℝ x o ∪ segment ℝ y o, ?_, .inl (left_mem_segment ℝ x o),
    .inr (left_mem_segment ℝ y o), ?_⟩
  · rintro z (hz | hz) hf
    · exact h2 z hf hz
    · exact h3 z hf hz
  · exact IsPreconnected.union o (right_mem_segment ℝ x o) (right_mem_segment ℝ y o)
      (convex_segment x o).isPreconnected (convex_segment y o).isPreconnected

end VertexGuards
