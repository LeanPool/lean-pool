/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: FaceBijectionA, FaceBijectionB
module

public import LeanPool.Kepler.Text.Fan.GaussBonnet.ConvexComponent

/-! ### Section: `FaceBijectionA` -/

@[expose] public section

section

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set
open scoped Topology BigOperators

/-- Open half-space on the positive side of the plane spanned by the dart endpoints. -/
def halfSpace (d : V3 × V3) : Set V3 := {p : V3 | 0 < dotV (crossV d.1 d.2) p}
/-- Intersect the open half-spaces of the oriented darts of a fan face. -/
def faceCone (f : Set (V3 × V3)) : Set V3 := ⋂ d ∈ f, halfSpace d

theorem isOpen_halfSpace (d : V3 × V3) : IsOpen (halfSpace d) :=
  isOpen_lt continuous_const (dotV_continuous_right (crossV d.1 d.2))

theorem convex_halfSpace (d : V3 × V3) : Convex ℝ (halfSpace d) := by
  intro x hx y hy a b ha hb hab
  change 0 < dotV (crossV d.1 d.2) x at hx; change 0 < dotV (crossV d.1 d.2) y at hy
  change 0 < dotV (crossV d.1 d.2) (a • x + b • y)
  rw [dotV_add_right, dotV_smul_right, dotV_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simpa using hy
  · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]

theorem hypermapOfFan_edgeMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).edgeMap d = eFanPair V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem hypermapOfFan_nodeMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).nodeMap d = nFanPair 0 V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem hypermapOfFan_faceMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).faceMap d = fFanPair 0 V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem sin_eq_zero_of_mem_Ico_two_pi {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi)
    (hs : Real.sin θ = 0) : θ = 0 ∨ θ = Real.pi := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hpi := Real.pi_pos
  have hk0 : (0 : ℤ) ≤ k := by
    by_contra hlt; push Not at hlt
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith
  have hk2 : k < 2 := by
    by_contra hge; push Not at hge
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    nlinarith
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; right] <;> simpa using hk.symm

theorem isOpen_faceCone {f : Set (V3 × V3)} (hf : f.Finite) : IsOpen (faceCone f) :=
  hf.isOpen_biInter fun d _ => isOpen_halfSpace d

theorem convex_faceCone (f : Set (V3 × V3)) : Convex ℝ (faceCone f) :=
  convex_iInter fun d => convex_iInter fun _ => convex_halfSpace d

theorem smul_mem_halfSpace {d : V3 × V3} {p : V3} (hp : p ∈ halfSpace d) {c : ℝ} (hc : 0 < c) :
    c • p ∈ halfSpace d := by
  change 0 < dotV (crossV d.1 d.2) (c • p); rw [dotV_smul_right]; exact mul_pos hc hp

theorem smul_mem_faceCone {f : Set (V3 × V3)} {p : V3} (hp : p ∈ faceCone f) {c : ℝ} (hc : 0 < c) :
    c • p ∈ faceCone f :=
  Set.mem_iInter₂.mpr fun d hd => smul_mem_halfSpace (Set.mem_iInter₂.mp hp d hd) hc

private theorem add_smul_mem_ball_of_le {x u : V3} {t r : ℝ} (ht : 0 < t)
    (hu : u ≠ 0) (hle : t ≤ r / (2 * ‖u‖)) : x + t • u ∈ Metric.ball x r := by
  have hr : 0 < r := by
    have : 0 < r / (2 * ‖u‖) := lt_of_lt_of_le ht hle
    exact (div_pos_iff_of_pos_right (mul_pos two_pos (norm_pos_iff.mpr hu))).mp this
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos
    ht]
  have h2 : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp
  nlinarith [norm_nonneg u]

private theorem add_half_smul_mem_ball {x u : V3} {r : ℝ} (hr : 0 < r) (hu : u ≠ 0) :
    x + (r / (2 * ‖u‖)) • u ∈ Metric.ball x r :=
  add_smul_mem_ball_of_le (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hu))) hu le_rfl

private theorem isClosed_biUnion_affGe {V : Set V3} {E S : Set (Set V3)}
    (hfan : FAN 0 V E) (hSE : S ⊆ E) : IsClosed (⋃ e ∈ S, affGe ({0} : Set V3) e) :=
  ((setEdgesFiniteFan hfan).subset hSE).isClosed_biUnion fun e he => by
    obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 (hSE he)
    exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ (hSE he))

private theorem component_eq_of_mem {V : Set V3} {E : Set (Set V3)} {U W : Set V3}
    (hU : U ∈ topologicalComponentYfan 0 V E) (hW : W ∈ topologicalComponentYfan 0 V E)
    {p : V3} (hpU : p ∈ U) (hpW : p ∈ W) : U = W := by
  obtain ⟨b1, _, rfl⟩ := hU; obtain ⟨b2, _, rfl⟩ := hW
  rw [connectedComponentIn_eq hpU, ← connectedComponentIn_eq hpW]

private theorem setOfEdge_ne_singleton {V : Set V3} {E : Set (Set V3)}
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) {v w : V3} (hv : v ∈ V) :
    setOfEdge v V E ≠ {w} := fun hs => by
  have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega

private theorem crossV_zero_right (v : V3) : crossV v 0 = 0 := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]

private theorem affGe_zero_empty_eq {x : V3} (hx : x ∈ affGe ({0} : Set V3) ∅) : x = 0 := by
  obtain ⟨f, hfin, hsum, _, _⟩ := hx
  have hfs : hfin.toFinset = {0} := by ext z; simp
  rw [hfs, Finset.sum_singleton, smul_zero] at hsum; exact hsum

private theorem not_mem_affGe_subset_singleton {v w : V3} {a b : ℝ} {s : Set V3}
    (hnc : ¬ Collinear3 0 v w) (hb : 0 < b) (hs : s ⊆ {v}) :
    a • v + b • w ∉ affGe ({0} : Set V3) s := fun hmem => by
  have h0v : (0 : V3) ≠ v := fun h => hnc (h ▸ collinear3_of_eq rfl)
  have hcr := crossV_ne_zero_iff_not_collinear3.mpr hnc
  rcases Set.subset_singleton_iff_eq.mp hs with rfl | rfl
  · have hcv := congrArg (crossV v) (affGe_zero_empty_eq hmem)
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add,
      crossV_zero_right] at hcv
    exact hcr ((smul_eq_zero.mp hcv).resolve_left hb.ne')
  · obtain ⟨t, ht⟩ := affGe_ray h0v hmem
    have hcv := congrArg (crossV v) (by simpa using ht)
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add] at hcv
    exact hcr ((smul_eq_zero.mp hcv).resolve_left hb.ne')

theorem not_mem_other_edge_of_affGt {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w m : V3} (he : {v, w} ∈ E)
    (hm : m ∈ affGt ({0} : Set V3) {v, w}) {e' : Set V3} (he' : e' ∈ E) (hne : e' ≠ {v, w}) :
    m ∉ affGe ({0} : Set V3) e' := fun hm' => by
  have hnc := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hm
  have hmem : a • v + b • w ∈ affGe ({0} : Set V3) ({v, w} ∩ e') := by
    rw [← hfan.2.2.2.2.2 {v, w} (Or.inl he) e' (Or.inl he')]
    exact ⟨(mem_affGe_zero_pair_iff hnc).mpr ⟨a, b, ha.le, hb.le, rfl⟩, hm'⟩
  have hvw : v ≠ w := edge_ne_of_fan hfan he
  obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 he'
  by_cases hw_in : w ∈ ({u1, u2} : Set V3)
  · have hv_out : v ∉ ({u1, u2} : Set V3) := fun hv_in => hne (Set.ext fun z => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in hw_in ⊢
      rcases hv_in with rfl | rfl <;> rcases hw_in with rfl | rfl <;> first | exact absurd rfl hvw |
        tauto)
    have hsub : ({v, w} ∩ {u1, u2} : Set V3) ⊆ {w} := fun z ⟨hz, hzu⟩ =>
      hz.elim (fun h => absurd (h ▸ hzu) hv_out) id
    exact not_mem_affGe_subset_singleton (hfan.2.2.2.2.1 _ (Set.pair_comm v w ▸ he)) ha hsub
      (add_comm (a • v) (b • w) ▸ hmem)
  · exact not_mem_affGe_subset_singleton hnc hb
      (show ({v, w} ∩ {u1, u2} : Set V3) ⊆ {v} from fun z ⟨hz, hzu⟩ => hz.elim id fun h => absurd (h
        ▸ hzu) hw_in)
      hmem

theorem exists_ball_edge_interior {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w m : V3} (he : {v, w} ∈ E)
    (hm : m ∈ affGt ({0} : Set V3) {v, w}) :
    ∃ δ > 0, Metric.ball m δ ∩ xfan 0 V E ⊆ affGe ({0} : Set V3) {v, w} := by
  have hm_notK : m ∉ ⋃ e' ∈ (E \ {{v, w}}), affGe ({0} : Set V3) e' := by
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, not_exists]
    exact fun e' he' => not_mem_other_edge_of_affGt hfan he hm he'.1 he'.2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_biUnion_affGe hfan Set.sdiff_subset).isOpen_compl m hm_notK
  refine ⟨δ, hδ, fun y ⟨hyb, e', he', hye'⟩ => ?_⟩
  by_cases heq : e' = {v, w}
  · exact heq ▸ hye'
  · exact absurd (Set.mem_biUnion (show e' ∈ E \ {{v, w}} from ⟨he', heq⟩) hye') (hball hyb)

theorem exists_ball_vertex {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v : V3} (hv : v ∈ V) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, Metric.ball (c • v) δ ∩ xfan 0 V E ⊆
      ⋃ w ∈ setOfEdge v V E, affGe ({0} : Set V3) {v, w} := by
  set E_away : Set (Set V3) := {e ∈ E | v ∉ e}
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv)
  have hcv_notK : c • v ∉ ⋃ e ∈ E_away, affGe ({0} : Set V3) e := by
    simp only [Set.mem_iUnion, not_exists]
    intro e he hmem_e
    have hfin : ({0} ∪ {v} : Set V3).Finite := (Set.finite_singleton 0).union (Set.finite_singleton
      v)
    have hcv_v : c • v ∈ affGe ({0} : Set V3) {v} :=
      ⟨fun z => if z = v then c else 1 - c, hfin,
        by rw [sum_insert_single_v hfin hv0.symm]; simp [hv0.symm],
        fun z hz => by rw [Set.mem_singleton_iff.mp hz]; simp [hc.le],
        by rw [sum_insert_single_s hfin hv0.symm]; simp [hv0.symm]⟩
    have hemp : ({v} ∩ e : Set V3) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzv, hze⟩ => he.2 (Set.mem_singleton_iff.mp hzv ▸
        hze)
    have hmem0 : c • v ∈ affGe ({0} : Set V3) ∅ := by
      rw [← hemp, ← hfan.2.2.2.2.2 {v} (Or.inr ⟨v, hv, rfl⟩) e (Or.inl he.1)]; exact ⟨hcv_v, hmem_e⟩
    exact hv0 ((smul_eq_zero.mp (affGe_zero_empty_eq hmem0)).resolve_left hc.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_biUnion_affGe hfan (show E_away ⊆ E from fun _ h => h.1)).isOpen_compl (c • v)
      hcv_notK
  refine ⟨δ, hδ, fun y ⟨hyb, e, he, hye⟩ => ?_⟩
  by_cases hve : v ∈ e
  · obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 he
    rcases hve with rfl | rfl
    · exact Set.mem_biUnion ⟨he, (fan_mem_of_edge hfan he).2⟩ hye
    · exact Set.mem_biUnion ⟨Set.pair_comm _ _ ▸ he, (fan_mem_of_edge hfan he).1⟩ (Set.pair_comm _ _
      ▸ hye)
  · exact absurd (Set.mem_biUnion (show e ∈ E_away from ⟨he, hve⟩) hye) (hball hyb)

theorem exists_dart_collar_pt {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ ε > 0, (d.1 + d.2) + ε • crossV d.1 d.2 ∈ yfan 0 V E ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) ε, (d.1 + d.2) + t • crossV d.1 d.2 ∈ yfan 0 V E := by
  have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 {d.1, d.2} hd
  obtain ⟨δ, hδ, hball⟩ := exists_ball_edge_interior hfan (m := d.1 + d.2) hd
    ((mem_affGt_zero_pair_iff hnc).mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp⟩)
  have hcr_ne : crossV d.1 d.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  set ε : ℝ := δ / (2 * ‖crossV d.1 d.2‖)
  have hε : 0 < ε := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))
  have hmem : ∀ t ∈ Set.Ioc (0 : ℝ) ε, (d.1 + d.2) + t • crossV d.1 d.2 ∈ yfan 0 V E := fun t ht =>
    ⟨Set.mem_univ _, fun hx => by
      have h0 := ((mem_affGe_zero_pair_dot_iff hnc).mp
        (hball ⟨add_smul_mem_ball_of_le ht.1 hcr_ne ht.2, hx⟩)).1
      rw [dotV_add_right, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
        crossV_dot_self_right, add_zero, zero_add] at h0
      exact (mul_pos ht.1 (dotV_self_pos hcr_ne)).ne' h0⟩
  exact ⟨ε, hε, hmem ε ⟨hε, le_rfl⟩, hmem⟩

/-- Choose the component attached to the face region incident to a dart. -/
noncomputable def compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (d : V3 × V3) : Set V3 := by
  classical
  exact if hd : d ∈ dart1OfFan V E then
    connectedComponentIn (yfan 0 V E)
      ((d.1 + d.2) + (Classical.choose (exists_dart_collar_pt hfan hd)) • crossV d.1 d.2)
  else ∅

theorem compOfDart_mem_components {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    compOfDart hfan d ∈ topologicalComponentYfan 0 V E := by
  simp only [compOfDart, hd, ↓reduceDIte]
  exact ⟨_, (Classical.choose_spec (exists_dart_collar_pt hfan hd)).2.1, rfl⟩

private theorem connectedComponentIn_eq_of_Icc {V : Set V3} {E : Set (Set V3)}
    {f : ℝ → V3} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hsub : ∀ t ∈ Set.Icc a b, f t ∈ yfan 0 V E) :
    connectedComponentIn (yfan 0 V E) (f a) = connectedComponentIn (yfan 0 V E) (f b) :=
  (connectedComponentIn_eq (((convex_Icc a b).isPreconnected.image f
    hf.continuousOn).subset_connectedComponentIn
    ⟨b, ⟨hab, le_rfl⟩, rfl⟩ ((Set.image_subset_iff (t := yfan 0 V E)).mpr hsub) ⟨a, ⟨le_rfl, hab⟩,
      rfl⟩)).symm

private theorem preconnected_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) {S : Set V3}
    (hS : IsPreconnected S) (hSy : S ⊆ yfan 0 V E) {p : V3} (hpS : p ∈ S) (hpc : p ∈ compOfDart hfan
      d) :
    S ⊆ compOfDart hfan d := by
  obtain ⟨b0, _, hb0⟩ := compOfDart_mem_components hfan hd
  rw [← hb0] at hpc ⊢; rw [connectedComponentIn_eq hpc]
  exact hS.subset_connectedComponentIn hpS hSy

theorem edge_halfBall_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    {m : V3} (hm : m ∈ affGt ({0} : Set V3) {d.1, d.2}) :
    ∃ δ > 0, Metric.ball m δ ∩ halfSpace d ⊆ compOfDart hfan d := by
  have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 {d.1, d.2} hd
  have hcr_ne : crossV d.1 d.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  obtain ⟨δm, hδm, hball_m⟩ := exists_ball_edge_interior hfan hd hm
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hm
  set m0 : V3 := d.1 + d.2; set m1 : V3 := a • d.1 + b • d.2
  have hseg_gt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • m0 + t • m1 ∈ affGt ({0} : Set V3) {d.1, d.2} :=
    fun t ht => (mem_affGt_zero_pair_iff hnc).mpr ⟨(1 - t) + t * a, (1 - t) + t * b,
      by rcases eq_or_lt_of_le ht.1 with rfl | h <;> nlinarith [ht.2],
      by rcases eq_or_lt_of_le ht.1 with rfl | h <;> nlinarith [ht.2], by
        simp only [m0, m1]
        module⟩
  obtain ⟨δs, hδs, htube⟩ := tube_Icc_of_isOpen
    (isClosed_biUnion_affGe hfan (show E \ {{d.1, d.2}} ⊆ E from Set.sdiff_subset)).isOpen_compl
    (F := fun r t => ((1 - t) • m0 + t • m1) + r • crossV d.1 d.2) (by fun_prop) (s := 0) fun t ht
      => by
      simp only [zero_smul, add_zero, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff,
        Set.mem_singleton_iff, not_exists]
      exact fun e' he' => not_mem_other_edge_of_affGt hfan hd (hseg_gt t ht) he'.1 he'.2
  set ε0 := Classical.choose (exists_dart_collar_pt hfan hd)
  have hε0_spec := Classical.choose_spec (exists_dart_collar_pt hfan hd)
  set ε : ℝ := min (min (ε0 / 2) (δs / 2)) (δm / (2 * ‖crossV d.1 d.2‖))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε0_spec.1) (half_pos hδs))
    (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
  have hshift_yfan : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2 ∈ yfan 0 V E := fun t ht =>
    ⟨Set.mem_univ _, fun ⟨e', he', hye'⟩ => by
      by_cases heq : e' = {d.1, d.2}
      · have h0 := ((mem_affGe_zero_pair_dot_iff hnc).mp (heq ▸ hye')).1
        simp only [m0, m1, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, mul_zero, add_zero, zero_add] at h0
        exact (mul_pos hε_pos (dotV_self_pos hcr_ne)).ne' h0
      · exact htube ε (by
          rw [sub_zero, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδs)) t
            ht
          (Set.mem_biUnion (show e' ∈ E \ {{d.1, d.2}} from ⟨he', heq⟩) hye')⟩
  have hbase_eq : connectedComponentIn (yfan 0 V E) (m0 + ε • crossV d.1 d.2) = compOfDart hfan d :=
    by
    simp only [compOfDart, hd, ↓reduceDIte]
    exact connectedComponentIn_eq_of_Icc
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (half_lt_self hε0_spec.1).le))
      (by fun_prop) fun r hr => hε0_spec.2.2 r ⟨lt_of_lt_of_le hε_pos hr.1, hr.2⟩
  have hm1_comp : connectedComponentIn (yfan 0 V E) (m1 + ε • crossV d.1 d.2) = compOfDart hfan d :=
    by
    rw [← hbase_eq]
    simpa using (connectedComponentIn_eq_of_Icc (f := fun t => ((1 - t) • m0 + t • m1) + ε • crossV
      d.1 d.2)
      zero_le_one (by fun_prop) hshift_yfan).symm
  exact ⟨δm, hδm, preconnected_subset_compOfDart hfan hd
    ((convex_ball m1 δm).inter (convex_halfSpace d)).isPreconnected
    (fun y ⟨hyb, hyh⟩ => ⟨Set.mem_univ _, fun hx => hyh.ne' ((mem_affGe_zero_pair_dot_iff hnc).mp
      (hball_m ⟨hyb, hx⟩)).1⟩)
    ⟨add_smul_mem_ball_of_le hε_pos hcr_ne (min_le_right _ _),
     by change 0 < dotV (crossV d.1 d.2) (m1 + ε • crossV d.1 d.2)
        simp only [m1, dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, add_zero, zero_add]; exact mul_pos hε_pos (dotV_self_pos hcr_ne)⟩
    (hm1_comp ▸ mem_connectedComponentIn (by simpa using hshift_yfan 1 ⟨zero_le_one, le_rfl⟩))⟩

theorem vertex_wedge_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v w : V3} (he : {v, w} ∈ E) :
    let z := sigmaFan 0 V E v w
    ∃ δ > 0,
      Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ compOfDart hfan (v, w) ∧
      Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ compOfDart hfan (z, v) := by
  intro z
  have hv : v ∈ V := (fan_mem_of_edge hfan he).1
  have hw_mem := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
  obtain ⟨hz_mem, -, hz_min⟩ := SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan hw_mem
  have hz_e : {v, z} ∈ E := (properties_of_setOfEdge_fan 0 V E v z hfan).mpr hz_mem
  have hzv_e : {z, v} ∈ E := Set.pair_comm v z ▸ hz_e
  have hnc_w := hfan.2.2.2.2.1 _ he; have hnc_z := hfan.2.2.2.2.1 _ hz_e
  have ⟨haz_pos, haz_lt⟩ := h80 v w he
  have hwedge_eq := wedge_eq_inter_halfSpaces hnc_w hnc_z haz_pos haz_lt
  obtain ⟨δ, hδ, hball_v⟩ := exists_ball_vertex hfan hv zero_lt_one; simp only [one_smul] at hball_v
  have hW_yfan : Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ yfan 0 V E :=
    fun y ⟨hyb, hyw, hyz⟩ => ⟨Set.mem_univ _, fun hx => by
      obtain ⟨u, hu_mem, hy_ge⟩ := Set.mem_iUnion₂.mp (hball_v ⟨hyb, hx⟩)
      obtain ⟨a, b, _, hb, rfl⟩ :=
        (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ ((properties_of_setOfEdge_fan 0 V E v u hfan).mpr
          hu_mem))).mp hy_ge
      change 0 < dotV (crossV v w) (a • v + b • u) at hyw; change 0 < dotV (crossV z v) (a • v + b •
        u) at hyz
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left, mul_zero,
        zero_add] at hyw
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero,
        zero_add] at hyz
      have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => by simp [← h0] at hyw
      have hu_hw : 0 < dotV (crossV v w) u := (mul_pos_iff_of_pos_left hb_pos).mp hyw
      have hu_wedge : u ∈ wedge 0 v w z := hwedge_eq.symm ▸ ⟨hu_hw, (mul_pos_iff_of_pos_left
        hb_pos).mp hyz⟩
      linarith [hz_min u hu_mem (fun h => hu_hw.ne' (h ▸ crossV_dot_self_right v u)), hu_wedge.2.2]⟩
  have hW_conn := ((convex_ball v δ).inter ((convex_halfSpace (v, w)).inter (convex_halfSpace (z,
    v)))).isPreconnected
  have hdot_vwz : 0 < dotV (crossV v w) z := (crossV_dot_pos_iff_azim hnc_w hnc_z).mpr ⟨haz_pos,
    haz_lt⟩
  have hhit : ∀ {d d' : V3 × V3} (hd : d ∈ dart1OfFan V E) {u : V3} (hu : u ≠ 0),
      v + (δ / (2 * ‖u‖)) • u ∈ affGt ({0} : Set V3) {d.1, d.2} →
      v + (δ / (2 * ‖u‖)) • u ∈ halfSpace d' → dotV (crossV d.1 d.2) (v + (δ / (2 * ‖u‖)) • u) = 0 →
      ∃ p ∈ Metric.ball v δ ∩ (halfSpace d ∩ halfSpace d'), p ∈ compOfDart hfan d := by
    intro d d' hd u hu hm_gt hm_hs hmdot
    set m := v + (δ / (2 * ‖u‖)) • u
    obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan hd hm_gt
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp
      ((Metric.isOpen_ball.inter (isOpen_halfSpace d')).inter Metric.isOpen_ball) m
      ⟨⟨add_half_smul_mem_ball hδ hu, hm_hs⟩, Metric.mem_ball_self hδm⟩
    have hcr := crossV_ne_zero_iff_not_collinear3.mpr (hfan.2.2.2.2.1 _ hd)
    have hp1 := hbr (add_half_smul_mem_ball hr hcr)
    have hp_hs : m + (r / (2 * ‖crossV d.1 d.2‖)) • crossV d.1 d.2 ∈ halfSpace d := by
      change 0 < dotV (crossV d.1 d.2) (m + (r / (2 * ‖crossV d.1 d.2‖)) • crossV d.1 d.2)
      rw [dotV_add_right, hmdot, zero_add, dotV_smul_right]
      exact mul_pos (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hcr))) (dotV_self_pos hcr)
    exact ⟨_, ⟨hp1.1.1, hp_hs, hp1.1.2⟩, hhb ⟨hp1.2, hp_hs⟩⟩
  have hw0 : w ≠ 0 := fun h => hnc_w (by rw [h]; exact collinear3_pair_left rfl)
  have hz0 : z ≠ 0 := fun h => hnc_z (by rw [h]; exact collinear3_pair_left rfl)
  have htw : 0 < δ / (2 * ‖w‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hw0))
  have htz : 0 < δ / (2 * ‖z‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hz0))
  obtain ⟨pw, hpw_W, hpw_c⟩ := hhit (d := (v, w)) (d' := (z, v)) he hw0
    ((mem_affGt_zero_pair_iff hnc_w).mpr ⟨1, δ / (2 * ‖w‖), zero_lt_one, htw, by simp⟩)
    (by change 0 < dotV (crossV z v) _; rw [dotV_add_right, dotV_smul_right, crossV_dot_self_right,
      zero_add, crossV_dot_cycle z v w]; exact mul_pos htw hdot_vwz)
    (by simp [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right])
  obtain ⟨pz, hpz_W, hpz_c⟩ := hhit (d := (z, v)) (d' := (v, w)) hzv_e hz0
    ((mem_affGt_zero_pair_iff (hfan.2.2.2.2.1 _ hzv_e)).mpr ⟨δ / (2 * ‖z‖), 1, htz, zero_lt_one, by
      simp [add_comm]⟩)
    (by change 0 < dotV (crossV v w) _; rw [dotV_add_right, dotV_smul_right, crossV_dot_self_left,
      zero_add]; exact mul_pos htz hdot_vwz)
    (by simp [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right])
  exact ⟨δ, hδ, preconnected_subset_compOfDart hfan he hW_conn hW_yfan hpw_W hpw_c,
    preconnected_subset_compOfDart hfan hzv_e hW_conn hW_yfan ⟨hpz_W.1, hpz_W.2.2, hpz_W.2.1⟩ hpz_c⟩

theorem compOfDart_faceMap {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    compOfDart hfan ((hypermapOfFan 0 V E hfan).faceMap d) = compOfDart hfan d := by
  have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd
  rw [hypermapOfFan_faceMap_apply hfan hd]
  set d' := fFanPair 0 V E d
  have hd'1 : d' ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd1
  have hd1_e : {d.2, d.1} ∈ E := Set.pair_comm d.1 d.2 ▸ hd1
  have hσ : sigmaFan 0 V E d'.1 d'.2 = d.1 := by
    change sigmaFan 0 V E d.2 (inverseSigmaFan 0 V E d.2 d.1) = d.1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hd1_e]
    exact (INVERSE1_SIGMA_FAN (v := d.2) hfan).2.1 d.1 hd1_e
  obtain ⟨δ, hδ, hsub1, hsub2⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hd'1
  have hnc' := hfan.2.2.2.2.1 _ hd'1; have hnc1 := hfan.2.2.2.2.1 _ hd1_e
  have ⟨hpos, hlt⟩ := h80 d'.1 d'.2 hd'1
  have hdot_pos : 0 < dotV (crossV d'.1 d'.2) d.1 :=
    hσ ▸ (crossV_dot_pos_iff_azim hnc' (hσ.symm ▸ hnc1)).mpr ⟨hpos, hlt⟩
  set u := d'.2 + d.1
  have hu0 : u ≠ 0 := fun h0 => hdot_pos.ne' (by
    have := congrArg (dotV (crossV d'.1 d'.2)) h0
    rwa [dotV_add_right, crossV_dot_self_right, zero_add, dotV_zero_right] at this)
  have ht : 0 < δ / (2 * ‖u‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hu0))
  have hp_mem : d'.1 + (δ / (2 * ‖u‖)) • u ∈
      Metric.ball d'.1 δ ∩ (halfSpace d' ∩ halfSpace (sigmaFan 0 V E d'.1 d'.2, d'.1)) := by
    refine ⟨add_half_smul_mem_ball hδ hu0, ?_, ?_⟩
    · change 0 < dotV (crossV d'.1 d'.2) (d'.1 + (δ / (2 * ‖u‖)) • (d'.2 + d.1))
      rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_left,
        crossV_dot_self_right, zero_add, zero_add]; exact mul_pos ht hdot_pos
    · rw [hσ]; change 0 < dotV (crossV d.1 d'.1) (d'.1 + (δ / (2 * ‖u‖)) • (d'.2 + d.1))
      rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_right,
        crossV_dot_self_left, add_zero, zero_add, crossV_dot_cycle d.1 d'.1 d'.2]
      exact mul_pos ht hdot_pos
  exact component_eq_of_mem (compOfDart_mem_components hfan hd'1) (compOfDart_mem_components hfan
    hd1)
    (hsub1 hp_mem) ((show (sigmaFan 0 V E d'.1 d'.2, d'.1) = d from Prod.ext hσ rfl) ▸ hsub2 hp_mem)

theorem compOfDart_eq_of_mem_face {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d d' : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts)
    (hd' : d' ∈ (hypermapOfFan 0 V E hfan).face d) :
    compOfDart hfan d' = compOfDart hfan d := by
  obtain ⟨n, rfl⟩ := hd'
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply,
      compOfDart_faceMap hfan hcard h80 ((hypermapOfFan 0 V E hfan).faceMap_permutes.pow_apply_mem k
        hd), ih]

theorem component_subset_halfSpace {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    compOfDart hfan d ⊆ halfSpace d := by
  set U := compOfDart hfan d
  have hU : U ∈ topologicalComponentYfan 0 V E := compOfDart_mem_components hfan hd
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, hUb0⟩ := hU
    rw [← hUb0]
    exact connectedComponentIn_subset _ b0
  have hnc := hfan.2.2.2.2.1 _ hd
  have hcr_ne := crossV_ne_zero_iff_not_collinear3.mpr hnc
  set n : V3 := crossV d.1 d.2; have hn_pos : 0 < dotV n n := dotV_self_pos hcr_ne
  set m : V3 := d.1 + d.2
  have hnm : dotV n m = 0 := by simp [n, m, dotV_add_right, crossV_dot_self_left,
    crossV_dot_self_right]
  obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan (m := m) hd
    ((mem_affGt_zero_pair_iff hnc).mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp [m]⟩)
  intro p hpU; by_contra hp_le; change ¬ (0 < dotV n p) at hp_le; push Not at hp_le
  obtain ⟨δp, hδp, hbp⟩ := Metric.isOpen_iff.mp (isOpen_component_yfan hfan hU) p hpU
  have hεp : 0 < δp / (2 * ‖n‖) := div_pos hδp (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))
  set p' : V3 := p + (δp / (2 * ‖-n‖)) • (-n)
  have hp'U : p' ∈ U := hbp (add_half_smul_mem_ball hδp (neg_ne_zero.mpr hcr_ne))
  set a : ℝ := -dotV n p'
  have ha_pos : 0 < a := by
    simp only [a, p', norm_neg, dotV_add_right, dotV_smul_right, dotV_neg_right]; nlinarith [mul_pos
      hεp hn_pos]
  set c1 : V3 := crossV d.2 n; set c2 : V3 := crossV n d.1
  have hc1_m : 0 < dotV c1 m := by
    simpa only [c1, m, dotV_add_right, crossV_dot_self_left, add_zero,
      crossV_dot_cycle d.2 n d.1, crossV_dot_cycle n d.1 d.2] using hn_pos
  have hc2_m : 0 < dotV c2 m := by
    simpa only [c2, m, dotV_add_right, crossV_dot_self_right, zero_add, crossV_dot_cycle n d.1 d.2]
      using hn_pos
  obtain ⟨δc, hδc, hbc⟩ := Metric.isOpen_iff.mp
    ((isOpen_lt continuous_const (dotV_continuous_right c1)).inter
      (isOpen_lt continuous_const (dotV_continuous_right c2))) m ⟨hc1_m, hc2_m⟩
  let t : ℝ → ℝ := fun ε => (ε * dotV n n) / (a + ε * dotV n n)
  let g : ℝ → V3 := fun ε => t ε • p' + (1 - t ε) • (m + ε • n)
  obtain ⟨δg, hδg, hgb⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt g 0 by fun_prop (disch := simp [ha_pos.ne'])) δc hδc
  set ε : ℝ := min (δm / (2 * ‖n‖)) (δg / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))) (half_pos
    hδg)
  have hqU : m + ε • n ∈ U := hhb ⟨add_smul_mem_ball_of_le hε_pos hcr_ne (min_le_left _ _),
    by change 0 < dotV n (m + ε • n); rw [dotV_add_right, hnm, zero_add, dotV_smul_right]; exact
      mul_pos hε_pos hn_pos⟩
  have hb_pos : 0 < ε * dotV n n := mul_pos hε_pos hn_pos
  have ht_pos : 0 < t ε := div_pos hb_pos (add_pos ha_pos hb_pos)
  have ht_lt1 : t ε < 1 := (div_lt_one (add_pos ha_pos hb_pos)).mpr (by linarith)
  have hrU : g ε ∈ U := (isConvex_component_yfan hfan hcard h80 hU) hp'U hqU ht_pos.le (by linarith)
    (by ring)
  have hr_plane : dotV n (g ε) = 0 := by
    simp only [g, t, dotV_add_right, dotV_smul_right, show dotV n p' = -a by simp [a], hnm,
      zero_add]
    have hab_ne : a + ε * dotV n n ≠ 0 := (add_pos ha_pos hb_pos).ne'; field_simp; ring
  have ⟨hc1_r, hc2_r⟩ := hbc (show g ε ∈ Metric.ball m δc by
    rw [Metric.mem_ball, show m = g 0 by simp [g, t]]
    exact hgb (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδg)))
  exact (hU_sub hrU).2 ⟨{d.1, d.2}, hd, (mem_affGe_zero_pair_dot_iff hnc).mpr ⟨hr_plane, hc1_r.le,
    hc2_r.le⟩⟩

theorem vertex_wedges_disjoint {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (_h80 : fan80 0 V E)
    {v w1 w2 : V3} (hw1 : {v, w1} ∈ E) (hw2 : {v, w2} ∈ E) (hne : w1 ≠ w2) :
    Disjoint (wedge 0 v w1 (sigmaFan 0 V E v w1)) (wedge 0 v w2 (sigmaFan 0 V E v w2)) := by
  rw [Set.disjoint_left]; intro p hp1 hp2
  have hv : v ∈ V := (fan_mem_of_edge hfan hw1).1
  have h1m := (properties_of_setOfEdge_fan 0 V E v w1 hfan).mp hw1
  have h2m := (properties_of_setOfEdge_fan 0 V E v w2 hfan).mp hw2
  have hmin1 := (SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan h1m).2.2 w2 h2m hne.symm
  have hmin2 := (SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan h2m).2.2 w1 h1m hne
  have hnc1 := hfan.2.2.2.2.1 _ hw1; have hnc2 := hfan.2.2.2.2.1 _ hw2; have hncp := hp1.1
  have h1p : azim 0 v w1 p < azim 0 v w1 w2 := lt_of_lt_of_le hp1.2.2 hmin1
  have h2p : azim 0 v w2 p < azim 0 v w2 w1 := lt_of_lt_of_le hp2.2.2 hmin2
  have hadd := azim_add_of_le hnc1 hncp hnc2 h1p.le
  have hp2_pos : 0 < azim 0 v p w2 := by linarith [hp1.2.1]
  have hcompl := azim_compl hncp hnc2; simp only [hp2_pos.ne', ↓reduceIte] at hcompl
  have h12_ne0 : azim 0 v w1 w2 ≠ 0 := fun h0 => hne (unique_azim0_point_fan hfan hw1 hw2 h0)
  have hcompl12 := azim_compl hnc1 hnc2; simp only [h12_ne0, ↓reduceIte] at hcompl12
  linarith [hp1.2.1, hp2.2.1]

theorem exists_vertex_wedge_mem {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v y : V3} (hv : v ∈ V) (hy : ∀ w ∈ setOfEdge v V E, dotV (crossV v w) y ≠ 0) :
    ∃ w ∈ setOfEdge v V E, y ∈ wedge 0 v w (sigmaFan 0 V E v w) := by
  have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp (by have := hcard v hv; omega)
    exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  obtain ⟨w0, hw0_fs, hw0_min⟩ := Finset.exists_min_image hfin.toFinset (fun w => azim 0 v w y) hne
  have hw0 := hfin.mem_toFinset.mp hw0_fs
  have he0 := (properties_of_setOfEdge_fan 0 V E v w0 hfan).mpr hw0
  have hnc0 := hfan.2.2.2.2.1 _ he0
  have hncy := not_collinear3_of_crossV_dot_ne_zero (hy w0 hw0)
  have h0y_pos : 0 < azim 0 v w0 y := lt_of_le_of_ne (azim_nonneg 0 v w0 y) fun h0 => by
    obtain ⟨c, _, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc0 hncy
    rw [← h0, Real.sin_zero, mul_zero] at hdot; exact hy w0 hw0 hdot
  set z := sigmaFan 0 V E v w0
  obtain ⟨hz_mem, -, -⟩ := SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan hw0
  have hncz := hfan.2.2.2.2.1 _ ((properties_of_setOfEdge_fan 0 V E v z hfan).mpr hz_mem)
  have h0y_lt : azim 0 v w0 y < azim 0 v w0 z := by
    by_contra hge
    linarith [azim_add_of_le hnc0 hncz hncy (not_lt.mp hge), hw0_min z (hfin.mem_toFinset.mpr
      hz_mem), (h80 v w0 he0).1]
  exact ⟨w0, hw0, hncy, h0y_pos, h0y_lt⟩

private theorem exists_pt_avoid_planes (S : Finset V3) (hne : ∀ n ∈ S, n ≠ 0)
    (x0 : V3) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ x1 ∈ Metric.ball x0 r0, ∀ n ∈ S, dotV n x1 ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x0, Metric.mem_ball_self hr0, by simp⟩
  | insert n0 S' _ ih =>
    obtain ⟨x1, hx1, hall1⟩ := ih (fun n hn => hne n (Finset.mem_insert_of_mem hn))
    by_cases h0 : dotV n0 x1 ≠ 0
    · exact ⟨x1, hx1, fun n hn => (Finset.mem_insert.mp hn).elim (· ▸ h0) (hall1 n)⟩
    · push Not at h0
      have hn0_ne : n0 ≠ 0 := hne n0 (Finset.mem_insert_self _ _)
      have hopen' : IsOpen (Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0}) :=
        Metric.isOpen_ball.inter (S'.finite_toSet.isOpen_biInter fun n _ =>
          isOpen_ne_fun (dotV_continuous_right n) continuous_const)
      obtain ⟨r1, hr1, hbr1⟩ := Metric.isOpen_iff.mp hopen' x1 ⟨hx1, Set.mem_iInter₂.mpr hall1⟩
      have hx2_in := hbr1 (add_half_smul_mem_ball hr1 hn0_ne)
      refine ⟨_, hx2_in.1, fun n hn => (Finset.mem_insert.mp hn).elim ?_ (Set.mem_iInter₂.mp
        hx2_in.2 n)⟩
      rintro rfl; rw [dotV_add_right, h0, zero_add, dotV_smul_right]
      exact (mul_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hn0_ne))) (dotV_self_pos
        hn0_ne)).ne'

private theorem exists_pt_in_ball_avoid_planes {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {x : V3} {δ : ℝ} (hx : x ∈ closure U) (hδ : 0 < δ) (S : Finset V3) (hne : ∀ n ∈ S, n ≠ 0) :
    ∃ y' ∈ Metric.ball x δ ∩ U, ∀ n ∈ S, dotV n y' ≠ 0 := by
  obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx δ hδ
  have hopen : IsOpen (Metric.ball x δ ∩ U) := Metric.isOpen_ball.inter (isOpen_component_yfan hfan
    hU)
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hopen y ⟨by simpa [Metric.mem_ball, dist_comm] using
    hyd, hyU⟩
  obtain ⟨y', hy'b, hy'off⟩ := exists_pt_avoid_planes S hne y hr
  exact ⟨y', hbr hy'b, hy'off⟩

private theorem exists_dart_of_vertex_ray {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {v z : V3} {a : ℝ} (hvV : v ∈ V) (ha_pos : 0 < a) (hz_v : z = a • v) (hz_cl : z ∈ closure U) :
    ∃ d ∈ dart1OfFan V E, compOfDart hfan d = U ∧ dotV (crossV d.1 d.2) z = 0 := by
  have hv_cl : v ∈ closure U := by
    have him := image_closure_subset_closure_image (continuous_const_smul a⁻¹)
      (⟨z, hz_cl, rfl⟩ : a⁻¹ • z ∈ (a⁻¹ • ·) '' closure U)
    have hsub : (a⁻¹ • ·) '' U ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩; exact smul_mem_component_yfan hfan hU hy (inv_pos.mpr ha_pos)
    exact closure_mono hsub ((by rw [hz_v, inv_smul_smul₀ ha_pos.ne'] : a⁻¹ • z = v) ▸ him)
  have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
  have hne_fs : hfin.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp (by have := hcard v hvV; omega)
    exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  choose δu hδu_pos hδu_sub using fun u (hu : u ∈ hfin.toFinset) =>
    let ⟨δ, hδ, h1, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80
      ((properties_of_setOfEdge_fan 0 V E v u hfan).mpr (hfin.mem_toFinset.mp hu))
    (⟨δ, hδ, h1⟩ : ∃ δ > 0, Metric.ball v δ ∩ (halfSpace (v, u) ∩ halfSpace (sigmaFan 0 V E v u, v))
      ⊆ compOfDart hfan (v, u))
  obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image hfin.toFinset
    (fun u => if h : u ∈ hfin.toFinset then δu u h else 1) hne_fs
  set δ := δu u0 hu0
  obtain ⟨y', hy'_in, hy'off⟩ := exists_pt_in_ball_avoid_planes hfan hU hv_cl (hδu_pos u0 hu0)
    (hfin.toFinset.image (fun u => crossV v u)) fun n hn => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      exact crossV_ne_zero_iff_not_collinear3.mpr
        (hfan.2.2.2.2.1 _ ((properties_of_setOfEdge_fan 0 V E v u hfan).mpr (hfin.mem_toFinset.mp
          hu)))
  obtain ⟨u, hu_mem, hy'_wedge⟩ := exists_vertex_wedge_mem hfan hcard h80 hvV fun u hu =>
    hy'off (crossV v u) (Finset.mem_image.mpr ⟨u, hfin.mem_toFinset.mpr hu, rfl⟩)
  have hue : {v, u} ∈ E := (properties_of_setOfEdge_fan 0 V E v u hfan).mpr hu_mem
  have hu_fs : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr hu_mem
  have hδ_le : δ ≤ δu u hu_fs := by have := hmin u hu_fs; simpa only [δ, hu0, hu_fs, ↓reduceDIte]
    using this
  have hσ_e : {v, sigmaFan 0 V E v u} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (SIGMA_FAN (setOfEdge_ne_singleton hcard hvV)
      hfan hu_mem).1
  have ⟨hpos_u, hlt_u⟩ := h80 v u hue
  have hy'_hs : y' ∈ halfSpace (v, u) ∩ halfSpace (sigmaFan 0 V E v u, v) := by
    rw [wedge_eq_inter_halfSpaces (hfan.2.2.2.2.1 _ hue) (hfan.2.2.2.2.1 _ hσ_e)
      hpos_u hlt_u] at hy'_wedge
    exact hy'_wedge
  exact ⟨(v, u), hue, component_eq_of_mem (compOfDart_mem_components hfan hue) hU
    (hδu_sub u hu_fs ⟨Metric.ball_subset_ball hδ_le hy'_in.1, hy'_hs⟩) hy'_in.2,
    by rw [hz_v, dotV_smul_right, crossV_dot_self_left, mul_zero]⟩

theorem exists_dart_of_mem_closure_xfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {z : V3} (hz_cl : z ∈ closure U) (hz_xf : z ∈ xfan 0 V E) (hz0 : z ≠ 0) :
    ∃ d ∈ dart1OfFan V E, compOfDart hfan d = U ∧ dotV (crossV d.1 d.2) z = 0 := by
  obtain ⟨e, he, hze⟩ := hz_xf
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc := hfan.2.2.2.2.1 _ he
  obtain ⟨a, b, ha, hb, hzeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hze
  by_cases ha_pos : 0 < a
  · by_cases hb_pos : 0 < b
    · have he' : {w, v} ∈ E := Set.pair_comm v w ▸ he
      obtain ⟨δ1, hδ1, hhb1⟩ := edge_halfBall_subset_compOfDart hfan (d := (v, w)) he
        ((mem_affGt_zero_pair_iff hnc).mpr ⟨a, b, ha_pos, hb_pos, hzeq⟩)
      obtain ⟨δ2, hδ2, hhb2⟩ := edge_halfBall_subset_compOfDart hfan (d := (w, v)) (m := z) he'
        ((mem_affGt_zero_pair_iff (hfan.2.2.2.2.1 _ he')).mpr ⟨b, a, hb_pos, ha_pos, by rw [hzeq,
          add_comm]⟩)
      obtain ⟨y', hy'_in, hy'off⟩ := exists_pt_in_ball_avoid_planes hfan hU hz_cl (lt_min hδ1 hδ2)
        {crossV v w} (by simpa using crossV_ne_zero_iff_not_collinear3.mpr hnc)
      have hdot_z : dotV (crossV v w) z = 0 := by
        rw [hzeq, dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right]; ring
      rcases lt_or_gt_of_ne (hy'off _ (Finset.mem_singleton_self _)) with hneg | hpos
      · exact ⟨(w, v), he', component_eq_of_mem (compOfDart_mem_components hfan he') hU
          (hhb2 ⟨Metric.ball_subset_ball (min_le_right _ _) hy'_in.1,
            by change 0 < dotV (crossV w v) y'; rw [crossV_anticomm, dotV_neg_left]; linarith⟩)
              hy'_in.2,
          by rw [crossV_anticomm, dotV_neg_left, hdot_z, neg_zero]⟩
      · exact ⟨(v, w), he, component_eq_of_mem (compOfDart_mem_components hfan he) hU
          (hhb1 ⟨Metric.ball_subset_ball (min_le_left _ _) hy'_in.1, hpos⟩) hy'_in.2, hdot_z⟩
    · exact exists_dart_of_vertex_ray hfan hcard h80 hU (fan_mem_of_edge hfan he).1 ha_pos
        (by simp [hzeq, le_antisymm (not_lt.mp hb_pos) hb]) hz_cl
  · have ha0 : a = 0 := le_antisymm (not_lt.mp ha_pos) ha
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => hz0 (by simp [hzeq, ha0, ← h0])
    exact exists_dart_of_vertex_ray hfan hcard h80 hU (fan_mem_of_edge hfan he).2 hb_pos
      (by simp [hzeq, ha0]) hz_cl

theorem exists_exit_point_of_not_mem {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {p q : V3} (hp : p ∈ U) (hq : q ∉ U) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      (1 - t) • p + t • q ∈ closure U ∧ (1 - t) • p + t • q ∈ xfan 0 V E := by
  set γ : ℝ → V3 := fun t => (1 - t) • p + t • q
  have hγ_cont : Continuous γ := by fun_prop
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∉ U}
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  have ht_mem : sInf S ∈ S :=
    (isClosed_Icc.inter ((isOpen_component_yfan hfan hU).isClosed_compl.preimage hγ_cont)).csInf_mem
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hq⟩ hS_bdd
  have ht_pos : 0 < sInf S := lt_of_le_of_ne ht_mem.1.1 fun h0 => ht_mem.2 (by rw [← h0]; simpa [γ]
    using hp)
  have ht_lt_in : ∀ r ∈ Set.Ico (0 : ℝ) (sInf S), γ r ∈ U := fun r hr => by
    by_contra hnot; linarith [csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans ht_mem.1.2⟩, hnot⟩, hr.2]
  have hz_cl : γ (sInf S) ∈ closure U := Metric.mem_closure_iff.mpr fun ε hε => by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hγ_cont (sInf S) ε hε
    set r := max 0 (sInf S - δ / 2)
    have hr_lt : r < sInf S := max_lt ht_pos (by linarith)
    refine ⟨γ r, ht_lt_in r ⟨le_max_left _ _, hr_lt⟩, ?_⟩
    rw [dist_comm]; exact hball r (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]; linarith [le_max_right (0 : ℝ) (sInf S - δ
        / 2)])
  have hz_xf : γ (sInf S) ∈ xfan 0 V E := by
    by_contra hnot_xf
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_yfan hfan) (γ (sInf S)) ⟨Set.mem_univ _,
      hnot_xf⟩
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0] at hyU
    have hz_in := (convex_ball (γ (sInf S)) ε).isPreconnected.subset_connectedComponentIn
      (by simpa [Metric.mem_ball, dist_comm] using hyd) hball (Metric.mem_ball_self hε)
    rw [(connectedComponentIn_eq hyU).symm, hUb0] at hz_in; exact ht_mem.2 hz_in
  exact ⟨sInf S, ⟨ht_pos, ht_mem.1.2⟩, hz_cl, hz_xf⟩

theorem component_eq_iInter_FU {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    let FU := {d ∈ dart1OfFan V E | compOfDart hfan d = U}
    FU.Nonempty ∧ U = ⋂ d ∈ FU, halfSpace d := by
  intro FU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact connectedComponentIn_subset _ b0
  obtain ⟨p, hpU⟩ : U.Nonempty := by obtain ⟨b0, hb0, rfl⟩ := hU; exact ⟨b0,
    mem_connectedComponentIn hb0⟩
  obtain ⟨v0, hv0⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  obtain ⟨w0, hw0⟩ := (Set.ncard_pos (remark_finite_fan1 v0 V E hfan.2.2.1.1)).mp (by
    have hcount := hcard v0 hv0
    omega)
  have he0 : {v0, w0} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 w0 hfan).mpr hw0
  have hnc0 := hfan.2.2.2.2.1 _ he0
  have hv0_xf : v0 ∈ xfan 0 V E := ⟨{v0, w0}, he0, (mem_affGe_zero_pair_iff hnc0).mpr ⟨1, 0,
    zero_le_one, le_rfl, by simp⟩⟩
  have hw0_xf : w0 ∈ xfan 0 V E := ⟨{v0, w0}, he0, (mem_affGe_zero_pair_iff hnc0).mpr ⟨0, 1, le_rfl,
    zero_le_one, by simp⟩⟩
  have hq_ex : ∃ q ∈ xfan 0 V E, ¬ Collinear3 0 p q := by
    by_cases h1 : ¬ Collinear3 0 p v0
    · exact ⟨v0, hv0_xf, h1⟩
    · push Not at h1
      refine ⟨w0, hw0_xf, fun h2 => hnc0 ?_⟩
      have hp0 := ne_zero_of_mem_yfan hfan hcard (hU_sub hpU)
      obtain ⟨c1, hc1⟩ := (collinear3_iff_smul hp0).mp h1
      obtain ⟨c2, hc2⟩ := (collinear3_iff_smul hp0).mp h2
      simp only [sub_zero] at hc1 hc2
      have hv0_ne : v0 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv0)
      have hc1_ne : c1 ≠ 0 := fun h => hv0_ne (by simp [hc1, h])
      exact (collinear3_iff_smul hv0_ne).mpr ⟨c2 / c1, by
        simp only [sub_zero, hc1, hc2, smul_smul]
        congr 1
        field_simp⟩
  obtain ⟨q, hq_xf, hnc_pq⟩ := hq_ex
  obtain ⟨t1, ht1, hz1_cl, hz1_xf⟩ := exists_exit_point_of_not_mem hfan hU hpU (fun h => (hU_sub
    h).2 hq_xf)
  have hz1_ne0 : (1 - t1) • p + t1 • q ≠ 0 := fun h0 => by
    have hcr := congrArg (crossV p) h0
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add,
      crossV_zero_right] at hcr
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc_pq) ((smul_eq_zero.mp hcr).resolve_left
      ht1.1.ne')
  obtain ⟨d0, hd0, hcd0, _⟩ := exists_dart_of_mem_closure_xfan hfan hcard h80 hU hz1_cl hz1_xf
    hz1_ne0
  have hU_in : U ⊆ ⋂ d ∈ FU, halfSpace d := fun x hxU =>
    Set.mem_iInter₂.mpr fun d ⟨hd1, hcd⟩ => component_subset_halfSpace hfan hcard h80 hd1 (hcd.symm
      ▸ hxU)
  refine ⟨⟨d0, hd0, hcd0⟩, Set.Subset.antisymm hU_in fun y hy_int => ?_⟩
  by_contra hy_notU
  obtain ⟨t, ht, hz_cl, hz_xf⟩ := exists_exit_point_of_not_mem hfan hU hpU hy_notU
  have hz_int : (1 - t) • p + t • y ∈ ⋂ d ∈ FU, halfSpace d :=
    (convex_faceCone FU) (hU_in hpU) hy_int (by linarith [ht.2]) ht.1.le (by ring)
  have hz_ne0 : (1 - t) • p + t • y ≠ 0 := fun h0 => by
    have hd0_z : 0 < dotV (crossV d0.1 d0.2) ((1 - t) • p + t • y) := Set.mem_iInter₂.mp hz_int d0
      ⟨hd0, hcd0⟩
    rw [h0, dotV_zero_right] at hd0_z; exact lt_irrefl 0 hd0_z
  obtain ⟨d, hd1, hcd, hdot0⟩ := exists_dart_of_mem_closure_xfan hfan hcard h80 hU hz_cl hz_xf
    hz_ne0
  exact (Set.mem_iInter₂.mp hz_int d ⟨hd1, hcd⟩).ne' hdot0

end Kepler.Text.Fan.GaussBonnet
end

/-! ### Section: `FaceBijectionB` -/
section

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set
open scoped Topology BigOperators

private theorem face_mem_dart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) {d : V3 × V3} (hd : d ∈ f) :
    d ∈ (hypermapOfFan 0 V E hfan).darts ∧ d ∈ dart1OfFan V E := by
  obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hd
  have hH := (hypermapOfFan 0 V E hfan).faceMap_permutes.pow_apply_mem k hd0
  exact ⟨hH, (finite_dart1_fan hfan).mem_toFinset.mp hH⟩

private theorem prev_dart_spec {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet)
    {d : V3 × V3} (hd : d ∈ f) :
    let z := sigmaFan 0 V E d.1 d.2
    {d.1, z} ∈ E ∧ (z, d.1) ∈ f ∧ (hypermapOfFan 0 V E hfan).faceMap (z, d.1) = d := by
  set H := hypermapOfFan 0 V E hfan
  have ⟨_, hd1⟩ := face_mem_dart hfan hf hd
  have hv : d.1 ∈ V := (fan_mem_of_edge hfan hd1).1
  have hw := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd1
  have hne : setOfEdge d.1 V E ≠ {d.2} := fun hs => by
    have := hcard d.1 hv; rw [hs, Set.ncard_singleton] at this; omega
  have hσ_e : {d.1, sigmaFan 0 V E d.1 d.2} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr (SIGMA_FAN hne hfan hw).1
  set dp : V3 × V3 := (sigmaFan 0 V E d.1 d.2, d.1)
  have hdp1 : dp ∈ dart1OfFan V E := by
    change {sigmaFan 0 V E d.1 d.2, d.1} ∈ E
    rwa [Set.pair_comm]
  have hdpH : dp ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hdp1
  have hfp : H.faceMap dp = d := by
    rw [hypermapOfFan_faceMap_apply hfan hdpH]; unfold fFanPair
    refine Prod.ext rfl ?_
    change inverseSigmaFan 0 V E d.1 (sigmaFan 0 V E d.1 d.2) = d.2
    rw [← inverse_sigma_fan_eq_inverse1 hfan hσ_e]
    exact (INVERSE1_SIGMA_FAN (v := d.1) hfan).2.2 d.2 hd1
  obtain ⟨d0, _, rfl⟩ := hf
  have hdp_f : dp ∈ H.face d0 := by
    have h1 : d ∈ H.face dp := ⟨1, by simpa using hfp⟩
    rw [Hypermap.face_eq_of_mem H hd, ← Hypermap.face_eq_of_mem H h1]
    exact mem_orbitMap_self _ dp
  exact ⟨hσ_e, hdp_f, hfp⟩

private theorem unit_midpoint_spec {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {d : V3 × V3} (hd1 : d ∈ dart1OfFan V E) (hcd : compOfDart hfan d = U) :
    ∃ z : V3, dotV z z = 1 ∧ z ∈ affGt ({0} : Set V3) {d.1, d.2} ∧
      z ∈ affGe ({0} : Set V3) {d.1, d.2} ∧ z ∈ closure U ∧ z ∉ U := by
  have hnc := hfan.2.2.2.2.1 _ hd1
  set m := d.1 + d.2
  have hm0 : m ≠ 0 := fun h0 => by
    have hcw := congrArg (crossV · d.2) h0
    simp only [m, crossV_add_left, crossV_self, add_zero] at hcw
    have hz : crossV 0 d.2 = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc) (hcw.trans hz)
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  set z : V3 := (‖m‖)⁻¹ • m
  have hdz : dotV z z = 1 := by
    rw [dotV_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos),
      inv_mul_cancel₀ hm_pos.ne', one_pow]
  have hz_gt : z ∈ affGt ({0} : Set V3) {d.1, d.2} :=
    (mem_affGt_zero_pair_iff hnc).mpr ⟨(‖m‖)⁻¹, (‖m‖)⁻¹, inv_pos.mpr hm_pos, inv_pos.mpr hm_pos,
      by simp [z, m, smul_add]⟩
  have hz_ge : z ∈ affGe ({0} : Set V3) {d.1, d.2} :=
    (mem_affGe_zero_pair_iff hnc).mpr ⟨(‖m‖)⁻¹, (‖m‖)⁻¹, (inv_pos.mpr hm_pos).le,
      (inv_pos.mpr hm_pos).le, by simp [z, m, smul_add]⟩
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU; exact connectedComponentIn_subset (yfan 0 V E) b0
  have hz_notU : z ∉ U := fun h => (hU_sub h).2 ⟨{d.1, d.2}, hd1, hz_ge⟩
  have hz_cl : z ∈ closure U := by
    obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan hd1 hz_gt
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcr := crossV_ne_zero_iff_not_collinear3.mpr hnc
    have hcr_pos : 0 < ‖crossV d.1 d.2‖ := norm_pos_iff.mpr hcr
    set r := min (δm / (2 * ‖crossV d.1 d.2‖)) (ε / (2 * ‖crossV d.1 d.2‖))
    have hr : 0 < r := lt_min (div_pos hδm (by positivity)) (div_pos hε (by positivity))
    refine ⟨z + r • crossV d.1 d.2, ?_, ?_⟩
    · rw [← hcd]; apply hhb
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr]
        have h1 : r ≤ δm / (2 * ‖crossV d.1 d.2‖) := min_le_left _ _
        have h2 : δm / (2 * ‖crossV d.1 d.2‖) * ‖crossV d.1 d.2‖ = δm / 2 := by field_simp
        nlinarith only [h1, h2, hcr_pos, hδm]
      · change 0 < dotV (crossV d.1 d.2) (z + r • crossV d.1 d.2)
        simp only [z, m, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, add_zero, mul_zero, zero_add]
        exact mul_pos hr (dotV_self_pos hcr)
    · rw [dist_eq_norm, show z - (z + r • crossV d.1 d.2) = -(r • crossV d.1 d.2) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have h1 : r ≤ ε / (2 * ‖crossV d.1 d.2‖) := min_le_right _ _
      have h2 : ε / (2 * ‖crossV d.1 d.2‖) * ‖crossV d.1 d.2‖ = ε / 2 := by field_simp
      nlinarith only [h1, h2, hcr_pos, hε]
  exact ⟨z, hdz, hz_gt, hz_ge, hz_cl, hz_notU⟩

private theorem boundarySweep_of_halfSpaces {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    (d0 : V3 × V3) (hd0 : d0 ∈ dart1OfFan V E) (hcd0 : compOfDart hfan d0 = U)
    (hU_eq : U = ⋂ d ∈ {d ∈ dart1OfFan V E | compOfDart hfan d = U}, halfSpace d) :
    ∃ p0 ∈ U, ∃ Φ : ℝ → V3, Continuous Φ ∧
      (∀ θ, Φ θ ∈ closure U ∧ Φ θ ∈ xfan 0 V E) ∧
      (∀ z ∈ closure U, z ∉ U → dotV z z = 1 → ∃ θ, Φ θ = z) ∧
      (∀ θ, dotV (Φ θ) (Φ θ) = 1) := by
  set FU : Set (V3 × V3) := {d ∈ dart1OfFan V E | compOfDart hfan d = U}
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU; exact connectedComponentIn_subset (yfan 0 V E) b0
  obtain ⟨p, hpU⟩ : U.Nonempty := by obtain ⟨b0, hb0, rfl⟩ := hU; exact ⟨b0,
    mem_connectedComponentIn hb0⟩
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (ne_zero_of_mem_yfan hfan hcard (hU_sub hpU))
  set p0 : V3 := (‖p‖)⁻¹ • p
  have hp0U : p0 ∈ U := smul_mem_component_yfan hfan hU hpU (inv_pos.mpr hp_pos)
  have hp0_norm : ‖p0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
  have dp0 : dotV p0 p0 = 1 := by rw [dotV_self_eq_norm_sq, hp0_norm, one_pow]
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (p0 - 0) (by
    simp only [sub_zero]; intro h; rw [h, norm_zero] at hp0_norm; norm_num at hp0_norm)
  have hon_keep := hon
  have he3_eq : e3 = p0 := by simp only [sub_zero, hp0_norm, one_smul] at halign; exact halign.symm
  obtain ⟨d11, d22, d33, d12, d13, d23, _⟩ := hon
  rw [dotV_eq_dotProduct] at d11 d22 d33 d12 d13 d23; rw [he3_eq] at d13 d23
  have d21 : dotV e2 e1 = 0 := dotV_comm e2 e1 ▸ d12
  have hFU_fin : FU.Finite := (finite_dart1_fan hfan).subset fun _ h => h.1
  have hFU_fs_ne : hFU_fin.toFinset.Nonempty := ⟨d0, hFU_fin.mem_toFinset.mpr ⟨hd0, hcd0⟩⟩
  set u : ℝ → V3 := fun θ => Real.cos θ • e1 + Real.sin θ • e2
  have hu_cont : Continuous u :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  set g : (V3 × V3) → ℝ → ℝ := fun d θ => -(dotV (crossV d.1 d.2) (u θ)) / dotV (crossV d.1 d.2) p0
  set M : ℝ → ℝ := fun θ => hFU_fin.toFinset.sup' hFU_fs_ne (fun d => g d θ)
  have hg_cont : ∀ d, Continuous (g d) := fun _ =>
    (((dotV_continuous_right _).comp hu_cont).neg).div_const _
  have hM_cont : Continuous M := by
    have hsup : ∀ (S : Finset (V3 × V3)) (hS : S.Nonempty),
        Continuous (fun θ => S.sup' hS (fun d => g d θ)) := fun S => by
      induction S using Finset.induction_on with
      | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
      | insert a s _ ih =>
        intro hS'
        by_cases hs : s.Nonempty
        · have heq : (fun θ => (insert a s).sup' hS' (fun d => g d θ)) =
              fun θ => max (g a θ) (s.sup' hs (fun d => g d θ)) :=
            funext fun θ => Finset.sup'_insert hs (fun d => g d θ)
          exact heq ▸ (hg_cont a).max (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          simpa using hg_cont a
    exact hsup hFU_fin.toFinset hFU_fs_ne
  set tθ : ℝ → ℝ := fun θ => Real.pi / 2 - Real.arctan (M θ)
  have htθ_cont : Continuous tθ := continuous_const.sub (Real.continuous_arctan.comp hM_cont)
  have htθ_mem : ∀ θ : ℝ, tθ θ ∈ Set.Ioo (0 : ℝ) Real.pi := fun θ => by
    simp only [tθ, Set.mem_Ioo]
    exact ⟨by linarith [Real.arctan_lt_pi_div_two (M θ)],
      by linarith [Real.neg_pi_div_two_lt_arctan (M θ)]⟩
  set Φ : ℝ → V3 := fun θ => Real.cos (tθ θ) • p0 + Real.sin (tθ θ) • u θ
  have hΦ_cont : Continuous Φ :=
    ((Real.continuous_cos.comp htθ_cont).smul continuous_const).add
      ((Real.continuous_sin.comp htθ_cont).smul hu_cont)
  have hp0_pos : ∀ d ∈ FU, 0 < dotV (crossV d.1 d.2) p0 := fun d hd =>
    Set.mem_iInter₂.mp (hU_eq ▸ hp0U) d hd
  have hsin_tθ_pos : ∀ θ : ℝ, 0 < Real.sin (tθ θ) :=
    fun θ => Real.sin_pos_of_pos_of_lt_pi (htθ_mem θ).1 (htθ_mem θ).2
  have hcot_tθ : ∀ θ : ℝ, Real.cos (tθ θ) / Real.sin (tθ θ) = M θ := fun θ => by
    simp only [tθ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hcl_nonneg : ∀ d ∈ FU, ∀ y ∈ closure U, 0 ≤ dotV (crossV d.1 d.2) y := fun d hd _ hy =>
    closure_minimal (fun x hx => le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hx) d hd))
      (isClosed_le continuous_const (dotV_continuous_right _)) hy
  -- Property 1: `Φ θ ∈ closure U` and `Φ θ ∈ xfan 0 V E`.
  have hΦ_cl_xf : ∀ θ : ℝ, Φ θ ∈ closure U ∧ Φ θ ∈ xfan 0 V E := fun θ => by
    have hlt_U : ∀ s ∈ Set.Ioo (0 : ℝ) (tθ θ), Real.cos s • p0 + Real.sin s • u θ ∈ U := by
      intro s hs
      rw [hU_eq]; simp only [Set.mem_iInter]
      intro d hd
      change 0 < dotV (crossV d.1 d.2) (Real.cos s • p0 + Real.sin s • u θ)
      rw [dotV_add_right, dotV_smul_right _ (Real.cos s) p0, dotV_smul_right _ (Real.sin s) (u θ)]
      have hsin_s := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (htθ_mem θ).2)
      have hcot_gt : M θ < Real.cos s / Real.sin s := by
        rw [← hcot_tθ θ, div_lt_div_iff₀ (hsin_tθ_pos θ) hsin_s]
        have hdiff := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2)
          (by linarith [(htθ_mem θ).2, hs.1])
        rw [Real.sin_sub] at hdiff; linarith
      have hgt : g d θ < Real.cos s / Real.sin s :=
        (Finset.le_sup' (fun d' => g d' θ) (hFU_fin.mem_toFinset.mpr hd)).trans_lt hcot_gt
      simp only [g] at hgt; rw [div_lt_div_iff₀ (hp0_pos d hd) hsin_s] at hgt; linarith
    have hcl : Φ θ ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcs : Continuous (fun s : ℝ => Real.cos s • p0 + Real.sin s • u θ) :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcs (tθ θ) ε hε
      set s := max (tθ θ / 2) (tθ θ - δ / 2)
      have hs_pos : 0 < s := (half_pos (htθ_mem θ).1).trans_le (le_max_left _ _)
      have hs_lt : s < tθ θ := max_lt (half_lt_self (htθ_mem θ).1) (by linarith)
      refine ⟨Real.cos s • p0 + Real.sin s • u θ, hlt_U s ⟨hs_pos, hs_lt⟩,
        by rw [dist_comm]; exact hball s (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith [le_max_right (tθ θ / 2) (tθ θ
            - δ / 2)])⟩
    have hnotU : Φ θ ∉ U := fun hmemU => by
      obtain ⟨dm, hdm_fs, hdm_eq⟩ := Finset.exists_mem_eq_sup' hFU_fs_ne (fun d => g d θ)
      have hdm := hFU_fin.mem_toFinset.mp hdm_fs
      have hpos : 0 < dotV (crossV dm.1 dm.2) (Φ θ) := Set.mem_iInter₂.mp (hU_eq ▸ hmemU) dm hdm
      have hcos_eq : Real.cos (tθ θ) = g dm θ * Real.sin (tθ θ) :=
        (div_eq_iff (hsin_tθ_pos θ).ne').mp ((hcot_tθ θ).trans hdm_eq)
      have h0 : dotV (crossV dm.1 dm.2) (Φ θ) = 0 := by
        simp only [Φ, dotV_add_right, dotV_smul_right, hcos_eq, g]
        have := (hp0_pos dm hdm).ne'; field_simp; ring
      exact hpos.ne' h0
    have hxf : Φ θ ∈ xfan 0 V E := by
      by_contra hnot_xf
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_yfan hfan) (Φ θ) ⟨Set.mem_univ _,
        hnot_xf⟩
      obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hcl ε hε
      obtain ⟨b0, _, hUb0⟩ := hU
      rw [← hUb0] at hyU
      have hsub := (convex_ball (Φ θ) ε).isPreconnected.subset_connectedComponentIn
        (by simpa [Metric.mem_ball, dist_comm] using hyd) hball
      have hmem := hsub (Metric.mem_ball_self hε)
      rw [← connectedComponentIn_eq hyU, hUb0] at hmem; exact hnotU hmem
    exact ⟨hcl, hxf⟩
  -- Property 2: Surjectivity onto unit boundary points.
  have hΦ_surj : ∀ z : V3, z ∈ closure U → z ∉ U → dotV z z = 1 → ∃ θ : ℝ, Φ θ = z := by
    intro z hz_cl hz_notU hdz
    have hz_exp := on3_expand hon_keep z
    simp only [dotV_eq_dotProduct, dotV_comm z, he3_eq] at hz_exp
    set c1 := dotV e1 z; set c2 := dotV e2 z; set c3 := dotV p0 z
    have hsum_sq : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1 := by
      have := hdz; conv_lhs at this => rw [hz_exp]
      simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        d11, d22, dp0, d12, d21, d13, d23, dotV_comm p0 e1, dotV_comm p0 e2] at this
      linear_combination this
    have hρ_pos : 0 < Real.sqrt (c1 ^ 2 + c2 ^ 2) := Real.sqrt_pos.mpr <|
      (by positivity : 0 ≤ c1 ^ 2 + c2 ^ 2).lt_of_ne' fun h0 => by
        have hc1 : c1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0, sq_nonneg c2])
          (sq_nonneg c1))
        have hc2 : c2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0, sq_nonneg c1])
          (sq_nonneg c2))
        rcases sq_eq_one_iff.mp (by linarith : c3 ^ 2 = 1) with hc3 | hc3
        · exact hz_notU ((by rw [hz_exp, hc1, hc2, hc3]; simp : z = p0).symm ▸ hp0U)
        · have hnn := hcl_nonneg d0 ⟨hd0, hcd0⟩ z hz_cl
          rw [show z = -p0 by rw [hz_exp, hc1, hc2, hc3]; simp, dotV_neg_right] at hnn
          linarith [hp0_pos d0 ⟨hd0, hcd0⟩]
    set ρ := Real.sqrt (c1 ^ 2 + c2 ^ 2); set zc : ℂ := ⟨c1, c2⟩
    have hzc_ne : zc ≠ 0 := fun h => by
      have h1 : c1 = 0 := congrArg Complex.re h
      have h2 : c2 = 0 := congrArg Complex.im h
      have : ρ = 0 := by simp [ρ, h1, h2]
      linarith
    set θ := Complex.arg zc
    have hnorm_zc : ‖zc‖ = ρ := by rw [Complex.norm_def, Complex.normSq_apply]; simp [zc, ρ, sq]
    have hz_u : z = c3 • p0 + ρ • u θ := by
      rw [hz_exp]
      simp only [u, show Real.cos θ = c1 / ρ by simpa [θ, hnorm_zc] using Complex.cos_arg hzc_ne,
        show Real.sin θ = c2 / ρ by simpa [θ, hnorm_zc] using Complex.sin_arg zc,
        smul_add, smul_smul, mul_div_cancel₀ _ hρ_pos.ne']; abel
    have hM_le : M θ ≤ c3 / ρ := Finset.sup'_le hFU_fs_ne _ fun d hd_fs => by
      have hd := hFU_fin.mem_toFinset.mp hd_fs
      have hnn := hcl_nonneg d hd z hz_cl
      rw [hz_u, dotV_add_right, dotV_smul_right _ c3 p0, dotV_smul_right _ ρ (u θ)] at hnn
      simp only [g]; rw [div_le_div_iff₀ (hp0_pos d hd) hρ_pos]; linarith
    have hM_ge : c3 / ρ ≤ M θ := by
      have hex : ∃ d ∈ FU, dotV (crossV d.1 d.2) z = 0 := by
        by_contra hall; push Not at hall; apply hz_notU
        rw [hU_eq]; simp only [Set.mem_iInter]
        exact fun d hd => (hcl_nonneg d hd z hz_cl).lt_of_ne' (hall d hd)
      obtain ⟨d, hd, h0⟩ := hex
      rw [hz_u, dotV_add_right, dotV_smul_right _ c3 p0, dotV_smul_right _ ρ (u θ)] at h0
      have hgd : g d θ = c3 / ρ := by
        simp only [g]; rw [div_eq_div_iff (hp0_pos d hd).ne' hρ_pos.ne']; linarith
      exact hgd ▸ Finset.le_sup' (fun d' => g d' θ) (hFU_fin.mem_toFinset.mpr hd)
    have hM_eq : M θ = c3 / ρ := le_antisymm hM_le hM_ge
    have hρ_sq : ρ ^ 2 = c1 ^ 2 + c2 ^ 2 := Real.sq_sqrt (by positivity)
    have h1_eq : 1 + (c3 / ρ) ^ 2 = (1 / ρ) ^ 2 := by field_simp; linarith only [hρ_sq, hsum_sq]
    have hsin_val : Real.sin (tθ θ) = ρ := by
      simp only [tθ, Real.sin_pi_div_two_sub, hM_eq, Real.cos_arctan, h1_eq,
        Real.sqrt_sq (div_pos one_pos hρ_pos).le]; field_simp
    have hcos_val : Real.cos (tθ θ) = c3 := by
      have h := hcot_tθ θ; rw [hsin_val, hM_eq] at h
      exact mul_right_cancel₀ hρ_pos.ne' ((div_eq_div_iff hρ_pos.ne' hρ_pos.ne').mp h)
    exact ⟨θ, by simp only [Φ, hcos_val, hsin_val, hz_u]⟩
  have hΦ_unit : ∀ θ, dotV (Φ θ) (Φ θ) = 1 := fun θ => by
    simp only [Φ, u, dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      dp0, d11, d22, d12, d21, d13, d23, dotV_comm p0 e1, dotV_comm p0 e2]
    linear_combination Real.sin (tθ θ) ^ 2 * Real.sin_sq_add_cos_sq θ +
      Real.sin_sq_add_cos_sq (tθ θ)
  exact ⟨p0, hp0U, Φ, hΦ_cont, hΦ_cl_xf, hΦ_surj, hΦ_unit⟩

/-- **Claim 2c (Single-Face Bijection via Clopenness on `ℝ → ∂U ∩ S²`)**:
For every connected component `U` of `yfan 0 V E`, `FU = {d ∈ dart1OfFan V E | compOfDart hfan d =
U}`
is a SINGLE face `f ∈ (hypermapOfFan 0 V E hfan).faceSet`, and `U = faceCone f`! -/
theorem component_eq_unique_faceCone {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    ∃ f ∈ (hypermapOfFan 0 V E hfan).faceSet,
      {d ∈ dart1OfFan V E | compOfDart hfan d = U} = f ∧ U = faceCone f := by
  set H := hypermapOfFan 0 V E hfan
  set FU : Set (V3 × V3) := {d ∈ dart1OfFan V E | compOfDart hfan d = U}
  obtain ⟨⟨d0, hd0, hcd0⟩, hU_eq⟩ := component_eq_iInter_FU hfan hcard h80 hU
  have hd0_H : d0 ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hd0
  set f : Set (V3 × V3) := H.face d0
  have hf_mem : f ∈ H.faceSet := ⟨d0, hd0_H, rfl⟩
  have hf_sub_FU : f ⊆ FU := fun d hd =>
    ⟨(face_mem_dart hfan hf_mem hd).2,
     (compOfDart_eq_of_mem_face hfan hcard h80 hd0_H hd).trans hcd0⟩
  obtain ⟨p0, hp0U, Φ, hΦ_cont, hΦ_cl_xf, hΦ_surj, hΦ_unit⟩ :=
    boundarySweep_of_halfSpaces hfan hcard hU d0 hd0 hcd0 hU_eq
  have hp0_pos : ∀ d ∈ FU, 0 < dotV (crossV d.1 d.2) p0 := fun d hd =>
    Set.mem_iInter₂.mp (hU_eq ▸ hp0U) d hd
  have hcl_nonneg : ∀ d ∈ FU, ∀ y ∈ closure U, 0 ≤ dotV (crossV d.1 d.2) y := fun d hd _ hy =>
    closure_minimal (fun x hx => le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hx) d hd))
      (isClosed_le continuous_const (dotV_continuous_right _)) hy
  set Af : Set V3 := ⋃ d ∈ f, affGe ({0} : Set V3) {d.1, d.2}
  set Sf : Set ℝ := {θ : ℝ | Φ θ ∈ Af}
  -- 1. `Sf` is nonempty (unit midpoint of `d0 ∈ f`).
  have hSf_ne : Sf.Nonempty := by
    obtain ⟨z0, hdz0, _, hz0_ge, hz0_cl, hz0_notU⟩ := unit_midpoint_spec hfan hU hd0 hcd0
    obtain ⟨θ0, hθ0⟩ := hΦ_surj z0 hz0_cl hz0_notU hdz0
    exact ⟨θ0, show Φ θ0 ∈ Af by rw [hθ0]; exact Set.mem_biUnion (mem_orbitMap_self _ d0) hz0_ge⟩
  -- 2. `Sf` is closed.
  have hSf_closed : IsClosed Sf :=
    (Set.Finite.isClosed_biUnion (Hypermap.face_finite H d0) fun d hd =>
      isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ (hf_sub_FU hd).1)).preimage hΦ_cont
  -- 3. `Sf` is open (unified vertex case via `d* ∈ f`!).
  have hSf_open : IsOpen Sf := by
    rw [isOpen_iff_mem_nhds]
    intro θ hθ
    set z := Φ θ
    have hz_Af : z ∈ Af := hθ; simp only [Af, Set.mem_iUnion] at hz_Af
    obtain ⟨d, hd_f, hz_ge⟩ := hz_Af
    have hd1 : d ∈ dart1OfFan V E := (hf_sub_FU hd_f).1
    have hnc := hfan.2.2.2.2.1 _ hd1
    obtain ⟨a, b, ha, hb, hzeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hz_ge
    have hz_ne0 : z ≠ 0 := fun h0 => by
      have hd : dotV z z = 1 := hΦ_unit θ
      rw [h0, dotV_zero_left] at hd; norm_num at hd
    have hvertex : ∀ {d' : V3 × V3} {c : ℝ}, d' ∈ f → 0 < c → z = c • d'.1 →
        ∃ W : Set V3, IsOpen W ∧ z ∈ W ∧ W ∩ closure U ∩ xfan 0 V E ⊆ Af := by
      intro d' c hd'_f hc hzc
      have hd'1 : d' ∈ dart1OfFan V E := (hf_sub_FU hd'_f).1
      have hnc' := hfan.2.2.2.2.1 _ hd'1
      have hv : d'.1 ∈ V := (fan_mem_of_edge hfan hd'1).1
      obtain ⟨δ, hδ, hball⟩ := exists_ball_vertex hfan hv hc
      obtain ⟨hσ_e, hdp_f, _⟩ := prev_dart_spec hfan hcard hf_mem hd'_f
      refine ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun y ⟨⟨hyb, hycl⟩, hyx⟩
        => ?_⟩
      have hy_edges := hball ⟨hzc ▸ hyb, hyx⟩; simp only [Set.mem_iUnion] at hy_edges
      obtain ⟨u', hu'_mem, hy_ge⟩ := hy_edges
      have hu'_e := (properties_of_setOfEdge_fan 0 V E d'.1 u' hfan).mpr hu'_mem
      have hnc_u := hfan.2.2.2.2.1 _ hu'_e
      obtain ⟨a', b', ha', hb', rfl⟩ := (mem_affGe_zero_pair_iff hnc_u).mp hy_ge
      rcases eq_or_lt_of_le hb' with rfl | hb'_pos
      · exact Set.mem_biUnion hd'_f ((mem_affGe_zero_pair_iff hnc').mpr ⟨a', 0, ha', le_rfl, by
        simp⟩)
      · have hcl1 := hcl_nonneg d' (hf_sub_FU hd'_f) _ hycl
        have hcl2 := hcl_nonneg (sigmaFan 0 V E d'.1 d'.2, d'.1) (hf_sub_FU hdp_f) _ hycl
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left, mul_zero,
          zero_add] at hcl1
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero,
          zero_add] at hcl2
        have hnn1 := nonneg_of_mul_nonneg_right hcl1 hb'_pos
        have hnn2 := nonneg_of_mul_nonneg_right hcl2 hb'_pos
        by_cases hu_w : u' = d'.2
        · subst hu_w; exact Set.mem_biUnion hd'_f hy_ge
        by_cases hu_σ : u' = sigmaFan 0 V E d'.1 d'.2
        · subst hu_σ; exact Set.mem_biUnion hdp_f (Set.pair_comm d'.1 _ ▸ hy_ge)
        exfalso
        have hw_mem := (properties_of_setOfEdge_fan 0 V E d'.1 d'.2 hfan).mp hd'1
        have hne_s : setOfEdge d'.1 V E ≠ {d'.2} := fun hs => by
          have := hcard d'.1 hv; rw [hs, Set.ncard_singleton] at this; omega
        obtain ⟨_, _, hσ_min⟩ := SIGMA_FAN hne_s hfan hw_mem
        have hnc_σ := hfan.2.2.2.2.1 _ hσ_e
        have ⟨hσ_pos, hσ_lt⟩ := h80 d'.1 d'.2 hd'1
        have hpos1 : 0 < dotV (crossV d'.1 d'.2) u' := hnn1.lt_of_ne' fun h0 => by
          obtain ⟨k, hk, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc' hnc_u
          have hsin0 : Real.sin (azim 0 d'.1 d'.2 u') = 0 :=
            (mul_eq_zero.mp (h0 ▸ hdot).symm).resolve_left hk.ne'
          rcases sin_eq_zero_of_mem_Ico_two_pi (azim_nonneg _ _ _ _) (azim_lt_two_pi _ _ _ _) hsin0
            with h | h
          · exact hu_w (unique_azim0_point_fan hfan hd'1 hu'_e h).symm
          · have hadd := azim_add_of_le hnc' hnc_σ hnc_u (by linarith)
            have hp := (crossV_dot_pos_iff_azim hnc_σ hnc_u).mpr ⟨by linarith, by linarith⟩
            rw [crossV_anticomm, dotV_neg_left] at hp; linarith
        have hpos2 : 0 < dotV (crossV (sigmaFan 0 V E d'.1 d'.2) d'.1) u' := hnn2.lt_of_ne' fun h0
          => by
          obtain ⟨k, hk, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc_σ hnc_u
          have h0' : dotV (crossV d'.1 (sigmaFan 0 V E d'.1 d'.2)) u' = 0 := by
            rw [crossV_anticomm, dotV_neg_left, h0, neg_zero]
          have hsin0 : Real.sin (azim 0 d'.1 (sigmaFan 0 V E d'.1 d'.2) u') = 0 :=
            (mul_eq_zero.mp (h0' ▸ hdot).symm).resolve_left hk.ne'
          rcases sin_eq_zero_of_mem_Ico_two_pi (azim_nonneg _ _ _ _) (azim_lt_two_pi _ _ _ _) hsin0
            with h | h
          · exact hu_σ (unique_azim0_point_fan hfan hσ_e hu'_e h).symm
          · have h1_lt := ((crossV_dot_pos_iff_azim hnc' hnc_u).mp hpos1).2
            by_cases hle : azim 0 d'.1 d'.2 u' ≤ azim 0 d'.1 d'.2 (sigmaFan 0 V E d'.1 d'.2)
            · exact hu_σ (unique_azim_point_fan hfan hd'1 hu'_e hσ_e (le_antisymm hle (hσ_min u'
              hu'_mem hu_w)))
            · linarith [azim_add_of_le hnc' hnc_σ hnc_u (le_of_not_ge hle)]
        have hu_wedge : u' ∈ wedge 0 d'.1 d'.2 (sigmaFan 0 V E d'.1 d'.2) :=
          (wedge_eq_inter_halfSpaces hnc' hnc_σ hσ_pos hσ_lt).symm ▸ ⟨hpos1, hpos2⟩
        linarith [hσ_min u' hu'_mem hu_w, hu_wedge.2.2]
    have hW_ex : ∃ W : Set V3, IsOpen W ∧ z ∈ W ∧ W ∩ closure U ∩ xfan 0 V E ⊆ Af := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_pos := hb.lt_of_ne' fun h => hz_ne0 (by simp [hzeq, h])
        have hdn_f : H.faceMap d ∈ f := by
          obtain ⟨k, rfl⟩ := hd_f; exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
        have h1_eq : (H.faceMap d).1 = d.2 := by
          rw [hypermapOfFan_faceMap_apply hfan ((finite_dart1_fan hfan).mem_toFinset.mpr hd1)]; rfl
        exact hvertex hdn_f hb_pos (by simp [hzeq, h1_eq])
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · exact hvertex hd_f ha_pos (by simp [hzeq])
        · obtain ⟨δ, hδ, hball⟩ := exists_ball_edge_interior hfan hd1
            ((mem_affGt_zero_pair_iff hnc).mpr ⟨a, b, ha_pos, hb_pos, hzeq⟩)
          exact ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
            fun y ⟨⟨hyb, _⟩, hyx⟩ => Set.mem_biUnion hd_f (hball ⟨hyb, hyx⟩)⟩
    obtain ⟨W, hW_open, hzW, hW_sub⟩ := hW_ex
    refine Filter.mem_of_superset (hΦ_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hzW))
      fun θ' hθ' => ?_
    exact hW_sub ⟨⟨hθ', (hΦ_cl_xf θ').1⟩, (hΦ_cl_xf θ').2⟩
  -- 4. Connectedness of `ℝ` gives `Sf = Set.univ`, hence `FU = f`!
  have hSf_univ : Sf = Set.univ := isClopen_iff.mp ⟨hSf_closed, hSf_open⟩ |>.resolve_left
    hSf_ne.ne_empty
  have hFU_eq_f : FU = f := Set.Subset.antisymm (fun d' hd' => by
    obtain ⟨z', hdz', hz'_gt, _, hz'_cl, hz'_notU⟩ := unit_midpoint_spec hfan hU hd'.1 hd'.2
    obtain ⟨θ', hθ'⟩ := hΦ_surj z' hz'_cl hz'_notU hdz'
    have hz'_Af : z' ∈ Af := hθ' ▸ (hSf_univ.symm ▸ Set.mem_univ θ' : θ' ∈ Sf)
    simp only [Af, Set.mem_iUnion] at hz'_Af
    obtain ⟨d, hd_f, hz'_ge⟩ := hz'_Af
    have heq_set : ({d.1, d.2} : Set V3) = {d'.1, d'.2} := by_contra fun hne =>
      not_mem_other_edge_of_affGt hfan hd'.1 hz'_gt (hf_sub_FU hd_f).1 hne hz'_ge
    have h1 : d'.1 ∈ ({d.1, d.2} : Set V3) := heq_set.symm ▸ Set.mem_insert _ _
    have h2 : d'.2 ∈ ({d.1, d.2} : Set V3) := heq_set.symm ▸ Set.mem_insert_of_mem _
      (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    have hne' := edge_ne_of_fan hfan hd'.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact Prod.ext h1 h2 ▸ hd_f
    · have hswap : d' = (d.2, d.1) := Prod.ext h1 h2
      have hp1 := hp0_pos d' hd'; have hp2 := hp0_pos d (hf_sub_FU hd_f)
      rw [hswap, crossV_anticomm, dotV_neg_left] at hp1; linarith
    · exact absurd (h1.trans h2.symm) hne') hf_sub_FU
  exact ⟨f, hf_mem, hFU_eq_f, hU_eq.trans (by
    change ⋂ d ∈ FU, halfSpace d = faceCone f
    rw [hFU_eq_f]
    rfl)⟩

/-- **Degree-1 Face-Cone Bijection (`conformingBijectionFan` & `conformingHalfSpaceFan`)**:
`f ↦ faceCone f` is a bijection between `(hypermapOfFan 0 V E hfan).faceSet` and
`topologicalComponentYfan 0 V E`! -/
theorem faceCone_bijection_components {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (∀ f ∈ (hypermapOfFan 0 V E hfan).faceSet,
      faceCone f ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ f, compOfDart hfan d = faceCone f) ∧
    (∀ U ∈ topologicalComponentYfan 0 V E,
      ∃! f, f ∈ (hypermapOfFan 0 V E hfan).faceSet ∧ U = faceCone f) := by
  set H := hypermapOfFan 0 V E hfan
  have hface_eq : ∀ f ∈ H.faceSet, faceCone f ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ f, compOfDart hfan d = faceCone f := by
    rintro f ⟨d0, hd0, rfl⟩
    have hd01 := (finite_dart1_fan hfan).mem_toFinset.mp hd0
    have hU := compOfDart_mem_components hfan hd01
    obtain ⟨f', hf', hFU_eq, hU_eq⟩ := component_eq_unique_faceCone hfan hcard h80 hU
    have hd0_f' : d0 ∈ f' := hFU_eq ▸ ⟨hd01, rfl⟩
    obtain ⟨d', _, rfl⟩ := hf'
    have hff : H.face d0 = H.face d' := (Hypermap.face_eq_of_mem H hd0_f').symm
    have hU_eq' : compOfDart hfan d0 = faceCone (H.face d') := hU_eq
    change faceCone (H.face d0) ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ H.face d0, compOfDart hfan d = faceCone (H.face d0)
    rw [hff, ← hU_eq']
    exact ⟨hU, fun d hd => compOfDart_eq_of_mem_face hfan hcard h80 hd0 (hff ▸ hd)⟩
  refine ⟨hface_eq, fun U hU => ?_⟩
  obtain ⟨f, hf, hFU, hU_eq⟩ := component_eq_unique_faceCone hfan hcard h80 hU
  refine ⟨f, ⟨hf, hU_eq⟩, fun f' ⟨hf', hU_eq'⟩ => ?_⟩
  obtain ⟨d', hd', rfl⟩ := hf'
  have hd'1 := (finite_dart1_fan hfan).mem_toFinset.mp hd'
  have hc := ((hface_eq _ ⟨d', hd', rfl⟩).2 d' (mem_orbitMap_self _ d')).trans hU_eq'.symm
  have hd'_f : d' ∈ f := hFU ▸ ⟨hd'1, hc⟩
  obtain ⟨d0, _, rfl⟩ := hf
  exact (Hypermap.face_eq_of_mem H hd'_f).symm

/-- Pairwise disjointness and full `yfan` coverage by `{faceCone f | f ∈ H.faceSet}`! -/
theorem faceCones_partition_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    ((hypermapOfFan 0 V E hfan).faceSet.PairwiseDisjoint faceCone) ∧
    (⋃ f ∈ (hypermapOfFan 0 V E hfan).faceSet, faceCone f) = yfan 0 V E := by
  obtain ⟨hmem_comp, hbij⟩ := faceCone_bijection_components hfan hcard h80
  refine ⟨fun f1 hf1 f2 hf2 hne => Set.disjoint_left.mpr fun x hx1 hx2 => ?_, ?_⟩
  · obtain ⟨b1, _, hb1⟩ := (hmem_comp f1 hf1).1; obtain ⟨b2, _, hb2⟩ := (hmem_comp f2 hf2).1
    have hEq : faceCone f1 = faceCone f2 := by
      rw [← hb1] at hx1 ⊢; rw [← hb2] at hx2 ⊢
      rw [connectedComponentIn_eq hx1, ← connectedComponentIn_eq hx2]
    obtain ⟨_, _, huniq⟩ := hbij (faceCone f1) (hmem_comp f1 hf1).1
    exact hne ((huniq f1 ⟨hf1, rfl⟩).trans (huniq f2 ⟨hf2, hEq⟩).symm)
  · ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨f, hf, hxf⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨b, _, hb⟩ := (hmem_comp f hf).1
      exact connectedComponentIn_subset (yfan 0 V E) b (hb.symm ▸ hxf)
    · obtain ⟨f, ⟨hf, hEq⟩, _⟩ := hbij _ ⟨x, hx, rfl⟩
      exact ⟨f, hf, hEq ▸ mem_connectedComponentIn hx⟩

/-- **`SRPRNPL` in 15 lines (`(hypermapOfFan 0 V E hfan).Simple`)**:
Every face visits each vertex at most once! -/
theorem simple_hypermapOfFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (hypermapOfFan 0 V E hfan).Simple := by
  set H := hypermapOfFan 0 V E hfan
  intro d hd; ext d'; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hd'_n, hd'_f⟩ => ?_, fun h => h ▸ ⟨mem_orbitMap_self _ _, mem_orbitMap_self _ _⟩⟩
  have h1_eq : d'.1 = d.1 := by
    have hpow : ∀ k : ℕ, ((H.nodeMap ^ k) d).1 = d.1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply,
          hypermapOfFan_nodeMap_apply hfan (H.nodeMap_permutes.pow_apply_mem k hd)]
        exact ih
    obtain ⟨k, rfl⟩ := hd'_n; exact hpow k
  by_contra hne
  have h2_ne : d.2 ≠ d'.2 := fun h => hne (Prod.ext h1_eq h.symm)
  have hf : H.face d ∈ H.faceSet := ⟨d, hd, rfl⟩
  have hd1 := (finite_dart1_fan hfan).mem_toFinset.mp hd
  have hd'1 := (face_mem_dart hfan hf hd'_f).2
  obtain ⟨b0, hb0, hb0_eq⟩ := (faceCone_bijection_components hfan hcard h80).1 _ hf |>.1
  have hp : b0 ∈ faceCone (H.face d) := hb0_eq ▸ mem_connectedComponentIn hb0
  have hsub_wedge : ∀ e ∈ H.face d, b0 ∈ wedge 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2) := fun e he_f =>
    by
    have he1 := (face_mem_dart hfan hf he_f).2
    obtain ⟨hσ_e, he_prev_f, _⟩ := prev_dart_spec hfan hcard hf he_f
    have ⟨hpos, hlt⟩ := h80 e.1 e.2 he1
    rw [wedge_eq_inter_halfSpaces (hfan.2.2.2.2.1 _ he1) (hfan.2.2.2.2.1 _ hσ_e) hpos hlt]
    exact ⟨Set.mem_iInter₂.mp hp e he_f, Set.mem_iInter₂.mp hp _ he_prev_f⟩
  exact Set.disjoint_left.mp (vertex_wedges_disjoint hfan hcard h80 hd1 (h1_eq ▸ hd'1) h2_ne)
    (hsub_wedge d (mem_orbitMap_self _ d)) (h1_eq ▸ hsub_wedge d' hd'_f)

/-- Every face of a fully-surrounded fan has size `≥ 3`! -/
theorem face_ncard_ge_three {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    3 ≤ f.ncard := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hd01 := (finite_dart1_fan hfan).mem_toFinset.mp hd0
  set d1 := H.faceMap d0; set d2 := H.faceMap d1
  have hd0_f : d0 ∈ H.face d0 := mem_orbitMap_self _ d0
  have hd1_f : d1 ∈ H.face d0 := ⟨1, by simp [d1]⟩
  have hd2_f : d2 ∈ H.face d0 := ⟨2, by simp [d2, d1, pow_succ', Equiv.Perm.mul_apply]⟩
  have hd1_eq : d1 = fFanPair 0 V E d0 := hypermapOfFan_faceMap_apply hfan hd0
  have hd1H := H.faceMap_permutes.apply_mem hd0
  have hd11 := (finite_dart1_fan hfan).mem_toFinset.mp hd1H
  have hd2_eq : d2 = fFanPair 0 V E d1 := hypermapOfFan_faceMap_apply hfan hd1H
  have hd0_ne_d1 : d0 ≠ d1 := hd1_eq ▸ (f_fan_no_fix hfan d0 hd01).symm
  have hd1_ne_d2 : d1 ≠ d2 := hd2_eq ▸ (f_fan_no_fix hfan d1 hd11).symm
  have hd0_ne_d2 : d0 ≠ d2 := fun heq => by
    have hd1_swap : d1 = (d0.2, d0.1) := Prod.ext (by rw [hd1_eq]; rfl)
      (by have := congrArg Prod.fst heq; rw [hd2_eq] at this; exact this.symm)
    obtain ⟨b0, hb0, hb0_eq⟩ := (faceCone_bijection_components hfan hcard h80).1 _ ⟨d0, hd0, rfl⟩
      |>.1
    have hp : b0 ∈ faceCone (H.face d0) := hb0_eq ▸ mem_connectedComponentIn hb0
    have hpos0 : 0 < dotV (crossV d0.1 d0.2) b0 := Set.mem_iInter₂.mp hp d0 hd0_f
    have hpos1 : 0 < dotV (crossV d1.1 d1.2) b0 := Set.mem_iInter₂.mp hp d1 hd1_f
    rw [hd1_swap, crossV_anticomm, dotV_neg_left] at hpos1; linarith
  have hsub : ({d0, d1, d2} : Set (V3 × V3)) ⊆ H.face d0 := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({d0, d1, d2} : Set (V3 × V3)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hd0_ne_d1, hd0_ne_d2]),
      Set.ncard_insert_of_notMem (by simp [hd1_ne_d2]), Set.ncard_singleton]
  exact le_trans (le_of_eq hcard3.symm) (Set.ncard_le_ncard hsub (Hypermap.face_finite H d0))

/-- Strict convexity of face vertices (also yields `GGZWYRM` / `conformingDiagonalFan`!):
for any dart `d1 ∈ f` and any vertex `v = d2.1` (`d2 ∈ f`) distinct from `d1.1` and `d1.2`,
`0 < dotV (crossV d1.1 d1.2) v`! -/
theorem face_vertex_strict_pos {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet)
    {d1 d2 : V3 × V3} (hd1 : d1 ∈ f) (hd2 : d2 ∈ f)
    (hne1 : d2.1 ≠ d1.1) (hne2 : d2.1 ≠ d1.2) :
    0 < dotV (crossV d1.1 d1.2) d2.1 := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨hmem_comp, _⟩ := faceCone_bijection_components hfan hcard h80
  have ⟨hd1H, hd11⟩ := face_mem_dart hfan hf hd1
  have ⟨_, hd21⟩ := face_mem_dart hfan hf hd2
  have hcl_vertex : ∀ d ∈ f, d.1 ∈ closure (faceCone f) := fun d hdf => by
    have hde := (face_mem_dart hfan hf hdf).2
    obtain ⟨δ, hδ, hsub, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hde
    obtain ⟨hz_e, _, _⟩ := prev_dart_spec hfan hcard hf hdf
    set z := sigmaFan 0 V E d.1 d.2
    have ⟨hpos, hlt⟩ := h80 d.1 d.2 hde
    have hdot1 : 0 < dotV (crossV d.1 d.2) z :=
      (crossV_dot_pos_iff_azim (hfan.2.2.2.2.1 _ hde) (hfan.2.2.2.2.1 _ hz_e)).mpr ⟨hpos, hlt⟩
    have hdot2 : 0 < dotV (crossV z d.1) d.2 := crossV_dot_cycle z d.1 d.2 ▸ hdot1
    set u := d.2 + z
    have hu0 : u ≠ 0 := fun h0 => hdot1.ne' <| by
      have := congrArg (dotV (crossV d.1 d.2)) h0
      simpa [u, dotV_add_right, crossV_dot_self_right, dotV_zero_right] using this
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [Metric.mem_closure_iff]
    intro ε hε
    set r := min (δ / (2 * ‖u‖)) (ε / (2 * ‖u‖))
    have hr : 0 < r := lt_min (div_pos hδ (by positivity)) (div_pos hε (by positivity))
    refine ⟨d.1 + r • u, ?_, ?_⟩
    · rw [← (hmem_comp f hf).2 d hdf]; apply hsub
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
        have h1 : r ≤ δ / (2 * ‖u‖) := min_le_left _ _
        have h2 : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp
        nlinarith only [h1, h2, hu_pos, hδ]
      · change 0 < dotV (crossV d.1 d.2) (d.1 + r • (d.2 + z))
        rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_left,
          crossV_dot_self_right, zero_add, zero_add]; exact mul_pos hr hdot1
      · change 0 < dotV (crossV z d.1) (d.1 + r • (d.2 + z))
        rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_right,
          crossV_dot_self_left, add_zero, zero_add]; exact mul_pos hr hdot2
    · rw [dist_eq_norm, show d.1 - (d.1 + r • u) = -(r • u) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have h1 : r ≤ ε / (2 * ‖u‖) := min_le_right _ _
      have h2 : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp
      nlinarith only [h1, h2, hu_pos, hε]
  have hcl_nn : ∀ d ∈ f, ∀ d' ∈ f, 0 ≤ dotV (crossV d.1 d.2) d'.1 := fun d hdf d' hd'f =>
    closure_minimal (fun y hy => le_of_lt (Set.mem_iInter₂.mp hy d hdf))
      (isClosed_le continuous_const (dotV_continuous_right _)) (hcl_vertex d' hd'f)
  refine (hcl_nn d1 hd1 d2 hd2).lt_of_ne' fun h0 => ?_
  have hnc1 := hfan.2.2.2.2.1 _ hd11
  have hexp := expand_in_plane (crossV_ne_zero_iff_not_collinear3.mpr hnc1) h0
  set a := dotV (crossV d2.1 d1.2) (crossV d1.1 d1.2) / dotV (crossV d1.1 d1.2) (crossV d1.1 d1.2)
  set b := dotV (crossV d1.1 d2.1) (crossV d1.1 d1.2) / dotV (crossV d1.1 d1.2) (crossV d1.1 d1.2)
  have hv2 : d2.1 ∈ V := (fan_mem_of_edge hfan hd21).1
  have hv2_ne0 : d2.1 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv2)
  have hnot_nn : ¬ (0 ≤ a ∧ 0 ≤ b) := fun ⟨ha, hb⟩ => by
    have hmem2 : d2.1 ∈ affGe ({0} : Set V3) {d2.1} := by
      have hfin : ({0} ∪ {d2.1} : Set V3).Finite := (Set.finite_singleton 0).union
        (Set.finite_singleton _)
      refine ⟨fun z => if z = d2.1 then 1 else 0, hfin,
        by rw [sum_insert_single_v hfin hv2_ne0.symm]; simp [hv2_ne0.symm],
        fun z hz => by rw [Set.mem_singleton_iff] at hz; subst hz; simp,
        by rw [sum_insert_single_s hfin hv2_ne0.symm]; simp [hv2_ne0.symm]⟩
    have hemp : ({d2.1} ∩ {d1.1, d1.2} : Set V3) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz, h1 | h2⟩
      · exact hne1 (hz.symm.trans h1)
      · exact hne2 (hz.symm.trans h2)
    have hmem0 : d2.1 ∈ affGe ({0} : Set V3) ∅ :=
      hemp ▸ (hfan.2.2.2.2.2 {d2.1} (Or.inr ⟨d2.1, hv2, rfl⟩) {d1.1, d1.2} (Or.inl hd11)) ▸
        ⟨hmem2, (mem_affGe_zero_pair_iff hnc1).mpr ⟨a, b, ha, hb, hexp⟩⟩
    obtain ⟨g, hfin, hsum, _, _⟩ := hmem0
    have hfs : hfin.toFinset = {0} := by ext z; simp
    rw [hfs, Finset.sum_singleton, smul_zero] at hsum; exact hv2_ne0 hsum
  set d1_next := H.faceMap d1
  have hd1_next_f : d1_next ∈ f := by
    obtain ⟨d0, _, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hd1
    exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hd1_next_eq : d1_next = fFanPair 0 V E d1 := hypermapOfFan_faceMap_apply hfan hd1H
  have h1_next : d1_next.1 = d1.2 := by rw [hd1_next_eq]; rfl
  have hdot_next : 0 < dotV (crossV d1_next.1 d1_next.2) d1.1 := by
    have hd1_next1 := (face_mem_dart hfan hf hd1_next_f).2
    have hσ : sigmaFan 0 V E d1_next.1 d1_next.2 = d1.1 := by
      have he_sw : {d1.2, d1.1} ∈ E := Set.pair_comm d1.1 d1.2 ▸ hd11
      have hinv : d1_next.2 = inverse1SigmaFan 0 V E d1.2 d1.1 :=
        hd1_next_eq ▸ (inverse_sigma_fan_eq_inverse1 hfan he_sw).symm
      rw [h1_next, hinv]; exact (INVERSE1_SIGMA_FAN (v := d1.2) hfan).2.1 d1.1 he_sw
    have ⟨hp, hl⟩ := h80 d1_next.1 d1_next.2 hd1_next1
    have hnc_σ : ¬ Collinear3 0 d1_next.1 (sigmaFan 0 V E d1_next.1 d1_next.2) := by
      rw [hσ, h1_next]; exact hfan.2.2.2.2.1 _ (Set.pair_comm d1.1 d1.2 ▸ hd11)
    exact hσ ▸ (crossV_dot_pos_iff_azim (hfan.2.2.2.2.1 _ hd1_next1) hnc_σ).mpr ⟨hp, hl⟩
  obtain ⟨hz1_e, hd1_prev_f, _⟩ := prev_dart_spec hfan hcard hf hd1
  set z1 := sigmaFan 0 V E d1.1 d1.2
  have hdot_prev : 0 < dotV (crossV z1 d1.1) d1.2 := by
    have ⟨hp, hl⟩ := h80 d1.1 d1.2 hd11
    exact crossV_dot_cycle z1 d1.1 d1.2 ▸ (crossV_dot_pos_iff_azim hnc1 (hfan.2.2.2.2.1 _
      hz1_e)).mpr ⟨hp, hl⟩
  have hdn_eq : dotV (crossV d1_next.1 d1_next.2) d2.1 = a * dotV (crossV d1_next.1 d1_next.2) d1.1
    := by
    conv_lhs => rw [hexp]
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right, ← h1_next, crossV_dot_self_left, mul_zero,
      add_zero]
  have hdp_eq : dotV (crossV z1 d1.1) d2.1 = b * dotV (crossV z1 d1.1) d1.2 := by
    conv_lhs => rw [hexp]
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero, zero_add]
  exact hnot_nn ⟨nonneg_of_mul_nonneg_left (hdn_eq ▸ hcl_nn d1_next hd1_next_f d2 hd2) hdot_next,
    nonneg_of_mul_nonneg_left (hdp_eq ▸ hcl_nn (z1, d1.1) hd1_prev_f d2 hd2) hdot_prev⟩

end Kepler.Text.Fan.GaussBonnet
end
