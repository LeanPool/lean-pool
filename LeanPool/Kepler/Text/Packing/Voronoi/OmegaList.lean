/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: VoronoiHalfspace, OmegaList
module

public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Voronoi Cell Bisectors, Halfspaces, and Face Chains

Self-contained Voronoi/bisector/halfspace lemmas (`initialSublist`, `truncateSimplex`,
`bisLe`, `voronoiClosed`, `voronoiList`, `omegaListN`, `HALFSPACE_EQ`, `IDBEZAL`,
`POLYHEDRON_VORONOI_LIST`) supporting `GLTVHUM_concl` and `DUUNHOR_concl`.
-/

@[expose] public section

/-! ### Section: `VoronoiHalfspace` -/
noncomputable section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-- HOL `bis` (sphere.hl:360). -/
def bis (u v : V3) : Set V3 := {x | dist x u = dist x v}

/-! ### §0 `initialSublist` / `truncateSimplex` kit -/

private theorem p2g_INITIAL_SUBLIST_UNIQUE {xl yl zl : List V3} {n : ℕ}
    (h1 : initialSublist xl zl) (h2 : initialSublist yl zl)
    (hl1 : xl.length = n) (hl2 : yl.length = n) : xl = yl := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.1 (ht1.symm.trans ht2) with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ <;>
    simp_all

private theorem p2g_INITIAL_SUBLIST_TRANS {xl yl zl : List V3}
    (h1 : initialSublist xl yl) (h2 : initialSublist yl zl) : initialSublist xl zl := by
  obtain ⟨t1, rfl⟩ := h1; obtain ⟨t2, rfl⟩ := h2
  exact ⟨t1 ++ t2, by rw [List.append_assoc]⟩

/-- pack3.hl:1051 `INITIAL_SUBLIST_REFL`. -/
theorem p2g_INITIAL_SUBLIST_REFL (ul : List V3) : initialSublist ul ul := ⟨[], by simp⟩

private theorem p2g_INITIAL_SUBLIST_LENGTH_LE {xl zl : List V3}
    (h : initialSublist xl zl) : xl.length ≤ zl.length := by
  obtain ⟨yl, rfl⟩ := h; simp

private theorem p2g_INITIAL_SUBLIST_HD (ul : List V3) (h : 1 ≤ ul.length) :
    initialSublist [hdV ul] ul := by
  cases ul with
  | nil => simp at h
  | cons a t => exact ⟨t, rfl⟩

/-- pack3.hl:1303 `SET_OF_LIST_INITIAL_SUBLIST_SUBSET`. -/
theorem p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET {vl ul : List V3}
    (h : initialSublist vl ul) : (vl.toFinset : Set V3) ⊆ (ul.toFinset : Set V3) := by
  obtain ⟨t, rfl⟩ := h
  intro x hx
  simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
  exact List.mem_append_left t hx

private theorem p2g_trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := @Classical.epsilon_spec _
    (fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le h,
      ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

/-- pack3.hl:1760 `TRUNCATE_SIMPLEX_INITIAL_SUBLIST`. -/
theorem p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k : ℕ) (xl zl : List V3) :
    (truncateSimplex k zl = xl ∧ k + 1 ≤ zl.length) ↔
      initialSublist xl zl ∧ xl.length = k + 1 := by
  constructor
  · rintro ⟨rfl, hle⟩; exact p2g_trunc_init_len k zl hle
  · rintro ⟨hinit, hlen⟩
    have hle : k + 1 ≤ zl.length := hlen ▸ p2g_INITIAL_SUBLIST_LENGTH_LE hinit
    have hw := p2g_trunc_init_len k zl hle
    exact ⟨p2g_INITIAL_SUBLIST_UNIQUE hw.1 hinit hw.2 hlen, hle⟩

/-- pack3.hl:1777 `TRUNCATE_SIMPLEX_BARV`. -/
theorem p2g_TRUNCATE_SIMPLEX_BARV (V : Set V3) (r k : ℕ) (zl : List V3)
    (hbar : barV V k zl) (hr : r ≤ k) : barV V r (truncateSimplex r zl) := by
  have h1 := p2g_trunc_init_len r zl (by have := hbar.1; omega)
  exact ⟨h1.2, fun wl hwl => hbar.2 wl ⟨p2g_INITIAL_SUBLIST_TRANS hwl.1 h1.1, hwl.2⟩⟩

/-- pack3.hl:1792 `TRUNCATE_SIMPLEX_REFL`. -/
theorem p2g_TRUNCATE_SIMPLEX_REFL (k : ℕ) (ul : List V3) (h : ul.length = k + 1) :
    truncateSimplex k ul = ul :=
  ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul ul).2 ⟨p2g_INITIAL_SUBLIST_REFL ul, h⟩).1

/-- pack3.hl:1799 `TRUNCATE_0_EQ_HEAD`. -/
theorem p2g_TRUNCATE_0_EQ_HEAD (ul : List V3) (h : 1 ≤ ul.length) :
    truncateSimplex 0 ul = [hdV ul] :=
  ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST 0 [hdV ul] ul).2 ⟨p2g_INITIAL_SUBLIST_HD ul h, rfl⟩).1

/-- HOL `TRUNCATE_TRUNCATE_SIMPLEX` (`pack3.hl:1831`). -/
theorem p2g_TRUNCATE_TRUNCATE_SIMPLEX (ul : List V3) (i j : ℕ) (hij : i ≤ j)
    (h : j + 1 ≤ ul.length) :
    truncateSimplex i (truncateSimplex j ul) = truncateSimplex i ul := by
  have hB := p2g_trunc_init_len j ul h
  have hA := p2g_trunc_init_len i (truncateSimplex j ul) (by omega)
  have hC := p2g_trunc_init_len i ul (by omega)
  exact p2g_INITIAL_SUBLIST_UNIQUE (p2g_INITIAL_SUBLIST_TRANS hA.1 hB.1) hC.1 hA.2 hC.2

private theorem p2g_HD_TRUNCATE_SIMPLEX (ul : List V3) (j : ℕ) (h : j + 1 ≤ ul.length) :
    hdV (truncateSimplex j ul) = hdV ul := by
  have ⟨⟨yl, hyl⟩, hlen⟩ := p2g_trunc_init_len j ul h
  cases ul with
  | nil => simp at h
  | cons a t =>
    cases hs : truncateSimplex j (a :: t) with
    | nil => simp [hs] at hlen
    | cons b s => rw [hs] at hyl; exact (List.cons.inj hyl).1.symm

/-- pack3.hl:1686 `BARV_SUBSET`. -/
theorem p2g_BARV_SUBSET (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    (ul.toFinset : Set V3) ⊆ V :=
  (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.1

private theorem p2g_BARV_CONS (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    ∃ hd : V3, ∃ tl : List V3, ul = hd :: tl ∧ hd = hdV ul := by
  cases ul with
  | nil => exact absurd hbar.1 (by simp)
  | cons a t => exact ⟨a, t, rfl, rfl⟩

/-- pack3.hl:1740 `BARV_IMP_K_LE_3`. -/
theorem p2g_BARV_IMP_K_LE_3 (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : k ≤ 3 := by
  have := (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).1
  have := hbar.1; omega

/-! ### §1 Bisector kit -/

private theorem p2g_dist_sq_sub (u v x : V3) :
    dist x v ^ 2 - dist x u ^ 2 = v ⬝ᵥ v - u ⬝ᵥ u - 2 * ((v - u) ⬝ᵥ x) := by
  have key : ∀ w : V3, dist x w ^ 2 = ‖x‖ ^ 2 - 2 * (w ⬝ᵥ x) + w ⬝ᵥ w := fun w => by
    rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_comm x w, inner_eq_dot,
      ← real_inner_self_eq_norm_sq w, inner_eq_dot]
  rw [key v, key u, ← inner_eq_dot (v - u) x, inner_sub_left, inner_eq_dot, inner_eq_dot]; ring

/-- Dot-product characterization of the bisector `{y | dist y u = dist y v}`. -/
theorem p2g_bis_mem_eq (u v x : V3) :
    x ∈ ({y : V3 | dist y u = dist y v} : Set V3) ↔ 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u := by
  change dist x u = dist x v ↔ _
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  have := p2g_dist_sq_sub u v x; constructor <;> intro h <;> linarith

private theorem p2g_bis_mem_le (u v x : V3) :
    x ∈ bisLe u v ↔ 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u := by
  change dist x u ≤ dist x v ↔ _
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  have := p2g_dist_sq_sub u v x; constructor <;> intro h <;> linarith

private theorem p2g_BIS_EQ_HYPERPLANE (u v : V3) :
    bis u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (p2g_bis_mem_eq u v)

private theorem p2g_BIS_LE_EQ_HALFSPACE (u v : V3) :
    bisLe u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (p2g_bis_mem_le u v)

private theorem p2g_CONVEX_BIS_LE (u v : V3) : Convex ℝ (bisLe u v) := by
  intro x hx y hy a b ha hb hab
  rw [p2g_bis_mem_le] at hx hy ⊢
  rw [← inner_eq_dot (v - u), inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_eq_dot, inner_eq_dot]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : (a + b) * (v ⬝ᵥ v - u ⬝ᵥ u) = v ⬝ᵥ v - u ⬝ᵥ u := by rw [hab, one_mul]
  linarith

private theorem p2g_CLOSED_BIS_LE (u v : V3) : IsClosed (bisLe u v) := by
  rw [p2g_BIS_LE_EQ_HALFSPACE]
  have hc : Continuous fun x : V3 => (v - u) ⬝ᵥ x := by
    simpa [inner_eq_dot] using (continuous_const.inner continuous_id : Continuous fun t : V3 =>
      inner ℝ (v - u) t)
  exact isClosed_le (continuous_const.mul hc) continuous_const

private theorem p2g_CONVEX_BIS (u v : V3) : Convex ℝ (bis u v) := by
  have h : bis u v = bisLe u v ∩ bisLe v u :=
    Set.ext fun _ => ⟨fun h => ⟨h.le, h.symm.le⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
  rw [h]; exact (p2g_CONVEX_BIS_LE u v).inter (p2g_CONVEX_BIS_LE v u)

private theorem p2g_BIS_FACE_OF_BIS_LE (u v : V3) : FaceOf (bis u v) (bisLe u v) := by
  refine ⟨fun _ hx => le_of_eq hx, p2g_CONVEX_BIS u v, fun a b x ha hb hx hseg => ?_⟩
  rw [p2g_bis_mem_le] at ha hb
  dsimp only [bis] at hx ⊢
  simp only [p2g_bis_mem_eq] at hx ⊢
  obtain ⟨t1, t2, ht1, ht2, ht12, hxt⟩ := hseg
  have hxlin : 2 * ((v - u) ⬝ᵥ x) = t1 * (2 * ((v - u) ⬝ᵥ a)) + t2 * (2 * ((v - u) ⬝ᵥ b)) := by
    rw [← hxt, ← inner_eq_dot, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_eq_dot, inner_eq_dot]; ring
  have h1 := mul_le_mul_of_nonneg_left ha ht1.le
  have h2 := mul_le_mul_of_nonneg_left hb ht2.le
  have h3 : (t1 + t2) * (v ⬝ᵥ v - u ⬝ᵥ u) = v ⬝ᵥ v - u ⬝ᵥ u := by rw [ht12, one_mul]
  exact ⟨mul_left_cancel₀ ht1.ne' (by linarith), mul_left_cancel₀ ht2.ne' (by linarith)⟩

/-! ### §2 Voronoi cell kit -/

private theorem p2g_CLOSED_PACKING (V : Set V3) (hV : Packing V) : IsClosed V := by
  refine closure_subset_iff_isClosed.1 fun x hxc => ?_
  by_contra hxV
  obtain ⟨y0, hy0V, hy0d⟩ := Metric.mem_closure_iff.1 hxc 1 one_pos
  have hpos : 0 < dist x y0 := dist_pos.2 fun h => hxV (h ▸ hy0V)
  obtain ⟨z, hzV, hzd⟩ := Metric.mem_closure_iff.1 hxc (min 1 (dist x y0 / 2))
    (lt_min one_pos (half_pos hpos))
  have hzy : y0 = z := hV y0 hy0V z hzV (by
    have := dist_triangle y0 x z; rw [dist_comm y0 x] at this
    linarith [min_le_left (1 : ℝ) (dist x y0 / 2)])
  rw [← hzy] at hzd
  linarith [min_le_right (1 : ℝ) (dist x y0 / 2)]

/-- pack3.hl:613 `CENTER_IN_VORONOI_CELL`. -/
theorem p2g_CENTER_IN_VORONOI_CELL (V : Set V3) (v : V3) :
    v ∈ voronoiClosed V v ∧ v ∈ ({x : V3 | ∀ w ∈ V, w ≠ v → dist x v < dist x w} : Set V3) :=
  ⟨fun _ _ => by rw [dist_self]; exact dist_nonneg,
   fun _ _ hwne => by rw [dist_self]; exact dist_pos.2 (Ne.symm hwne)⟩

private theorem p2g_VORONOI_CLOSED_CONTAINS_BALL (V : Set V3) (v : V3) (hV : Packing V) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball v r ⊆ voronoiClosed V v := by
  by_cases hvV : v ∈ V
  · refine ⟨1, one_pos, fun x hx w hw => ?_⟩
    by_cases hvw : w = v
    · exact hvw ▸ le_refl _
    · have h2 : 2 ≤ dist v w := dist_comm w v ▸ hV.dist_ge_two hw hvV hvw
      have := Metric.mem_ball.1 hx; have := dist_triangle v x w; rw [dist_comm v x] at this
      linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (p2g_CLOSED_PACKING V hV).isOpen_compl v hvV
    refine ⟨ε / 4, by linarith, fun x hx u hu => ?_⟩
    have hge : ε ≤ dist v u := le_of_not_gt fun hlt =>
      hball (Metric.mem_ball.2 (dist_comm v u ▸ hlt)) hu
    have := Metric.mem_ball.1 hx; have := dist_triangle v x u; rw [dist_comm v x] at this
    linarith

/-- pack3.hl:753 `AFF_DIM_VORONOI_CLOSED`. -/
theorem p2g_AFF_DIM_VORONOI_CLOSED (V : Set V3) (v : V3) (hV : Packing V) :
    affDim (voronoiClosed V v) = 3 := by
  obtain ⟨r, hr, hball⟩ := p2g_VORONOI_CLOSED_CONTAINS_BALL V v hV
  have hne : voronoiClosed V v ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨v, hball (Metric.mem_ball_self
    hr)⟩
  have htop : affineSpan ℝ (voronoiClosed V v) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      ⟨v, interior_maximal ((subset_convexHull ℝ _).trans (convexHull_mono hball))
        Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  have hd : vectorSpan ℝ (voronoiClosed V v) = ⊤ := by
    rw [← direction_affineSpan, htop]; exact AffineSubspace.direction_top _ _ _
  rw [affDim_ne_empty hne, hd, finrank_top, finrank_euclideanSpace_fin]; norm_num

private theorem p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE (S : Set V3) (v : V3) :
    voronoiClosed S v = ⋂₀ ((fun w : V3 => bisLe v w) '' S) :=
  Set.ext fun _ => ⟨fun h _ ⟨w, hw, heq⟩ => heq ▸ h w hw, fun h w hw => h _ ⟨w, hw, rfl⟩⟩

/-- pack3.hl:940 `CONVEX_VORONOI_CLOSED`. -/
theorem p2g_CONVEX_VORONOI_CLOSED (S : Set V3) (v : V3) : Convex ℝ (voronoiClosed S v) := by
  rw [p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  exact convex_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CONVEX_BIS_LE v w)

/-- pack3.hl:949 `CLOSED_VORONOI_CLOSED`. -/
theorem p2g_CLOSED_VORONOI_CLOSED (S : Set V3) (v : V3) : IsClosed (voronoiClosed S v) := by
  rw [p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  exact isClosed_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CLOSED_BIS_LE v w)

/-- pack3.hl:1961 `VORONOI_LIST_SING`. -/
theorem p2g_VORONOI_LIST_SING (V : Set V3) (u : V3) : voronoiList V [u] = voronoiClosed V u := by
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_sInter, Finset.mem_coe, List.mem_toFinset,
    List.mem_singleton]
  exact ⟨fun h => h _ ⟨u, rfl, rfl⟩, fun h _ ⟨_, hv, hvt⟩ => hvt ▸ hv ▸ h⟩

private theorem p2g_VORONOI_LIST_INTER_BIS (V : Set V3) (ul : List V3) (v : V3) (h : V3)
    (t : List V3) (hsub : (ul.toFinset : Set V3) ⊆ V) (hv : v ∈ V) (hcons : ul = h :: t) :
    voronoiList V ul ∩ bis h v = voronoiList V (ul ++ [v]) := by
  subst hcons
  have hVh : h ∈ V := hsub (by simp)
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, bis, Set.mem_sInter,
    Finset.mem_coe, List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hxl, hbis⟩ _ ⟨w, hw | hwt | hw, rfl⟩ z hz
    · rw [hw]; exact hxl _ ⟨h, Or.inl rfl, rfl⟩ z hz
    · exact hxl _ ⟨w, Or.inr hwt, rfl⟩ z hz
    · rw [hw, ← hbis]; exact hxl _ ⟨h, Or.inl rfl, rfl⟩ z hz
  · intro hxm
    refine ⟨fun _ ⟨w, hw, hT⟩ => hT ▸ hxm _ ⟨w, hw.imp id Or.inl, rfl⟩, ?_⟩
    exact le_antisymm (hxm _ ⟨h, Or.inl rfl, rfl⟩ v hv)
      (hxm _ ⟨v, Or.inr (Or.inr rfl), rfl⟩ h hVh)

/-- pack3.hl:2380 `CONVEX_VORONOI_LIST`. -/
theorem p2g_CONVEX_VORONOI_LIST (V : Set V3) (ul : List V3) : Convex ℝ (voronoiList V ul) :=
  convex_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CONVEX_VORONOI_CLOSED V w)

/-- pack3.hl:2370 `CLOSED_VORONOI_LIST`. -/
theorem p2g_CLOSED_VORONOI_LIST (V : Set V3) (ul : List V3) : IsClosed (voronoiList V ul) :=
  isClosed_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CLOSED_VORONOI_CLOSED V w)

/-! ### §3 `omegaListN` kit (`pack3.hl:2423/2451/2472`) -/

/-- pack3.hl:2391 `AFF_DIM_VORONOI_LIST`. -/
theorem p2g_AFF_DIM_VORONOI_LIST (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : affDim (voronoiList V ul) = 3 - k := by
  have := hbar.1
  have := (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.2
  omega

/-- HOL `BARV_IMP_VORONOI_LIST_NOT_EMPTY` (`pack3.hl:2451`). -/
theorem p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : voronoiList V ul ≠ ∅ := fun hc => by
  have hdim := p2g_AFF_DIM_VORONOI_LIST V ul k hbar
  rw [hc, affDim_empty] at hdim
  have := p2g_BARV_IMP_K_LE_3 V ul k hbar; omega

/-- HOL `OMEGA_LIST_N_LEMMA` (`pack3.hl:2423`). -/
theorem p2g_OMEGA_LIST_N_LEMMA (V : Set V3) (ul : List V3) (k i : ℕ)
    (h : k + i + 1 ≤ ul.length) :
    omegaListN V ul k = omegaListN V (truncateSimplex (k + i) ul) k := by
  induction k generalizing i with
  | zero =>
    change hdV ul = hdV (truncateSimplex (0 + i) ul)
    rw [Nat.zero_add]; exact (p2g_HD_TRUNCATE_SIMPLEX ul i (by omega)).symm
  | succ k ih =>
    have h2 := ih (i + 1) (by omega)
    rw [show k + (i + 1) = k + 1 + i by omega] at h2
    change closestPoint (voronoiList V (truncateSimplex (k + 1) ul)) (omegaListN V ul k) =
      closestPoint (voronoiList V (truncateSimplex (k + 1) (truncateSimplex (k + 1 + i) ul)))
        (omegaListN V (truncateSimplex (k + 1 + i) ul) k)
    rw [p2g_TRUNCATE_TRUNCATE_SIMPLEX ul (k + 1) (k + 1 + i) (by omega) (by omega), h2]

/-- HOL `OMEGA_LIST_N_IN_VORONOI_LIST` (`pack3.hl:2472`). -/
theorem p2g_OMEGA_LIST_N_IN_VORONOI_LIST (V : Set V3) (ul : List V3) (k i : ℕ)
    (hbar : barV V k ul) (hi : i ≤ k) :
    omegaListN V ul i ∈ voronoiList V (truncateSimplex i ul) := by
  have hbl := hbar.1
  induction i with
  | zero =>
    rw [show omegaListN V ul 0 = hdV ul from rfl, p2g_TRUNCATE_0_EQ_HEAD ul (by omega),
      p2g_VORONOI_LIST_SING]
    exact (p2g_CENTER_IN_VORONOI_CELL V (hdV ul)).1
  | succ n _ =>
    set K := voronoiList V (truncateSimplex (n + 1) ul)
    have hKne : K.Nonempty := Set.ne_empty_iff_nonempty.1
      (p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V _ (n + 1)
        (p2g_TRUNCATE_SIMPLEX_BARV V (n + 1) k ul hbar hi))
    obtain ⟨y, hyK, hynorm⟩ := exists_norm_eq_iInf_of_complete_convex hKne
      (p2g_CLOSED_VORONOI_LIST V _).isComplete (p2g_CONVEX_VORONOI_LIST V _) (omegaListN V ul n)
    have hmin : ∀ z ∈ K, dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z := fun z hz => by
      rw [dist_eq_norm, dist_eq_norm, hynorm]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : K)
    exact (Classical.epsilon_spec
      (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z)
      ⟨y, hyK, hmin⟩).1

/-! ### §4 Voronoi list face chain and canonical halfspace representation -/

private theorem p2g_voronoi_list_eq_inters_bis (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul =
      voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  have hhd_mem : hdV ul ∈ (ul.toFinset : Set V3) := by
    cases ul with
    | nil => simp at h1
    | cons a t => simp [hdV]
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, Set.mem_sInter]
  constructor
  · intro hx
    have hA : x ∈ voronoiClosed V (hdV ul) := hx _ ⟨hdV ul, hhd_mem, rfl⟩
    refine ⟨hA, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact le_antisymm (hA u (hsub hu)) ((hx _ ⟨u, hu, rfl⟩) (hdV ul) (hsub hhd_mem))
  · rintro ⟨hx1, hxI⟩ _ ⟨u, hu, rfl⟩ w hw
    have hC : dist x (hdV ul) = dist x u := hxI _ ⟨u, hu, rfl⟩
    exact hC ▸ hx1 w hw

private theorem p2g_KHEJKCI_GEN (V : Set V3) (k r : ℕ) (ul vl : List V3)
    (hk : barV V k ul) (hr : barV V r vl) (hinit : initialSublist ul vl) :
    FaceOf (voronoiList V vl) (voronoiList V ul) := by
  obtain ⟨h, t, hcons, -⟩ := p2g_BARV_CONS V k ul hk
  obtain ⟨yl, hvle⟩ := hinit
  have hvcons : vl = h :: (t ++ yl) := by rw [hvle, hcons]; rfl
  have hsubU : ((h :: t).toFinset : Set V3) ⊆ V := hcons ▸ p2g_BARV_SUBSET V k ul hk
  have hsubV : ((h :: (t ++ yl)).toFinset : Set V3) ⊆ V := hvcons ▸ p2g_BARV_SUBSET V r vl hr
  rw [hcons, hvcons, p2g_voronoi_list_eq_inters_bis V (h :: t) hsubU (by simp),
    p2g_voronoi_list_eq_inters_bis V (h :: (t ++ yl)) hsubV (by simp)]
  have hsubTT : ((h :: t).toFinset : Set V3) ⊆ ((h :: (t ++ yl)).toFinset : Set V3) := fun u hu =>
    by
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢; tauto
  refine ⟨by rintro x ⟨hx1, hx2⟩; exact ⟨hx1, by rintro _ ⟨u, hu, rfl⟩; exact hx2 _ ⟨u, hsubTT hu,
    rfl⟩⟩,
    (p2g_CONVEX_VORONOI_CLOSED V _).inter (convex_sInter (by
      rintro _ ⟨u, -, rfl⟩
      exact p2g_CONVEX_BIS _ _)),
    ?_⟩
  rintro a b x ⟨ha1, -⟩ ⟨hb1, -⟩ ⟨-, hx2⟩ hseg
  have hstep : ∀ u ∈ ((h :: (t ++ yl)).toFinset : Set V3), a ∈ bis h u ∧ b ∈ bis h u := fun u hu =>
    (p2g_BIS_FACE_OF_BIS_LE h u).2.2 a b x (ha1 u (hsubV hu)) (hb1 u (hsubV hu))
      (hx2 _ ⟨u, hu, rfl⟩) hseg
  exact ⟨⟨ha1, by rintro _ ⟨u, hu, rfl⟩; exact (hstep u hu).1⟩,
    ⟨hb1, by rintro _ ⟨u, hu, rfl⟩; exact (hstep u hu).2⟩⟩

private theorem p2g_MID_POINT_EXISTS (v w : V3) (d : ℝ) (hd1 : 0 ≤ d) (hd2 : d ≤ dist v w) :
    ∃ x : V3, dist v x + dist x w = dist v w ∧ dist v x = d := by
  by_cases hvw : v = w
  · subst hvw; exact ⟨v, by simp [show d = 0 by linarith [dist_self v]]⟩
  have hD : 0 < dist v w := dist_pos.2 hvw
  have hnorm : ‖w - v‖ = dist v w := by rw [← dist_eq_norm, dist_comm]
  set x := v + (d / dist v w) • (w - v)
  have hx1 : dist v x = d := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hd1 hD.le), hnorm, div_mul_cancel₀ _ hD.ne']
  have hx2 : dist x w = dist v w - d := by
    rw [dist_eq_norm, show x - w = (d / dist v w - 1) • (w - v) by dsimp only [x]; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 ((div_le_one hD).2 hd2)), hnorm]
    field_simp; ring
  exact ⟨x, by linarith, hx1⟩

private theorem p2g_KIUMVTC (p : V3) (r : ℝ) (V : Set V3) (hV : Packing V) :
    (V ∩ Metric.ball p r).Finite := by
  have hV' : Packing ((· - p) '' V) := by
    rintro _ ⟨u, huV, rfl⟩ _ ⟨v, hvV, rfl⟩ hlt
    exact congrArg (· - p) (hV u huV v hvV (by simpa [dist_eq_norm] using hlt))
  refine ((hV'.finite_inter_ball r).image (· + p)).subset fun x ⟨hxV, hxb⟩ => ?_
  refine ⟨x - p, ⟨⟨x, hxV, rfl⟩, Metric.mem_ball.2 ?_⟩, sub_add_cancel x p⟩
  simpa [dist_eq_norm] using Metric.mem_ball.1 hxb

/-- pack3.hl:767 `VORONOI_BALL2`. -/
theorem p2g_VORONOI_BALL2 (V : Set V3) (v : V3) (hs : saturated V) :
    voronoiClosed V v ⊆ Metric.ball v 2 := fun x hx =>
  let ⟨y, hy, hxy⟩ := hs x; Metric.mem_ball.2 (lt_of_le_of_lt (hx y hy) hxy)

private theorem p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE (V : Set V3) (v : V3) (hV : Packing V)
    (hs : saturated V) :
    ∃ W : Set V3, W ⊆ V ∧ v ∉ W ∧ W.Finite ∧
      voronoiClosed V v = ⋂₀ ((fun u : V3 => bisLe v u) '' W) := by
  refine ⟨(V ∩ Metric.ball v 4) \ {v}, fun _ hu => hu.1.1, fun h => h.2 rfl,
    (p2g_KIUMVTC v 4 V hV).subset Set.sdiff_subset, Set.ext fun x => ?_⟩
  constructor
  · rintro hx _ ⟨u, hu, rfl⟩; exact hx u hu.1.1
  · intro hx w hw
    by_cases hwv : w = v; · exact hwv ▸ le_refl _
    by_cases hwb : w ∈ Metric.ball v 4; · exact hx _ ⟨w, ⟨⟨hw, hwb⟩, hwv⟩, rfl⟩
    simp only [Metric.mem_ball, not_lt] at hwb
    have hx2 : dist x v ≤ 2 := by
      by_contra hcon; push Not at hcon
      obtain ⟨q, hqx, hqv⟩ := p2g_MID_POINT_EXISTS v x 2 (by norm_num) (by rw [dist_comm]; linarith)
      obtain ⟨p, hpV, hpq⟩ := hs q
      have hpb : dist p v < 4 := by
        have := dist_triangle p q v; rw [dist_comm p q, dist_comm q v] at this; linarith
      have hpv : p ≠ v := fun h0 => by rw [h0, dist_comm] at hpq; linarith
      have hB : dist x v ≤ dist x p := hx _ ⟨p, ⟨⟨hpV, Metric.mem_ball.2 hpb⟩, hpv⟩, rfl⟩
      have := dist_triangle x q p; rw [dist_comm v x, dist_comm q x] at hqx; linarith
    have := dist_triangle w x v; rw [dist_comm w x] at this; linarith

private theorem p2g_polyhedron_bisLe (u v : V3) : polyhedron (bisLe u v) := by
  by_cases huv : u = v
  · rw [huv, show bisLe v v = Set.univ by ext y; simp [bisLe]]; exact POLYHEDRON_UNIV
  rw [p2g_BIS_LE_EQ_HALFSPACE]
  have hset : {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} =
      {x : V3 | ((2 : ℝ) • (v - u)) ⬝ᵥ x ≤ v ⬝ᵥ v - u ⬝ᵥ u} :=
    Set.ext fun x => by simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct,
      smul_eq_mul]
  rw [hset]
  exact POLYHEDRON_HALFSPACE_LE (fun h0 => huv (sub_eq_zero.1
    ((smul_eq_zero.1 h0).resolve_left (by norm_num))).symm) _

private theorem p2g_minimal_inters_aux {α : Type*} (s t : Set α) (f : Set (Set α))
    (hf : f.Finite) (hs : s = t ∩ ⋂₀ f) :
    ∃ g ⊆ f, s = t ∩ ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ t ∩ ⋂₀ g' := by
  classical
  set A : Set (Set (Set α)) := {g | g ⊆ f ∧ s = t ∩ ⋂₀ g}
  obtain ⟨g, hgA, hmin⟩ := Set.exists_min_image A (fun g => Nat.card g)
    (hf.powerset.subset fun _ hg => hg.1) ⟨f, Subset.rfl, hs⟩
  refine ⟨g, hgA.1, hgA.2, fun g' hg' => Set.ssubset_iff_subset_ne.2
    ⟨hgA.2 ▸ fun _ ⟨hx1, hx2⟩ => ⟨hx1, fun T hT => hx2 T (hg'.1 hT)⟩, fun heq => ?_⟩⟩
  exact absurd (hmin g' ⟨hg'.1.trans hgA.1, heq⟩) (not_le.2 ((hf.subset hgA.1).card_lt_card hg'))

private theorem p2g_VORONOI_LIST_BIS_LE (V : Set V3) (h : V3) (t : List V3)
    (hsub : ((h :: t).toFinset : Set V3) ⊆ V) :
    voronoiList V (h :: t) = voronoiClosed V h ∩ ⋂₀ ((fun u : V3 => bisLe u h) '' (t.toFinset : Set
      V3)) := by
  have hVh : h ∈ V := hsub (by simp)
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, Set.mem_sInter, Set.mem_image,
    Finset.mem_coe, List.mem_toFinset, List.mem_cons]
  constructor
  · intro hx
    refine ⟨hx _ ⟨h, Or.inl rfl, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩; exact hx _ ⟨u, Or.inr hu, rfl⟩ h hVh
  · rintro ⟨hcell, hu⟩ _ ⟨v, rfl | hv, rfl⟩
    · exact hcell
    · exact fun w hw => le_trans (hu _ ⟨v, hv, rfl⟩) (hcell w hw)

private theorem p2g_VORONOI_BARV_CANONICAL (V : Set V3) (k : ℕ) (ul : List V3)
    (hP : Packing V) (hs : saturated V) (hk : barV V k ul) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ hdV ul ∧ (a = bisLe v (hdV ul) ∨ a = bisLe (hdV ul) v)) ∧
      ∀ K' ⊂ K, voronoiList V ul ⊂
        (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K' := by
  obtain ⟨h, t, hcons, -⟩ := p2g_BARV_CONS V k ul hk
  have hsub : ((h :: t).toFinset : Set V3) ⊆ V := hcons ▸ p2g_BARV_SUBSET V k ul hk
  rw [hcons]; change ∃ K : Set (Set V3), K.Finite ∧ voronoiList V (h :: t) = _ ∧
    (∀ a ∈ K, ∃ v ∈ V, v ≠ h ∧ (a = bisLe v h ∨ a = bisLe h v)) ∧ _
  obtain ⟨W, hWV, -, hWfin, hWeq⟩ := p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V h hP hs
  have huniv : ∀ z : V3, bisLe z z = Set.univ := fun z => by ext; simp [bisLe]
  set K₀ : Set (Set V3) := (fun u => bisLe h u) '' W ∪ (fun u => bisLe u h) '' (t.toFinset : Set V3)
  have hK₀fin : (K₀ \ {Set.univ}).Finite :=
    ((hWfin.image _).union ((Finset.finite_toSet t.toFinset).image _)).subset Set.sdiff_subset
  have hInterU : ⋂₀ (K₀ \ {Set.univ}) = ⋂₀ K₀ := Set.ext fun _ =>
    ⟨fun h S hS => if hU : S = Set.univ then hU.symm ▸ trivial else h S ⟨hS, hU⟩,
     fun h S ⟨hS, _⟩ => h S hS⟩
  have heqK : voronoiList V (h :: t) =
      (affineSpan ℝ (voronoiList V (h :: t)) : Set V3) ∩ ⋂₀ (K₀ \ {Set.univ}) := by
    rw [hInterU, Set.sInter_union, ← hWeq, ← p2g_VORONOI_LIST_BIS_LE V h t hsub]
    exact (Set.inter_eq_self_of_subset_right (subset_affineSpan ℝ _)).symm
  obtain ⟨g, hg₀, hgeq, hgmin⟩ := p2g_minimal_inters_aux _ _ _ hK₀fin heqK
  refine ⟨g, hK₀fin.subset hg₀, hgeq, fun a ha => ?_, hgmin⟩
  obtain ⟨⟨u, huW, rfl⟩ | ⟨u, hut, rfl⟩, haU⟩ := hg₀ ha
  · exact ⟨u, hWV huW, fun h0 => haU (h0 ▸ huniv h), Or.inr rfl⟩
  · exact ⟨u, hsub (by simp only [Finset.mem_coe, List.mem_toFinset] at hut ⊢; exact
    List.mem_cons_of_mem h hut),
      fun h0 => haU (h0 ▸ huniv h), Or.inl rfl⟩

private theorem p2g_initial_sublist_prefix {w u z : List V3}
    (h1 : initialSublist w z) (h2 : initialSublist u z) (hlen : w.length ≤ u.length) :
    initialSublist w u := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.1 (ht1.symm.trans ht2) with ⟨t, hw, -⟩ | ⟨t, hu, -⟩
  · exact ⟨t, hw⟩
  · rw [hu, List.length_append] at hlen
    have ht0 : t = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by rw [hu, ht0, List.append_nil, List.append_nil]⟩

private theorem p2g_HALFSPACE_EQ (a : V3) (b : ℝ) (c : V3) (d : ℝ) :
    {x : V3 | a ⬝ᵥ x ≤ b} = {x : V3 | c ⬝ᵥ x ≤ d} ↔
      (∃ t : ℝ, c = t • a ∧ d = t * b ∧ 0 < t) ∨
        (a = 0 ∧ c = 0 ∧ ((0 ≤ b ∧ 0 ≤ d) ∨ (b < 0 ∧ d < 0))) := by
  have hzdot : ∀ x : V3, (0 : V3) ⬝ᵥ x = 0 := fun _ => zero_dotProduct _
  have hdotself : ∀ y : V3, y ⬝ᵥ y = 0 → y = 0 := fun y h =>
    WithLp.ofLp_injective 2 (by simpa using dotProduct_self_eq_zero.1 h)
  have hsmulL : ∀ (r : ℝ) (y z : V3), ((r • y : V3) : V3) ⬝ᵥ z = r * (y ⬝ᵥ z) := fun r _ _ =>
    smul_dotProduct r _ _
  have hsmulR : ∀ (r : ℝ) (y z : V3), y ⬝ᵥ ((r • z : V3) : V3) = r * (y ⬝ᵥ z) := fun r _ _ =>
    dotProduct_smul r _ _
  have haddR : ∀ y z w : V3, y ⬝ᵥ ((z + w : V3) : V3) = y ⬝ᵥ z + y ⬝ᵥ w := fun _ _ _ =>
    dotProduct_add _ _ _
  constructor
  · intro heq
    have hiff : ∀ x : V3, a ⬝ᵥ x ≤ b ↔ c ⬝ᵥ x ≤ d := fun x => by
      simpa only [Set.mem_ofPred_eq] using Set.ext_iff.1 heq x
    by_cases ha : a = 0
    · subst ha
      by_cases hc : c = 0
      · subst hc
        have hz : 0 ≤ b ↔ 0 ≤ d := by simpa [hzdot] using hiff 0
        refine Or.inr ⟨rfl, rfl, ?_⟩
        by_cases hb : 0 ≤ b
        · exact Or.inl ⟨hb, hz.1 hb⟩
        · exact Or.inr ⟨lt_of_not_ge hb, lt_of_not_ge (fun hd => hb (hz.2 hd))⟩
      · exfalso
        have hcc : c ⬝ᵥ c ≠ 0 := fun h0 => hc (hdotself c h0)
        by_cases hb : 0 ≤ b
        · have h1 := (hiff (((d + 1) / (c ⬝ᵥ c)) • c)).1 (by rw [hzdot]; exact hb)
          rw [hsmulR, div_mul_cancel₀ _ hcc] at h1; linarith
        · have h1 := (hiff ((d / (c ⬝ᵥ c)) • c)).2 (by rw [hsmulR, div_mul_cancel₀ _ hcc])
          rw [hzdot] at h1; exact hb h1
    · have haa : a ⬝ᵥ a ≠ 0 := fun h0 => ha (hdotself a h0)
      have hge0 : 0 ≤ a ⬝ᵥ a := by rw [← inner_eq_dot, real_inner_self_eq_norm_sq]; positivity
      have key : ∀ u : ℝ, u * ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c)) ≤
          d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c) := fun u => by
        set w := (b - u * (a ⬝ᵥ c)) / (a ⬝ᵥ a)
        have hwaa : w * (a ⬝ᵥ a) = b - u * (a ⬝ᵥ c) := div_mul_cancel₀ _ haa
        have hcx : c ⬝ᵥ ((w • a + u • c : V3) : V3) ≤ d := (hiff (w • a + u • c)).1 (by
          rw [haddR, hsmulR, hsmulR, hwaa]; linarith)
        rw [haddR, hsmulR, hsmulR, dotProduct_comm c.ofLp a.ofLp] at hcx
        have h3 := mul_le_mul_of_nonneg_right hcx hge0
        have e1 : w * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (b - u * (a ⬝ᵥ c)) * (a ⬝ᵥ c) := by rw [← hwaa]; ring
        nlinarith
      have hCauchy : (a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c) = 0 := by
        by_contra hne
        have := key ((d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c) + 1) / ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ
          c)))
        rw [div_mul_cancel₀ _ hne] at this; linarith
      set s := (a ⬝ᵥ c) / (a ⬝ᵥ a)
      have hSab : s * (a ⬝ᵥ a) = a ⬝ᵥ c := div_mul_cancel₀ _ haa
      have hcc' : c ⬝ᵥ c = s * (a ⬝ᵥ c) := mul_right_cancel₀ haa (by
        have : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by rw [← hSab]; ring
        linarith)
      have hceq : c = s • a := sub_eq_zero.1 (hdotself _ (by
        rw [← inner_eq_dot, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          inner_eq_dot, inner_eq_dot, inner_eq_dot, inner_eq_dot,
          dotProduct_comm c.ofLp a.ofLp, hcc', hSab]; ring))
      have htest : ∀ r : ℝ, a ⬝ᵥ (((r / (a ⬝ᵥ a)) • a : V3) : V3) = r := fun r => by
        rw [hsmulR, div_mul_cancel₀ _ haa]
      have htestC : ∀ r : ℝ, c ⬝ᵥ (((r / (a ⬝ᵥ a)) • a : V3) : V3) = s * r := fun r => by
        rw [hceq, hsmulL, htest]
      have hs0 : s ≠ 0 := fun h0 => by
        have h1 := (hiff (((b - 1) / (a ⬝ᵥ a)) • a)).1 (by rw [htest]; linarith)
        have h2 := (hiff (((b + 1) / (a ⬝ᵥ a)) • a)).2 (by rw [htestC, h0, zero_mul] at h1 ⊢; exact
          h1)
        rw [htest] at h2; linarith
      have h1 : s * b ≤ d := by
        have := (hiff ((b / (a ⬝ᵥ a)) • a)).1 (by rw [htest]); rwa [htestC] at this
      have h4 : d / s ≤ b := by
        have := (hiff (((d / s) / (a ⬝ᵥ a)) • a)).2 (by rw [htestC, mul_div_cancel₀ _ hs0])
        rwa [htest] at this
      have hpos : 0 < s := lt_of_le_of_ne (le_of_not_gt fun hsneg => by
        have := (hiff (((b + 1) / (a ⬝ᵥ a)) • a)).2 (by rw [htestC]; nlinarith)
        rw [htest] at this; linarith) (Ne.symm hs0)
      exact Or.inl ⟨s, hceq, le_antisymm ((div_le_iff₀' hpos).1 h4) h1, hpos⟩
  · rintro (⟨t, rfl, rfl, ht⟩ | ⟨rfl, rfl, hsign⟩)
    · exact Set.ext fun x => by simp only [Set.mem_ofPred_eq, hsmulL, mul_le_mul_iff_of_pos_left ht]
    · exact Set.ext fun x => by
        simp only [Set.mem_ofPred_eq, hzdot]
        rcases hsign with ⟨hb, hd⟩ | ⟨hb, hd⟩
        · exact ⟨fun _ => hd, fun _ => hb⟩
        · exact iff_of_false (not_le.2 hb) (not_le.2 hd)

private theorem p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a v w : V3) (b : ℝ) (ha : a ≠ 0)
    (h : {x : V3 | a ⬝ᵥ x ≤ b} = bisLe v w) : {x : V3 | a ⬝ᵥ x = b} = bis v w := by
  have h2 : {x : V3 | a ⬝ᵥ x ≤ b} = {y : V3 | ((2 : ℝ) • (w - v)) ⬝ᵥ y ≤ w ⬝ᵥ w - v ⬝ᵥ v} := by
    rw [h, p2g_BIS_LE_EQ_HALFSPACE]
    exact Set.ext fun _ => by simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct,
      smul_eq_mul]
  rcases (p2g_HALFSPACE_EQ a b _ _).1 h2 with ⟨t, ht1, ht2, ht3⟩ | hcase
  · rw [p2g_BIS_EQ_HYPERPLANE v w]
    refine Set.ext fun y => ?_
    have e1 : 2 * ((w - v) ⬝ᵥ y) = t * (a ⬝ᵥ y) := by
      have : ((2 : ℝ) • (w - v)) ⬝ᵥ y = t * (a ⬝ᵥ y) := by
        rw [ht1, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
      simpa [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul] using this
    simp only [Set.mem_ofPred_eq, e1, ht2, mul_eq_mul_left_iff, ht3.ne', or_false]
  · exact absurd hcase.1 ha

private theorem p2g_FACET_OF_POLYHEDRON_EXPLICIT_BIS (V : Set V3) (K : Set (Set V3)) (s : Set V3)
    (u : V3) (h1 : K.Finite) (h2 : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ K)
    (h3 : ∀ a ∈ K, ∃ v ∈ V, v ≠ u ∧ (a = bisLe v u ∨ a = bisLe u v))
    (h4 : ∀ K' ⊂ K, s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ K') (c : Set V3) :
    FacetOf c s ↔ ∃ v ∈ V, (bisLe v u ∈ K ∨ bisLe u v ∈ K) ∧ c = s ∩ bis u v := by
  classical
  have hbisRep : ∀ p q : V3, p ≠ q →
      ((2 : ℝ) • (q - p) ≠ 0 ∧ bisLe p q = {x : V3 | ((2 : ℝ) • (q - p)) ⬝ᵥ x ≤ q ⬝ᵥ q - p ⬝ᵥ p}) :=
    fun p q hpq =>
      ⟨fun hc => hpq (sub_eq_zero.1 ((smul_eq_zero.1 hc).resolve_left (by norm_num))).symm,
       (p2g_BIS_LE_EQ_HALFSPACE p q).trans (Set.ext fun _ => by
         simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul])⟩
  have hsk : ∀ h : Set V3, ∃ a : V3, ∃ b : ℝ, h ∈ K → a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b} := fun h =>
    by
    by_cases hK : h ∈ K
    · obtain ⟨v, -, hvu, rfl | rfl⟩ := h3 h hK
      · exact ⟨_, _, fun _ => hbisRep v u hvu⟩
      · exact ⟨_, _, fun _ => hbisRep u v hvu.symm⟩
    · exact ⟨0, 0, fun hm => absurd hm hK⟩
  choose a b hab using hsk
  rw [FACET_OF_POLYHEDRON_EXPLICIT (s := s) (F := K) a b h1 h2 hab h4 c]
  have hbisSym : ∀ p q : V3, bis p q = bis q p := fun _ _ => Set.ext fun _ => eq_comm
  constructor
  · rintro ⟨h, hK, rfl⟩
    obtain ⟨v, hvV, -, rfl | rfl⟩ := h3 h hK
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _
      hK).2.symm
      exact ⟨v, hvV, Or.inl hK, by rw [hp, hbisSym]⟩
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _
      hK).2.symm
      exact ⟨v, hvV, Or.inr hK, by rw [hp]⟩
  · rintro ⟨v, -, hK | hK, rfl⟩
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _
      hK).2.symm
      exact ⟨bisLe v u, hK, by rw [hp, hbisSym]⟩
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _
      hK).2.symm
      exact ⟨bisLe u v, hK, by rw [hp]⟩

/-- Rogers.hl:523 `IDBEZAL`. -/
theorem p2g_IDBEZAL (V : Set V3) (ul : List V3) (k : ℕ) (F : Set V3)
    (hs : saturated V) (hP : Packing V) (hbar : barV V k ul) (h3 : k < 3) :
    FacetOf F (voronoiList V ul) ↔
      ∃ vl : List V3, F = voronoiList V vl ∧ barV V (k + 1) vl ∧
        truncateSimplex k vl = ul := by
  constructor
  · intro hF
    obtain ⟨h, t, hcons, hhd⟩ := p2g_BARV_CONS V k ul hbar
    have hsub : (ul.toFinset : Set V3) ⊆ V := p2g_BARV_SUBSET V k ul hbar
    obtain ⟨K, hKfin, hKeq, hKprop, hKmin⟩ := p2g_VORONOI_BARV_CANONICAL V k ul hP hs hbar
    obtain ⟨v, hvV, -, hFv⟩ :=
      (p2g_FACET_OF_POLYHEDRON_EXPLICIT_BIS V K _ (hdV ul) hKfin hKeq hKprop hKmin F).1 hF
    have hFext : voronoiList V (ul ++ [v]) = F := by
      rw [← p2g_VORONOI_LIST_INTER_BIS V ul v (hdV ul) t hsub hvV (hhd ▸ hcons), hFv]
    refine ⟨ul ++ [v], hFext.symm, ⟨by simp [hbar.1], ?_⟩,
      ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul (ul ++ [v])).2 ⟨⟨[v], rfl⟩, hbar.1⟩).1⟩
    rintro w ⟨hwinit, hwpos⟩
    by_cases hlen : w.length ≤ k + 1
    · exact hbar.2 w ⟨p2g_initial_sublist_prefix hwinit ⟨[v], rfl⟩ (by rw [hbar.1]; exact hlen),
      hwpos⟩
    · have hwle := p2g_INITIAL_SUBLIST_LENGTH_LE hwinit
      have hlen4 : (ul ++ [v]).length = k + 2 := by simp [hbar.1]
      have hwEq : w = ul ++ [v] :=
        p2g_INITIAL_SUBLIST_UNIQUE hwinit (p2g_INITIAL_SUBLIST_REFL _) (by omega) rfl
      subst hwEq
      refine ⟨by omega, fun z hz => by
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hsub (by simp [hz])
          · exact hvV, ?_⟩
      have := hF.2.2; rw [p2g_AFF_DIM_VORONOI_LIST V ul k hbar] at this
      rw [hFext, hlen4]; omega
  · rintro ⟨vl, rfl, hbarvl, hts⟩
    obtain ⟨hinit, -⟩ := (p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul vl).1
      ⟨hts, by have := hbarvl.1; omega⟩
    exact ⟨p2g_KHEJKCI_GEN V k (k + 1) ul vl hbar hbarvl hinit,
      p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl (k + 1) hbarvl,
      by rw [p2g_AFF_DIM_VORONOI_LIST V vl (k + 1) hbarvl,
           p2g_AFF_DIM_VORONOI_LIST V ul k hbar]; omega⟩

/-- pack3.hl:2297 `POLYHEDRON_VORONOI_LIST`. -/
theorem p2g_POLYHEDRON_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : (ul.toFinset : Set V3) ⊆ V) : polyhedron (voronoiList V ul) := by
  rcases ul with _ | ⟨h, t⟩
  · rw [show voronoiList V [] = Set.univ by ext; simp [voronoiList, voronoiSet]]
    exact POLYHEDRON_UNIV
  · obtain ⟨W, -, -, hWfin, hWeq⟩ := p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V h hV hs
    rw [p2g_VORONOI_LIST_BIS_LE V h t hsub, hWeq]
    exact POLYHEDRON_INTER
      (POLYHEDRON_INTERS (hWfin.image _) (by rintro _ ⟨u, -, rfl⟩; exact p2g_polyhedron_bisLe h u))
      (POLYHEDRON_INTERS ((Finset.finite_toSet t.toFinset).image _) (by
        rintro _ ⟨u, -, rfl⟩
        exact p2g_polyhedron_bisLe u h))

end Kepler.Text
end

/-! ### Section: `OmegaList` -/
section
/-!
# Voronoi Lists, Bisector Halfspaces, and `omega_list` Calculus (`pack3.hl`)

Port of Flyspeck `packing/pack3.hl` and `sphere.hl` support lemmas:
* Discreteness, finiteness, and covering of closed Voronoi cells (`KIUMVTC`, `TIWWFYQ`,
`VORONOI_BALL2`).
* Bisector hyperplanes, affine-hull intersections, and `barV` monotonicity.
* `truncateSimplex`, `omegaListN`, and `omegaList` properties, including polytopality of
`voronoiList`.
-/

namespace Kepler.Text

open Kepler.Geom Set

/-! ## Definitions and Bridges -/

/-- HOL `discrete` (pack3.hl:49). -/
def discrete (S : Set V3) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ x y : V3, x ∈ S → y ∈ S → dist x y < e → x = y

/-- HOL `voronoi_open` (sphere.hl:304). -/
def voronoiOpen (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

/-- HOL `projection` (vectors.ml): `v - ((v dot d) / (d dot d)) % d`. -/
noncomputable def projection (v d : V3) : V3 := v - ((v ⬝ᵥ d) / (d ⬝ᵥ d)) • d

theorem packing_lt (V : Set V3) :
    Packing V ↔ ∀ u v : V3, u ∈ V → v ∈ V → dist u v < 2 → u = v :=
  ⟨fun h u v hu hv => h u hu v hv, fun h u hu v hv => h u v hu hv⟩

theorem BIS_SYM (p q : V3) : bis p q = bis q p := Set.ext fun _ => eq_comm

/-! ## Auxiliary general lemmas (pack3.hl:45-381) -/

theorem LENGTH_IMP_CONS (l : List V3) (h : 1 ≤ l.length) :
    ∃ (hd : V3) (tl : List V3), l = hd :: tl := by
  rcases l with _ | ⟨a, t⟩; · simp at h
  exact ⟨a, t, rfl⟩

theorem LENGTH_1_LEMMA (ul : List V3) (h : ul.length = 1) : ul = [hdV ul] := by
  rcases ul with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [hdV] at h ⊢

theorem CONTAINS_BALL_AFFINE_HULL (s : Set V3) (x : V3) (r : ℝ) (hr : 0 < r)
    (h : Metric.ball x r ⊆ s) : affineSpan ℝ s = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior
    ⟨x, (interior_maximal ((subset_convexHull ℝ (Metric.ball x r)).trans (convexHull_mono h))
      Metric.isOpen_ball) (Metric.mem_ball_self hr)⟩

private lemma mem_convexHull_fintype {s : Set V3} [Fintype ↥s] {y : V3}
    (hy : y ∈ convexHull ℝ s) :
    ∃ w : ↥s → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • (i : V3) = y := by
  have hy' : y ∈ convexHull ℝ (Set.range ((↑) : ↥s → V3)) := by simpa using hy
  rw [convexHull_range_eq_exists_affineCombination] at hy'
  obtain ⟨F, w, hw0, hw1, hwF⟩ := hy'
  refine ⟨fun i => if i ∈ F then w i else 0, ?_,
    by simpa [Finset.sum_ite_mem] using hw1, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hw0 i hi
    · rfl
  rw [← hwF, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  simp [ite_smul, Finset.sum_ite_mem]

private lemma mem_extremePoints_of_affineIndependent {s : Set V3}
    (hs : ¬ affineDependent s) {x : V3} (hx : x ∈ s) :
    x ∈ (convexHull ℝ s).extremePoints ℝ := by
  classical
  have hfinite : Finite ↥s := (finite_vectorSpan_iff_finite ℝ (not_not.mp hs)).mp inferInstance
  let := Fintype.ofFinite ↥s
  refine ⟨subset_convexHull ℝ s hx, fun a ha b hb ⟨t, u, ht, hu, htu, hcomb⟩ => ?_⟩
  obtain ⟨wa, hwa0, hwa1, hwa⟩ := mem_convexHull_fintype ha
  obtain ⟨wb, hwb0, hwb1, hwb⟩ := mem_convexHull_fintype hb
  set ix : ↥s := ⟨x, hx⟩
  set W : ↥s → ℝ := fun i => t * wa i + u * wb i
  set W0 : ↥s → ℝ := fun i => if i = ix then 1 else 0
  have hW1 : ∑ i, W i = 1 := by
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hwa1, hwb1]; linarith
  have hW01 : ∑ i, W0 i = 1 := by simp [W0]
  have hWeq : ∑ i, W i • (i : V3) = ∑ i, W0 i • (i : V3) := by
    calc ∑ i, W i • (i : V3)
        = t • ∑ i, wa i • (i : V3) + u • ∑ i, wb i • (i : V3) := by
          simp only [W, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
      _ = x := by rw [hwa, hwb, hcomb]
      _ = ∑ i, W0 i • (i : V3) := by simp [W0, ix]
  have huniq := ((not_not.mp hs).affineCombination_eq_iff_eq (s := Finset.univ) hW1 hW01).1
    (by rw [Finset.affineCombination_eq_linear_combination _ _ _ hW1,
            Finset.affineCombination_eq_linear_combination _ _ _ hW01]; exact hWeq)
  have hzero : ∀ j ≠ ix, wa j = 0 ∧ wb j = 0 := fun j hj => by
    have h0 : t * wa j + u * wb j = 0 := by simpa [W, W0, hj] using huniq j (Finset.mem_univ j)
    have := hwa0 j; have := hwb0 j; exact ⟨by nlinarith, by nlinarith⟩
  have hpt : ∀ (w : ↥s → ℝ), (∑ i, w i = 1) → (∀ j ≠ ix, w j = 0) → ∑ i, w i • (i : V3) = x := by
    intro w hw1 hwz
    have h1 : w ix = 1 := by rw [← hw1, Finset.sum_eq_single ix (fun j _ hj => hwz j hj) (by simp)]
    rw [Finset.sum_eq_single ix (fun j _ hj => by simp [hwz j hj]) (by simp), h1, one_smul]
  have hax : a = x := by rw [← hwa, hpt wa hwa1 fun j hj => (hzero j hj).1]
  have hbx : b = x := by rw [← hwb, hpt wb hwb1 fun j hj => (hzero j hj).2]
  grind

theorem CONVEX_HULL_EQ_EQ_SET_EQ (s t : Set V3) (hs : ¬ affineDependent s)
    (ht : ¬ affineDependent t) : (convexHull ℝ s = convexHull ℝ t ↔ s = t) := by
  refine ⟨fun hconv => Set.Subset.antisymm ?_ ?_, fun h => by rw [h]⟩
  · exact fun x hx => extremePoints_convexHull_subset (hconv ▸
    mem_extremePoints_of_affineIndependent hs hx)
  · exact fun x hx => extremePoints_convexHull_subset (hconv.symm ▸
    mem_extremePoints_of_affineIndependent ht hx)

theorem INTERS_UNIV {α : Type*} (f : Set (Set α)) : ⋂₀ f = ⋂₀ (f \ {Set.univ}) := by
  ext x; simp only [Set.mem_sInter, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun h t ht => h t ht.1, fun h t ht => ?_⟩
  by_cases hU : t = Set.univ; · exact hU ▸ Set.mem_univ x
  exact h t ⟨ht, hU⟩

theorem INTERS_INTER_INTERS {α : Type*} (f g : Set (Set α)) :
    ⋂₀ f ∩ ⋂₀ g = ⋂₀ (f ∪ g) := (Set.sInter_union f g).symm

/-! ## Bisector halfspaces (pack3.hl:385-431) -/

private lemma norm_sub_sq_sub (u v x : V3) :
    ‖x - u‖ ^ 2 - ‖x - v‖ ^ 2 = 2 * ((v - u) ⬝ᵥ x) - (v ⬝ᵥ v - u ⬝ᵥ u) := by
  have h1 := norm_sub_sq_real x u; have h2 := norm_sub_sq_real x v
  rw [← inner_eq_dot (v - u) x, inner_sub_left, ← inner_eq_dot v v, ← inner_eq_dot u u,
    real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq u,
    real_inner_comm x v, real_inner_comm x u]; linarith

theorem BIS_EQ_HYPERPLANE (u v : V3) :
    bis u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u} := by
  ext x; have h := norm_sub_sq_sub u v x
  simp only [bis, Set.mem_ofPred_eq, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro <;> linarith

theorem BIS_LE_EQ_HALFSPACE (u v : V3) :
    bisLe u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} := by
  ext x; have h := norm_sub_sq_sub u v x
  simp only [bisLe, Set.mem_ofPred_eq, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro <;> linarith

theorem CONVEX_BIS_LE (u v : V3) : Convex ℝ (bisLe u v) := by
  rw [BIS_LE_EQ_HALFSPACE]; intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [← inner_eq_dot (v - u), inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_eq_dot, inner_eq_dot, show 2 * (a * ((v - u) ⬝ᵥ x) + b * ((v - u) ⬝ᵥ y)) =
      a * (2 * ((v - u) ⬝ᵥ x)) + b * (2 * ((v - u) ⬝ᵥ y)) by ring]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * (v ⬝ᵥ v - u ⬝ᵥ u) + b * (v ⬝ᵥ v - u ⬝ᵥ u) = v ⬝ᵥ v - u ⬝ᵥ u by rw [← add_mul, hab,
      one_mul]]

theorem CLOSED_BIS_LE (u v : V3) : IsClosed (bisLe u v) := by
  rw [BIS_LE_EQ_HALFSPACE]
  have hc : Continuous fun x : V3 => (v - u) ⬝ᵥ x := by
    simpa [inner_eq_dot] using (continuous_const.inner continuous_id : Continuous fun t : V3 =>
      inner ℝ (v - u) t)
  exact isClosed_le (continuous_const.mul hc) continuous_const

theorem CONVEX_BIS (u v : V3) : Convex ℝ (bis u v) := by
  have h : bis u v = bisLe u v ∩ bisLe v u :=
    Set.ext fun _ => ⟨fun h => ⟨h.le, h.symm.le⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
  rw [h]; exact (CONVEX_BIS_LE u v).inter (CONVEX_BIS_LE v u)

theorem AFFINE_BIS (a b : V3) : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = bis a b := by
  refine ⟨AffineSubspace.mk' ((2⁻¹ : ℝ) • (a + b))
    (LinearMap.ker (innerSL ℝ (b - a) : V3 →ₗ[ℝ] ℝ)), ?_⟩
  rw [BIS_EQ_HYPERPLANE]; ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change inner ℝ (b - a) (x - (2⁻¹ : ℝ) • (a + b)) = 0 ↔ _
  simp only [inner_sub_right, real_inner_smul_right, Set.mem_ofPred_eq, ← inner_eq_dot]
  have hE : inner ℝ (b - a) (a + b) = inner ℝ b b - inner ℝ a a := by
    rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm b a]; ring
  rw [hE]; constructor <;> intro <;> linarith

theorem AFFINE_HULL_INTERS_BIS (p : V3) (s : Set V3) :
    affineSpan ℝ (⋂₀ {bis p u | u ∈ s}) = ⋂₀ {bis p u | u ∈ s} := by
  choose Kf hKf using fun u : s => AFFINE_BIS p u
  have hcarrier : ⋂₀ {bis p u | u ∈ s} = ((sInf (Set.range Kf) : AffineSubspace ℝ V3) : Set V3) :=
    by
    ext x; rw [Set.mem_sInter, SetLike.mem_coe, AffineSubspace.mem_sInf_iff]
    refine ⟨fun hx K' hK' => ?_, fun hx T ⟨u, hu, hT⟩ => hT ▸ hKf ⟨u, hu⟩ ▸ hx _ ⟨⟨u, hu⟩, rfl⟩⟩
    obtain ⟨u, rfl⟩ := Set.mem_range.1 hK'; rw [← SetLike.mem_coe, hKf u]; exact hx _ ⟨u.val,
        u.property,
      rfl⟩
  rw [hcarrier, AffineSubspace.affineSpan_coe]

theorem MID_POINT_EXISTS (v w : V3) (d : ℝ) (hd1 : 0 ≤ d) (hd2 : d ≤ dist v w) :
    ∃ x : V3, dist v x + dist x w = dist v w ∧ dist v x = d := by
  rcases eq_or_ne v w with rfl | hvw
  · simp only [dist_self] at hd2 ⊢; exact ⟨v, by simp, by simp; linarith⟩
  have hD : 0 < dist v w := dist_pos.2 hvw
  have hnorm : ‖w - v‖ = dist v w := by rw [← dist_eq_norm, dist_comm]
  set t := d / dist v w
  have ht0 : 0 ≤ t := div_nonneg hd1 hD.le
  have ht1 : t ≤ 1 := (div_le_one hD).2 hd2
  have htd : t * dist v w = d := div_mul_cancel₀ d hD.ne'
  have h1 : dist v (v + t • (w - v)) = d := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      ht0, hnorm, htd]
  have h2 : dist (v + t • (w - v)) w = dist v w - d := by
    rw [dist_eq_norm, show v + t • (w - v) - w = (t - 1) • (w - v) by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), hnorm]; linarith
  exact ⟨v + t • (w - v), by linarith, h1⟩

/-! ## Discreteness, KIUMVTC, TIWWFYQ (pack3.hl:464-613) -/

theorem CLOSED_DISCRETE (A : Set V3) (hA : discrete A) : IsClosed A := by
  obtain ⟨e, he, hsep⟩ := hA
  refine closure_subset_iff_isClosed.1 fun x hxc => by_contra fun hxA => ?_
  obtain ⟨y0, hy0A, hy0d⟩ := Metric.mem_closure_iff.1 hxc (e / 2) (by linarith)
  have hpos : 0 < dist x y0 := dist_pos.2 fun h => hxA (h ▸ hy0A)
  obtain ⟨z, hzA, hzd⟩ := Metric.mem_closure_iff.1 hxc (min (e / 2) (dist x y0)) (lt_min (by
    linarith) hpos)
  have hzy : y0 = z := hsep y0 z hy0A hzA (by
    have := dist_triangle y0 x z; rw [dist_comm y0 x] at this; linarith [min_le_left (e / 2) (dist x
      y0)])
  subst hzy; linarith [min_le_right (e / 2) (dist x y0)]

theorem PACKING_IMP_DISCRETE (V : Set V3) (hV : Packing V) : discrete V :=
  ⟨2, two_pos, fun x y hx hy => hV x hx y hy⟩

theorem KIUMVTC (p : V3) (r : ℝ) (V : Set V3) (hV : Packing V) :
    (V ∩ Metric.ball p r).Finite := by
  have hV' : Packing ((· - p) '' V) := fun _ ⟨u, hu, hu'⟩ _ ⟨v, hv, hv'⟩ hlt =>
    hu' ▸ hv' ▸ congrArg (· - p) (hV u hu v hv (by simpa [dist_eq_norm, ← hu', ← hv'] using hlt))
  refine ((hV'.finite_inter_ball r).image (· + p)).subset fun x ⟨hxV, hxb⟩ =>
    ⟨x - p, ⟨⟨x, hxV, rfl⟩, Metric.mem_ball.2 (by simpa [dist_eq_norm, Metric.mem_ball] using hxb)⟩,
      by simp⟩

theorem TIWWFYQ (V : Set V3) (p : V3) (hV : Packing V) (hs : saturated V) :
    ∃ v ∈ V, p ∈ voronoiClosed V v := by
  obtain ⟨y, hyV, hyd⟩ := hs p
  have hyb : y ∈ V ∩ Metric.ball p 2 := ⟨hyV, Metric.mem_ball.2 (by rwa [dist_comm])⟩
  obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image _ (dist p) (KIUMVTC p 2 V hV) ⟨y, hyb⟩
  refine ⟨v, hv.1, fun w hw => ?_⟩
  by_cases hfar : 2 ≤ dist p w; · linarith [hvmin y hyb]
  exact hvmin w ⟨hw, Metric.mem_ball.2 (by rw [dist_comm]; exact not_le.1 hfar)⟩

/-! ## Center, ball containment, and bisector intersections (pack3.hl:613-970) -/

theorem CENTER_IN_VORONOI_CELL (V : Set V3) (v : V3) :
    v ∈ voronoiClosed V v ∧ v ∈ voronoiOpen V v :=
  ⟨fun _ _ => by rw [dist_self]; exact dist_nonneg,
   fun _ _ hne => by rw [dist_self]; exact dist_pos.2 hne.symm⟩

theorem VORONOI_CLOSED_CONTAINS_BALL (V : Set V3) (v : V3) (hV : Packing V) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball v r ⊆ voronoiClosed V v := by
  by_cases hvV : v ∈ V
  · refine ⟨1, one_pos, fun x hx w hw => ?_⟩
    rcases eq_or_ne w v with rfl | hvw; · exact le_rfl
    have h2 := hV.dist_ge_two hw hvV hvw; have h1 := Metric.mem_ball.1 hx
    have ht := dist_triangle v x w; rw [dist_comm w v] at h2; rw [dist_comm v x] at ht; linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (CLOSED_DISCRETE V (PACKING_IMP_DISCRETE V
    hV)).isOpen_compl v hvV
    refine ⟨ε / 4, by linarith, fun x hx u hu => ?_⟩
    have hge : ε ≤ dist v u := le_of_not_gt fun h => hball (Metric.mem_ball.2 (by rwa [dist_comm]))
      hu
    have hxv := Metric.mem_ball.1 hx; have ht := dist_triangle v x u; rw [dist_comm v x] at ht;
      linarith

theorem AFF_DIM_VORONOI_CLOSED (V : Set V3) (v : V3) (hV : Packing V) :
    affDim (voronoiClosed V v) = 3 := by
  obtain ⟨r, hr, hball⟩ := VORONOI_CLOSED_CONTAINS_BALL V v hV
  have hne : voronoiClosed V v ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨v, hball (Metric.mem_ball_self
    hr)⟩
  have hd : vectorSpan ℝ (voronoiClosed V v) = ⊤ := by
    rw [← direction_affineSpan, CONTAINS_BALL_AFFINE_HULL _ v r hr hball]; exact
      AffineSubspace.direction_top _ _ _
  rw [affDim_ne_empty hne, hd, finrank_top, finrank_euclideanSpace_fin]; norm_num

theorem VORONOI_BALL2 (V : Set V3) (v : V3) (hs : saturated V) :
    voronoiClosed V v ⊆ Metric.ball v 2 := fun x hx => by
  obtain ⟨y, hy, hxy⟩ := hs x; exact Metric.mem_ball.2 (lt_of_le_of_lt (hx y hy) hxy)

theorem VORONOI_CLOSED_EQ_INTERS_BIS_LE (S : Set V3) (v : V3) :
    voronoiClosed S v = ⋂₀ ((fun w : V3 => bisLe v w) '' S) := by
  ext x; simp [voronoiClosed, bisLe]

theorem VORONOI_INTER_BIS_LE (V : Set V3) (v : V3) (hV : Packing V) (hs : saturated V)
    (hv : v ∈ V) :
    voronoiClosed V v =
      ⋂₀ ((fun u : V3 => bisLe v u) '' {u : V3 | u ∈ V ∧ u ∈ Metric.ball v 4 ∧ u ≠ v}) := by
  have _ := hV; have _ := hv
  ext x
  refine ⟨fun hx _ ⟨u, hu, hT⟩ => hT ▸ hx u hu.1, fun hx w hw => ?_⟩
  by_cases hwb : w ∈ Metric.ball v 4
  · rcases eq_or_ne w v with rfl | hwv; · exact le_rfl
    exact hx (bisLe v w) ⟨w, ⟨hw, hwb, hwv⟩, rfl⟩
  · simp only [Metric.mem_ball, not_lt] at hwb
    have hx2 : dist x v ≤ 2 := by
      by_contra hcon; push Not at hcon
      obtain ⟨q, hqx, hqv⟩ := MID_POINT_EXISTS v x 2 (by norm_num) (by rw [dist_comm]; linarith)
      obtain ⟨p, hpV, hpq⟩ := hs q
      have hqv' : dist q v = 2 := by rwa [dist_comm]
      have hpb : dist p v < 4 := by
        have := dist_triangle p q v
        rw [dist_comm p q] at this
        linarith
      have hpv : p ≠ v := fun h0 => by rw [h0] at hpq; linarith
      have hB : dist x v ≤ dist x p := hx (bisLe v p) ⟨p, ⟨hpV, Metric.mem_ball.2 hpb, hpv⟩, rfl⟩
      have htri := dist_triangle x q p; rw [dist_comm v x, dist_comm q x] at hqx; linarith
    have := dist_triangle w x v; rw [dist_comm w x] at this; linarith

theorem VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE (V : Set V3) (v : V3) (hV : Packing V)
    (hs : saturated V) (hv : v ∈ V) :
    ∃ W : Set V3, W ⊆ V ∧ v ∉ W ∧ W.Finite ∧
      voronoiClosed V v = ⋂₀ ((fun u : V3 => bisLe v u) '' W) := by
  refine ⟨(V ∩ Metric.ball v 4) \ {v}, fun _ hu => hu.1.1, fun h => h.2 rfl,
    (KIUMVTC v 4 V hV).subset Set.sdiff_subset, ?_⟩
  have hidx : {u : V3 | u ∈ V ∧ u ∈ Metric.ball v 4 ∧ u ≠ v} = (V ∩ Metric.ball v 4) \ {v} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_singleton_iff,
      and_assoc]
  rw [← hidx]; exact VORONOI_INTER_BIS_LE V v hV hs hv

private lemma polyhedron_bisLe (u v : V3) : polyhedron (bisLe u v) := by
  rcases eq_or_ne u v with rfl | huv
  · convert POLYHEDRON_UNIV; ext y; simp [bisLe]
  · rw [BIS_LE_EQ_HALFSPACE, show {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} =
        {x : V3 | ((2 : ℝ) • (v - u)) ⬝ᵥ x ≤ v ⬝ᵥ v - u ⬝ᵥ u} by
      ext x; simp only [Set.mem_ofPred_eq, ← inner_eq_dot, real_inner_smul_left]]
    exact POLYHEDRON_HALFSPACE_LE (fun h0 => huv (sub_eq_zero.1
      ((smul_eq_zero.1 h0).resolve_left two_ne_zero)).symm) _

theorem VORONOI_POLYHEDRON (V : Set V3) (v : V3) (hV : Packing V) (hs : saturated V)
    (hv : v ∈ V) : polyhedron (voronoiClosed V v) := by
  obtain ⟨W, -, -, hWfin, hWeq⟩ := VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V v hV hs hv
  rw [hWeq]; exact POLYHEDRON_INTERS (hWfin.image _) fun _ ⟨u, _, h⟩ => h ▸ polyhedron_bisLe v u

theorem CONVEX_VORONOI_CLOSED (S : Set V3) (v : V3) : Convex ℝ (voronoiClosed S v) := by
  rw [VORONOI_CLOSED_EQ_INTERS_BIS_LE]; exact convex_sInter fun _ ⟨w, _, h⟩ => h ▸ CONVEX_BIS_LE v w

theorem CLOSED_VORONOI_CLOSED (S : Set V3) (v : V3) : IsClosed (voronoiClosed S v) := by
  rw [VORONOI_CLOSED_EQ_INTERS_BIS_LE]; exact isClosed_sInter fun _ ⟨w, _, h⟩ => h ▸ CLOSED_BIS_LE v
    w

/-! ## initial_sublist and list utilities (pack3.hl:992-1672) -/

theorem INITIAL_SUBLIST_APPEND (ul vl : List V3) : initialSublist ul (ul ++ vl) := ⟨vl, rfl⟩
theorem INITIAL_SUBLIST_REFL (ul : List V3) : initialSublist ul ul := ⟨[], by simp⟩
theorem INITIAL_SUBLIST_TRANS {xl yl zl : List V3} (h1 : initialSublist xl yl)
    (h2 : initialSublist yl zl) : initialSublist xl zl := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2; exact ⟨t1 ++ t2, by rw [ht2, ht1,
    List.append_assoc]⟩
theorem INITIAL_SUBLIST_LENGTH_LE {xl zl : List V3} (h : initialSublist xl zl) :
    xl.length ≤ zl.length := by obtain ⟨yl, rfl⟩ := h; simp

theorem INITIAL_SUBLIST_UNIQUE {xl yl zl : List V3} {n : ℕ} (h1 : initialSublist xl zl)
    (h2 : initialSublist yl zl) (hl1 : xl.length = n) (hl2 : yl.length = n) : xl = yl := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.1 (ht1.symm.trans ht2) with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
  · simp [List.eq_nil_of_length_eq_zero (by rw [List.length_append, hl1] at hl2; omega : t.length =
    0)]
  · simp [List.eq_nil_of_length_eq_zero (by rw [List.length_append, hl2] at hl1; omega : t.length =
    0)]

theorem INITIAL_SUBLIST_HD (ul : List V3) (h : 1 ≤ ul.length) : initialSublist [hdV ul] ul := by
  rcases ul with _ | ⟨a, t⟩; · simp at h
  exact ⟨t, rfl⟩

theorem BUTLAST_INITIAL_SUBLIST (ul : List V3) (h : 1 ≤ ul.length) :
    initialSublist ul.dropLast ul := by
  have hne : ul ≠ [] := by rintro rfl; simp at h
  exact ⟨[ul.getLast hne], (List.dropLast_append_getLast hne).symm⟩

theorem LENGTH_BUTLAST (ul : List V3) (h : 1 ≤ ul.length) : ul.dropLast.length = ul.length - 1 := by
  have _ := h; exact List.length_dropLast

theorem HD_IN_SET_OF_LIST (ul : List V3) (h : 1 ≤ ul.length) : hdV ul ∈ (ul.toFinset : Set V3) := by
  rcases ul with _ | ⟨a, t⟩; · simp at h
  simp [hdV]

theorem SET_OF_LIST_INITIAL_SUBLIST_SUBSET {vl ul : List V3} (h : initialSublist vl ul) :
    (vl.toFinset : Set V3) ⊆ (ul.toFinset : Set V3) := by
  obtain ⟨t, rfl⟩ := h
  intro x hx
  simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
  exact List.mem_append_left t hx

theorem LENGTH_LEFT_ACTION_LIST (ul : List V3) (p : Equiv.Perm ℕ) :
    (leftActionList p ul).length = ul.length := by simp [leftActionList]

theorem MEM_LEFT_ACTION_LIST (ul : List V3) (p : Equiv.Perm ℕ)
    (hp : permutes p {i : ℕ | i < ul.length}) (x : V3) :
    x ∈ leftActionList p ul ↔ x ∈ ul := by
  rw [leftActionList, List.mem_map]
  refine ⟨fun ⟨j, hj, hx⟩ => ?_, fun hx => ?_⟩
  · have hj' : p.symm j < ul.length := (hp (p.symm j)).2 (by simpa using hj)
    rw [← hx, List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    exact ⟨p k, List.mem_range.2 ((hp k).1 hk), by rw [Equiv.symm_apply_apply, List.getD_eq_getElem
      _ _ hk]⟩

theorem SET_OF_LIST_LEFT_ACTION_LIST (ul : List V3) (p : Equiv.Perm ℕ)
    (hp : permutes p {i : ℕ | i < ul.length}) :
    ((leftActionList p ul).toFinset : Set V3) = (ul.toFinset : Set V3) := by
  ext x; simp [MEM_LEFT_ACTION_LIST ul p hp x]

theorem CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT (ul : List V3)
    (h : Nat.card (ul.toFinset : Set V3) = ul.length) (i j : ℕ) (hi : i < ul.length)
    (hj : j < ul.length) (hij : i ≠ j) : elV ul i ≠ elV ul j := by
  have hcard : ul.toFinset.card = ul.length := by
    rw [Nat.card_eq_card_toFinset] at h; simpa using h
  have hnodup : ul.Nodup :=
    List.dedup_eq_self.1 ((List.dedup_sublist ul).eq_of_length (by rw [← List.card_toFinset,
      hcard]))
  simp only [elV, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, ne_eq,
    hnodup.getElem_inj_iff]
  exact hij

/-! ## barV and the truncation calculus (pack3.hl:1686-1960) -/

private lemma trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := Classical.epsilon_spec
    (p := fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le h, ⟨zl.drop (k + 1), (List.take_append_drop (k + 1)
      zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

theorem BARV_SUBSET (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    (ul.toFinset : Set V3) ⊆ V := (hbar.2 ul ⟨INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.1

theorem BARV_CONS (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    ∃ hd : V3, ∃ tl : List V3, ul = hd :: tl ∧ hd = hdV ul := by
  rcases ul with _ | ⟨a, t⟩; · exact absurd hbar.1 (by simp)
  exact ⟨a, t, rfl, rfl⟩

theorem BARV_INITIAL_SUBLIST (V : Set V3) (k : ℕ) (ul : List V3) (vl : List V3)
    (hbar : barV V k ul) (hsub : initialSublist vl ul) (hpos : 0 < vl.length) :
    barV V (vl.length - 1) vl :=
  ⟨by omega, fun wl hwl => hbar.2 wl ⟨INITIAL_SUBLIST_TRANS hwl.1 hsub, hwl.2⟩⟩

theorem BARV_IMP_K_LE_3 (V : Set V3) (ul : List V3) (k : ℕ) (hbar : barV V k ul) : k ≤ 3 := by
  have := (hbar.2 ul ⟨INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).1; have := hbar.1; omega

theorem TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k : ℕ) (xl zl : List V3) :
    (truncateSimplex k zl = xl ∧ k + 1 ≤ zl.length) ↔
      initialSublist xl zl ∧ xl.length = k + 1 := by
  refine ⟨fun ⟨he, hle⟩ => he ▸ trunc_init_len k zl hle, fun ⟨hinit, hlen⟩ => ?_⟩
  have hle : k + 1 ≤ zl.length := by have := INITIAL_SUBLIST_LENGTH_LE hinit; omega
  have hw := trunc_init_len k zl hle; exact ⟨INITIAL_SUBLIST_UNIQUE hw.1 hinit hw.2 hlen, hle⟩

theorem TRUNCATE_SIMPLEX_BARV (V : Set V3) (r k : ℕ) (zl : List V3) (hbar : barV V k zl)
    (hr : r ≤ k) : barV V r (truncateSimplex r zl) := by
  have h1 := trunc_init_len r zl (by have := hbar.1; omega)
  simpa [h1.2] using BARV_INITIAL_SUBLIST V k zl (truncateSimplex r zl) hbar h1.1 (by omega)

theorem TRUNCATE_SIMPLEX_REFL (k : ℕ) (ul : List V3) (h : ul.length = k + 1) :
    truncateSimplex k ul = ul :=
  ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul ul).2 ⟨INITIAL_SUBLIST_REFL ul, h⟩).1

theorem TRUNCATE_0_EQ_HEAD (ul : List V3) (h : 1 ≤ ul.length) :
    truncateSimplex 0 ul = [hdV ul] :=
  ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 0 [hdV ul] ul).2 ⟨INITIAL_SUBLIST_HD ul h, rfl⟩).1

theorem LENGTH_TRUNCATE_SIMPLEX (k : ℕ) (ul : List V3) (h : k + 1 ≤ ul.length) :
    (truncateSimplex k ul).length = k + 1 := (trunc_init_len k ul h).2

theorem TRUNCATE_SIMPLEX_EQ_BUTLAST (ul : List V3) (h : 2 ≤ ul.length) :
    truncateSimplex (ul.length - 2) ul = ul.dropLast :=
  ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST _ ul.dropLast ul).2 ⟨BUTLAST_INITIAL_SUBLIST ul (by omega), by
    simp; omega⟩).1

theorem HD_TRUNCATE_SIMPLEX (ul : List V3) (j : ℕ) (h : j + 1 ≤ ul.length) :
    hdV (truncateSimplex j ul) = hdV ul := by
  have ⟨⟨yl, hyl⟩, hlen⟩ := trunc_init_len j ul h
  rcases hts : truncateSimplex j ul with _ | ⟨b, s⟩; · simp [hts] at hlen
  rw [hts] at hyl; rw [hyl]; rfl

theorem TRUNCATE_TRUNCATE_SIMPLEX (ul : List V3) (i j : ℕ) (hij : i ≤ j)
    (h : j + 1 ≤ ul.length) :
    truncateSimplex i (truncateSimplex j ul) = truncateSimplex i ul := by
  have hB := trunc_init_len j ul h
  have hA := trunc_init_len i (truncateSimplex j ul) (by omega)
  have hC := trunc_init_len i ul (by omega)
  exact INITIAL_SUBLIST_UNIQUE (INITIAL_SUBLIST_TRANS hA.1 hB.1) hC.1 hA.2 hC.2

theorem INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX {xl yl : List V3} (h : initialSublist yl xl)
    (hpos : 1 ≤ yl.length) : yl = truncateSimplex (yl.length - 1) xl ∧ yl.length ≤ xl.length :=
  ⟨((TRUNCATE_SIMPLEX_INITIAL_SUBLIST _ yl xl).2 ⟨h, by omega⟩).1.symm, INITIAL_SUBLIST_LENGTH_LE h⟩

theorem LIST_EQ_TRUNCATE_SIMPLEX_APPEND_LAST (ul : List V3) (h : 2 ≤ ul.length) :
    ul = truncateSimplex (ul.length - 2) ul ++ [elV ul (ul.length - 1)] := by
  have hne : ul ≠ [] := by rintro rfl; simp at h
  have hlast : elV ul (ul.length - 1) = ul.getLast hne := by
    simp only [elV, List.getD_eq_getElem _ _ (by omega : ul.length - 1 < ul.length),
      List.getLast_eq_getElem]
  rw [TRUNCATE_SIMPLEX_EQ_BUTLAST ul h, hlast, List.dropLast_append_getLast hne]

theorem EL_TRUNCATE_SIMPLEX (ul : List V3) (k j : ℕ) (h : k + 1 ≤ ul.length)
    (hj : j ≤ k) : elV (truncateSimplex k ul) j = elV ul j := by
  have ⟨⟨yl, hyl⟩, hlen⟩ := trunc_init_len k ul h
  have hj1 : j < (truncateSimplex k ul).length := by omega
  have hj2 : j < (truncateSimplex k ul ++ yl).length := by simp; omega
  conv_rhs => rw [hyl]
  simp only [elV, List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2,
    List.getElem_append_left hj1]

/-! ## voronoi_set / voronoi_list (pack3.hl:1956-2158) -/

theorem VORONOI_SET_SING (V : Set V3) (u : V3) : voronoiSet V {u} = voronoiClosed V u := by
  ext x; simp [voronoiSet]

theorem VORONOI_LIST_SING (V : Set V3) (u : V3) : voronoiList V [u] = voronoiClosed V u := by
  simp [voronoiList, VORONOI_SET_SING]

theorem VORONOI_SET_2 (V : Set V3) (u v : V3) :
    voronoiSet V {u, v} = voronoiClosed V v ∩ voronoiClosed V u := by
  ext x; simp only [voronoiSet, Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_inter_iff]
  exact ⟨fun h => ⟨h _ ⟨v, Or.inr rfl, rfl⟩, h _ ⟨u, Or.inl rfl, rfl⟩⟩,
    fun ⟨hv, hu⟩ _ ⟨w, hw, hT⟩ => hT ▸ hw.elim (· ▸ hu) (· ▸ hv)⟩

theorem LIST_SUBSET (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (hcons : ul = h :: t) : h ∈ V ∧ (t.toFinset : Set V3) ⊆ V :=
      by
  subst hcons
  refine ⟨hsub (by simp), fun u hu => hsub ?_⟩
  simp only [Finset.mem_coe, List.mem_toFinset] at hu ⊢
  exact List.mem_cons_of_mem h hu

theorem VORONOI_LIST_BIS_LE (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (hcons : ul = h :: t) :
    voronoiList V ul = voronoiClosed V h ∩ ⋂₀ ((fun u : V3 => bisLe u h) '' (t.toFinset : Set V3))
      := by
  subst hcons; have hVh : h ∈ V := hsub (by simp); ext x
  simp only [voronoiList, voronoiSet, bisLe, Set.mem_inter_iff, Set.mem_sInter,
    Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_cons]
  refine ⟨fun hx => ⟨hx h (Or.inl rfl), fun u hu => hx u (Or.inr hu) h hVh⟩, ?_⟩
  rintro ⟨hh, ht⟩ v (rfl | hv); · exact hh
  exact fun w hw => le_trans (ht v hv) (hh w hw)

theorem VORONOI_LIST_INTER_BIS (V : Set V3) (ul : List V3) (v : V3) (h : V3) (t : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (hv : v ∈ V) (hcons : ul = h :: t) :
    voronoiList V ul ∩ bis h v = voronoiList V (ul ++ [v]) := by
  subst hcons; have hVh : h ∈ V := hsub (by simp); ext x
  simp only [voronoiList, voronoiSet, bis, Set.mem_inter_iff, Set.mem_sInter,
    Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.cons_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false]
  refine ⟨fun ⟨hxl, hbis⟩ w hw => ?_, fun hxm => ⟨fun w hw => hxm w (hw.imp id Or.inl),
    le_antisymm (hxm h (Or.inl rfl) v hv) (hxm v (Or.inr (Or.inr rfl)) h hVh)⟩⟩
  rcases hw with rfl | hw | rfl
  · exact hxl w (Or.inl rfl)
  · exact hxl w (Or.inr hw)
  · intro z hz; rw [← hbis]; exact hxl h (Or.inl rfl) z hz

theorem INTER_AFFINE_HULL (s : Set V3) : s = ((affineSpan ℝ s : Set V3) ∩ s) :=
  (Set.inter_eq_self_of_subset_right (subset_affineSpan ℝ s)).symm

/-! ## Canonical forms and polytope results (pack3.hl:2156-2420) -/

theorem MINIMAL_INTER_INTERS_EXISTS {α : Type*} (s t : Set α) (f : Set (Set α))
    (hf : f.Finite) (hs : s = t ∩ ⋂₀ f) :
    ∃ g ⊆ f, s = t ∩ ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ t ∩ ⋂₀ g' := by
  set A : Set (Set (Set α)) := {g | g ⊆ f ∧ s = t ∩ ⋂₀ g}
  obtain ⟨g, hgA, hmin⟩ := Set.exists_min_image A (fun g => Nat.card ↥g)
    (hf.powerset.subset fun _ hg => hg.1) ⟨f, le_rfl, hs⟩
  refine ⟨g, hgA.1, hgA.2, fun g' hg' => Set.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩⟩
  · rw [hgA.2]; exact Set.inter_subset_inter_right t (Set.sInter_subset_sInter hg'.1)
  · exact absurd (hmin g' ⟨hg'.1.trans hgA.1, heq⟩) (not_le.2 ((hf.subset hgA.1).card_lt_card hg'))

theorem VORONOI_LIST_CANONICAL (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hV : Packing V) (hs : saturated V) (hsub : (ul.toFinset : Set V3) ⊆ V) (hcons : ul = h :: t) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = ((affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K) ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ h ∧ (a = bisLe v h ∨ a = bisLe h v)) ∧
      (∀ K' ⊂ K, voronoiList V ul ⊂ ((affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K')) := by
  subst hcons
  obtain ⟨hVh, hsubt⟩ := LIST_SUBSET V (h :: t) h t hsub rfl
  obtain ⟨W, hWV, -, hWfin, hWeq⟩ := VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V h hV hs hVh
  set K₀ : Set (Set V3) := (bisLe h '' W) ∪ ((fun u => bisLe u h) '' (t.toFinset : Set V3))
  have hKfin : (K₀ \ {Set.univ}).Finite :=
    ((hWfin.image _).union ((Finset.finite_toSet t.toFinset).image _)).subset Set.sdiff_subset
  have heqK : voronoiList V (h :: t) =
      ((affineSpan ℝ (voronoiList V (h :: t)) : Set V3) ∩ ⋂₀ (K₀ \ {Set.univ})) := by
    rw [← INTERS_UNIV, ← INTERS_INTER_INTERS, ← hWeq, ← VORONOI_LIST_BIS_LE V (h :: t) h t hsub rfl]
    exact INTER_AFFINE_HULL _
  obtain ⟨g, hg₀, hgeq, hgmin⟩ := MINIMAL_INTER_INTERS_EXISTS _ _ _ hKfin heqK
  refine ⟨g, hKfin.subset hg₀, hgeq, fun a ha => ?_, hgmin⟩
  have huniv : bisLe h h = Set.univ := by ext; simp [bisLe]
  obtain ⟨haK, haU⟩ := hg₀ ha
  rcases haK with ⟨u, huW, rfl⟩ | ⟨u, hu, rfl⟩
  · exact ⟨u, hWV huW, fun h0 => haU (by simp [h0, huniv]), Or.inr rfl⟩
  · exact ⟨u, hsubt hu, fun h0 => haU (by simp [h0, huniv]), Or.inl rfl⟩

theorem POLYHEDRON_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : (ul.toFinset : Set V3) ⊆ V) : polyhedron (voronoiList V ul) := by
  rcases ul with _ | ⟨h, t⟩
  · convert POLYHEDRON_UNIV; ext; simp [voronoiList, voronoiSet]
  · obtain ⟨hVh, -⟩ := LIST_SUBSET V (h :: t) h t hsub rfl
    rw [VORONOI_LIST_BIS_LE V (h :: t) h t hsub rfl]
    exact POLYHEDRON_INTER (VORONOI_POLYHEDRON V h hV hs hVh)
      (POLYHEDRON_INTERS ((Finset.finite_toSet t.toFinset).image _) fun _ ⟨u, _, h'⟩ => h' ▸
        polyhedron_bisLe u h)

theorem CLOSED_VORONOI_LIST (V : Set V3) (ul : List V3) : IsClosed (voronoiList V ul) :=
  isClosed_sInter fun _ ⟨w, _, h⟩ => h ▸ CLOSED_VORONOI_CLOSED V w

theorem CONVEX_VORONOI_LIST (V : Set V3) (ul : List V3) : Convex ℝ (voronoiList V ul) :=
  convex_sInter fun _ ⟨w, _, h⟩ => h ▸ CONVEX_VORONOI_CLOSED V w

private lemma mem_hull_insert_facet {s : Set V3} {p0 v : V3}
    (hsp : polyhedron s) (hcomp : _root_.IsCompact s) (hp0 : p0 ∈ s) (hv : v ∈ s) (hv0 : v ≠ p0) :
    ∃ f : Set V3, FacetOf f s ∧ v ∈ convexHull ℝ (insert p0 f) := by
  have hnormpos : 0 < ‖v - p0‖ := norm_pos_iff.2 (sub_ne_zero.2 hv0)
  set I : Set ℝ := {t | p0 + t • (v - p0) ∈ s}
  have h1I : (1 : ℝ) ∈ I := by simpa [I] using hv
  have hbdd : BddAbove I := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall p0
    refine ⟨max R 0 / ‖v - p0‖, fun t ht => (le_div_iff₀ hnormpos).2 ?_⟩
    have hdist : |t| * ‖v - p0‖ ≤ R := by
      have := Metric.mem_closedBall.1 (hR ht)
      rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hnormpos.le).trans (hdist.trans (le_max_left R
      0))
  set T := sSup I
  have hTmem : p0 + T • (v - p0) ∈ s := (hcomp.isClosed.preimage (by fun_prop)).csSup_mem ⟨1, h1I⟩
    hbdd
  have hT1 : (1 : ℝ) ≤ T := le_csSup hbdd h1I
  have hwint : p0 + T • (v - p0) ∉ intrinsicInterior ℝ s := by
    intro hm; obtain ⟨-, ε, hε, hball⟩ := mem_rint_iff.1 hm
    set δ := ε / (2 * ‖v - p0‖); have hδ : 0 < δ := by positivity
    have haff : p0 + (T + δ) • (v - p0) ∈ (affineSpan ℝ s : Set V3) := by
      have := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ (T + δ) (direction_affineSpan ℝ s ▸ vsub_mem_vectorSpan ℝ hv hp0))
        (subset_affineSpan ℝ s hp0)
      simpa [vadd_eq_add, add_comm] using this
    have hd : dist (p0 + (T + δ) • (v - p0)) (p0 + T • (v - p0)) < ε := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; dsimp only [δ]; field_simp; linarith
    linarith [le_csSup hbdd (show T + δ ∈ I from hball ⟨hd, haff⟩)]
  rw [RELATIVE_INTERIOR_OF_POLYHEDRON hsp] at hwint
  have ⟨f, hf, hwf⟩ : ∃ f ∈ {f | FacetOf f s}, p0 + T • (v - p0) ∈ f :=
    Set.mem_sUnion.1 (by_contra fun h => hwint ⟨hTmem, h⟩)
  refine ⟨f, hf, convexHull_mono (fun z hz => by
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff.1 hz]; exact Set.mem_insert_of_mem _ hwf) ?_⟩
  rw [convexHull_pair, segment_eq_image']
  exact ⟨1 / T, ⟨by positivity, (div_le_one (by linarith)).2 hT1⟩, by
    simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by linarith : T ≠ 0)]⟩

private lemma polytope_of_compact_polyhedron_aux :
    ∀ (d : ℕ) (s : Set V3), polyhedron s → _root_.IsCompact s → affDim s ≤ (d : ℤ) → polytope s :=
      by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hsp hcomp hle
    rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀s⟩
    · exact ⟨∅, Set.finite_empty, convexHull_empty⟩
    by_cases hsingle : ∀ v ∈ s, v = p₀
    · exact ⟨{p₀}, Set.finite_singleton _, by
        rw [convexHull_singleton]; exact (Set.eq_singleton_iff_unique_mem.2 ⟨hp₀s, hsingle⟩).symm⟩
    have hfacpoly : ∀ f ∈ {f : Set V3 | FacetOf f s}, polytope f := fun f hf => by
      have hfp := FACE_OF_POLYHEDRON_POLYHEDRON hsp hf.1
      have := affDim_nonneg_iff.2 (Set.ne_empty_iff_nonempty.1 hf.2.1); have := hf.2.2
      exact ih (d - 1) (by omega) f hfp (Metric.isCompact_of_isClosed_isBounded
        (POLYHEDRON_IMP_CLOSED hfp) (hcomp.isBounded.subset hf.1.1)) (by omega)
    let Gfam (f : Set V3) : Set V3 :=
      @dite (Set V3) (FacetOf f s) (Classical.propDecidable _)
        (fun hf => (hfacpoly f hf).choose) (fun _ => ∅)
    have hG1 : ∀ f, FacetOf f s → (Gfam f).Finite := fun f hf => by simpa [Gfam, hf] using (hfacpoly
      f hf).choose_spec.1
    have hG2 : ∀ f, FacetOf f s → convexHull ℝ (Gfam f) = f := fun f hf => by simpa [Gfam, hf] using
      (hfacpoly f hf).choose_spec.2
    refine ⟨insert p₀ (⋃₀ (Gfam '' {f | FacetOf f s})),
      (((FINITE_POLYHEDRON_FACES hsp).subset (t := {f | FacetOf f s}) fun _ hf => hf.1).image Gfam
        |>.sUnion
        fun _ ⟨f, hf, h⟩ => h ▸ hG1 f hf).insert p₀,
      subset_antisymm (convexHull_min ?_ (POLYHEDRON_IMP_CONVEX hsp)) ?_⟩
    · rintro z (rfl | ⟨_, ⟨f, hf, rfl⟩, hz⟩); · exact hp₀s
      exact hf.1.1 (hG2 f hf ▸ subset_convexHull ℝ (Gfam f) hz)
    · intro v hv
      rcases eq_or_ne v p₀ with rfl | hv0; · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      obtain ⟨f, hf, hvf⟩ := mem_hull_insert_facet hsp hcomp hp₀s hv hv0
      have hstep : convexHull ℝ (insert p₀ f) ⊆ convexHull ℝ (insert p₀ (Gfam f)) :=
        convexHull_min (fun z hz => by
          rcases hz with rfl | hzf; · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
          rw [← hG2 f hf] at hzf; exact convexHull_mono (Set.subset_insert _ _) hzf)
            (convex_convexHull ℝ _)
      exact convexHull_mono (fun z hz => by
        rcases hz with rfl | hz; · exact Set.mem_insert _ _
        exact Set.mem_insert_of_mem _ ⟨Gfam f, ⟨f, hf, rfl⟩, hz⟩) (hstep hvf)

theorem POLYTOPE_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : (ul.toFinset : Set V3) ⊆ V) (hne : ul ≠ []) :
    polytope (voronoiList V ul) := by
  have hlen : 1 ≤ ul.length := by cases ul with | nil => exact absurd rfl hne | cons _ _ => simp
  have hcomp := Metric.isCompact_of_isClosed_isBounded (CLOSED_VORONOI_LIST V ul)
    ((Metric.isBounded_ball (x := hdV ul) (r := 2)).subset fun x hx =>
      VORONOI_BALL2 V (hdV ul) hs (hx _ ⟨hdV ul, HD_IN_SET_OF_LIST ul hlen, rfl⟩))
  by_cases hs0 : voronoiList V ul = ∅
  · exact ⟨∅, Set.finite_empty, by rw [hs0, convexHull_empty]⟩
  exact polytope_of_compact_polyhedron_aux (affDim (voronoiList V ul)).toNat _
    (POLYHEDRON_VORONOI_LIST V ul hV hs hsub) hcomp
    (le_of_eq (Int.toNat_of_nonneg (affDim_nonneg_iff.2 (Set.ne_empty_iff_nonempty.1 hs0))).symm)

theorem POLYTOPE_VORONOI_LIST_BARV (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hs : saturated V) (hbar : barV V k ul) : polytope (voronoiList V ul) :=
  POLYTOPE_VORONOI_LIST V ul hV hs (BARV_SUBSET V k ul hbar) (by rintro rfl; exact absurd hbar.1 (by
    simp))

theorem AFF_DIM_VORONOI_LIST (V : Set V3) (ul : List V3) (k : ℕ) (hbar : barV V k ul) :
    affDim (voronoiList V ul) = 3 - k := by
  have := hbar.1; have := (hbar.2 ul ⟨INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.2; omega

theorem VORONOI_LIST_SUBSET_VORONOI_CLOSED (V : Set V3) (vl : List V3) (h : 1 ≤ vl.length) :
    voronoiList V vl ⊆ voronoiClosed V (hdV vl) :=
  fun _ hx => hx _ ⟨hdV vl, HD_IN_SET_OF_LIST vl h, rfl⟩

/-! ## omega_list (pack3.hl:2423-2529) -/

theorem OMEGA_LIST_N_LEMMA (V : Set V3) (ul : List V3) (k i : ℕ)
    (h : k + i + 1 ≤ ul.length) :
    omegaListN V ul k = omegaListN V (truncateSimplex (k + i) ul) k := by
  induction k generalizing i with
  | zero =>
    change hdV ul = hdV (truncateSimplex (0 + i) ul)
    rw [Nat.zero_add]; exact (HD_TRUNCATE_SIMPLEX ul i (by omega)).symm
  | succ k ih =>
    have h2 := ih (i + 1) (by omega)
    rw [show k + (i + 1) = k + 1 + i by omega] at h2
    change closestPoint (voronoiList V (truncateSimplex (k + 1) ul)) (omegaListN V ul k) =
      closestPoint (voronoiList V (truncateSimplex (k + 1) (truncateSimplex (k + 1 + i) ul)))
        (omegaListN V (truncateSimplex (k + 1 + i) ul) k)
    rw [TRUNCATE_TRUNCATE_SIMPLEX ul (k + 1) (k + 1 + i) (by omega) (by omega), h2]

theorem OMEGA_LIST_LEMMA (V : Set V3) (ul : List V3) (k : ℕ) (h : k + 1 ≤ ul.length) :
    omegaList V (truncateSimplex k ul) = omegaListN V ul k := by
  change omegaListN V (truncateSimplex k ul) ((truncateSimplex k ul).length - 1) = _
  rw [LENGTH_TRUNCATE_SIMPLEX k ul h]; simpa using (OMEGA_LIST_N_LEMMA V ul k 0 (by omega)).symm

theorem BARV_IMP_VORONOI_LIST_NOT_EMPTY (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : voronoiList V ul ≠ ∅ := fun hc => by
  have hdim := AFF_DIM_VORONOI_LIST V ul k hbar; rw [hc, affDim_empty] at hdim
  have := BARV_IMP_K_LE_3 V ul k hbar; omega

theorem OMEGA_LIST_N_IN_VORONOI_LIST (V : Set V3) (ul : List V3) (k i : ℕ)
    (hbar : barV V k ul) (hi : i ≤ k) :
    omegaListN V ul i ∈ voronoiList V (truncateSimplex i ul) := by
  have hbl := hbar.1
  induction i with
  | zero =>
    rw [show omegaListN V ul 0 = hdV ul from rfl, TRUNCATE_0_EQ_HEAD ul (by omega),
      VORONOI_LIST_SING]
    exact (CENTER_IN_VORONOI_CELL V (hdV ul)).1
  | succ n _ =>
    set K := voronoiList V (truncateSimplex (n + 1) ul)
    have hKne : K.Nonempty := Set.ne_empty_iff_nonempty.1
      (BARV_IMP_VORONOI_LIST_NOT_EMPTY V _ (n + 1) (TRUNCATE_SIMPLEX_BARV V (n + 1) k ul hbar hi))
    obtain ⟨y, hyK, hynorm⟩ := exists_norm_eq_iInf_of_complete_convex hKne
      (CLOSED_VORONOI_LIST V _).isComplete (CONVEX_VORONOI_LIST V _) (omegaListN V ul n)
    have hmin : ∀ z ∈ K, dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z := fun z hz => by
      simp only [dist_eq_norm, hynorm]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : ↥K)
    exact (Classical.epsilon_spec (p := fun y : V3 =>
      y ∈ K ∧ ∀ z ∈ K, dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z) ⟨y, hyK, hmin⟩).1

theorem OMEGA_LIST_IN_VORONOI_LIST (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : omegaList V ul ∈ voronoiList V ul := by
  have hbl := hbar.1
  simpa [omegaList, hbl, TRUNCATE_SIMPLEX_REFL k ul hbl] using
    OMEGA_LIST_N_IN_VORONOI_LIST V ul k k hbar le_rfl

end Kepler.Text
end
