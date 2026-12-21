/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: ConformingBridge, SplitFanDiag
module

public import LeanPool.Kepler.Text.Fan.GaussBonnet.DiscreteGaussBonnet
public import LeanPool.Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import LeanPool.Kepler.Text.Fan.TopologyFan

/-! ### Section: `ConformingBridge` -/

@[expose] public section

section

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Kepler.Text.Fan.GaussBonnet MeasureTheory
open scoped Topology BigOperators

/-! ## 1. Canonical Conforming Definitions (exact signatures from `ConformingDefs`) -/

/-- Next dart along a face in the pair-dart encoding (`(v, w) ↦ (w, σ⁻¹_w v)`). -/
noncomputable def f1Fan (x : V3) (V : Set V3) (E : Set (Set V3))
    (d : V3 × V3) : V3 × V3 :=
  (d.2, inverse1SigmaFan x V E d.2 d.1)

/-- The connected component of `yfan x V E` that every dart in `ds` leads into. -/
noncomputable def dartsetLeadsIntoFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (ds : Set (V3 × V3)) : Set V3 :=
  Classical.epsilon (fun s => ∀ y ∈ ds, s = dartLeadsInto x V E y.1 y.2)

/-- Bijection between `topologicalComponentYfan` and `(hypermapOfFan).faceSet`. -/
def conformingBijectionFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ s ∈ topologicalComponentYfan x V E,
    ∃! f, f ∈ (hypermapOfFan x V E hfan).faceSet ∧
      s = dartsetLeadsIntoFan x V E f

/-- Half-space intersection characterization of each face component. -/
def conformingHalfSpaceFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet,
    dartsetLeadsIntoFan x V E f =
      ⋂ y ∈ f, affGt ({x, y.1, y.2} : Set V3) {(f1Fan x V E y).2}

/-- Girard solid-angle formula for each face component. -/
def conformingSolidAngleFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet,
    let U := dartsetLeadsIntoFan x V E f
    (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ U)) ∧
      EventuallyRadial x U ∧
      sol x U = 2 * Real.pi +
        ∑ᶠ y ∈ f, (azimFan x V E y.1 y.2 - Real.pi)

/-- Convexity of diagonals inside each face component. -/
def conformingDiagonalFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet, ∀ y ∈ f, ∀ z ∈ f, y ≠ z →
    ¬ Collinear3 x y.1 z.1 ∧
      (y = f1Fan x V E z ∨ z = f1Fan x V E y ∨
        affGt ({x} : Set V3) {y.1, z.1} ⊆ dartsetLeadsIntoFan x V E f)

/-- Full conforming-fan predicate (`Conforming.hl:43`). -/
def conformingFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  (∀ v ∈ V, 1 < (setOfEdge v V E).ncard) ∧
    fan80 x V E ∧
    conformingBijectionFan x V E hfan ∧
    conformingHalfSpaceFan x V E hfan ∧
    conformingSolidAngleFan x V E hfan ∧
    conformingDiagonalFan x V E hfan

/-- Non-triangular face excess counter `N_FAN`. -/
noncomputable def nFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : ℕ :=
  ∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet, (f.ncard - 3)

/-! ## 2. Origin (`x = 0`) Bridge from `DiscreteGaussBonnet` -/

private lemma finsum_mem_image_inj {α β : Type*} {s : Set α} (hs : s.Finite)
    {e : α → β} (hinj : Set.InjOn e s) (g : β → ℝ) :
    (∑ᶠ y ∈ e '' s, g y) = ∑ᶠ x ∈ s, g (e x) := by
  classical
  have hfe := hs.image e
  rw [finsum_mem_eq_finite_toFinset_sum _ hfe, finsum_mem_eq_finite_toFinset_sum _ hs,
    show hfe.toFinset = hs.toFinset.image e by ext z; simp,
    Finset.sum_image (fun a ha b hb => hinj (hs.mem_toFinset.mp ha) (hs.mem_toFinset.mp hb))]

section PrivateHelpers
variable {x : V3} {V : Set V3} {E : Set (Set V3)}

private lemma hypermapOfFan_edgeMap_eq (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V
  E hfan).darts) :
    (hypermapOfFan x V E hfan).edgeMap d = eFanPair V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)
private lemma hypermapOfFan_nodeMap_eq (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V
  E hfan).darts) :
    (hypermapOfFan x V E hfan).nodeMap d = nFanPair x V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)
private lemma hypermapOfFan_faceMap_eq (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V
  E hfan).darts) :
    (hypermapOfFan x V E hfan).faceMap d = fFanPair x V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)
private lemma f1Fan_eq_faceMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    f1Fan x V E d = (hypermapOfFan x V E hfan).faceMap d := by
  rw [hypermapOfFan_faceMap_eq hfan ((finite_dart1_fan hfan).mem_toFinset.mpr hd)]
  exact Prod.ext rfl (inverse_sigma_fan_eq_inverse1 hfan (Set.pair_comm d.1 d.2 ▸ hd))
private lemma dart1_of_mem_face (hfan : FAN x V E) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) {d : V3 × V3} (hd : d ∈ f) : d ∈ dart1OfFan V E :=
      by
  obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨n, rfl⟩ := hd
  exact (finite_dart1_fan hfan).mem_toFinset.mp ((hypermapOfFan x V E
    hfan).faceMap_permutes.pow_apply_mem n hd0)
private lemma face_nonempty (hfan : FAN x V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan x V E
  hfan).faceSet) : f.Nonempty :=
  let ⟨d0, _, h⟩ := hf; h ▸ ⟨d0, 0, by simp⟩
private lemma face_finite (hfan : FAN x V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan x V E
  hfan).faceSet) : f.Finite :=
  let ⟨d0, _, h⟩ := hf; h ▸ Hypermap.face_finite (hypermapOfFan x V E hfan) d0

private lemma dartLeadsInto_zero_eq_compOfDart (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v
  V E).ncard)
    (h80 : fan80 0 V E) {v u : V3} (hvu : {v, u} ∈ E) : dartLeadsInto 0 V E v u = compOfDart hfan
      (v, u) := by
  have hvV := (fan_mem_of_edge hfan hvu).1; have hcv := hcard v hvV; set z := sigmaFan 0 V E v u
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hfan.2.2.2.1 (h ▸ hvV)
  have hvz : {v, z} ∈ E := (properties_of_setOfEdge_fan 0 V E v z hfan).mpr
    (SIGMA_FAN (fun he => by rw [he, Set.ncard_singleton] at hcv; omega) hfan
      ((properties_of_setOfEdge_fan 0 V E v u hfan).mp hvu)).1
  have hnc_vu := hfan.2.2.2.2.1 _ hvu; have hnc_vz := hfan.2.2.2.2.1 _ hvz; obtain ⟨h0_az, hpi_az⟩
    := h80 v u hvu
  obtain ⟨r, hr0, hball, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hvu
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  have hcos_tend : Filter.Tendsto (fun s : ℝ => 2 * ‖v‖ ^ 2 * (1 - Real.cos s)) (nhds 0) (nhds 0) :=
    by
    simpa [Real.cos_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub (Real.continuous_cos.tendsto
      0)).const_mul (2 * ‖v‖ ^ 2)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (hcos_tend.eventually (gt_mem_nhds (sq_pos_of_pos
    hr0)))
  set s := min (min (h / 2) (Real.pi / 3)) (δ / 2)
  have hs0 : 0 < s := lt_min (lt_min (half_pos hh0) (by positivity)) (half_pos hδ0)
  have hsδ : 2 * ‖v‖ ^ 2 * (1 - Real.cos s) < r ^ 2 :=
    hδ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0))
  obtain ⟨y, hy⟩ := (jgiydle hfan hvu).1 s hs0 (lt_of_le_of_lt (le_trans (min_le_left _ _)
    (min_le_right _ _)) (by linarith [Real.pi_pos]))
  have hy_w : y ∈ wedge 0 v u z := by have hw := hy.1; unfold wDartFan at hw; simpa [hcv] using hw
  have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hyeq => hy_w.1 (hyeq ▸ collinear3_pair_left rfl)
  set c := ‖v‖ / ‖y‖; have hc_pos : 0 < c := div_pos hvn_pos hyn_pos; set y' := c • y
  have hy'_norm : ‖y'‖ = ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
    div_mul_cancel₀ _ hyn_pos.ne']
  have hy'_hs : y' ∈ halfSpace (v, u) ∩ halfSpace (z, v) := by
    rw [wedge_eq_inter_halfSpaces hnc_vu hnc_vz h0_az hpi_az] at hy_w
    exact ⟨by change 0 < dotV _ _; rw [dotV_smul_right]; exact mul_pos hc_pos hy_w.1,
      by change 0 < dotV _ _; rw [dotV_smul_right]; exact mul_pos hc_pos hy_w.2⟩
  have hdot_gt : dotV y' v > ‖v‖ * ‖v‖ * Real.cos s := by
    have hrc : dotV y v > ‖y‖ * ‖v‖ * Real.cos s := by
      have h1 := hy.2; change ((y - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - 0 : V3) : Fin 3 → ℝ) > dist y 0 *
        dist v 0 * Real.cos s at h1
      simpa only [sub_zero, dist_zero_right, ← dotV_eq_dotProduct] using h1
    rw [dotV_smul_left]; have := mul_lt_mul_of_pos_left hrc hc_pos
    have hc_eq : c * (‖y‖ * ‖v‖ * Real.cos s) = ‖v‖ * ‖v‖ * Real.cos s := by
      simp only [c]
      field_simp [hyn_pos.ne']
    linarith
  have hy'_rw : y' ∈ rwDartFan 0 V E (0, v, u, z) (Real.cos s) :=
    ⟨by unfold wDartFan; simp only [gt_iff_lt, hcv, ↓reduceIte]; rw [wedge_eq_inter_halfSpaces
      hnc_vu hnc_vz h0_az hpi_az]; exact hy'_hs,
     by change ((y' - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - 0 : V3) : Fin 3 → ℝ) > dist y' 0 * dist v 0 *
       Real.cos s
        simpa only [sub_zero, dist_zero_right, ← dotV_eq_dotProduct, hy'_norm] using hdot_gt⟩
  have hy'_ball : y' ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hexp : ‖y' - v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * dotV y' v := by
      rw [← dotV_self_eq_norm_sq, dotV_sub_left, dotV_sub_right, dotV_sub_right,
        dotV_self_eq_norm_sq, dotV_self_eq_norm_sq, hy'_norm, dotV_comm v y']; ring
    nlinarith [norm_nonneg (y' - v)]
  obtain ⟨b0, _, hb0⟩ := compOfDart_mem_components hfan (d := (v, u)) hvu
  rw [← (hspec s y' hs0 (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self
    hh0)) hy'_rw).2, ← hb0]
  exact (connectedComponentIn_eq (hb0 ▸ hball ⟨hy'_ball, hy'_hs⟩)).symm

private lemma dartsetLeadsIntoFan_zero_eq_faceCone (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 <
  (setOfEdge v V E).ncard)
    (h80 : fan80 0 V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    dartsetLeadsIntoFan 0 V E f = faceCone f ∧ ∀ y ∈ f, dartsetLeadsIntoFan 0 V E f = dartLeadsInto
      0 V E y.1 y.2 := by
  have hbij := (faceCone_bijection_components hfan hcard h80).1 f hf
  have hex : ∃ s : Set V3, ∀ y ∈ f, s = dartLeadsInto 0 V E y.1 y.2 :=
    ⟨faceCone f, fun y hy => by rw [dartLeadsInto_zero_eq_compOfDart hfan hcard h80
      (dart1_of_mem_face hfan hf hy), hbij.2 y hy]⟩
  have hspec : ∀ y ∈ f, dartsetLeadsIntoFan 0 V E f = dartLeadsInto 0 V E y.1 y.2 :=
    Classical.epsilon_spec hex
  obtain ⟨y0, hy0⟩ := face_nonempty hfan hf
  exact ⟨by rw [hspec y0 hy0, dartLeadsInto_zero_eq_compOfDart hfan hcard h80 (dart1_of_mem_face
    hfan hf hy0), hbij.2 y0 hy0], hspec⟩

private lemma halfSpace_eq_affGt_f1Fan_zero (hfan : FAN 0 V E) (h80 : fan80 0 V E) {d : V3 × V3} (hd
  : d ∈ dart1OfFan V E) :
    affGt ({(0 : V3), d.1, d.2} : Set V3) {(f1Fan 0 V E d).2} = halfSpace d := by
  set v := d.1; set w := d.2; set z := inverse1SigmaFan 0 V E w v; have hwv : {w, v} ∈ E :=
    Set.pair_comm v w ▸ hd
  have hwz := (INVERSE1_SIGMA_FAN hfan).1 v hwv; obtain ⟨h0, hpi⟩ := h80 w z hwz
  rw [(INVERSE1_SIGMA_FAN hfan).2.1 v hwv] at h0 hpi
  have hdot_z : 0 < dotV (crossV v w) z := by
    rw [crossV_dot_cycle v w z]; exact (crossV_dot_pos_iff_azim (hfan.2.2.2.2.1 _ hwz)
      (hfan.2.2.2.2.1 _ hwv)).mpr ⟨h0, hpi⟩
  have hdis : Disjoint ({(0 : V3), v, w} : Set V3) {z} := Set.disjoint_singleton_right.mpr <| by
    rintro (h | h | h)
    · rw [h, dotV_zero_right] at hdot_z; linarith
    · rw [h, crossV_dot_self_left] at hdot_z; linarith
    · rw [h, crossV_dot_self_right] at hdot_z; linarith
  change affGt ({(0 : V3), v, w} : Set V3) {z} = halfSpace d
  rw [AFF_GT_3_1 0 v w z hdis]; ext p; simp only [halfSpace, smul_zero, zero_add]; constructor
  · rintro ⟨_, t2, t3, t4, ht4, _, rfl⟩
    change 0 < dotV (crossV v w) (t2 • v + t3 • w + t4 • z)
    simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
      mul_zero, zero_add]
    exact mul_pos ht4 hdot_z
  · intro hp; set t4 := dotV (crossV v w) p / dotV (crossV v w) z
    have hexp := expand_in_plane (x := p - t4 • z) (crossV_ne_zero_iff_not_collinear3.mpr
      (hfan.2.2.2.2.1 _ hd))
      (by rw [dotV_sub_right, dotV_smul_right, div_mul_cancel₀ _ hdot_z.ne', sub_self])
    set t2 := dotV (crossV (p - t4 • z) w) (crossV v w) / dotV (crossV v w) (crossV v w)
    set t3 := dotV (crossV v (p - t4 • z)) (crossV v w) / dotV (crossV v w) (crossV v w)
    exact ⟨1 - t2 - t3 - t4, t2, t3, t4, div_pos hp hdot_z, by ring, by rw [← hexp, sub_add_cancel]⟩

private lemma conformingFan_zero_of_fan80 (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V
  E).ncard) (h80 : fan80 0 V E) :
    conformingFan 0 V E hfan := by
  set H := hypermapOfFan 0 V E hfan; refine ⟨hcard, h80, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨f, ⟨hf, rfl⟩, huniq⟩ := (faceCone_bijection_components hfan hcard h80).2 s hs
    exact ⟨f, ⟨hf, (dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1.symm⟩,
      fun f' ⟨hf', hfeq⟩ => huniq f' ⟨hf', by rwa [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard
        h80 hf').1] at hfeq⟩⟩
  · intro f hf; rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]; unfold faceCone
    ext p; simp only [Set.mem_iInter]
    exact forall₂_congr fun y hy => by rw [halfSpace_eq_affGt_f1Fan_zero hfan h80 (dart1_of_mem_face
      hfan hf hy)]
  · intro f hf; dsimp only; rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]
    have hopen := isOpen_faceCone (face_finite hfan hf)
    refine ⟨fun r => (Metric.isOpen_ball.inter hopen).measurableSet,
      ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => by
        simp only [zero_add] at hu ⊢
        exact ⟨smul_mem_faceCone hu.1 ht, by rwa [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht]⟩⟩,
      sol_faceCone_eq_girard hfan hcard h80 hf⟩
  · intro f hf y hy z hz hyz; rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]
    have hy1 := dart1_of_mem_face hfan hf hy; have hz1 := dart1_of_mem_face hfan hf hz
    have hsimp := simple_hypermapOfFan hfan hcard h80
    have huniq_v : ∀ a ∈ f, ∀ b ∈ f, a.1 = b.1 → a = b := fun a ha b hb heq => by
      have ⟨d0, _, hf_eq⟩ := hf
      have haH := (finite_dart1_fan hfan).mem_toFinset.mpr (dart1_of_mem_face hfan hf ha)
      have hb_node : b ∈ H.node a := by
        rw [(node_orbit_full_and_sum_azim_two_pi hfan hcard haH).1]
        exact ⟨heq.symm, (properties_of_setOfEdge_fan 0 V E a.1 b.2 hfan).mp (heq ▸
          dart1_of_mem_face hfan hf hb)⟩
      have hb_face : b ∈ H.face a := by
        have ha_f : a ∈ H.face d0 := by change a ∈ orbitMap H.faceMap d0; rwa [hf_eq]
        have hb_f : b ∈ H.face d0 := by change b ∈ orbitMap H.faceMap d0; rwa [hf_eq]
        rwa [← Hypermap.face_eq_of_mem H ha_f]
      exact (Set.mem_singleton_iff.mp (hsimp a haH ▸ ⟨hb_node, hb_face⟩)).symm
    have hyz_fst : y.1 ≠ z.1 := fun h => hyz (huniq_v y hy z hz h)
    have hnc : ¬ Collinear3 0 y.1 z.1 := by
      by_cases hadj : z.1 = y.2
      · exact hadj ▸ hfan.2.2.2.2.1 _ hy1
      · have hpos := face_vertex_strict_pos hfan hcard h80 hf hy hz hyz_fst.symm hadj
        intro hcol; have hy0 : y.1 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ (fan_mem_of_edge hfan hy1).1)
        obtain ⟨t, ht⟩ := (collinear3_iff_smul hy0).mp hcol
        simp only [sub_zero] at ht
        rw [ht, dotV_smul_right, crossV_dot_self_left, mul_zero] at hpos
        linarith
    refine ⟨hnc, ?_⟩
    by_cases h1 : y = f1Fan 0 V E z; · exact Or.inl h1
    by_cases h2 : z = f1Fan 0 V E y; · exact Or.inr (Or.inl h2)
    right; right
    have hdis : Disjoint ({(0 : V3)} : Set V3) {y.1, z.1} := Set.disjoint_singleton_left.mpr fun h
      =>
      h.elim (fun h => hfan.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan hy1).1))
             (fun h => hfan.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan hz1).1))
    intro p hp; rw [aff_gt_1_2 hdis] at hp; obtain ⟨_, t2, t3, ht2, ht3, _, rfl⟩ := hp
    simp only [smul_zero, zero_add, faceCone, Set.mem_iInter]; intro d hd
    change 0 < dotV (crossV d.1 d.2) (t2 • y.1 + t3 • z.1); rw [dotV_add_right, dotV_smul_right,
      dotV_smul_right]
    have hge : ∀ w ∈ f, 0 ≤ dotV (crossV d.1 d.2) w.1 := fun w hw => by
      by_cases hw1 : w.1 = d.1; · rw [hw1, crossV_dot_self_left]
      by_cases hw2 : w.1 = d.2; · rw [hw2, crossV_dot_self_right]
      exact (face_vertex_strict_pos hfan hcard h80 hf hd hw hw1 hw2).le
    have hge_y := hge y hy; have hge_z := hge z hz
    have hfd_mem : f1Fan 0 V E d ∈ f := by
      rw [f1Fan_eq_faceMap hfan (dart1_of_mem_face hfan hf hd)]
      obtain ⟨d0, _, rfl⟩ := hf; obtain ⟨n, rfl⟩ := hd; exact ⟨n + 1, by rw [pow_succ',
        Equiv.Perm.mul_apply]⟩
    have hnotboth : ¬ ((y.1 = d.1 ∨ y.1 = d.2) ∧ (z.1 = d.1 ∨ z.1 = d.2)) := by
      rintro ⟨hy_d, hz_d⟩; rcases hy_d with h | h <;> rcases hz_d with h' | h'
      · exact hyz_fst (h.trans h'.symm)
      · exact h2 (huniq_v y hy d hd h ▸ huniq_v z hz _ hfd_mem h')
      · exact h1 (huniq_v z hz d hd h' ▸ huniq_v y hy _ hfd_mem h)
      · exact hyz_fst (h.trans h'.symm)
    by_cases hy_in : y.1 = d.1 ∨ y.1 = d.2
    · nlinarith [face_vertex_strict_pos hfan hcard h80 hf hd hz (fun h => hnotboth ⟨hy_in, Or.inl
      h⟩) (fun h => hnotboth ⟨hy_in, Or.inr h⟩)]
    · push Not at hy_in; nlinarith [face_vertex_strict_pos hfan hcard h80 hf hd hy hy_in.1 hy_in.2]

/-! ## 3. Translation Functor (`x : V3` ↔ `0 : V3`) -/

private def shiftPt (x : V3) : V3 ≃ V3 := Equiv.subRight x
private def shiftPair (x : V3) : (V3 × V3) ≃ (V3 × V3) := Equiv.prodCongr (shiftPt x) (shiftPt x)
private def shiftV (x : V3) (V : Set V3) : Set V3 := (· - x) '' V
private def shiftE (x : V3) (E : Set (Set V3)) : Set (Set V3) := (fun e => (· - x) '' e) '' E

private lemma shift_image_eq_preimage (x : V3) (S : Set V3) : (· - x) '' S = (· + x) ⁻¹' S := by
  ext z; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨w, hw, h⟩ => by rwa [show z + x = w by rw [← h, sub_add_cancel]], fun hz => ⟨z + x,
    hz, add_sub_cancel_right z x⟩⟩

private lemma pair_mem_shiftE {v w : V3} : ({v - x, w - x} : Set V3) ∈ shiftE x E ↔ {v, w} ∈ E := by
  rw [show ({v - x, w - x} : Set V3) = (· - x) '' {v, w} by ext z; simp]
  exact (Set.image_injective.mpr (shiftPt x).injective).mem_set_image

private lemma collinear3_shift_iff {v w : V3} : Collinear3 0 (v - x) (w - x) ↔ Collinear3 x v w :=
  by
  by_cases hvx : v = x
  · subst hvx; rw [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul (sub_ne_zero.mpr hvx), collinear3_iff_smul hvx]; simp only [sub_zero]

private lemma affSign_shift {sgn : ℝ → Prop} {s t : Set V3} {y : V3} :
    Affsign sgn ((· - x) '' s) ((· - x) '' t) (y - x) ↔ Affsign sgn s t y := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  have himg_eq : ∀ (h1 : ((· - x) '' s ∪ (· - x) '' t).Finite) (h2 : (s ∪ t).Finite), h1.toFinset =
    h2.toFinset.image (· - x) :=
    fun h1 h2 => by
      ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_union, Set.mem_image]
      exact ⟨fun h => h.elim (fun ⟨a, ha, hz⟩ => ⟨a, Or.inl ha, hz⟩) (fun ⟨a, ha, hz⟩ => ⟨a, Or.inr
        ha, hz⟩),
        fun ⟨a, ha, hz⟩ => ha.elim (fun h => Or.inl ⟨a, h, hz⟩) (fun h => Or.inr ⟨a, h, hz⟩)⟩
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : (s ∪ t).Finite := (by rwa [Set.image_union] : ((· - x) '' (s ∪
      t)).Finite).of_finite_image hinj.injOn
    rw [himg_eq hfin hfin', Finset.sum_image (fun _ _ _ _ h => hinj h)] at hsum hone
    refine ⟨fun z => f (z - x), hfin', ?_, fun z hz => hsgn (z - x) ⟨z, hz, rfl⟩, hone⟩
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone, one_smul] at hsum
    simpa only [sub_add_cancel] using congrArg (· + x) hsum
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : ((· - x) '' s ∪ (· - x) '' t).Finite := by
      rw [← Set.image_union]
      exact hfin.image _
    refine ⟨fun z => f (z + x), hfin', ?_, ?_, ?_⟩
    · rw [himg_eq hfin' hfin, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp only [sub_add_cancel, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone,
        one_smul, ← hsum]
    · rintro _ ⟨z, hz, hz'⟩
      simpa [← hz', sub_add_cancel] using hsgn z hz
    · rw [himg_eq hfin' hfin, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simpa [sub_add_cancel] using hone

private lemma affSign_shift_image {sgn : ℝ → Prop} {s t : Set V3} :
    {y | Affsign sgn ((· - x) '' s) ((· - x) '' t) y} = (· - x) '' {y | Affsign sgn s t y} := by
  ext y; rw [shift_image_eq_preimage (S := {y | Affsign sgn s t y})]
  change Affsign sgn _ _ y ↔ Affsign sgn s t (y + x)
  simpa only [add_sub_cancel_right] using affSign_shift (sgn := sgn) (x := x) (s := s) (t := t) (y
    := y + x)
private lemma affGe_shift_image {s t : Set V3} : affGe ((· - x) '' s) ((· - x) '' t) = (· - x) ''
  affGe s t := affSign_shift_image
private lemma affGt_shift_image {s t : Set V3} : affGt ((· - x) '' s) ((· - x) '' t) = (· - x) ''
  affGt s t := affSign_shift_image

private lemma FAN_shift (hfan : FAN x V E) : FAN 0 (shiftV x V) (shiftE x E) := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  obtain ⟨hsub, hgraph, ⟨hVfin, hVne⟩, hfan2, hfan6, hfan7⟩ := hfan
  have hshift_ne : shiftV x V ≠ ∅ := by
    intro hempty
    rw [shiftV, Set.image_eq_empty] at hempty
    exact hVne hempty
  refine ⟨?_, ?_, ⟨hVfin.image _, hshift_ne⟩,
    fun ⟨v, hv, hvx⟩ => hfan2 (sub_eq_zero.mp hvx ▸ hv), ?_, ?_⟩
  · rintro _ ⟨_, ⟨e, he, rfl⟩, ⟨v, hv, rfl⟩⟩; exact ⟨v, hsub (Set.mem_sUnion.mpr ⟨e, he, hv⟩), rfl⟩
  · rintro _ ⟨e, he, rfl⟩; obtain ⟨hfin, hcard⟩ := hgraph e he
    exact ⟨hfin.image _, by rw [show (hfin.image (· - x)).toFinset = hfin.toFinset.image (· - x) by
      ext z; simp,
      Finset.card_image_of_injective _ hinj, hcard]⟩
  · rintro _ ⟨e, he, rfl⟩ hcol; apply hfan6 e he
    have heq : insert (0 : V3) ((· - x) '' e) = (· - x) '' insert x e := by rw [Set.image_insert_eq,
      sub_self]
    rw [collinear_iff_of_mem (Set.mem_insert (0 : V3) _)] at hcol; obtain ⟨v0, hv0⟩ := hcol
    rw [collinear_iff_of_mem (Set.mem_insert x e)]
    refine ⟨v0, fun z hz => ?_⟩
    obtain ⟨r, hr⟩ := hv0 (z - x) (heq ▸ ⟨z, hz, rfl⟩)
    exact ⟨r, by simpa [vadd_eq_add, sub_eq_add_neg] using congrArg (· + x) hr⟩
  · intro e1' he1' e2' he2'
    have hmem : ∀ s' ∈ shiftE x E ∪ {s | ∃ v ∈ shiftV x V, s = {v}}, ∃ s ∈ E ∪ {s | ∃ v ∈ V, s =
      {v}}, s' = (· - x) '' s := by
      rintro _ (⟨e, he, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩); · exact ⟨e, Or.inl he, rfl⟩
      exact ⟨{v}, Or.inr ⟨v, hv, rfl⟩, by simp⟩
    obtain ⟨e1, he1, rfl⟩ := hmem e1' he1'; obtain ⟨e2, he2, rfl⟩ := hmem e2' he2'
    rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, affGe_shift_image, affGe_shift_image,
      ← Set.image_inter hinj, hfan7 e1 he1 e2 he2, ← Set.image_inter hinj, affGe_shift_image]

private lemma setOfEdge_shift {v : V3} : setOfEdge (v - x) (shiftV x V) (shiftE x E) = (· - x) ''
  setOfEdge v V E := by
  ext z; exact ⟨fun ⟨he, ⟨w, hwV, h⟩⟩ => ⟨w, ⟨pair_mem_shiftE.mp (h ▸ he), hwV⟩, h⟩,
    fun ⟨w, ⟨he, hwV⟩, h⟩ => ⟨h ▸ pair_mem_shiftE.mpr he, ⟨w, hwV, h⟩⟩⟩

private lemma ncard_setOfEdge_shift {v : V3} : (setOfEdge (v - x) (shiftV x V) (shiftE x E)).ncard =
  (setOfEdge v V E).ncard := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  rw [setOfEdge_shift, Set.ncard_image_of_injective _ hinj]

private lemma card_shift (x : V3) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
  rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard v hv

private lemma sigmaFan_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = sigmaFan x V E v u - x := by
  have huS := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hsing_iff : setOfEdge (v - x) (shiftV x V) (shiftE x E) = {u - x} ↔ setOfEdge v V E = {u} :=
    by
    rw [setOfEdge_shift, show ({u - x} : Set V3) = (· - x) '' {u} by simp]
    exact (Set.image_injective.mpr (shiftPt x).injective).eq_iff
  by_cases hsing : setOfEdge v V E = {u}
  · simp only [sigmaFan, hsing_iff.mpr hsing, hsing, ↓reduceIte]
  · obtain ⟨hσmem, hσne, hσmin⟩ := SIGMA_FAN hsing hfan huS
    refine UNIQUE_SIGMA_FAN (mt hsing_iff.mp hsing) (FAN_shift hfan)
      (setOfEdge_shift ▸ ⟨u, huS, rfl⟩) (setOfEdge_shift ▸ ⟨_, hσmem, rfl⟩)
      (fun h => hσne ((shiftPt x).injective h)) fun w1 hw1 hne1 => ?_
    rw [setOfEdge_shift] at hw1; obtain ⟨w, hwS, rfl⟩ := hw1
    change azim 0 (v - x) (u - x) (sigmaFan x V E v u - x) ≤ azim 0 (v - x) (u - x) (w - x)
    rw [← azim_sub_self, ← azim_sub_self]; exact hσmin w hwS (fun h => hne1 (congrArg (· - x) h))

private lemma inverse1SigmaFan_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    inverse1SigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = inverse1SigmaFan x V E v u - x :=
      by
  set w := inverse1SigmaFan x V E v u; have hvw := (INVERSE1_SIGMA_FAN hfan).1 u hvu
  have hσw0 : sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (w - x) = u - x := by
    rw [sigmaFan_shift hfan hvw, (INVERSE1_SIGMA_FAN hfan).2.1 u hvu]
  rw [← hσw0]; exact (INVERSE1_SIGMA_FAN (FAN_shift hfan)).2.2 (w - x) (pair_mem_shiftE.mpr hvw)

private lemma azimFan_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    azimFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = azimFan x V E v u := by
  unfold azimFan; rw [ncard_setOfEdge_shift]; split_ifs
  · rw [sigmaFan_shift hfan hvu, ← azim_sub_self]
  · rfl

private lemma fan80_shift (hfan : FAN x V E) (h80 : fan80 x V E) : fan80 0 (shiftV x V) (shiftE x E)
  := by
  intro v' u' ⟨e, he, himg⟩; obtain ⟨v, w, hvw, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hpair : ({v - x, w - x} : Set V3) = {v', u'} := by simpa [Set.image_pair] using himg
  have h1 : v' ∈ ({v - x, w - x} : Set V3) := hpair ▸ Set.mem_insert v' {u'}
  have h2 : u' ∈ ({v - x, w - x} : Set V3) := hpair ▸ Set.mem_insert_of_mem v' rfl
  have hne : v' ≠ u' := fun h => by
    have hc : ({v - x, w - x} : Set V3).ncard = 2 := Set.ncard_pair (fun heq => hvw ((shiftPt
      x).injective heq))
    rw [hpair, h, Set.pair_eq_singleton, Set.ncard_singleton] at hc; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · rw [sigmaFan_shift hfan he, ← azim_sub_self]; exact h80 v w he
  · have he_sw : {w, v} ∈ E := Set.pair_comm v w ▸ he; rw [sigmaFan_shift hfan he_sw, ←
    azim_sub_self]; exact h80 w v he_sw
  · exact absurd rfl hne

private lemma xfan_shift : xfan 0 (shiftV x V) (shiftE x E) = (· - x) '' xfan x V E := by
  ext y; simp only [xfan, Set.mem_image]; constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩; rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp,
    affGe_shift_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy; exact ⟨z, ⟨e, he, hz⟩, rfl⟩
  · rintro ⟨z, ⟨e, he, hz⟩, rfl⟩
    refine ⟨(· - x) '' e, ⟨e, he, rfl⟩, ?_⟩
    rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, affGe_shift_image]
    exact ⟨z, hz, rfl⟩

private lemma yfan_shift : yfan 0 (shiftV x V) (shiftE x E) = (· - x) '' yfan x V E := by
  ext y; simp [yfan, xfan_shift, shift_image_eq_preimage]

private lemma connectedComponentIn_shift {S : Set V3} {b : V3} :
    connectedComponentIn ((· - x) '' S) (b - x) = (· - x) '' connectedComponentIn S b := by
  have hsub : ∀ {A : Set V3} {a y t : V3}, y ∈ connectedComponentIn A a → y - t ∈
    connectedComponentIn ((· - t) '' A) (a - t) :=
    fun {A a y t} hy => by
      by_cases ha : a ∈ A
      · exact (isPreconnected_connectedComponentIn.image (· - t) (continuous_id.sub
        continuous_const).continuousOn).subset_connectedComponentIn
          ⟨a, mem_connectedComponentIn ha, rfl⟩ (Set.image_mono (connectedComponentIn_subset A a))
            ⟨y, hy, rfl⟩
      · rw [connectedComponentIn_eq_empty ha] at hy; exact False.elim hy
  ext y; rw [shift_image_eq_preimage (S := connectedComponentIn S b), Set.mem_preimage]
  constructor
  · intro hy
    simpa only [sub_neg_eq_add, Set.image_image, sub_add_cancel, Set.image_id'] using
      hsub (t := -x) hy
  · intro hy
    simpa only [add_sub_cancel_right] using hsub (t := x) hy

private lemma topologicalComponentYfan_shift :
    topologicalComponentYfan 0 (shiftV x V) (shiftE x E) = (fun U => (· - x) '' U) ''
      topologicalComponentYfan x V E := by
  ext U; simp only [topologicalComponentYfan, yfan_shift, Set.mem_image]
  exact ⟨fun ⟨_, ⟨b, hb, h1⟩, h2⟩ => ⟨connectedComponentIn (yfan x V E) b, ⟨b, hb, rfl⟩, h2 ▸ h1 ▸
    connectedComponentIn_shift.symm⟩,
    fun ⟨_, ⟨b, hb, h1⟩, h2⟩ => ⟨b - x, ⟨b, hb, rfl⟩, h2 ▸ h1 ▸ connectedComponentIn_shift⟩⟩

private lemma dartLeadsInto_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    dartLeadsInto 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = (· - x) '' dartLeadsInto x V E v u
      := by
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  refine unique_dart_leads_into (FAN_shift hfan) (pair_mem_shiftE.mpr hvu) _ ⟨h, hh0, fun s y hs0
    hsh hy => ?_⟩
  have hrw_eq : rwDartFan 0 (shiftV x V) (shiftE x E)
      (0, v - x, u - x, sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x)) (Real.cos s) =
      (· - x) '' rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) := by
    ext p; rw [shift_image_eq_preimage, Set.mem_preimage]
    suffices ∀ q : V3, q - x ∈ rwDartFan 0 (shiftV x V) (shiftE x E)
        (0, v - x, u - x, sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x)) (Real.cos s) ↔
        q ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) by
      simpa only [add_sub_cancel_right] using this (p + x)
    intro q; simp only [rwDartFan, Set.mem_inter_iff, rconeFan, sub_zero, dist_eq_norm]
    refine and_congr ?_ (by simp only [WithLp.ofLp_zero, sub_zero]; rfl)
    unfold wDartFan; rw [ncard_setOfEdge_shift, sigmaFan_shift hfan hvu]
    by_cases h1 : 1 < (setOfEdge v V E).ncard
    · simp only [gt_iff_lt, h1, ↓reduceIte, wedge]
      change (¬ Collinear3 0 (v - x) (q - x) ∧ 0 < azim 0 (v - x) (u - x) (q - x) ∧
        azim 0 (v - x) (u - x) (q - x) < azim 0 (v - x) (u - x) (sigmaFan x V E v u - x)) ↔
        (¬ Collinear3 x v q ∧ 0 < azim x v u q ∧ azim x v u q < azim x v u (sigmaFan x V E v u))
      rw [← azim_sub_self x v u q, ← azim_sub_self x v u (sigmaFan x V E v u)]
      exact and_congr (not_congr collinear3_shift_iff) Iff.rfl
    · simp only [gt_iff_lt, h1, ↓reduceIte]
      have hsing : setOfEdge (v - x) (shiftV x V) (shiftE x E) = {u - x} ↔ setOfEdge v V E = {u} :=
        by
        rw [setOfEdge_shift, show ({u - x} : Set V3) = (· - x) '' {u} by simp]
        exact (Set.image_injective.mpr (shiftPt x).injective).eq_iff
      by_cases h2 : setOfEdge v V E = {u}
      · simp only [hsing.mpr h2, h2, ↓reduceIte, Set.mem_sdiff, Set.mem_univ, true_and, not_iff_not]
        rw [show ({(0 : V3), v - x} : Set V3) = (· - x) '' {x, v} by ext z; simp,
          show ({u - x} : Set V3) = (· - x) '' {u} by simp, affGe_shift_image]
        exact (shiftPt x).injective.mem_set_image
      · have h3 : setOfEdge v V E ≠ ∅ := by
          intro h
          have := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
          rw [h] at this
          exact this
        have h3' : setOfEdge (v - x) (shiftV x V) (shiftE x E) ≠ ∅ := fun h => h3 (by rwa
          [setOfEdge_shift, Set.image_eq_empty] at h)
        simp only [mt hsing.mp h2, h2, h3', h3, ↓reduceIte]; rfl
  rw [hrw_eq] at hy ⊢; obtain ⟨q, hq, rfl⟩ := hy; obtain ⟨hsub, hcomp⟩ := hspec s q hs0 hsh hq
  exact ⟨Set.image_mono hsub, by rw [yfan_shift, connectedComponentIn_shift, hcomp]⟩

/-! ### Hypermap isomorphism under translation `shiftPair x` -/

private lemma hypermap_shift_darts (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).darts =
      (hypermapOfFan x V E hfan).darts.image (shiftPair x) := by
  ext d; simp only [hypermapOfFan, Set.Finite.mem_toFinset, Finset.mem_image, dart1OfFan]
  exact ⟨fun hd => ⟨(d.1 + x, d.2 + x), (pair_mem_shiftE (x := x)).mp (by simpa
    [add_sub_cancel_right] using hd),
      by ext <;> simp [shiftPair, shiftPt]⟩,
    fun ⟨_, hd0, h⟩ => h ▸ pair_mem_shiftE.mpr hd0⟩

private lemma hypermap_shift_edgeMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E
  hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).edgeMap (shiftPair x d) = shiftPair
      x ((hypermapOfFan x V E hfan).edgeMap d) := by
  rw [hypermapOfFan_edgeMap_eq (FAN_shift hfan) (by
    rw [hypermap_shift_darts hfan]
    exact Finset.mem_image_of_mem _ hd), hypermapOfFan_edgeMap_eq hfan hd]; rfl
private lemma hypermap_shift_nodeMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E
  hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).nodeMap (shiftPair x d) = shiftPair
      x ((hypermapOfFan x V E hfan).nodeMap d) := by
  rw [hypermapOfFan_nodeMap_eq (FAN_shift hfan) (by
    rw [hypermap_shift_darts hfan]
    exact Finset.mem_image_of_mem _ hd), hypermapOfFan_nodeMap_eq hfan hd]
  exact Prod.ext rfl (sigmaFan_shift hfan ((finite_dart1_fan hfan).mem_toFinset.mp hd))
private lemma hypermap_shift_faceMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E
  hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceMap (shiftPair x d) = shiftPair
      x ((hypermapOfFan x V E hfan).faceMap d) := by
  have h21 : {d.2, d.1} ∈ E := Set.pair_comm d.1 d.2 ▸ (finite_dart1_fan hfan).mem_toFinset.mp hd
  rw [hypermapOfFan_faceMap_eq (FAN_shift hfan) (by
    rw [hypermap_shift_darts hfan]
    exact Finset.mem_image_of_mem _ hd), hypermapOfFan_faceMap_eq hfan hd]
  simp only [fFanPair, shiftPair, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
    shiftPt, Equiv.subRight_apply]
  congr 1; rw [← inverse_sigma_fan_eq_inverse1 (FAN_shift hfan) (pair_mem_shiftE.mpr h21), ←
    inverse_sigma_fan_eq_inverse1 hfan h21]
  exact inverse1SigmaFan_shift hfan h21
private lemma orbitMap_conj {α : Type*} {D : Finset α} {f g : Equiv.Perm α}
    (hf : PermutesOn f D) (e : α ≃ α) (hconj : ∀ a ∈ D, g (e a) = e (f a)) {a : α} (ha : a ∈ D) :
    orbitMap g (e a) = e '' orbitMap f a := by
  have hpow : ∀ n : ℕ, (g ^ n) (e a) = e ((f ^ n) a) := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact hconj _ (hf.pow_apply_mem k ha)
  ext y; exact ⟨fun ⟨n, h⟩ => ⟨(f ^ n) a, ⟨n, rfl⟩, h ▸ (hpow n).symm⟩, fun ⟨_, ⟨n, h1⟩, h2⟩ => ⟨n,
    h2 ▸ h1 ▸ hpow n⟩⟩
private lemma setOfOrbits_conj {α : Type*} [DecidableEq α] {D D' : Finset α}
    {f g : Equiv.Perm α} (hf : PermutesOn f D) (e : α ≃ α) (hD : D' = D.image e) (hconj : ∀ a ∈ D, g
      (e a) = e (f a)) :
    setOfOrbits D' g = (fun s => e '' s) '' setOfOrbits D f := by
  ext s; simp only [setOfOrbits, Set.mem_image, hD, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, h2⟩ => ⟨orbitMap f a, ⟨a, ha, rfl⟩, h2 ▸ h1 ▸ (orbitMap_conj hf e
    hconj ha).symm⟩,
    fun ⟨_, ⟨a, ha, h1⟩, h2⟩ => ⟨e a, ⟨a, ha, rfl⟩, h2 ▸ h1 ▸ orbitMap_conj hf e hconj ha⟩⟩
private lemma hypermap_shift_faceSet (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceSet = (fun f => (shiftPair x)
      '' f) '' (hypermapOfFan x V E hfan).faceSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).faceMap_permutes (shiftPair x) (hypermap_shift_darts
    hfan) (fun _ hd => hypermap_shift_faceMap hfan hd)
private lemma hypermap_shift_nodeSet (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).nodeSet = (fun f => (shiftPair x)
      '' f) '' (hypermapOfFan x V E hfan).nodeSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x) (hypermap_shift_darts
    hfan) (fun _ hd => hypermap_shift_nodeMap hfan hd)
private lemma hypermap_shift_edgeSet (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).edgeSet = (fun f => (shiftPair x)
      '' f) '' (hypermapOfFan x V E hfan).edgeSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).edgeMap_permutes (shiftPair x) (hypermap_shift_darts
    hfan) (fun _ hd => hypermap_shift_edgeMap hfan hd)
private lemma faceSet_shift_mem (hfan : FAN x V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan x V
  E hfan).faceSet) :
    (shiftPair x) '' f ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceSet := by
  rw [hypermap_shift_faceSet hfan]; exact ⟨f, hf, rfl⟩

private lemma hypermap_shift_setOfComponents (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).setOfComponents =
      (fun s => (shiftPair x) '' s) '' (hypermapOfFan x V E hfan).setOfComponents := by
  set H := hypermapOfFan x V E hfan; set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift
    hfan)
  have hpush : ∀ {H1 H2 : Hypermap (V3 × V3)} (e : V3 × V3 → V3 × V3),
      (∀ u ∈ H1.darts, ∀ v, H1.goOneStep u v → v ∈ H1.darts ∧ H2.goOneStep (e u) (e v)) →
      ∀ a ∈ H1.darts, e '' H1.combComponent a ⊆ H2.combComponent (e a) := by
    rintro H1 H2 e he a ha _ ⟨y, ⟨p, n, hp0, hpn, hpath⟩, rfl⟩
    have hfwd : ∀ k ≤ n, p k ∈ H1.darts ∧ H2.isPath (fun i => e (p i)) k := fun k hk => by
      induction k with
      | zero => exact ⟨hp0.symm ▸ ha, True.intro⟩
      | succ m ih =>
        obtain ⟨hpm, hpm_p⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨hpm1, hst⟩ := he (p m) hpm (p (m + 1)) (H1.goOneStep_of_isPath hpath hk)
        exact ⟨hpm1, (H2.isPath_succ _ m).mpr ⟨hpm_p, hst⟩⟩
    exact ⟨fun i => e (p i), n, congrArg e hp0, congrArg e hpn, (hfwd n le_rfl).2⟩
  have hgo : ∀ u ∈ H.darts, ∀ v, H.goOneStep u v → v ∈ H.darts ∧ H0.goOneStep (shiftPair x u)
    (shiftPair x v) := by
    intro u hu v hstep; rcases hstep with rfl | rfl | rfl
    · exact ⟨H.edgeMap_permutes.apply_mem hu, Or.inl (hypermap_shift_edgeMap hfan hu).symm⟩
    · exact ⟨H.nodeMap_permutes.apply_mem hu, Or.inr (Or.inl (hypermap_shift_nodeMap hfan hu).symm)⟩
    · exact ⟨H.faceMap_permutes.apply_mem hu, Or.inr (Or.inr (hypermap_shift_faceMap hfan hu).symm)⟩
  have hgo_inv : ∀ u' ∈ H0.darts, ∀ v', H0.goOneStep u' v' → v' ∈ H0.darts ∧ H.goOneStep ((shiftPair
    x).symm u') ((shiftPair x).symm v') := by
    intro u' hu' v' hstep
    have hd_img : ∀ {w}, w ∈ H.darts → shiftPair x w ∈ H0.darts := fun hw => by
      rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan]; exact
        Finset.mem_image_of_mem _ hw
    rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan,
      Finset.mem_image] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'; rw [Equiv.symm_apply_apply]
    rcases hstep with rfl | rfl | rfl
    · rw [hypermap_shift_edgeMap hfan hu, Equiv.symm_apply_apply]; exact ⟨hd_img
      (H.edgeMap_permutes.apply_mem hu), Or.inl rfl⟩
    · rw [hypermap_shift_nodeMap hfan hu, Equiv.symm_apply_apply]; exact ⟨hd_img
      (H.nodeMap_permutes.apply_mem hu), Or.inr (Or.inl rfl)⟩
    · rw [hypermap_shift_faceMap hfan hu, Equiv.symm_apply_apply]; exact ⟨hd_img
      (H.faceMap_permutes.apply_mem hu), Or.inr (Or.inr rfl)⟩
  have hrel : ∀ a ∈ H.darts, H0.combComponent (shiftPair x a) = (shiftPair x) '' H.combComponent a
    := fun a ha => by
    have ha0 : shiftPair x a ∈ H0.darts := by
      rw [show H0.darts = _ from hypermap_shift_darts hfan]
      exact Finset.mem_image_of_mem _ ha
    refine Set.Subset.antisymm (fun y hy => ?_) (hpush (shiftPair x) hgo a ha)
    have hmem := hpush (shiftPair x).symm hgo_inv (shiftPair x a) ha0 ⟨y, hy, rfl⟩
    rw [Equiv.symm_apply_apply] at hmem; exact ⟨(shiftPair x).symm y, hmem, Equiv.apply_symm_apply _
      _⟩
  ext s; simp only [Hypermap.setOfComponents, Hypermap.setPartComponents, Set.mem_image];
    constructor
  · rintro ⟨a0, ha0, rfl⟩
    rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan,
      Finset.mem_image] at ha0
    obtain ⟨a, ha, rfl⟩ := ha0; exact ⟨H.combComponent a, ⟨a, ha, rfl⟩, (hrel a ha).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨shiftPair x a, by rw [show H0.darts = H.darts.image (shiftPair x) from
      hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ ha, hrel a ha⟩

private lemma sol_shift {U : Set V3} : sol 0 ((· - x) '' U) = sol x U := by
  have hball : ∀ r : ℝ, ((· - x) '' U) ∩ Metric.ball (0 : V3) r = (· - x) '' (U ∩ Metric.ball x r)
    := fun r => by
    ext y; simp only [Set.mem_inter_iff, shift_image_eq_preimage, Set.mem_preimage, Metric.mem_ball,
      dist_eq_norm, sub_zero, add_sub_cancel_right]
  have hrad : ∀ r : ℝ, radialNorm r 0 (((· - x) '' U) ∩ Metric.ball 0 r) ↔ radialNorm r x (U ∩
    Metric.ball x r) := fun r => by
    rw [hball r, shift_image_eq_preimage]; unfold radialNorm
    constructor
    · rintro ⟨_, hcl⟩
      refine ⟨Set.inter_subset_right, fun u hu t ht htn => ?_⟩
      simpa [zero_add, add_comm] using hcl u (by simpa [zero_add, add_comm] using hu) t ht htn
    · rintro ⟨_, hcl⟩
      refine ⟨fun _ hz => ?_, fun u hu t ht htn => ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right] using hz.2
      · simpa [zero_add, add_comm] using hcl u (by simpa [zero_add, add_comm] using hu) t ht htn
  have hmeas : ∀ r : ℝ, MeasurableSet (((· - x) '' U) ∩ Metric.ball 0 r) ↔ MeasurableSet (U ∩
    Metric.ball x r) := fun r => by
    rw [hball r, shift_image_eq_preimage]
    exact ⟨fun h => by
        have h' := (measurable_id.sub (measurable_const (a := x))) h
        rwa [show ((id : V3 → V3) - fun _ => x) ⁻¹' ((· + x) ⁻¹' (U ∩ Metric.ball x r)) = U ∩
          Metric.ball x r by ext z; simp [Metric.mem_ball, dist_eq_norm]] at h',
      fun h => (measurable_id.add (measurable_const (a := x))) h⟩
  have hvol : ∀ r : ℝ, volume.real (((· - x) '' U) ∩ Metric.ball 0 r) = volume.real (U ∩ Metric.ball
    x r) := fun r => by
    rw [hball r, show (· - x) '' (U ∩ Metric.ball x r) = (fun z : V3 => (-x) + z) '' (U ∩
      Metric.ball x r) by ext z; simp [sub_eq_add_neg, add_comm], volume_real_add_left]
  unfold sol
  have hex := exists_congr fun r => and_congr_right fun (_ : 0 < r) => and_congr (hmeas r) (hrad r)
  by_cases h1 : ∃ r, 0 < r ∧ MeasurableSet (U ∩ Metric.ball x r) ∧ radialNorm r x (U ∩ Metric.ball x
    r)
  · have h0 := hex.mpr h1; simp only [h0, h1, ↓reduceDIte]
    set r0 := Classical.choose h0; obtain ⟨hr0, hm0, hrad0⟩ := Classical.choose_spec h0
    set r1 := Classical.choose h1; obtain ⟨hr1, hm1, hrad1⟩ := Classical.choose_spec h1
    have heq1 := sol_spec (x := x) (C := U) (r := r0) hr0 ((hmeas r0).mp hm0) ((hrad r0).mp hrad0)
    have heq2 := sol_spec (x := x) (C := U) (r := r1) hr1 hm1 hrad1
    unfold sol at heq1 heq2; simp only [h1, ↓reduceDIte] at heq1 heq2; rw [hvol r0]; linarith
  · simp only [mt hex.mp h1, h1, ↓reduceDIte]

end PrivateHelpers

/-! ## 4. General `x : V3` Exported Theorems (Exact Legacy Signatures) -/

/-- `DARTSET_LEADS_INTO_FAN` (`PlanarityComponent.lean:381`). -/
theorem DARTSET_LEADS_INTO_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)} (hfan : FAN x V E)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    ∀ y ∈ ds, dartsetLeadsIntoFan x V E ds = dartLeadsInto x V E y.1 y.2 := by
  have hspec0 := (dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hcard)
    (fan80_shift hfan hfan80) (faceSet_shift_mem hfan hds)).2
  have hex : ∃ s : Set V3, ∀ y ∈ ds, s = dartLeadsInto x V E y.1 y.2 :=
    ⟨(· + x) '' dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds), fun y hy =>
      by
      have h1 : dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) =
          dartLeadsInto 0 (shiftV x V) (shiftE x E) (y.1 - x) (y.2 - x) := hspec0 (shiftPair x y)
            ⟨y, hy, rfl⟩
      rw [h1, dartLeadsInto_shift hfan (dart1_of_mem_face hfan hds hy)]; ext z; simp
        [Set.image_image]⟩
  exact Classical.epsilon_spec hex

private lemma dartsetLeadsIntoFan_shift {x : V3} {V : Set V3} {E : Set (Set V3)} {ds : Set (V3 ×
  V3)}
    (hfan : FAN x V E) (hcard : ∀ z ∈ V, 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) = (· - x) ''
      dartsetLeadsIntoFan x V E ds := by
  obtain ⟨y0, hy0⟩ := face_nonempty hfan hds
  rw [DARTSET_LEADS_INTO_FAN hfan hcard hfan80 hds y0 hy0,
    (dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hcard)
      (fan80_shift hfan hfan80) (faceSet_shift_mem hfan hds)).2 (shiftPair x y0) ⟨y0, hy0, rfl⟩]
  exact dartLeadsInto_shift hfan (dart1_of_mem_face hfan hds hy0)

/-- `dartset_leads_into_is_topological_component_yfan` (`PlanarityComponent.lean`). -/
theorem dartset_leads_into_is_topological_component_yfan {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)} (hfan : FAN x V E)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan x V E ds ∈ topologicalComponentYfan x V E := by
  have hds0 := faceSet_shift_mem hfan hds
  have hmem0 : dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) ∈
      topologicalComponentYfan 0 (shiftV x V) (shiftE x E) := by
    rw [(dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hcard) (fan80_shift
      hfan hfan80) hds0).1]
    exact ((faceCone_bijection_components (FAN_shift hfan) (card_shift x hcard) (fan80_shift hfan
      hfan80)).1 _ hds0).1
  rw [dartsetLeadsIntoFan_shift hfan hcard hfan80 hds, topologicalComponentYfan_shift] at hmem0
  exact (Set.image_injective.mpr (shiftPt x).injective).mem_set_image.mp hmem0

/-- `dartset_leads_into_subset_yfan` (`PlanarityComponent.lean`). -/
theorem dartset_leads_into_subset_yfan {x : V3} {V : Set V3} {E : Set (Set V3)} {ds : Set (V3 × V3)}
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V
      E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan x V E ds ⊆ yfan x V E :=
  topological_component_subset_yfan (dartset_leads_into_is_topological_component_yfan hfan hcard
    hfan80 hds)

/-- `PIIJBJK` (`ConformingAuto21.lean:828`): `FAN ∧ deg > 1 ∧ fan80 → conformingFan`. -/
theorem PIIJBJK (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E) :
    FAN x V E ∧ (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧ fan80 x V E →
      conformingFan x V E hfan := by
  rintro ⟨_, hcard, h80⟩
  obtain ⟨_, _, hbij0, hhs0, hsol0, hdiag0⟩ :=
    conformingFan_zero_of_fan80 (FAN_shift hfan) (card_shift x hcard) (fan80_shift hfan h80)
  have hinj_set : Function.Injective (fun s : Set V3 => (· - x) '' s) := Set.image_injective.mpr
    (shiftPt x).injective
  have hinj_pairset : Function.Injective (fun f : Set (V3 × V3) => (shiftPair x) '' f) :=
    Set.image_injective.mpr (shiftPair x).injective
  have hf1_eq : ∀ d ∈ dart1OfFan V E, f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x d) = shiftPair
    x (f1Fan x V E d) := fun d hd =>
    Prod.ext rfl (inverse1SigmaFan_shift hfan (Set.pair_comm d.1 d.2 ▸ hd))
  refine ⟨hcard, h80, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs0 : (· - x) '' s ∈ topologicalComponentYfan 0 (shiftV x V) (shiftE x E) := by
      rw [topologicalComponentYfan_shift]
      exact ⟨s, hs, rfl⟩
    obtain ⟨f0, ⟨hf0, hseq0⟩, huniq0⟩ := hbij0 _ hs0
    rw [hypermap_shift_faceSet hfan] at hf0; obtain ⟨f, hf, rfl⟩ := hf0
    exact ⟨f, ⟨hf, hinj_set (hseq0.trans (dartsetLeadsIntoFan_shift hfan hcard h80 hf))⟩,
      fun f' ⟨hf', hs'⟩ => hinj_pairset <| huniq0 _ ⟨faceSet_shift_mem hfan hf', by rw
        [dartsetLeadsIntoFan_shift hfan hcard h80 hf', hs']⟩⟩
  · intro f hf; apply hinj_set; dsimp only
    rw [← dartsetLeadsIntoFan_shift hfan hcard h80 hf, hhs0 _ (faceSet_shift_mem hfan hf),
      shift_image_eq_preimage]
    have haff : ∀ y ∈ f, affGt ({(0 : V3), (shiftPair x y).1, (shiftPair x y).2} : Set V3)
        {(f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x y)).2} = (· + x) ⁻¹' affGt ({x, y.1, y.2} :
          Set V3) {(f1Fan x V E y).2} :=
      fun y hy => by
        rw [show ({(0 : V3), (shiftPair x y).1, (shiftPair x y).2} : Set V3) = (· - x) '' {x, y.1,
          y.2} by ext z; simp [shiftPair, shiftPt],
          show ({(f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x y)).2} : Set V3) = (· - x) ''
            {(f1Fan x V E y).2} by
            rw [hf1_eq y (dart1_of_mem_face hfan hf hy)]; simp [shiftPair, shiftPt],
          affGt_shift_image, shift_image_eq_preimage]
    ext p; simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun hp y hy => by have h := hp (shiftPair x y) ⟨y, hy, rfl⟩; rwa [haff y hy] at h,
      fun hp _ ⟨y, hy, h⟩ => h ▸ by rw [haff y hy]; exact hp y hy⟩
  · intro f hf; dsimp only
    obtain ⟨hmeas0, hrad0, hsol_eq0⟩ := hsol0 _ (faceSet_shift_mem hfan hf)
    rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf] at hmeas0 hrad0 hsol_eq0
    refine ⟨fun r => by
        have hball : Metric.ball x r ∩ dartsetLeadsIntoFan x V E f =
            (· - x) ⁻¹' (Metric.ball (0 : V3) r ∩ ((· - x) '' dartsetLeadsIntoFan x V E f)) := by
          ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm,
            sub_zero, shift_image_eq_preimage, sub_add_cancel]
        rw [hball]; exact (measurable_id.sub (measurable_const (a := x))) (hmeas0 r),
      ?_, ?_⟩
    · obtain ⟨r, hr, _, hcl⟩ := hrad0
      refine ⟨r, hr, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
      obtain ⟨hz, hzb⟩ := hcl u ⟨⟨x + u, hu.1, by simp⟩, by simpa [Metric.mem_ball, dist_eq_norm,
        sub_zero] using hu.2⟩ t ht htn
      rw [shift_image_eq_preimage] at hz
      refine ⟨by simpa [zero_add, add_comm] using hz, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_ball, dist_eq_norm] using hzb
    · rw [← sol_shift, hsol_eq0]; congr 1
      rw [finsum_mem_image_inj (face_finite hfan hf) (shiftPair x).injective.injOn]
      exact finsum_mem_congr rfl fun y hy => by
        change azimFan 0 (shiftV x V) (shiftE x E) (y.1 - x) (y.2 - x) - Real.pi = azimFan x V E y.1
          y.2 - Real.pi
        rw [azimFan_shift hfan (dart1_of_mem_face hfan hf hy)]
  · intro f hf y hy z hz hyz
    obtain ⟨hnc0, hcase0⟩ := hdiag0 _ (faceSet_shift_mem hfan hf) (shiftPair x y) ⟨y, hy, rfl⟩
      (shiftPair x z) ⟨z, hz, rfl⟩ (fun h => hyz ((shiftPair x).injective h))
    refine ⟨fun h => hnc0 (collinear3_shift_iff.mpr h), ?_⟩
    rcases hcase0 with h1 | h2 | h3
    · rw [hf1_eq z (dart1_of_mem_face hfan hf hz)] at h1; exact Or.inl ((shiftPair x).injective h1)
    · rw [hf1_eq y (dart1_of_mem_face hfan hf hy)] at h2; exact Or.inr (Or.inl ((shiftPair
      x).injective h2))
    · right; right; rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf] at h3
      intro p hp
      have hpair : ({(shiftPair x y).1, (shiftPair x z).1} : Set V3) = (· - x) '' {y.1, z.1} := by
        ext q
        simp [shiftPair, shiftPt]
      rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, hpair, affGt_shift_image] at h3
      exact (shiftPt x).injective.mem_set_image.mp (h3 ⟨p, hp, rfl⟩)

/-- `SRPRNPL` (`ConformingAuto1.lean:504`): conforming fan hypermap is simple. -/
theorem SRPRNPL {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) :
    (hypermapOfFan x V E hfan).Simple := by
  have hsimp0 := simple_hypermapOfFan (FAN_shift hfan) (card_shift x hconf.1) (fan80_shift hfan
    hconf.2.1)
  intro d hd
  have h0 := hsimp0 (shiftPair x d) (by
    rw [hypermap_shift_darts hfan]
    exact Finset.mem_image_of_mem _ hd)
  have hnode0 : (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).node (shiftPair x d) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).node d :=
    orbitMap_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x) (fun _ ha =>
      hypermap_shift_nodeMap hfan ha) hd
  have hface0 : (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).face (shiftPair x d) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).face d :=
    orbitMap_conj (hypermapOfFan x V E hfan).faceMap_permutes (shiftPair x) (fun _ ha =>
      hypermap_shift_faceMap hfan ha) hd
  rw [hnode0, hface0, ← Set.image_inter (shiftPair x).injective, show ({shiftPair x d} : Set (V3 ×
    V3)) = (shiftPair x) '' {d} by simp] at h0
  exact Set.image_injective.mpr (shiftPair x).injective h0

/-- `WGVWSKE` (`ConformingAuto23.lean:1628`): conforming fan hypermap is connected. -/
theorem WGVWSKE (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) : (hypermapOfFan x V E hfan).Connected := by
  have hconn0 := numberOfComponents_hypermapOfFan_eq_one (FAN_shift hfan) (card_shift x hconf.1)
    (fan80_shift hfan hconf.2.1)
  unfold Hypermap.Connected Hypermap.numberOfComponents at hconn0 ⊢
  rwa [hypermap_shift_setOfComponents hfan, Set.ncard_image_of_injective _ (Set.image_injective.mpr
    (shiftPair x).injective)] at hconn0

/-- `GGRLKHP` (`ConformingAuto23.lean:1796`): conforming fan hypermap is planar. -/
theorem GGRLKHP (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) : (hypermapOfFan x V E hfan).Planar := by
  have heul0 := euler_comb_hypermapOfFan (FAN_shift hfan) (card_shift x hconf.1) (fan80_shift hfan
    hconf.2.1)
  have hinj := Set.image_injective.mpr (shiftPair x).injective
  unfold Hypermap.Planar; rw [WGVWSKE x V E hfan hconf, mul_one]
  dsimp only [Hypermap.numberOfNodes, Hypermap.numberOfEdges, Hypermap.numberOfFaces] at heul0 ⊢
  rwa [hypermap_shift_nodeSet hfan, hypermap_shift_edgeSet hfan, hypermap_shift_faceSet hfan,
    hypermap_shift_darts hfan,
    Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj,
      Set.ncard_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (shiftPair x).injective] at heul0

/-- `SUM_SOL_IN_FACE_SET_EQ_4PI` (`ConformingAuto6.lean:663`). -/
theorem SUM_SOL_IN_FACE_SET_EQ_4PI {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) :
    (∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet, sol x (dartsetLeadsIntoFan x V E f)) = 4 * Real.pi
      := by
  have hsum0 := sum_sol_faceCone_eq_four_pi (FAN_shift hfan) (card_shift x hconf.1) (fan80_shift
    hfan hconf.2.1)
  rw [hypermap_shift_faceSet hfan, finsum_mem_image_inj (hypermapOfFan x V E hfan).faceSet_finite
    (Set.image_injective.mpr (shiftPair x).injective).injOn] at hsum0
  rw [← hsum0]
  exact finsum_mem_congr rfl fun f hf => by
    rw [← sol_shift, ← dartsetLeadsIntoFan_shift hfan hconf.1 hconf.2.1 hf,
      (dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hconf.1)
        (fan80_shift hfan hconf.2.1) (faceSet_shift_mem hfan hf)).1]

/-- `SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET` (`ConformingAuto5.lean:54`). -/
theorem SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET {x : V3} {V : Set V3}
    {E : Set (Set V3)} (hfan : FAN x V E) (hconf : conformingFan x V E hfan) :
    (∑ᶠ f ∈ topologicalComponentYfan x V E, sol x f) =
      ∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet, sol x (dartsetLeadsIntoFan x V E f) := by
  have himg : topologicalComponentYfan x V E = (fun f => dartsetLeadsIntoFan x V E f) ''
    (hypermapOfFan x V E hfan).faceSet := by
    ext s; exact ⟨fun hs => let ⟨f, ⟨hf, h⟩, _⟩ := hconf.2.2.1 s hs; ⟨f, hf, h.symm⟩,
      fun ⟨f, hf, h⟩ => h ▸ dartset_leads_into_is_topological_component_yfan hfan hconf.1 hconf.2.1
        hf⟩
  have hinj : Set.InjOn (fun f => dartsetLeadsIntoFan x V E f) (hypermapOfFan x V E hfan).faceSet :=
    fun f1 hf1 f2 hf2 heq => by
    obtain ⟨_, _, huniq⟩ := hconf.2.2.1 _ (dartset_leads_into_is_topological_component_yfan hfan
      hconf.1 hconf.2.1 hf1)
    exact (huniq f1 ⟨hf1, rfl⟩).trans (huniq f2 ⟨hf2, heq⟩).symm
  rw [himg, finsum_mem_image_inj (hypermapOfFan x V E hfan).faceSet_finite hinj]

/-- `SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN` (`ConformingAuto7.lean:409`). -/
theorem SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN {x : V3} {V : Set V3} {E : Set (Set V3)} {f : Set (V3 ×
  V3)}
    (hfan : FAN x V E) (hf : f ∈ (hypermapOfFan x V E hfan).nodeSet)
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    (∑ᶠ y ∈ f, azimFan x V E y.1 y.2) = 2 * Real.pi := by
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hsum0 := (node_orbit_full_and_sum_azim_two_pi (FAN_shift hfan) (card_shift x hcard)
    (by rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd0)).2
  rw [show (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).node (shiftPair x d0) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).node d0 from
        orbitMap_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x) (fun _ ha =>
          hypermap_shift_nodeMap hfan ha) hd0,
    finsum_mem_image_inj (Hypermap.node_finite (hypermapOfFan x V E hfan) d0) (shiftPair
      x).injective.injOn] at hsum0
  rw [← hsum0]
  exact finsum_mem_congr rfl fun _ ⟨n, hy⟩ => hy ▸
    (azimFan_shift hfan ((finite_dart1_fan hfan).mem_toFinset.mp ((hypermapOfFan x V E
      hfan).nodeMap_permutes.pow_apply_mem n hd0))).symm

/-- `DARTSET_LEADS_INTO_SUBSET_WDART_FAN` (`ConformingAuto1.lean:299`). -/
theorem DARTSET_LEADS_INTO_SUBSET_WDART_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)} {y : V3 × V3} (hfan : FAN x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) (hy : y ∈ ds) (hconf : conformingFan x V E hfan)
      :
    dartsetLeadsIntoFan x V E ds ⊆ wDartFan x V E (x, y.1, y.2, sigmaFan x V E y.1 y.2) := by
  have hfan0 := FAN_shift hfan; have hcard0 := card_shift x hconf.1; have h80_0 := fan80_shift hfan
    hconf.2.1
  have hds0 := faceSet_shift_mem hfan hds; have hy1 := dart1_of_mem_face hfan hds hy
  have hcv := hconf.1 y.1 (fan_mem_of_edge hfan hy1).1
  set v0 := y.1 - x; set w0 := y.2 - x; set z0 := sigmaFan 0 (shiftV x V) (shiftE x E) v0 w0
  have hv0w0 : {v0, w0} ∈ shiftE x E := pair_mem_shiftE.mpr hy1
  have hcv0 : 1 < (setOfEdge v0 (shiftV x V) (shiftE x E)).ncard := by
    rw [ncard_setOfEdge_shift]
    exact hcv
  have hv0z0 : {v0, z0} ∈ shiftE x E := (properties_of_setOfEdge_fan 0 (shiftV x V) (shiftE x E) v0
    z0 hfan0).mpr
    (SIGMA_FAN (fun he => by rw [he, Set.ncard_singleton] at hcv0; omega) hfan0
      ((properties_of_setOfEdge_fan 0 (shiftV x V) (shiftE x E) v0 w0 hfan0).mp hv0w0)).1
  have hprev_mem : (z0, v0) ∈ (shiftPair x) '' ds := by
    have hz0v0 : {z0, v0} ∈ shiftE x E := Set.pair_comm v0 z0 ▸ hv0z0
    set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0
    have hfmap : H0.faceMap (z0, v0) = (v0, w0) := by
      rw [hypermapOfFan_faceMap_apply hfan0 ((finite_dart1_fan hfan0).mem_toFinset.mpr hz0v0)]
      refine Prod.ext ?_ ?_
      · rfl
      dsimp only [fFanPair]
      rw [← inverse_sigma_fan_eq_inverse1 hfan0 hv0z0]
      exact (INVERSE1_SIGMA_FAN hfan0).2.2 w0 hv0w0
    obtain ⟨d0, _, hds0_eq⟩ := hds0
    have hvw_f0 : (v0, w0) ∈ H0.face d0 := by
      change (v0, w0) ∈ orbitMap H0.faceMap d0
      rw [hds0_eq]
      exact ⟨y, hy, rfl⟩
    have heq : H0.face d0 = H0.face (z0, v0) :=
      (Hypermap.face_eq_of_mem H0 hvw_f0).trans (Hypermap.face_eq_of_mem H0 ⟨1, by simpa using
        hfmap⟩).symm
    rw [← hds0_eq]; change (z0, v0) ∈ H0.face d0; rw [heq]; exact ⟨0, by simp⟩
  intro p hp
  have hp0 : p - x ∈ faceCone ((shiftPair x) '' ds) := by
    rw [← (dartsetLeadsIntoFan_zero_eq_faceCone hfan0 hcard0 h80_0 hds0).1,
      dartsetLeadsIntoFan_shift hfan hconf.1 hconf.2.1 hds]
    exact ⟨p, hp, rfl⟩
  simp only [faceCone, Set.mem_iInter] at hp0
  have hp_w0 : p - x ∈ wedge 0 v0 w0 z0 := by
    rw [wedge_eq_inter_halfSpaces (hfan0.2.2.2.2.1 _ hv0w0) (hfan0.2.2.2.2.1 _ hv0z0) (h80_0 v0 w0
      hv0w0).1 (h80_0 v0 w0 hv0w0).2]
    exact ⟨hp0 (v0, w0) ⟨y, hy, rfl⟩, hp0 (z0, v0) hprev_mem⟩
  unfold wDartFan; simp only [gt_iff_lt, hcv, ↓reduceIte, wedge]
  exact ⟨fun hcol => hp_w0.1 (collinear3_shift_iff.mpr hcol),
    by rw [azim_sub_self x y.1 y.2 p]; exact hp_w0.2.1,
    by rw [azim_sub_self x y.1 y.2 p, azim_sub_self x y.1 y.2 (sigmaFan x V E y.1 y.2), ←
      sigmaFan_shift hfan hy1]; exact hp_w0.2.2⟩

/-- `aff_gt_1_3_subset_dart_leads_into_fan` (`PlanarityAuto12.lean:270`). -/
theorem aff_gt_1_3_subset_dart_leads_into_fan (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u w : V3) (hfan : FAN x V E) (hvu : {v, u} ∈ E) (huw : {u, w} ∈ E)
    (hsigma : sigmaFan x V E u w = v) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E) :
    affGt ({x} : Set V3) ({v, u, w} : Set V3) ⊆ dartLeadsInto x V E u w := by
  have hfan0 := FAN_shift hfan; have hcard0 := card_shift x hcard; have h80_0 := fan80_shift hfan
    hfan80
  set v0 := v - x; set u0 := u - x; set w0 := w - x
  have hv0u0 : {v0, u0} ∈ shiftE x E := pair_mem_shiftE.mpr hvu; have hu0w0 : {u0, w0} ∈ shiftE x E
    := pair_mem_shiftE.mpr huw
  have hσ0 : sigmaFan 0 (shiftV x V) (shiftE x E) u0 w0 = v0 := by rw [sigmaFan_shift hfan huw,
    hsigma]
  set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0
  have hd1H : (v0, u0) ∈ H0.darts := (finite_dart1_fan hfan0).mem_toFinset.mpr hv0u0
  set f := H0.face (v0, u0); have hf : f ∈ H0.faceSet := ⟨(v0, u0), hd1H, rfl⟩
  have hvu_mem : (v0, u0) ∈ f := ⟨0, by simp⟩
  have huw_mem : (u0, w0) ∈ f := ⟨1, by
    rw [pow_one, hypermapOfFan_faceMap_eq hfan0 hd1H]
    exact Prod.ext rfl (by dsimp only [fFanPair]; rw [← inverse_sigma_fan_eq_inverse1 hfan0
      (Set.pair_comm v0 u0 ▸ hv0u0), ← hσ0]; exact (INVERSE1_SIGMA_FAN hfan0).2.2 w0 hu0w0)⟩
  have hw_mem : (w0, inverse1SigmaFan 0 (shiftV x V) (shiftE x E) w0 u0) ∈ f := by
    obtain ⟨n, hn⟩ := huw_mem; exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hn, ←
      f1Fan_eq_faceMap hfan0 (d := (u0, w0)) hu0w0]; rfl⟩
  have hvw_ne : v0 ≠ w0 := fun heq => by
    have h0 := (h80_0 u0 w0 hu0w0).1
    rw [hσ0, heq, azim_self] at h0
    linarith
  have hvu_ne := edge_ne_of_fan hfan0 hv0u0; have huw_ne := edge_ne_of_fan hfan0 hu0w0
  intro p hp
  have hp0 : p - x ∈ affGt ({(0 : V3)} : Set V3) {v0, u0, w0} := by
    rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, show ({v0, u0, w0} : Set V3) = (· - x)
      '' {v, u, w} by ext z; simp [v0, u0, w0],
      affGt_shift_image]; exact ⟨p, hp, rfl⟩
  have hdis0 : Disjoint ({(0 : V3)} : Set V3) {v0, u0, w0} := Set.disjoint_singleton_left.mpr <| by
    rintro (h | h | h)
    · exact hfan0.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan0 hv0u0).1)
    · exact hfan0.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan0 hu0w0).1)
    · exact hfan0.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan0 hu0w0).2)
  rw [AFF_GT_1_3 0 v0 u0 w0 hdis0] at hp0; obtain ⟨_, t2, t3, t4, ht2, ht3, ht4, _, hpeq⟩ := hp0;
    simp only [smul_zero, zero_add] at hpeq
  have hp_cone : p - x ∈ faceCone f := by
    simp only [faceCone, Set.mem_iInter]; intro d hd
    change 0 < dotV (crossV d.1 d.2) (p - x); rw [hpeq, dotV_add_right, dotV_add_right,
      dotV_smul_right, dotV_smul_right, dotV_smul_right]
    have hge : ∀ q ∈ f, 0 ≤ dotV (crossV d.1 d.2) q.1 := fun q hq => by
      by_cases h1 : q.1 = d.1; · rw [h1, crossV_dot_self_left]
      by_cases h2 : q.1 = d.2; · rw [h2, crossV_dot_self_right]
      exact (face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hq h1 h2).le
    have hge_v := hge _ hvu_mem; have hge_u := hge _ huw_mem; have hge_w := hge _ hw_mem
    by_cases hv_out : v0 ≠ d.1 ∧ v0 ≠ d.2
    · nlinarith [face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hvu_mem hv_out.1 hv_out.2]
    by_cases hu_out : u0 ≠ d.1 ∧ u0 ≠ d.2
    · nlinarith [face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd huw_mem hu_out.1 hu_out.2]
    have hw_out : w0 ≠ d.1 ∧ w0 ≠ d.2 := by
      push Not at hv_out hu_out; by_cases hvd1 : v0 = d.1
      · have hud2 := hu_out (hvd1 ▸ hvu_ne.symm); exact ⟨fun h => hvw_ne (hvd1.trans h.symm), fun h
        => huw_ne (hud2.trans h.symm)⟩
      · have hvd2 := hv_out hvd1
        have hud1 : u0 = d.1 := by by_contra h; exact hvu_ne (hvd2.trans (hu_out h).symm)
        exact ⟨fun h => huw_ne (hud1.trans h.symm), fun h => hvw_ne (hvd2.trans h.symm)⟩
    nlinarith [face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hw_mem hw_out.1 hw_out.2]
  rw [← ((faceCone_bijection_components hfan0 hcard0 h80_0).1 f hf).2 (u0, w0) huw_mem,
    ← dartLeadsInto_zero_eq_compOfDart hfan0 hcard0 h80_0 hu0w0,
    dartLeadsInto_shift hfan huw] at hp_cone
  exact (shiftPt x).injective.mem_set_image.mp hp_cone

/-- `PROPERTIES_TRIANGLE_FAN` (`PlanarityAuto14.lean:368`). -/
theorem PROPERTIES_TRIANGLE_FAN {x v u w : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hvu : {v, u} ∈ E) (huw : {u, w} ∈ E)
    (hwv : {w, v} ∈ E) (hsigma : sigmaFan x V E u w = v)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E) :
    sigmaFan x V E v u = w ∧ sigmaFan x V E w v = u := by
  have hconf := PIIJBJK x V E hfan ⟨hfan, hcard, hfan80⟩; set H := hypermapOfFan x V E hfan
  set f := H.face (v, u); have hf : f ∈ H.faceSet := ⟨(v, u), (finite_dart1_fan
    hfan).mem_toFinset.mpr hvu, rfl⟩
  have hf1_vu : f1Fan x V E (v, u) = (u, w) := Prod.ext rfl (by
    rw [← hsigma]
    exact (INVERSE1_SIGMA_FAN hfan).2.2 w huw)
  have huw_mem : (u, w) ∈ f := ⟨1, by rw [pow_one, ← f1Fan_eq_faceMap hfan hvu, hf1_vu]⟩
  set z := f1Fan x V E (u, w)
  have hz_mem : z ∈ f := by obtain ⟨n, hn⟩ := huw_mem; exact ⟨n + 1, by rw [pow_succ',
    Equiv.Perm.mul_apply, hn, ← f1Fan_eq_faceMap hfan huw]⟩
  have hvw_ne := edge_ne_of_fan hfan (Set.pair_comm w v ▸ hwv)
  obtain ⟨hnc, hdiag⟩ := hconf.2.2.2.2.2 f hf (v, u) ⟨0, by simp⟩ z hz_mem (fun h => hvw_ne
    (congrArg Prod.fst h))
  rcases hdiag with h1 | h2 | h3
  · have hz2 : inverse1SigmaFan x V E w u = v := (congrArg Prod.fst h1).symm
    have hinv_vw : inverse1SigmaFan x V E v w = u := by simpa [f1Fan, z, hz2] using (congrArg
      Prod.snd h1).symm
    exact ⟨hinv_vw ▸ (INVERSE1_SIGMA_FAN hfan).2.1 w (Set.pair_comm w v ▸ hwv),
      hz2 ▸ (INVERSE1_SIGMA_FAN hfan).2.1 u (Set.pair_comm u w ▸ huw)⟩
  · rw [hf1_vu] at h2; exact absurd (congrArg Prod.fst h2).symm (edge_ne_of_fan hfan huw)
  · obtain ⟨m, hm⟩ := exists_in_aff_gt hnc
    have hdis : Disjoint ({x} : Set V3) {v, w} := Set.disjoint_singleton_left.mpr fun h =>
      h.elim (fun h => hnc (h ▸ collinear3_of_eq rfl)) (fun h => hnc (h ▸ collinear3_pair_left rfl))
    exact False.elim ((dartset_leads_into_subset_yfan hfan hcard hfan80 hf (h3 hm)).2
      (AFF_GE_SUBSET_XFAN x V E w v hwv (Set.pair_comm v w ▸ aff_gt_subset_aff_ge hdis hm)))

end Kepler.Text
end

/-! ### Section: `SplitFanDiag` -/
section

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set

/-! ## 1. Cyclic-order insertion lemma for `sigmaFan` -/

private theorem fan_ne_zero' {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v : V3} (hv : v ∈ V) : v ≠ 0 :=
  fun h => hfan.2.2.2.1 (h ▸ hv)

private theorem fan6_edge' {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (he : {v, w} ∈ E) : ¬ Collinear3 0 v w :=
  hfan.2.2.2.2.1 {v, w} he

private theorem azim_refl' (v w : V3) : azim 0 v w w = 0 := by
  by_cases h : Collinear3 0 v w
  · unfold azim; simp [h]
  · exact (azim_eq_zero_iff h h).mpr (by
      have h0v : (0 : V3) ≠ v := fun he => h (collinear3_of_eq he.symm)
      have hw0 : w ≠ 0 := fun he => h (collinear3_pair_left he)
      have hwv : w ≠ v := fun he => h (collinear3_pair_right he)
      exact (affGt_pair_iff h0v hw0 hwv).mpr ⟨1, one_pos, 0, by simp⟩)

private theorem azim_pos_of_ne_edges {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v a b : V3} (ha : {v, a} ∈ E) (hb : {v, b} ∈ E) (hne : a ≠ b) :
    0 < azim 0 v a b := by
  have h0 := azim_nonneg 0 v a b
  rcases eq_or_lt_of_le h0 with h | h
  · exfalso
    have hEq := unique_azim_point_fan hfan ha hb ha (by rw [← h, azim_refl'])
    exact hne hEq.symm
  · exact h

/-- Inserting a new neighbor `c` strictly inside the open sector `(a, σ_v a)` at vertex `v0`
updates `sigmaFan` at `a` and `c` only, splits `azim 0 v0 a b` into two positive pieces,
and leaves `sigmaFan` unchanged at every other neighbor `y ≠ a`. -/
private theorem sigmaFan_insert_between {V : Set V3} {E E1 : Set (Set V3)}
    (hfan : FAN 0 V E) (hfan1 : FAN 0 V E1)
    {v0 a c : V3} (ha : {v0, a} ∈ E)
    (hcard_v : 1 < (setOfEdge v0 V E).ncard)
    (hsoe : setOfEdge v0 V E1 = insert c (setOfEdge v0 V E))
    (hc_not : c ∉ setOfEdge v0 V E)
    (hc_edge : {v0, c} ∈ E1)
    (hsubE : E ⊆ E1)
    (h0_ac : 0 < azim 0 v0 a c)
    (hlt_ab : azim 0 v0 a c < azim 0 v0 a (sigmaFan 0 V E v0 a)) :
    let b := sigmaFan 0 V E v0 a
    sigmaFan 0 V E1 v0 a = c ∧
    sigmaFan 0 V E1 v0 c = b ∧
    0 < azim 0 v0 c b ∧
    azim 0 v0 c b < azim 0 v0 a b ∧
    (∀ y ∈ setOfEdge v0 V E, y ≠ a → sigmaFan 0 V E1 v0 y = sigmaFan 0 V E v0 y) := by
  intro b
  have haS : a ∈ setOfEdge v0 V E := (properties_of_setOfEdge_fan 0 V E v0 a hfan).mp ha
  have haS1 : a ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert_of_mem c haS
  have hcS1 : c ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert c _
  have hne_sing : setOfEdge v0 V E ≠ {a} := by
    intro h; rw [h, Set.ncard_singleton] at hcard_v; omega
  obtain ⟨hbS, hba, hbmin⟩ := SIGMA_FAN hne_sing hfan haS
  have hbE : {v0, b} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 b hfan).mpr hbS
  have hbS1 : b ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert_of_mem c hbS
  have hca : c ≠ a := fun h => hc_not (h ▸ haS)
  have hcb : c ≠ b := fun h => hc_not (h ▸ hbS)
  have hne_sing1 : ∀ u ∈ setOfEdge v0 V E1, setOfEdge v0 V E1 ≠ {u} := by
    intro u _ hsing
    have hle : (setOfEdge v0 V E).ncard ≤ (setOfEdge v0 V E1).ncard := by
      refine Set.ncard_le_ncard (by rw [hsoe]; exact Set.subset_insert _ _) ?_
      exact (hfan1.2.2.1.1).subset (fun z hz => hz.2)
    rw [hsing, Set.ncard_singleton] at hle
    omega
  have hnc_a : ¬ Collinear3 0 v0 a := fan6_edge' hfan1 (hsubE ha)
  have hnc_b : ¬ Collinear3 0 v0 b := fan6_edge' hfan1 (hsubE hbE)
  have hnc_c : ¬ Collinear3 0 v0 c := fan6_edge' hfan1 hc_edge
  -- (1) `sigmaFan 0 V E1 v0 a = c`
  have hσ_a : sigmaFan 0 V E1 v0 a = c := by
    apply UNIQUE_SIGMA_FAN (hne_sing1 a haS1) hfan1 haS1 hcS1 hca
    intro w1 hw1 hw1a
    rw [hsoe, Set.mem_insert_iff] at hw1
    rcases hw1 with rfl | hw1E
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hlt_ab (hbmin w1 hw1E hw1a))
  -- (2) `azim 0 v0 a b = azim 0 v0 a c + azim 0 v0 c b`
  have hadd_ab : azim 0 v0 a b = azim 0 v0 a c + azim 0 v0 c b :=
    azim_add_of_le hnc_a hnc_c hnc_b (le_of_lt hlt_ab)
  have hcb_pos : 0 < azim 0 v0 c b := by linarith
  have hcb_lt : azim 0 v0 c b < azim 0 v0 a b := by linarith
  -- (3) `sigmaFan 0 V E1 v0 c = b`
  have hσ_c : sigmaFan 0 V E1 v0 c = b := by
    apply UNIQUE_SIGMA_FAN (hne_sing1 c hcS1) hfan1 hcS1 hbS1 hcb.symm
    intro w1 hw1 hw1c
    rw [hsoe, Set.mem_insert_iff] at hw1
    rcases hw1 with rfl | hw1E
    · exact absurd rfl hw1c
    · have hw1E' : {v0, w1} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 w1 hfan).mpr hw1E
      have hnc_w1 : ¬ Collinear3 0 v0 w1 := fan6_edge' hfan1 (hsubE hw1E')
      by_cases hw1a : w1 = a
      · rw [hw1a]
        have hcomp := azim_compl hnc_a hnc_c
        have hne0 : azim 0 v0 a c ≠ 0 := h0_ac.ne'
        rw [ite_eq_right hne0] at hcomp
        have hlt2pi := azim_lt_two_pi 0 v0 a b
        linarith
      · have hle_bw : azim 0 v0 a b ≤ azim 0 v0 a w1 := hbmin w1 hw1E hw1a
        have hadd_aw : azim 0 v0 a w1 = azim 0 v0 a c + azim 0 v0 c w1 :=
          azim_add_of_le hnc_a hnc_c hnc_w1 (le_of_lt (lt_of_lt_of_le hlt_ab hle_bw))
        linarith
  -- (4) `sigmaFan 0 V E1 v0 y = sigmaFan 0 V E v0 y` for `y ∈ setOfEdge v0 V E`, `y ≠ a`
  refine ⟨hσ_a, hσ_c, hcb_pos, hcb_lt, fun y hyS hya => ?_⟩
  have hyE : {v0, y} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 y hfan).mpr hyS
  have hyS1 : y ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert_of_mem c hyS
  have hne_sing_y : setOfEdge v0 V E ≠ {y} := by
    intro h; rw [h, Set.ncard_singleton] at hcard_v; omega
  obtain ⟨hsS, hsy, hsmin⟩ := SIGMA_FAN hne_sing_y hfan hyS
  have hsS1 : sigmaFan 0 V E v0 y ∈ setOfEdge v0 V E1 := by
    rw [hsoe]; exact Set.mem_insert_of_mem c hsS
  apply UNIQUE_SIGMA_FAN (hne_sing1 y hyS1) hfan1 hyS1 hsS1 hsy
  intro w1 hw1 hw1y
  rw [hsoe, Set.mem_insert_iff] at hw1
  rcases hw1 with hw1c | hw1E
  · -- Compare `azim 0 v0 y (sigmaFan y) ≤ azim 0 v0 y a < azim 0 v0 y c`
    rw [hw1c]
    have hnc_y : ¬ Collinear3 0 v0 y := fan6_edge' hfan1 (hsubE hyE)
    have hle_sa : azim 0 v0 y (sigmaFan 0 V E v0 y) ≤ azim 0 v0 y a := hsmin a haS hya.symm
    have hle_by : azim 0 v0 a b ≤ azim 0 v0 a y := hbmin y hyS hya
    have hadd_ay : azim 0 v0 a y = azim 0 v0 a c + azim 0 v0 c y :=
      azim_add_of_le hnc_a hnc_c hnc_y (le_of_lt (lt_of_lt_of_le hlt_ab hle_by))
    have hay_pos : 0 < azim 0 v0 a y := azim_pos_of_ne_edges hfan1 (hsubE ha) (hsubE hyE) hya.symm
    have hcy_pos : 0 < azim 0 v0 c y :=
      azim_pos_of_ne_edges hfan1 hc_edge (hsubE hyE) (fun h => hc_not (h ▸ hyS))
    have hcomp_ya := azim_compl hnc_a hnc_y
    rw [ite_eq_right hay_pos.ne'] at hcomp_ya
    have hcomp_yc := azim_compl hnc_c hnc_y
    rw [ite_eq_right hcy_pos.ne'] at hcomp_yc
    linarith
  · exact hsmin w1 hw1E hw1y

/-! ## 2. Master Diagonal-Split Theorem for Fully Surrounded Fans -/

private theorem affGe_empty_subset_singleton {x : V3} (hx0 : x ≠ 0) :
    affGe ({(0 : V3)} : Set V3) ∅ ⊆ affGe ({(0 : V3)} : Set V3) {x} := by
  intro y hy
  have hy0 : y = 0 := by
    obtain ⟨f', hfin, hsum, -, hone⟩ := hy
    have hto : hfin.toFinset = ({(0 : V3)} : Finset V3) := by ext z; simp
    rw [hto, Finset.sum_singleton] at hsum hone
    rw [hsum, hone, one_smul]
  rw [hy0]
  have h0x : (0 : V3) ≠ x := hx0.symm
  have hfin : ({(0 : V3)} ∪ ({x} : Set V3)).Finite :=
    (Set.finite_singleton 0).union (Set.finite_singleton x)
  have hto : hfin.toFinset = ({(0 : V3), x} : Finset V3) := by ext z; simp; tauto
  refine ⟨fun z => if z = 0 then 1 else 0, hfin, ?_, ?_, ?_⟩
  · rw [hto, Finset.sum_pair h0x]; simp [h0x.symm]
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [h0x.symm]
  · rw [hto, Finset.sum_pair h0x]; simp [h0x.symm]

private theorem splitFanDiag_fan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ z ∈ V, 1 < (setOfEdge z V E).ncard)
    {w w1 : V3} (hwV : w ∈ V) (hw1V : w1 ∈ V) (hw1_ne_w : w1 ≠ w)
    (hdiag_not : ({w, w1} : Set V3) ∉ E)
    (hnc_ww1 : ¬ Collinear3 0 w w1)
    (hdiag_yfan : affGt ({(0 : V3)} : Set V3) {w, w1} ⊆ yfan 0 V E) :
    FAN 0 V (insert ({w, w1} : Set V3) E) := by
  have ⟨hsubV, hgraph, hfan1', hfan2', hfan6', hfan7'⟩ := hfan
  refine ⟨?_, ?_, hfan1', hfan2', ?_, ?_⟩
  · rintro z ⟨e, he, hze⟩
    rcases Set.mem_insert_iff.mp he with rfl | heE
    · rcases hze with rfl | rfl <;> assumption
    · exact hsubV (Set.mem_sUnion.mpr ⟨e, heE, hze⟩)
  · intro e he
    rcases Set.mem_insert_iff.mp he with rfl | heE
    · refine ⟨Set.toFinite ({w, w1} : Set V3), ?_⟩
      have hto : (Set.toFinite ({w, w1} : Set V3)).toFinset = ({w, w1} : Finset V3) := by
        ext z; simp
      rw [hto, Finset.card_pair hw1_ne_w.symm]
    · exact hgraph e heE
  · intro e he
    rcases Set.mem_insert_iff.mp he with rfl | heE
    · exact hnc_ww1
    · exact hfan6' e heE
  · have hoff : ∀ e ∈ E ∪ {s | ∃ z ∈ V, s = {z}},
        affGe ({(0 : V3)} : Set V3) e ⊆ xfan 0 V E := by
      rintro e (heE | ⟨z, hzV, rfl⟩)
      · intro y hy; exact ⟨e, heE, hy⟩
      · have hcz := hcard z hzV
        have hne_emp : (setOfEdge z V E).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Set.ncard_empty] at hcz; omega
        obtain ⟨z', hz'⟩ := hne_emp
        have hzz' : {z, z'} ∈ E := (properties_of_setOfEdge_fan 0 V E z z' hfan).mpr hz'
        have hnc_zz' : ¬ Collinear3 0 z z' := fan6_edge' hfan hzz'
        intro y hy
        refine ⟨{z, z'}, hzz', ?_⟩
        rw [aff_ge_eq_aff_gt_union_aff_ge hnc_zz']
        exact Set.mem_union_left _ (Set.mem_union_right _ hy)
    have hpair_inter : ∀ e ∈ E ∪ {s | ∃ z ∈ V, s = {z}},
        affGe ({(0 : V3)} : Set V3) {w, w1} ∩ affGe ({(0 : V3)} : Set V3) e =
          affGe ({(0 : V3)} : Set V3) ({w, w1} ∩ e) := by
      intro e he
      have hw_mem : ({w} : Set V3) ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := Or.inr ⟨w, hwV, rfl⟩
      have hw1_mem : ({w1} : Set V3) ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := Or.inr ⟨w1, hw1V, rfl⟩
      have hdis_gt : Disjoint (affGt ({(0 : V3)} : Set V3) {w, w1})
          (affGe ({(0 : V3)} : Set V3) e) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        exact (hdiag_yfan hy1).2 (hoff e he hy2)
      have hnot_both : ¬ (w ∈ e ∧ w1 ∈ e) := by
        rintro ⟨hwe, hw1e⟩
        rcases he with heE | ⟨z, _, rfl⟩
        · obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hgraph heE
          have heq : ({a, b} : Set V3) = {w, w1} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwe hw1e ⊢
            rcases hwe with hwe1 | hwe2 <;> rcases hw1e with hw1e1 | hw1e2
            · exact absurd (hwe1.trans hw1e1.symm) hw1_ne_w.symm
            · rw [← hwe1, ← hw1e2]
            · rw [← hwe2, ← hw1e1]; tauto
            · exact absurd (hwe2.trans hw1e2.symm) hw1_ne_w.symm
          exact hdiag_not (heq ▸ heE)
        · exact hw1_ne_w (hw1e.trans hwe.symm)
      rw [aff_ge_eq_aff_gt_union_aff_ge hnc_ww1, Set.union_inter_distrib_right,
        Set.union_inter_distrib_right, hdis_gt.inter_eq, Set.empty_union,
        hfan7' {w} hw_mem e he, hfan7' {w1} hw1_mem e he]
      by_cases hwe : w ∈ e
      · have hw1e : w1 ∉ e := fun h => hnot_both ⟨hwe, h⟩
        have h1 : ({w} : Set V3) ∩ e = {w} := Set.singleton_inter_of_mem hwe
        have h2 : ({w1} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hw1e
        have h3 : ({w, w1} : Set V3) ∩ e = {w} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hz⟩
            · rfl
            · exact absurd hz hw1e
          · rintro rfl; exact ⟨Or.inl rfl, hwe⟩
        rw [h1, h2, h3]
        exact Set.union_eq_left.mpr (affGe_empty_subset_singleton (fan_ne_zero' hfan hwV))
      · by_cases hw1e : w1 ∈ e
        · have h1 : ({w} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hwe
          have h2 : ({w1} : Set V3) ∩ e = {w1} := Set.singleton_inter_of_mem hw1e
          have h3 : ({w, w1} : Set V3) ∩ e = {w1} := by
            ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl, hz⟩
              · exact absurd hz hwe
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hw1e⟩
          rw [h1, h2, h3]
          exact Set.union_eq_right.mpr (affGe_empty_subset_singleton (fan_ne_zero' hfan hw1V))
        · have h1 : ({w} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hwe
          have h2 : ({w1} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hw1e
          have h3 : ({w, w1} : Set V3) ∩ e = ∅ := by
            ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro (rfl | rfl) <;> assumption
          rw [h1, h2, h3, Set.union_self]
    intro e1 he1 e2 he2
    have hsplit_mem : ∀ e, e ∈ insert ({w, w1} : Set V3) E ∪ {s | ∃ z ∈ V, s = {z}} →
        e = {w, w1} ∨ e ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := by
      rintro e (heE1 | heV)
      · rcases Set.mem_insert_iff.mp heE1 with rfl | heE
        · exact Or.inl rfl
        · exact Or.inr (Or.inl heE)
      · exact Or.inr (Or.inr heV)
    rcases hsplit_mem e1 he1 with rfl | he1' <;> rcases hsplit_mem e2 he2 with rfl | he2'
    · simp
    · exact hpair_inter e2 he2'
    · rw [Set.inter_comm, hpair_inter e1 he1', Set.inter_comm]
    · exact hfan7' e1 he1' e2 he2'

private theorem splitFanDiag_darts {V : Set V3} {E : Set (Set V3)}
    {w w1 : V3} (hw1_ne_w : w1 ≠ w)
    (hfan1 : ∀ z ∈ V, 1 < (setOfEdge z V (insert ({w, w1} : Set V3) E)).ncard) :
    dartOfFan V (insert ({w, w1} : Set V3) E) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
  let E1 := insert ({w, w1} : Set V3) E
  have hdart1_eq : dart1OfFan V E1 = dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
    ext d
    simp only [dart1OfFan, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, E1]
    constructor
    · rintro (heq | hE)
      · right
        have h1 : d.1 ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert d.1 {d.2}
        have h2 : d.2 ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem d.1 rfl
        have hne : d.1 ≠ d.2 := by
          intro h; rw [h] at heq
          have hc : ({w, w1} : Set V3).ncard = 2 := Set.ncard_pair hw1_ne_w.symm
          rw [← heq] at hc; simp at hc
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inr (Prod.ext h1 h2)
        · exact Or.inl (Prod.ext h1 h2)
        · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl hE
    · rintro (hE | rfl | rfl)
      · exact Or.inr hE
      · exact Or.inl (Set.pair_comm w1 w)
      · exact Or.inl rfl
  rw [← hdart1_eq]
  ext d
  simp only [dartOfFan, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨-, hdV, hemp⟩ | hd1)
    · exfalso; have h1 := hfan1 d.1 hdV; rw [hemp, Set.ncard_empty] at h1; omega
    · exact hd1
  · exact Or.inr

private theorem splitFanDiag_setOfEdge {V : Set V3} {E : Set (Set V3)}
    {w w1 : V3} (hwV : w ∈ V) (hw1V : w1 ∈ V) (hw1_ne_w : w1 ≠ w) :
    setOfEdge w1 V (insert ({w, w1} : Set V3) E) = insert w (setOfEdge w1 V E) ∧
    setOfEdge w V (insert ({w, w1} : Set V3) E) = insert w1 (setOfEdge w V E) ∧
    (∀ z, z ≠ w → z ≠ w1 →
      setOfEdge z V (insert ({w, w1} : Set V3) E) = setOfEdge z V E) := by
  let E1 := insert ({w, w1} : Set V3) E
  refine ⟨?_, ?_, ?_⟩
  · ext z; simp only [setOfEdge, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨heq | hE, hzV⟩
      · left
        have hz : z ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w1 rfl
        have hne : w1 ≠ z := by
          intro h; rw [← h] at heq
          have hc : ({w, w1} : Set V3).ncard = 2 := Set.ncard_pair hw1_ne_w.symm
          rw [← heq] at hc; simp at hc
        rcases hz with hzw | hzw1
        · exact hzw
        · exact absurd hzw1.symm hne
      · exact Or.inr ⟨hE, hzV⟩
    · rintro (hzw | ⟨hE, hzV⟩)
      · rw [hzw]; exact ⟨Or.inl (Set.pair_comm w1 w), hwV⟩
      · exact ⟨Or.inr hE, hzV⟩
  · ext z; simp only [setOfEdge, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨heq | hE, hzV⟩
      · left
        have hz : z ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w rfl
        have hne : w ≠ z := by
          intro h; rw [← h] at heq
          have hc : ({w, w1} : Set V3).ncard = 2 := Set.ncard_pair hw1_ne_w.symm
          rw [← heq] at hc; simp at hc
        rcases hz with hzw | hzw1
        · exact absurd hzw.symm hne
        · exact hzw1
      · exact Or.inr ⟨hE, hzV⟩
    · rintro (rfl | ⟨hE, hzV⟩)
      · exact ⟨Or.inl rfl, hw1V⟩
      · exact ⟨Or.inr hE, hzV⟩
  · intro z hzw hzw1
    ext y; simp only [setOfEdge, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨heq | hE, hyV⟩
      · exfalso
        have hz : z ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert z {y}
        rcases hz with rfl | rfl
        · exact hzw rfl
        · exact hzw1 rfl
      · exact ⟨hE, hyV⟩
    · rintro ⟨hE, hyV⟩; exact ⟨Or.inr hE, hyV⟩

private theorem splitFanDiag_wedges {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ z ∈ V, 1 < (setOfEdge z V E).ncard) (h80 : fan80 0 V E)
    {v w w1 p q : V3} (hvw : {v, w} ∈ E) (hw1v : {w1, v} ∈ E) (hw1q : {w1, q} ∈ E)
    (hwp : {w, p} ∈ E) (hσw1 : sigmaFan 0 V E w1 v = q) (hσwp : sigmaFan 0 V E w p = v)
    (hw1_ne_w : w1 ≠ w) (hpw1_ne : p ≠ w1) (hqw_ne : q ≠ w)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet)
    (hqw1_f : (q, w1) ∈ f) (hw1v_f : (w1, v) ∈ f) (hvw_f : (v, w) ∈ f) (hwp_f : (w, p) ∈ f) :
    (0 < azim 0 w1 v w ∧ azim 0 w1 v w < azim 0 w1 v q) ∧
    (0 < azim 0 w p w1 ∧ azim 0 w p w1 < azim 0 w p v) := by
  have hwv : {w, v} ∈ E := by rw [Set.pair_comm]; exact hvw
  have hw_in_wedge_w1 : 0 < azim 0 w1 v w ∧ azim 0 w1 v w < azim 0 w1 v q := by
    have h1 : 0 < dotV (crossV w1 v) w :=
      face_vertex_strict_pos hfan hcard h80 hf hw1v_f hwp_f hw1_ne_w.symm (edge_ne_of_fan hfan
        hvw).symm
    have h2 : 0 < dotV (crossV q w1) w :=
      face_vertex_strict_pos hfan hcard h80 hf hqw1_f hwp_f hqw_ne.symm hw1_ne_w.symm
    have h80_w1v := h80 w1 v hw1v
    rw [hσw1] at h80_w1v
    have hw_eq := wedge_eq_inter_halfSpaces (fan6_edge' hfan hw1v) (fan6_edge' hfan hw1q)
      h80_w1v.1 h80_w1v.2
    have hmem : w ∈ wedge 0 w1 v q := by rw [hw_eq]; exact ⟨h1, h2⟩
    exact hmem.2
  have hw1_in_wedge_w : 0 < azim 0 w p w1 ∧ azim 0 w p w1 < azim 0 w p v := by
    have h1 : 0 < dotV (crossV w p) w1 :=
      face_vertex_strict_pos hfan hcard h80 hf hwp_f hw1v_f hw1_ne_w hpw1_ne.symm
    have h2 : 0 < dotV (crossV v w) w1 :=
      face_vertex_strict_pos hfan hcard h80 hf hvw_f hw1v_f (edge_ne_of_fan hfan hw1v) hw1_ne_w
    have h80_wp := h80 w p hwp
    rw [hσwp] at h80_wp
    have hw_eq := wedge_eq_inter_halfSpaces (fan6_edge' hfan hwp) (fan6_edge' hfan hwv)
      h80_wp.1 h80_wp.2
    have hmem : w1 ∈ wedge 0 w p v := by rw [hw_eq]; exact ⟨h1, h2⟩
    exact hmem.2
  exact ⟨hw_in_wedge_w1, hw1_in_wedge_w⟩

private theorem splitFanDiag_fan80 {V : Set V3} {E : Set (Set V3)} {v w w1 p q : V3}
    (hfan : FAN 0 V E) (hfan1 : FAN 0 V (insert ({w, w1} : Set V3) E)) (h80 : fan80 0 V E)
    (hw1v : {w1, v} ∈ E) (hwp : {w, p} ∈ E)
    (hσw1 : sigmaFan 0 V E w1 v = q) (hσwp : sigmaFan 0 V E w p = v)
    (hσ_w1v : sigmaFan 0 V (insert ({w, w1} : Set V3) E) w1 v = w)
    (hσ_w1w : sigmaFan 0 V (insert ({w, w1} : Set V3) E) w1 w = q)
    (hσ_wp : sigmaFan 0 V (insert ({w, w1} : Set V3) E) w p = w1)
    (hσ_ww1 : sigmaFan 0 V (insert ({w, w1} : Set V3) E) w w1 = v)
    (hw_in_wedge_w1 : 0 < azim 0 w1 v w ∧ azim 0 w1 v w < azim 0 w1 v q)
    (hw1_in_wedge_w : 0 < azim 0 w p w1 ∧ azim 0 w p w1 < azim 0 w p v)
    (h0_w1w : 0 < azim 0 w1 w q) (hlt_w1w : azim 0 w1 w q < azim 0 w1 v q)
    (h0_ww1 : 0 < azim 0 w w1 v) (hlt_ww1 : azim 0 w w1 v < azim 0 w p v)
    (hσ_w1_rest : ∀ y ∈ setOfEdge w1 V E, y ≠ v →
      sigmaFan 0 V (insert ({w, w1} : Set V3) E) w1 y = sigmaFan 0 V E w1 y)
    (hσ_w_rest : ∀ y ∈ setOfEdge w V E, y ≠ p →
      sigmaFan 0 V (insert ({w, w1} : Set V3) E) w y = sigmaFan 0 V E w y)
    (hsoe_other : ∀ z, z ≠ w → z ≠ w1 →
      setOfEdge z V (insert ({w, w1} : Set V3) E) = setOfEdge z V E) :
    fan80 0 V (insert ({w, w1} : Set V3) E) := by
  intro a b hab
  by_cases ha_w1 : a = w1
  · rw [ha_w1] at hab ⊢
    by_cases hb_v : b = v
    · rw [hb_v, hσ_w1v]
      have h80_w1v := (h80 w1 v hw1v).2; rw [hσw1] at h80_w1v
      exact ⟨hw_in_wedge_w1.1, lt_trans hw_in_wedge_w1.2 h80_w1v⟩
    · by_cases hb_w : b = w
      · rw [hb_w, hσ_w1w]
        have h80_w1v := (h80 w1 v hw1v).2; rw [hσw1] at h80_w1v
        exact ⟨h0_w1w, lt_trans hlt_w1w h80_w1v⟩
      · have habE : {w1, b} ∈ E := by
          rcases Set.mem_insert_iff.mp hab with heq | hE
          · exfalso
            have hb' : b ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w1 rfl
            rcases hb' with hbw | hbw1
            · exact hb_w hbw
            · exact (edge_ne_of_fan hfan1 hab) hbw1.symm
          · exact hE
        have hbS : b ∈ setOfEdge w1 V E := (properties_of_setOfEdge_fan 0 V E w1 b hfan).mp habE
        rw [hσ_w1_rest b hbS hb_v]
        exact h80 w1 b habE
  · by_cases ha_w : a = w
    · rw [ha_w] at hab ⊢
      by_cases hb_p : b = p
      · rw [hb_p, hσ_wp]
        have h80_wp := (h80 w p hwp).2; rw [hσwp] at h80_wp
        exact ⟨hw1_in_wedge_w.1, lt_trans hw1_in_wedge_w.2 h80_wp⟩
      · by_cases hb_w1 : b = w1
        · rw [hb_w1, hσ_ww1]
          have h80_wp := (h80 w p hwp).2; rw [hσwp] at h80_wp
          exact ⟨h0_ww1, lt_trans hlt_ww1 h80_wp⟩
        · have habE : {w, b} ∈ E := by
            rcases Set.mem_insert_iff.mp hab with heq | hE
            · exfalso
              have hb' : b ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w rfl
              rcases hb' with hbw | hbw1
              · exact (edge_ne_of_fan hfan1 hab) hbw.symm
              · exact hb_w1 hbw1
            · exact hE
          have hbS : b ∈ setOfEdge w V E := (properties_of_setOfEdge_fan 0 V E w b hfan).mp habE
          rw [hσ_w_rest b hbS hb_p]
          exact h80 w b habE
    · have habE : {a, b} ∈ E := by
        rcases Set.mem_insert_iff.mp hab with heq | hE
        · exfalso
          have ha' : a ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert a {b}
          rcases ha' with haw | haw1
          · exact ha_w haw
          · exact ha_w1 haw1
        · exact hE
      have hσ_eq : sigmaFan 0 V (insert ({w, w1} : Set V3) E) a b = sigmaFan 0 V E a b := by
        unfold sigmaFan; rw [hsoe_other a ha_w ha_w1]
      rw [hσ_eq]
      exact h80 a b habE

/-- Adding the diagonal `{w, σ_v w}` across a non-triangular face (`|face (v, w)| > 3`)
of a `fan80` fan with all degrees `> 1` yields a valid `FAN 0 V E1` with `fan80 0 V E1`,
exact dart set `dart1OfFan V E ∪ {(w1, w), (w, w1)}`, and exact `sigmaFan` values everywhere. -/
theorem splitFanDiag_suite {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E)
    (hcard : ∀ z ∈ V, 1 < (setOfEdge z V E).ncard)
    (h80 : fan80 0 V E)
    {v w : V3} (hvw : {v, w} ∈ E)
    (hdiag_not : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E) :
    let w1 := sigmaFan 0 V E v w
    let E1 := insert ({w, w1} : Set V3) E
    let p := inverse1SigmaFan 0 V E w v
    FAN 0 V E1 ∧
    (∀ z ∈ V, 1 < (setOfEdge z V E1).ncard) ∧
    dartOfFan V E1 = dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) ∧
    fan80 0 V E1 ∧
    sigmaFan 0 V E1 w1 w = sigmaFan 0 V E w1 v ∧
    sigmaFan 0 V E1 w1 v = w ∧
    sigmaFan 0 V E1 w w1 = v ∧
    sigmaFan 0 V E1 w p = w1 ∧
    (∀ y, {w1, y} ∈ E → y ≠ v → sigmaFan 0 V E1 w1 y = sigmaFan 0 V E w1 y) ∧
    (∀ y, {w, y} ∈ E → y ≠ p → sigmaFan 0 V E1 w y = sigmaFan 0 V E w y) := by
  intro w1 E1 p
  have hsubE : E ⊆ E1 := Set.subset_insert _ _
  have hvV : v ∈ V := (fan_mem_of_edge hfan hvw).1
  have hwV : w ∈ V := (fan_mem_of_edge hfan hvw).2
  have hwv : {w, v} ∈ E := by rw [Set.pair_comm]; exact hvw
  have hcv : 1 < (setOfEdge v V E).ncard := hcard v hvV
  have hcw : 1 < (setOfEdge w V E).ncard := hcard w hwV
  have hne_v : setOfEdge v V E ≠ {w} := by
    intro h; rw [h, Set.ncard_singleton] at hcv; omega
  have hwS_v : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw
  obtain ⟨hw1S_v, hw1_ne_w, _⟩ := SIGMA_FAN hne_v hfan hwS_v
  have hvw1 : {v, w1} ∈ E := (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr hw1S_v
  have hw1v : {w1, v} ∈ E := by rw [Set.pair_comm]; exact hvw1
  have hw1V : w1 ∈ V := (fan_mem_of_edge hfan hw1v).1
  have hcw1 : 1 < (setOfEdge w1 V E).ncard := hcard w1 hw1V
  have hwp : {w, p} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 v hwv
  have hσwp : sigmaFan 0 V E w p = v := (INVERSE1_SIGMA_FAN hfan).2.1 v hwv
  have hpw_ne : p ≠ w := (edge_ne_of_fan hfan hwp).symm
  have hpw1_ne : p ≠ w1 := by
    intro h
    apply hdiag_not
    change ({w, w1} : Set V3) ∈ E
    rwa [← h]
  set q := sigmaFan 0 V E w1 v
  have hne_w1 : setOfEdge w1 V E ≠ {v} := by
    intro h; rw [h, Set.ncard_singleton] at hcw1; omega
  have hvS_w1 : v ∈ setOfEdge w1 V E := (properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hw1v
  obtain ⟨hqS_w1, hqv_ne, _⟩ := SIGMA_FAN hne_w1 hfan hvS_w1
  have hw1q : {w1, q} ∈ E := (properties_of_setOfEdge_fan 0 V E w1 q hfan).mpr hqS_w1
  have hqw1 : {q, w1} ∈ E := by rw [Set.pair_comm]; exact hw1q
  have hqw_ne : q ≠ w := by
    intro h
    apply hdiag_not
    change ({w, w1} : Set V3) ∈ E
    rwa [Set.pair_comm, ← h]
  -- Put `(q, w1), (w1, v), (v, w), (w, p)` in the same face `f` of `H = hypermapOfFan 0 V E hfan`.
  set H := hypermapOfFan 0 V E hfan
  have hqw1H : (q, w1) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hqw1
  have hw1vH : (w1, v) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hw1v
  have hvwH : (v, w) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hvw
  have hwpH : (w, p) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hwp
  set f := H.face (q, w1)
  have hf : f ∈ H.faceSet := ⟨(q, w1), hqw1H, rfl⟩
  have hqw1_f : (q, w1) ∈ f := ⟨0, by simp⟩
  have hfm_qw1 : H.faceMap (q, w1) = (w1, v) := by
    rw [hypermapOfFan_faceMap_apply hfan hqw1H]
    simp only [fFanPair]
    congr 1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hw1q]
    exact (INVERSE1_SIGMA_FAN hfan).2.2 v hw1v
  have hw1v_f : (w1, v) ∈ f := ⟨1, by simpa [pow_one] using hfm_qw1⟩
  have hfm_w1v : H.faceMap (w1, v) = (v, w) := by
    rw [hypermapOfFan_faceMap_apply hfan hw1vH]
    simp only [fFanPair]
    congr 1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hvw1]
    exact (INVERSE1_SIGMA_FAN hfan).2.2 w hvw
  have hvw_f : (v, w) ∈ f := ⟨2, by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_one, hfm_qw1, hfm_w1v]⟩
  have hfm_vw : H.faceMap (v, w) = (w, p) := by
    rw [hypermapOfFan_faceMap_apply hfan hvwH]
    simp only [fFanPair]
    congr 1
    exact (inverse_sigma_fan_eq_inverse1 hfan hwv).symm
  have hwp_f : (w, p) ∈ f := ⟨3, by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, pow_one,
      hfm_qw1, hfm_w1v, hfm_vw]⟩
  -- Use `PIIJBJK` (`conformingDiagonalFan`) on `(w1, v), (w, p) ∈ f`!
  have hconf := PIIJBJK 0 V E hfan ⟨hfan, hcard, h80⟩
  have hne_d : (w1, v) ≠ (w, p) := fun h => hw1_ne_w (congrArg Prod.fst h)
  obtain ⟨hnc_w1w, hdiag_cases⟩ := hconf.2.2.2.2.2 f hf (w1, v) hw1v_f (w, p) hwp_f hne_d
  have hnc_ww1 : ¬ Collinear3 0 w w1 := fun h => hnc_w1w (by
    change Collinear ℝ ({(0 : V3), w1, w} : Set V3)
    have hs : ({(0 : V3), w1, w} : Set V3) = {0, w, w1} := by ext z; simp; tauto
    rw [hs]; exact h)
  have hdiag_sub : affGt ({(0 : V3)} : Set V3) {w1, w} ⊆ dartsetLeadsIntoFan 0 V E f := by
    rcases hdiag_cases with h1 | h2 | h3
    · exfalso
      have hfst : w1 = p := congrArg Prod.fst h1
      exact hpw1_ne hfst.symm
    · exfalso
      have hfst : w = v := congrArg Prod.fst h2
      exact edge_ne_of_fan hfan hvw hfst.symm
    · exact h3
  have hdiag_yfan : affGt ({(0 : V3)} : Set V3) {w, w1} ⊆ yfan 0 V E := by
    rw [Set.pair_comm]
    exact hdiag_sub.trans (dartset_leads_into_subset_yfan hfan hcard h80 hf)
  -- Step 1: `FAN 0 V E1`
  have hfan1 : FAN 0 V E1 :=
    splitFanDiag_fan hfan hcard hwV hw1V hw1_ne_w hdiag_not hnc_ww1 hdiag_yfan
  -- Step 2: `setOfEdge` & degree `> 1` & `dartOfFan`
  have hsoe_sub : ∀ z, setOfEdge z V E ⊆ setOfEdge z V E1 := fun z y hy =>
    ⟨hsubE hy.1, hy.2⟩
  have hcard1 : ∀ z ∈ V, 1 < (setOfEdge z V E1).ncard := fun z hzV =>
    lt_of_lt_of_le (hcard z hzV)
      (Set.ncard_le_ncard (hsoe_sub z) (hfan1.2.2.1.1.subset (fun _ hy => hy.2)))
  have hdart_eq : dartOfFan V E1 = dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) :=
    splitFanDiag_darts hw1_ne_w hcard1
  -- Step 3: `setOfEdge` at `w1`, `w`, and off `{w1, w}`
  obtain ⟨hsoe_w1, hsoe_w, hsoe_other⟩ := splitFanDiag_setOfEdge hwV hw1V hw1_ne_w
  -- Step 4: Strict wedge inclusions via `face_vertex_strict_pos` at `w1` and `w`!
  obtain ⟨hw_in_wedge_w1, hw1_in_wedge_w⟩ :=
    splitFanDiag_wedges hfan hcard h80 hvw hw1v hw1q hwp rfl hσwp hw1_ne_w hpw1_ne hqw_ne
      hf hqw1_f hw1v_f hvw_f hwp_f
  -- Apply `sigmaFan_insert_between` at `w1` and `w`!
  have hw_not_w1 : w ∉ setOfEdge w1 V E := fun h =>
    hdiag_not (by rw [Set.pair_comm]; exact (properties_of_setOfEdge_fan 0 V E w1 w hfan).mpr h)
  have hw1_not_w : w1 ∉ setOfEdge w V E := fun h =>
    hdiag_not ((properties_of_setOfEdge_fan 0 V E w w1 hfan).mpr h)
  have hw1w_E1 : {w1, w} ∈ E1 := by rw [Set.pair_comm]; exact Set.mem_insert _ _
  have hww1_E1 : {w, w1} ∈ E1 := Set.mem_insert _ _
  obtain ⟨hσ_w1v, hσ_w1w, h0_w1w, hlt_w1w, hσ_w1_rest⟩ :=
    sigmaFan_insert_between hfan hfan1 hw1v hcw1 hsoe_w1 hw_not_w1 hw1w_E1 hsubE
      hw_in_wedge_w1.1 hw_in_wedge_w1.2
  have hlt_wp_w1 : azim 0 w p w1 < azim 0 w p (sigmaFan 0 V E w p) := by
    rw [hσwp]; exact hw1_in_wedge_w.2
  obtain ⟨hσ_wp, hσ_ww1, h0_ww1, hlt_ww1, hσ_w_rest⟩ :=
    sigmaFan_insert_between hfan hfan1 hwp hcw hsoe_w hw1_not_w hww1_E1 hsubE
      hw1_in_wedge_w.1 hlt_wp_w1
  rw [hσwp] at hσ_ww1 h0_ww1 hlt_ww1
  -- Step 5: `fan80 0 V E1`
  have h80_1 : fan80 0 V E1 :=
    splitFanDiag_fan80 hfan hfan1 h80 hw1v hwp rfl hσwp hσ_w1v hσ_w1w hσ_wp hσ_ww1
      hw_in_wedge_w1 hw1_in_wedge_w h0_w1w hlt_w1w h0_ww1 hlt_ww1 hσ_w1_rest hσ_w_rest hsoe_other
  refine ⟨hfan1, hcard1, hdart_eq, h80_1, hσ_w1w, hσ_w1v, hσ_ww1, hσ_wp, ?_, ?_⟩
  · intro y hyE hyv
    exact hσ_w1_rest y ((properties_of_setOfEdge_fan 0 V E w1 y hfan).mp hyE) hyv
  · intro y hyE hyp
    exact hσ_w_rest y ((properties_of_setOfEdge_fan 0 V E w y hfan).mp hyE) hyp

end Kepler.Text.Fan.GaussBonnet
end
