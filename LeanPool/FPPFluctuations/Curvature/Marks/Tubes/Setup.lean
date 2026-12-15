/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single channel at fixed scales, and the fields of the successive box choices. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Fixed data of the deterministic argument along one curve. -/
structure TubeSetup where
  /-- Passage-time norm governing the deterministic tube estimates. -/
  μ : PtNorm 1
  /-- Reference slope used in the reduced cost and tube coordinates. -/
  t : ℝ
  /-- Longitudinal length scale used to normalize channel time. -/
  r : ℝ
  /-- Length of the normalized time interval for the channel curve. -/
  α : ℝ
  /-- Parameter determining the tube's transverse tolerance. -/
  δ₀ : ℝ
  /-- Horizontal distance between adjacent layer cuts. -/
  L : ℕ
  /-- Index of the starting layer cut. -/
  i₀ : ℤ
  /-- Layer span used to construct the short intervals. -/
  ℓ : ℕ
  /-- Reference height at the first layer cut. -/
  y₀ : ℤ
  /-- Number of subdivisions of the channel time interval. -/
  K : ℕ
  /-- Uniform height and Lipschitz bound for the channel curve. -/
  D : ℝ
  /-- Positive scale constant used in the tube cost estimates. -/
  c₁ : ℝ
  /-- Width multiplier bounding the connector needed in a short interval. -/
  PK : ℝ
  /-- Spacing of the discrete transverse grid used to choose a box. -/
  w : ℝ
  /-- Transverse radius of each short candidate box. -/
  R : ℝ
  /-- Reference cost scale for a short channel interval. -/
  Qs : ℝ
  /-- Benefit required for the first choice of short-box filling. -/
  H₁ : ℝ
  /-- Charge of the first filling and reference benefit for the second. -/
  B₁ : ℝ
  /-- Charge allowed for the second filling. -/
  B₂ : ℝ
  /-- Cost scale for a group of short intervals, indexed by its length. -/
  Qm : ℕ → ℝ
  /-- Normalized transverse height of the channel curve as a function of time. -/
  f : ℝ → ℝ
  /-- Original edge configuration outside the selected short boxes. -/
  ω : Config 1
  /-- Replacement configurations indexed by short interval, grid height, and filling choice. -/
  fresh : ℕ × ℤ × Fin 2 → Config 1

namespace TubeSetup

/-- Transverse fluctuation scale of the tube. -/
noncomputable def W (T : TubeSetup) : ℝ := scaleW T.μ T.r T.t
/-- Layer index of the `j`th short cut in the tube construction. -/
def cut (T : TubeSetup) (j : ℕ) : ℤ := shortCut T.i₀ T.ℓ T.K j
/-- Rescaled longitudinal parameter of the `j`th division of the tube. -/
noncomputable def divTime (T : TubeSetup) (j : ℕ) : ℝ := (j : ℝ) * T.α / T.K
/-- Site at the `j`th division and the corresponding centerline height. -/
noncomputable def anchor (T : TubeSetup) (j : ℕ) : Vertex 1 :=
  channelAnchor T.μ T.t T.r T.L T.i₀ T.y₀ (T.divTime j) (T.f (T.divTime j))
/-- Grid location nearest to the centerline at the `j`th division. -/
noncomputable def grid (T : TubeSetup) (j : ℕ) : ℤ := nearestGrid T.α T.K j T.f T.w T.W
/-- Candidate vertices in the replacement box at site `j`. -/
noncomputable def sites (T : TubeSetup) (j : ℕ) : Set (Vertex 1) :=
  candidateBox T.t T.L T.i₀ T.y₀ T.ℓ T.K j (T.grid j) T.w T.R
/-- Edges of the candidate replacement box at site `j`. -/
noncomputable def boxEdges (T : TubeSetup) (j : ℕ) : Set (Edge 1) := edgesWithin T.L (T.sites j)
/-- A vertex lies within one tenth of the tube tolerance of its centerline. -/
def inTube (T : TubeSetup) (v : Vertex 1) : Prop :=
  |channelHeight T.μ T.t T.r T.L T.i₀ T.y₀ v - T.f (channelTime T.L T.r T.i₀ v)| ≤ T.δ₀ / 10

/-- Replacement triples for the first `n` sites of the prescribed strength schedule. -/
noncomputable def tubesChoices (T : TubeSetup) (s : ℕ → Fin 2) (n : ℕ) : Finset (ℕ × ℤ × Fin 2) :=
  (Finset.range n).image fun j => (j, T.grid j, s j)

/-- The ambient field with the scheduled replacements of its first `n` sites glued in. -/
noncomputable def field (T : TubeSetup) (s : ℕ → Fin 2) (n : ℕ) : Config 1 :=
  gluedField T.t T.L T.i₀ T.y₀ T.ℓ T.K T.w T.R T.ω T.fresh (T.tubesChoices s n)

/-- Minimum reduced cost through the first `n` tube divisions in the modified field. -/
noncomputable def value (T : TubeSetup) (s : ℕ → Fin 2) (n : ℕ) : EReal :=
  tubeMin T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀ T.K n T.f (T.field s n)

/-- Cost of the walk after subtracting the tangent linear functional. -/
noncomputable def cost (T : TubeSetup) (ω : Config 1) {u v : Vertex 1} (π : (latticeGraph 1).Walk u
  v) : ℝ :=
  reducedCost T.μ T.t (deriv (slopeCost T.μ) T.t) ω π

/-- Benefit budget for an initial piece or a later piece of the tube. -/
def benefit (T : TubeSetup) (i : Fin 2) : ℝ := if i = 0 then T.H₁ else 20 * T.B₁
/-- Replacement charge for the initial piece and for each later piece. -/
def charge (T : TubeSetup) (i : Fin 2) : ℝ := if i = 0 then T.B₁ else T.B₂

/-- Length and scale bounds at which the short-box geometry applies. -/
structure Fits (T : TubeSetup) : Prop where
  layer_pos : 1 ≤ T.L
  K_pos : 0 < T.K
  α_pos : 0 < T.α
  r_pos : 0 < T.r
  length_eq : (shortLen T.L T.ℓ T.K : ℝ) * T.K = T.α * T.r
  length_ge : 8 ≤ shortLen T.L T.ℓ T.K
  δ_le : T.δ₀ ≤ 1
  D_nonneg : 0 ≤ T.D
  w_ge : 1 ≤ T.w
  width_pos : 0 < T.W
  w_le : T.w ≤ T.W
  interval_width : T.α * T.W / T.K ≤ T.w
  radius_ge : 1 / 2 ≤ T.R
  box_width : T.R + (T.D + 1 / 2) * T.w ≤ T.δ₀ / 10 * T.W
  connector_width : (T.PK + T.D + 1 / 2) * T.w ≤ T.δ₀ / 10 * T.W
  curve_bound : ∀ a ∈ Set.Icc (0 : ℝ) T.α, |T.f a| ≤ T.D
  curve_lip : LipschitzOnWith (Real.toNNReal T.D) T.f (Set.Icc (0 : ℝ) T.α)

theorem tubes_cut_mono (T : TubeSetup) : Monotone T.cut := tubes_shortCut_mono _ _ _

theorem tubes_start_cut (T : TubeSetup) : T.cut 0 = T.i₀ := by
  simp only [cut, shortCut, zero_mul, Nat.cast_zero, add_zero]

theorem tubes_value_eq (T : TubeSetup) (s : ℕ → Fin 2) (n : ℕ) :
    T.value s n = ⨅ (π : (latticeGraph 1).Walk (T.anchor 0) (T.anchor n))
      (_ : IsLayeredWalk T.L (T.cut 0) (T.cut n) π ∧ ∀ v ∈ π.support, T.inTube v),
      ((T.cost (T.field s n) π : ℝ) : EReal) := by
  rw [tubes_start_cut]
  let V := fun x : Vertex 1 => ⨅ (π : (latticeGraph 1).Walk x (T.anchor n))
    (_ : IsLayeredWalk T.L T.i₀ (T.cut n) π ∧ ∀ v ∈ π.support, T.inTube v),
    ((T.cost (T.field s n) π : ℝ) : EReal)
  change V (channelAnchor T.μ T.t T.r T.L T.i₀ T.y₀ 0 (T.f 0)) = V (T.anchor 0)
  congr 1
  simp only [anchor, divTime, Nat.cast_zero, zero_mul, zero_div]

theorem tubes_anchor_col {T : TubeSetup} (h : T.Fits) (n : ℕ) :
    (T.anchor n).1 = T.cut n * T.L := by
  unfold anchor divTime
  rw [tubes_anchor_eq_cut h.K_pos h.length_eq]
  rfl

theorem tubes_anchor_as_cutSite {T : TubeSetup} (h : T.Fits) (n : ℕ) :
    T.anchor n = cutSite T.L (T.cut n) ((T.anchor n).2 0) := by
  apply Prod.ext (tubes_anchor_col h n)
  funext k
  rw [Subsingleton.elim k 0]
  rfl

theorem tubes_cut_cols (T : TubeSetup) (n : ℕ) :
    T.cut n * T.L = T.i₀ * T.L + (n : ℤ) * (shortLen T.L T.ℓ T.K : ℤ) := by
  simp only [cut, shortCut, shortLen, Nat.cast_mul, add_mul, mul_assoc]

theorem tubes_globalTime_mem {T : TubeSetup} (h : T.Fits) {v : Vertex 1}
    (hv₁ : T.cut 0 * T.L ≤ v.1) (hv₂ : v.1 ≤ T.cut T.K * T.L) :
    channelTime T.L T.r T.i₀ v ∈ Set.Icc (0 : ℝ) T.α := by
  rw [tubes_cut_cols T] at hv₁ hv₂
  rw [Nat.cast_zero, zero_mul, add_zero] at hv₁
  refine ⟨div_nonneg (by exact_mod_cast (sub_nonneg.mpr hv₁)) h.r_pos.le, ?_⟩
  apply (div_le_iff₀ h.r_pos).2
  rw [← h.length_eq, mul_comm (shortLen T.L T.ℓ T.K : ℝ)]
  exact_mod_cast (show v.1 - T.i₀ * T.L ≤ (T.K : ℤ) * shortLen T.L T.ℓ T.K by omega)

theorem tubes_box_cols {T : TubeSetup} {j : ℕ} {v : Vertex 1} (hv : v ∈ T.sites j) :
    T.cut j * T.L ≤ v.1 ∧ v.1 ≤ T.cut (j + 1) * T.L := by
  have hlo := hv.1
  have hhi := hv.2.1
  change T.cut j * T.L + ((3 * shortLen T.L T.ℓ T.K / 8 : ℕ) : ℤ) ≤ v.1 at hlo
  change v.1 ≤ T.cut j * T.L + ((5 * shortLen T.L T.ℓ T.K / 8 : ℕ) : ℤ) at hhi
  rw [tubes_cut_cols T (j + 1)]
  rw [tubes_cut_cols T j] at hlo hhi ⊢
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hhi ⊢
  omega

theorem tubes_box_in_tube {T : TubeSetup} (h : T.Fits) {j : ℕ} (hj : j < T.K)
    {v : Vertex 1} (hv : v ∈ T.sites j) : T.inTube v := by
  obtain ⟨hl, hh⟩ := tubes_box_cols hv
  refine tubes_near_grid_in_tube hj h.α_pos h.D_nonneg h.w_ge h.width_pos h.interval_width
    (M := T.R / T.w) ?_ h.curve_lip
    (tubes_channelTime_mem h.r_pos h.K_pos h.length_eq hl hh) ?_
  · have hw : T.w ≠ 0 := by linarith only [h.w_ge]
    calc
      _ = T.R + (T.D + 1 / 2) * T.w := by rw [add_assoc, add_mul, div_mul_cancel₀ _ hw]
      _ ≤ _ := h.box_width
  · rw [div_mul_cancel₀ _ (by linarith only [h.w_ge] : T.w ≠ 0)]
    exact hv.2.2

theorem tubes_center_mem {T : TubeSetup} (h : T.Fits) (j : ℕ) :
    let lo := boxLo T.L T.i₀ T.ℓ T.K j
    let hi := boxHi T.L T.i₀ T.ℓ T.K j
    gridSite T.t T.L T.i₀ T.y₀ (T.grid j) T.w lo ∈ T.sites j ∧
      gridSite T.t T.L T.i₀ T.y₀ (T.grid j) T.w hi ∈ T.sites j := by
  intro lo hi
  have hcol : lo ≤ hi := by
    dsimp only [lo, hi, boxLo, boxHi]
    omega
  exact ⟨⟨le_rfl, hcol, (tubes_gridSite_offset _ _ _).trans h.radius_ge⟩,
    ⟨hcol, le_rfl, (tubes_gridSite_offset _ _ _).trans h.radius_ge⟩⟩

theorem tubes_grid_is_candidate {T : TubeSetup} (h : T.Fits) {j : ℕ} (hj : j < T.K)
    (i : Fin 2) : (j, T.grid j, i) ∈ channelCands T.K T.w T.W T.D := by
  obtain ⟨hl, hm, hh⟩ := tubes_midpoint_bounds hj h.α_pos
  have hz : (0 : ℝ) ≤ (j : ℝ) * T.α / T.K :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) h.α_pos.le) (Nat.cast_nonneg _)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_product.mpr
    ⟨tubes_grid_mem h.w_ge h.w_le (h.curve_bound _ ⟨hz.trans hl, hm.trans hh⟩), Finset.mem_univ _⟩⟩

theorem tubes_box_layer {T : TubeSetup} (h : T.Fits) {j : ℕ} {e : Edge 1}
    (he : e ∈ T.boxEdges j) : T.cut j ≤ layerOf T.L e ∧ layerOf T.L e < T.cut (j + 1) :=
  tubes_edge_short_layer h.layer_pos h.length_ge he

theorem tubes_choices_disjoint {T : TubeSetup} (h : T.Fits) (s : ℕ → Fin 2) (n : ℕ) :
    (T.tubesChoices s n : Set (ℕ × ℤ × Fin 2)).PairwiseDisjoint
      (fun c => edgesWithin T.L (candidateBox T.t T.L T.i₀ T.y₀ T.ℓ T.K c.1 c.2.1 T.w T.R)) := by
  intro c hc d hd hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
  have hij : i ≠ j := by intro he; subst j; exact hne rfl
  refine Set.disjoint_left.mpr fun e hi hj => ?_
  have hi' := tubes_box_layer h (j := i) hi
  have hj' := tubes_box_layer h (j := j) hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge ((T.tubes_cut_mono hlt).trans hj'.1)) hi'.2
  · exact (not_lt_of_ge ((T.tubes_cut_mono hgt).trans hi'.1)) hj'.2

theorem tubes_field_on_box {T : TubeSetup} (h : T.Fits) (s : ℕ → Fin 2) {n j : ℕ}
    (hj : j < n) {e : Edge 1} (he : e ∈ T.boxEdges j) :
    T.field s n e = T.fresh (j, T.grid j, s j) e :=
  gluedField_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ (tubes_choices_disjoint h s n)
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩) he

theorem tubes_field_off_boxes {T : TubeSetup} (s : ℕ → Fin 2) {n : ℕ} {e : Edge 1}
    (he : ∀ j < n, e ∉ T.boxEdges j) : T.field s n e = T.ω e := by
  apply gluedField_apply_of_notMem
  intro c hc
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
  exact he j (Finset.mem_range.mp hj)

theorem tubes_field_below {T : TubeSetup} (h : T.Fits) (s : ℕ → Fin 2) {n : ℕ} (hn : n ≤ T.K)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh) : T.field s n ≤ T.ω := by
  intro e
  by_cases he : ∃ j < n, e ∈ T.boxEdges j
  · obtain ⟨j, hj, he⟩ := he
    rw [tubes_field_on_box h s hj he]
    exact (hs.2 _ (tubes_grid_is_candidate h (hj.trans_le hn) (s j))).1 e
  · rw [tubes_field_off_boxes s fun j hj hj' => he ⟨j, hj, hj'⟩]

theorem tubes_field_agrees_prefix {T : TubeSetup} (h : T.Fits) (s : ℕ → Fin 2)
    {m n : ℕ} (hmn : m ≤ n) {e : Edge 1} (he : layerOf T.L e < T.cut m) :
    T.field s n e = T.field s m e := by
  by_cases hex : ∃ j < m, e ∈ T.boxEdges j
  · obtain ⟨j, hj, hbox⟩ := hex
    rw [tubes_field_on_box h s (hj.trans_le hmn) hbox, tubes_field_on_box h s hj hbox]
  · have hnot (j : ℕ) (hbox : e ∈ T.boxEdges j) : False := by
      by_cases hj : j < m
      · exact hex ⟨j, hj, hbox⟩
      · exact (not_lt_of_ge ((T.tubes_cut_mono (Nat.le_of_not_gt hj)).trans
          (tubes_box_layer h hbox).1)) he
    rw [tubes_field_off_boxes s (fun j _ hj => hnot j hj),
      tubes_field_off_boxes s (fun j _ hj => hnot j hj)]

theorem tubes_field_agrees_single {T : TubeSetup} (h : T.Fits) (s : ℕ → Fin 2) {n j : ℕ}
    (hj : j < n) (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh) (hK : j < T.K)
    {e : Edge 1} (he : T.cut j ≤ layerOf T.L e ∧ layerOf T.L e < T.cut (j + 1)) :
    T.field s n e = T.fresh (j, T.grid j, s j) e := by
  by_cases hb : e ∈ T.boxEdges j
  · exact tubes_field_on_box h s hj hb
  · rw [(hs.2 _ (tubes_grid_is_candidate h hK (s j))).2.1 e hb]
    apply tubes_field_off_boxes
    intro k _ hk
    have hl := tubes_box_layer h hk
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · exact (not_lt_of_ge ((T.tubes_cut_mono hlt).trans he.1)) hl.2
    · exact hb hk
    · exact (not_lt_of_ge ((T.tubes_cut_mono hgt).trans hl.1)) he.2

theorem tubes_cost_append (T : TubeSetup) (ω : Config 1) {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w) :
    T.cost ω (p.append q) = T.cost ω p + T.cost ω q :=
  reducedCost_append _ _ _ _ _ _

end TubeSetup
end FPPCurvature
