/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: RconeFrame, RwDart, TopologyFan
module

public import LeanPool.Kepler.Text.Fan.Topology.Wedge

/-!
# Kepler.Text.Fan.Topology.RconeFrame

`rconeFan` and orthonormal `e`-frame geometry, unit-sphere compact–closed
separation, cone disjointness, `CTVTAQA`, and `rwDartFan` avoidance of `xfan`.
-/

@[expose] public section

/-! ### Section: `RconeFrame` -/
section
namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Complex TopologyInternal

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)} {v1 w1 : V3}

/-! ## `rconeFan` and the Orthonormal `e`-Frame -/

/-- Open circular cone with apex `x`, axial direction `v - x` and cosine cutoff `h`. -/
def rconeFan (x v : V3) (h : ℝ) : Set V3 :=
  {y | (y - x) ⬝ᵥ (v - x) > dist y x * dist v x * h}

/-- Cross product in the Euclidean three-space representation. -/
noncomputable def cross3 (a b : V3) : V3 :=
  WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ))

/-- Unit frame vector in the axial direction from `x` to `v`. -/
noncomputable def e3Fan (x v _u : V3) : V3 := (‖v - x‖⁻¹ : ℝ) • (v - x)

/-- Unit frame vector orthogonal to both the axis and the direction from `x` to `u`. -/
noncomputable def e2Fan (x v u : V3) : V3 :=
  (‖cross3 (e3Fan x v u) (u - x)‖⁻¹ : ℝ) • cross3 (e3Fan x v u) (u - x)

/-- Third oriented frame vector obtained from the other two by cross product. -/
noncomputable def e1Fan (x v u : V3) : V3 := cross3 (e2Fan x v u) (e3Fan x v u)

theorem TopologyInternal.coe_cross3 (a b : V3) :
    ((cross3 a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) := coe_toLp _

theorem TopologyInternal.coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • (a : Fin 3 → ℝ) := rfl

theorem TopologyInternal.coe_sub (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

theorem TopologyInternal.zero_dot (a : V3) : (0 : V3) ⬝ᵥ a = 0 :=
  zero_dotProduct (a : Fin 3 → ℝ)

theorem TopologyInternal.dot_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a :=
  dotProduct_comm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

private theorem cross3_smul_left (t : ℝ) (a b : V3) : cross3 (t • a) b = t • cross3 a b := by
  apply WithLp.ofLp_injective 2
  change crossProduct (t • (a : Fin 3 → ℝ)) (b : Fin 3 → ℝ) = _
  rw [map_smul, LinearMap.smul_apply]; rfl

private theorem cross3_dot_left (a b : V3) : a ⬝ᵥ cross3 a b = 0 := by
  rw [cross3, dotProduct_comm, dot_toLp, dotProduct_comm, triple_product_permutation]
  exact dot_cross_self _ _

private theorem cross3_dot_right (a b : V3) : b ⬝ᵥ cross3 a b = 0 := by
  rw [cross3, dotProduct_comm, dot_toLp, dotProduct_comm]
  exact dot_cross_self _ _

theorem TopologyInternal.cross3_cross3 (a b c : V3) :
    cross3 (cross3 a b) c = ((a : Fin 3 → ℝ) ⬝ᵥ (c : Fin 3 → ℝ)) • b -
      ((b : Fin 3 → ℝ) ⬝ᵥ (c : Fin 3 → ℝ)) • a := by
  apply WithLp.ofLp_injective 2
  exact cross_cross_eq_smul_sub_smul (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

private theorem unit_dot_self {a : V3} (ha : a ≠ 0) :
    (‖a‖⁻¹ • a) ⬝ᵥ (‖a‖⁻¹ • a) = 1 := by
  have h1 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [coe_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_sq_eq_dot]
  field_simp [h1]

theorem e3Fan_dot_self (hvx : v ≠ x) (u : V3) : e3Fan x v u ⬝ᵥ e3Fan x v u = 1 :=
  unit_dot_self (sub_ne_zero.mpr hvx)

theorem e3Fan_cross_ux_ne_zero (hnc : ¬ Collinear3 x v u) :
    cross3 (e3Fan x v u) (u - x) ≠ 0 := by
  intro hzero
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have he3 : e3Fan x v u ⬝ᵥ e3Fan x v u = 1 := e3Fan_dot_self hvx u
  have hsq : ‖u - x‖ ^ 2 = ((u - x) ⬝ᵥ e3Fan x v u) ^ 2 := by
    have h1 : cross3 (e3Fan x v u) (u - x) ⬝ᵥ cross3 (e3Fan x v u) (u - x) = 0 := by
      rw [hzero]; exact zero_dot _
    rw [cross3, dot_toLp, coe_toLp, cross_dot_cross, he3,
      dot_comm (e3Fan x v u) (u - x), ← norm_sq_eq_dot] at h1
    linarith
  have hp : ‖(u - x) - ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, inner_eq_dot, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_eq_dot (e3Fan x v u), he3, hsq]
    ring
  have hux : u - x = ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
  exact hnc ((collinear3_iff_smul hvx).mpr ⟨((u - x) ⬝ᵥ e3Fan x v u) * ‖v - x‖⁻¹, by
    rwa [e3Fan, smul_smul] at hux⟩)

theorem e2Fan_dot_self (hnc : ¬ Collinear3 x v u) : e2Fan x v u ⬝ᵥ e2Fan x v u = 1 :=
  unit_dot_self (e3Fan_cross_ux_ne_zero hnc)

theorem e2Fan_dot_e3 (_hnc : ¬ Collinear3 x v u) : e2Fan x v u ⬝ᵥ e3Fan x v u = 0 := by
  rw [e2Fan, coe_smul, smul_dotProduct, dot_comm, cross3_dot_left, smul_zero]

theorem e1Fan_dot_self (hnc : ¬ Collinear3 x v u) : e1Fan x v u ⬝ᵥ e1Fan x v u = 1 := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  rw [e1Fan, cross3, dot_toLp, coe_toLp, cross_dot_cross, e2Fan_dot_self hnc, e3Fan_dot_self hvx u,
    dot_comm (e3Fan x v u) (e2Fan x v u), e2Fan_dot_e3 hnc]
  ring

theorem e1Fan_dot_e2 (_hnc : ¬ Collinear3 x v u) : e1Fan x v u ⬝ᵥ e2Fan x v u = 0 := by
  rw [e1Fan, dot_comm]; exact cross3_dot_left _ _

theorem e1Fan_dot_e3 (_hnc : ¬ Collinear3 x v u) : e1Fan x v u ⬝ᵥ e3Fan x v u = 0 := by
  rw [e1Fan, dot_comm]; exact cross3_dot_right _ _

theorem dot_e2Fan (_hnc : ¬ Collinear3 x v u) : (u - x) ⬝ᵥ e2Fan x v u = 0 := by
  rw [e2Fan, coe_smul, dotProduct_smul, cross3_dot_right, smul_zero]

theorem vdot_e2Fan (_hnc : ¬ Collinear3 x v u) : (v - x) ⬝ᵥ e2Fan x v u = 0 := by
  rw [e2Fan, coe_smul, dotProduct_smul, e3Fan, cross3_smul_left, coe_smul,
    dotProduct_smul, cross3_dot_left, smul_zero, smul_zero]

theorem udot_e1Fan (hnc : ¬ Collinear3 x v u) : 0 < (u - x) ⬝ᵥ e1Fan x v u := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hn : 0 < ‖cross3 (e3Fan x v u) (u - x)‖ :=
    norm_pos_iff.mpr (e3Fan_cross_ux_ne_zero hnc)
  have he1eq : e1Fan x v u = ‖cross3 (e3Fan x v u) (u - x)‖⁻¹ •
      ((u - x) - ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u) := by
    rw [e1Fan, e2Fan, cross3_smul_left, cross3_cross3, e3Fan_dot_self hvx u, one_smul]
  have hsq : ‖u - x‖ ^ 2 - ((u - x) ⬝ᵥ e3Fan x v u) * ((u - x) ⬝ᵥ e3Fan x v u) =
      ‖cross3 (e3Fan x v u) (u - x)‖ ^ 2 := by
    rw [norm_sq_eq_dot (cross3 _ _), cross3, dot_toLp, coe_toLp, cross_dot_cross,
      e3Fan_dot_self hvx u, dot_comm (e3Fan x v u) (u - x), ← norm_sq_eq_dot]
    ring
  have h1 : (u - x) ⬝ᵥ e1Fan x v u = ‖cross3 (e3Fan x v u) (u - x)‖ := by
    rw [he1eq, ← inner_eq_dot, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_eq_dot, hsq]
    field_simp [hn.ne']
  rw [h1]; exact hn

theorem vdot_e1Fan (_hnc : ¬ Collinear3 x v u) : (v - x) ⬝ᵥ e1Fan x v u = 0 := by
  rw [e1Fan, cross3, dot_comm, dot_toLp, dotProduct_comm, triple_product_permutation, e3Fan,
    coe_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, dotProduct_zero]

theorem TopologyInternal.coord_eq_sum {e1 e2 e3 : V3} (h1 : e1 ⬝ᵥ e1 = 1) (h2 : e2 ⬝ᵥ e2 = 1)
    (h3 : e3 ⬝ᵥ e3 = 1) (h12 : e1 ⬝ᵥ e2 = 0) (h13 : e1 ⬝ᵥ e3 = 0)
    (h23 : e2 ⬝ᵥ e3 = 0) (w : V3) :
    w = (w ⬝ᵥ e1) • e1 + (w ⬝ᵥ e2) • e2 + (w ⬝ᵥ e3) • e3 := by
  have hdot : ∀ (a b c : ℝ),
      (a • e1 + b • e2 + c • e3) ⬝ᵥ e1 = a ∧
      (a • e1 + b • e2 + c • e3) ⬝ᵥ e2 = b ∧
      (a • e1 + b • e2 + c • e3) ⬝ᵥ e3 = c := fun a b c => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [← inner_eq_dot, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot]
      simp only [h1, h2, h3, h12, h13, h23, dot_comm e2 e1, dot_comm e3 e1, dot_comm e3 e2]
      ring
  have hli : LinearIndependent ℝ ![e1, e2, e3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • e1 + g 1 • e2 + g 2 • e3 = 0 := by
      simpa [Fin.sum_univ_three] using hg
    fin_cases i
    · exact (hdot (g 0) (g 1) (g 2)).1.symm.trans (by rw [hsum, zero_dot])
    · exact (hdot (g 0) (g 1) (g 2)).2.1.symm.trans (by rw [hsum, zero_dot])
    · exact (hdot (g 0) (g 1) (g 2)).2.2.symm.trans (by rw [hsum, zero_dot])
  have hmem : w ∈ Submodule.span ℝ (Set.range ![e1, e2, e3]) :=
    (hli.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])).symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hw : w = c 0 • e1 + c 1 • e2 + c 2 • e3 := by
    rw [← hc, Finsupp.sum_fintype c (fun i a => a • ![e1, e2, e3] i) (fun _ => zero_smul _ _)]
    simp [Fin.sum_univ_three]
  rw [hw, (hdot _ _ _).1, (hdot _ _ _).2.1, (hdot _ _ _).2.2]

theorem exp_aff_ge_by_dot {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    affGe {x, v} {u} =
      {w : V3 | (w - x) ⬝ᵥ e2Fan x v u = 0 ∧ 0 ≤ (w - x) ⬝ᵥ e1Fan x v u} := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hdisj : Disjoint ({x, v} : Set V3) {u} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he => hnc (collinear3_pair_left he), fun he => hnc (collinear3_pair_right he)⟩
  ext w
  rw [mem_affGe_pair hdisj hvx.symm, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t1, t2, t3, ht3, hsum, hy⟩
    have hwx : w - x = t2 • (v - x) + t3 • (u - x) := by
      rw [hy, show t1 = 1 - t2 - t3 by linarith]; module
    rw [hwx, ← inner_eq_dot, ← inner_eq_dot, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot, inner_eq_dot, inner_eq_dot,
      vdot_e2Fan hnc, dot_e2Fan hnc, vdot_e1Fan hnc]
    exact ⟨by ring, by rw [mul_zero, zero_add]; exact mul_nonneg ht3 (udot_e1Fan hnc).le⟩
  · rintro ⟨he2, he1⟩
    have hcoord := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc) (w - x)
    have hux := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc) (u - x)
    rw [he2, zero_smul, add_zero] at hcoord
    rw [dot_e2Fan hnc, zero_smul, add_zero] at hux
    set A := (w - x) ⬝ᵥ e1Fan x v u
    set T1 := (u - x) ⬝ᵥ e1Fan x v u
    set T3 := (u - x) ⬝ᵥ e3Fan x v u
    set C := (w - x) ⬝ᵥ e3Fan x v u
    have hT1 : 0 < T1 := udot_e1Fan hnc
    have he1eq : e1Fan x v u = T1⁻¹ • ((u - x) - T3 • e3Fan x v u) := by
      have h : (u - x) - T3 • e3Fan x v u = T1 • e1Fan x v u := by
        conv_lhs => rw [hux]
        module
      rw [h, inv_smul_smul₀ hT1.ne']
    have hcoord2 : w - x = (A * T1⁻¹) • (u - x) + ((C - A * T1⁻¹ * T3) * ‖v - x‖⁻¹) • (v - x) := by
      conv_lhs => rw [hcoord]
      rw [he1eq, e3Fan]; module
    refine ⟨1 - (C - A * T1⁻¹ * T3) * ‖v - x‖⁻¹ - A * T1⁻¹,
      (C - A * T1⁻¹ * T3) * ‖v - x‖⁻¹, A * T1⁻¹, mul_nonneg he1 (inv_nonneg.mpr hT1.le),
      by ring, ?_⟩
    conv_lhs => rw [show w = x + (w - x) by abel, hcoord2]
    module

private theorem continuous_dot_sub (x e : V3) : Continuous fun w : V3 => (w - x) ⬝ᵥ e := by
  have h : Continuous fun w : V3 => inner ℝ (w - x) e :=
    (continuous_id.sub continuous_const).inner continuous_const
  simpa only [inner_eq_dot] using h

theorem closed_aff_ge_2_1 {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    IsClosed (affGe {x, v} {u}) := by
  rw [exp_aff_ge_by_dot hnc]
  exact (isClosed_eq (continuous_dot_sub x _) continuous_const).inter
    (isClosed_le continuous_const (continuous_dot_sub x _))

theorem closed_aff_ge_1_2 {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    IsClosed (affGe {x} {v, w}) := by
  have hnc' : ¬ Collinear3 x w v := fun hc => hnc (by
    rwa [Collinear3, show ({x, v, w} : Set V3) = {x, w, v} by ext; simp; tauto])
  rw [aff_ge_inter_aff_ge hnc]
  exact (closed_aff_ge_2_1 hnc).inter (closed_aff_ge_2_1 hnc')

theorem mem_affGe_singleton {x v : V3} (hxv : x ≠ v) {y : V3} :
    y ∈ affGe {x} {v} ↔
      ∃ t1 t2 : ℝ, 0 ≤ t2 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • v := by
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    rw [sum_insert_single_s hfin hxv] at hone
    rw [sum_insert_single_v hfin hxv] at hsum
    exact ⟨f x, f v, hpos v rfl, hone, hsum⟩
  · rintro ⟨t1, t2, ht2, hsum, hy⟩
    have hfin : ({x} ∪ {v} : Set V3).Finite := by simp
    refine ⟨fun z => if z = v then t2 else 1 - t2, hfin, ?_, ?_, ?_⟩
    · rw [sum_insert_single_v hfin hxv]; simp [hxv, show 1 - t2 = t1 by linarith, hy]
    · intro z hz; subst hz; simpa using ht2
    · rw [sum_insert_single_s hfin hxv]; simp [hxv]

theorem exp_aff_ge_by_dot_1_1 {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    affGe {x} {v} =
      {w : V3 | (w - x) ⬝ᵥ e2Fan x v u = 0 ∧ 0 ≤ (w - x) ⬝ᵥ e3Fan x v u ∧
        (w - x) ⬝ᵥ e1Fan x v u = 0} := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hdote3 : (v - x) ⬝ᵥ e3Fan x v u = ‖v - x‖ := by
    have hn : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
    rw [e3Fan, coe_smul, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dot]; field_simp [hn]
  ext w
  rw [mem_affGe_singleton hvx.symm, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t1, t2, ht2, hsum, hy⟩
    have hwx : w - x = t2 • (v - x) := by rw [hy, show t1 = 1 - t2 by linarith]; module
    rw [hwx, coe_smul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      vdot_e2Fan hnc, hdote3, vdot_e1Fan hnc]
    exact ⟨by simp, mul_nonneg ht2 (norm_nonneg _), by simp⟩
  · rintro ⟨he2, he3, he1⟩
    have hcoord := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc) (w - x)
    rw [he1, he2, zero_smul, zero_smul, add_zero, zero_add] at hcoord
    set C := (w - x) ⬝ᵥ e3Fan x v u
    refine ⟨1 - C * ‖v - x‖⁻¹, C * ‖v - x‖⁻¹, mul_nonneg he3 (inv_nonneg.mpr (norm_nonneg _)),
      by ring, ?_⟩
    conv_lhs => rw [show w = x + (w - x) by abel, hcoord, e3Fan]
    module

theorem closed_halfline_fan {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    IsClosed (affGe {x} {v}) := by
  rw [exp_aff_ge_by_dot_1_1 hnc]
  exact (isClosed_eq (continuous_dot_sub x _) continuous_const).inter
    ((isClosed_le continuous_const (continuous_dot_sub x _)).inter
      (isClosed_eq (continuous_dot_sub x _) continuous_const))

/-! ## Unit Sphere and Compact–Closed Separation -/

/-- The unit sphere centered at the selected point. -/
def ballnormFan (x : V3) : Set V3 := {y | dist x y = 1}

private theorem ballnormFan_eq_sphere (x : V3) : ballnormFan x = Metric.sphere x 1 := by
  ext y; simp [ballnormFan, Metric.sphere, dist_comm]

theorem closed_ballnorm_fan (x : V3) : IsClosed (ballnormFan x) :=
  ballnormFan_eq_sphere x ▸ Metric.isClosed_sphere

theorem bounded_ballnorm_fan (x : V3) : Bornology.IsBounded (ballnormFan x) :=
  ballnormFan_eq_sphere x ▸ Metric.isBounded_sphere

theorem bounded_ballnorm_fans (x v w : V3) :
    Bornology.IsBounded (affGe {x} {v, w} ∩ ballnormFan x) :=
  (bounded_ballnorm_fan x).subset Set.inter_subset_right

theorem closed_aff_ge_ballnorm_fan {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    IsClosed (affGe {x} {v, w} ∩ ballnormFan x) :=
  (closed_aff_ge_1_2 hnc).inter (closed_ballnorm_fan x)

theorem compact_aff_ge_ballnorm_fan {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    IsCompact (affGe {x} {v, w} ∩ ballnormFan x) :=
  Metric.isCompact_of_isClosed_isBounded (closed_aff_ge_ballnorm_fan hnc)
    (bounded_ballnorm_fans x v w)

theorem closed_point_fan {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    IsClosed (affGe {x} {v} ∩ ballnormFan x) :=
  (closed_halfline_fan hnc).inter (closed_ballnorm_fan x)

private theorem unit_pt_mem_ballnormFan {x y : V3} (hyx : y ≠ x) :
    ‖y - x‖⁻¹ • (y - x) + x ∈ ballnormFan x := by
  have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  change dist x (‖y - x‖⁻¹ • (y - x) + x) = 1
  rw [dist_comm, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]

private theorem unit_pt_mem_affGe {x v : V3} (hvx : v ≠ x) :
    ‖v - x‖⁻¹ • (v - x) + x ∈ affGe {x} {v} :=
  (mem_affGe_singleton hvx.symm).mpr
    ⟨1 - ‖v - x‖⁻¹, ‖v - x‖⁻¹, inv_nonneg.mpr (norm_nonneg _), by ring, by module⟩

private theorem affGe_singleton_empty (x : V3) : affGe {x} ∅ = {x} := by
  ext y; constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have h2 : hfin.toFinset = {x} := by ext; simp
    rw [h2, Finset.sum_singleton] at hsum hone
    simp [hsum, hone]
  · intro hy; subst y
    have hfin : ({x} ∪ ∅ : Set V3).Finite := by simp
    exact ⟨fun _ => 1, hfin, by simp, fun _ h => h.elim, by simp⟩

theorem exist_fan (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 0 < h ∧
      ∀ y1 y2 : V3, y1 ∈ affGe {x} {v} ∩ ballnormFan x →
        y2 ∈ affGe {x} {v1, w1} ∩ ballnormFan x → h ≤ dist y1 y2 := by
  have hnc : ¬ Collinear3 x v w := fan_not_collinear hfan he
  have hnc1 : ¬ Collinear3 x v1 w1 := fan_not_collinear hfan he1
  have hvx : v ≠ x := fun he2 => hnc (collinear3_of_eq (v := x) (w := v) (w1 := w) he2)
  have hVv : v ∈ V := hfan.1 (Set.mem_sUnion.mpr ⟨{v, w}, he, Set.mem_insert v {w}⟩)
  have h77 : affGe {x} {v} ∩ affGe {x} {v1, w1} = affGe {x} ({v} ∩ {v1, w1}) :=
    hfan.2.2.2.2.2 {v} (Or.inr ⟨v, hVv, rfl⟩) {v1, w1} (Or.inl he1)
  have hAB : (affGe {x} {v} ∩ ballnormFan x) ∩ (affGe {x} {v1, w1} ∩ ballnormFan x) = ∅ := by
    rw [Set.inter_inter_inter_comm, Set.inter_self, h77, Set.singleton_inter_eq_empty.mpr hv,
      affGe_singleton_empty]
    ext y; simp [ballnormFan]
  have hAne : (affGe {x} {v} ∩ ballnormFan x).Nonempty :=
    ⟨‖v - x‖⁻¹ • (v - x) + x, unit_pt_mem_affGe hvx, unit_pt_mem_ballnormFan hvx⟩
  obtain ⟨h, hh0, hh⟩ := (compact_aff_ge_ballnorm_fan hnc1).exists_forall_le'
    (Metric.continuous_infDist_pt _).continuousOn fun y2 hy2 =>
      (Metric.infDist_pos_iff_notMem_closure hAne).mp <| by
        rw [(closed_point_fan hnc).closure_eq]
        exact fun hmem => Set.notMem_empty y2 (hAB ▸ ⟨hmem, hy2⟩)
  exact ⟨h, hh0, fun y1 y2 hy1 hy2 =>
    (hh y2 hy2).trans (by rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hy1)⟩

/-- The union of open balls of the given radius centered on the set. -/
def ballsetsFan (s : Set V3) (h : ℝ) : Set V3 := {y | ∃ x, dist x y < h ∧ x ∈ s}

theorem exists_ballsets_fan (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 0 < h ∧
      ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩
        (affGe {x} {v1, w1} ∩ ballnormFan x) = ∅ := by
  obtain ⟨h, hh0, hh⟩ := exist_fan hfan hv he1 he
  refine ⟨h, hh0, ?_⟩
  ext y; simp only [Set.mem_inter_iff, ballsetsFan, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨z, hzd, hzA⟩ hyA2 hyB2
  linarith [hh z y hzA ⟨hyA2, hyB2⟩]

/-- The cone used in the fan topology with nonnegative conic coefficients. -/
def coneGeFan (x : V3) (s : Set V3) : Set V3 :=
  {y | ∃ a : ℝ, ∃ z : V3, 0 ≤ a ∧ z ∈ s ∧ y = a • (z - x) + x}

/-! ## Cone Regions, `rconeFan`, `CTVTAQA`, and `rwDartFan` Avoidance -/

theorem cone_ge_fan_inter_aff_ge_is_empty (hfan : FAN x V E)
    (hv : v ∉ ({v1, w1} : Set V3)) (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 0 < h ∧
      coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) ∩
        affGe {x} {v1, w1} = {x} := by
  have hnc : ¬ Collinear3 x v w := fan_not_collinear hfan he
  have hnc1 : ¬ Collinear3 x v1 w1 := fan_not_collinear hfan he1
  have hvx : v ≠ x := fun he2 => hnc (collinear3_of_eq (v := x) (w := v) (w1 := w) he2)
  have hdisj1 : Disjoint ({x} : Set V3) {v1, w1} := by
    rw [Set.disjoint_singleton_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he2 => hnc1 (collinear3_of_eq (v := x) (w := v1) (w1 := w1) he2.symm),
      fun he2 => hnc1 (collinear3_pair_left he2.symm)⟩
  have hv1w1 : v1 ≠ w1 := fun he2 => hnc1
    (collinear3_pair_right (v0 := x) (v1 := v1) (x := w1) he2.symm)
  obtain ⟨h, hh0, hh⟩ := exists_ballsets_fan hfan hv he1 he
  refine ⟨h, hh0, ?_⟩
  ext y; constructor
  · rintro ⟨⟨a, z, ha, hz, hy⟩, hyB⟩
    by_cases hyx : y = x
    · exact hyx
    · exfalso
      obtain ⟨t1, t2, t3, ht2, ht3, hsum, hyaff⟩ := (mem_affGe_singleton_pair hdisj1 hv1w1).mp hyB
      have hapos : 0 < a := lt_of_le_of_ne ha fun h0 => hyx (by rw [hy, ← h0]; module)
      have hnorm : ‖y - x‖ = a := by
        have hzn : ‖z - x‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hz.2
        rw [show y - x = a • (z - x) by rw [hy]; abel, norm_smul,
          Real.norm_of_nonneg hapos.le, hzn, mul_one]
      have hy1z : ‖y - x‖⁻¹ • (y - x) + x = z := by
        rw [hnorm, show y - x = a • (z - x) by rw [hy]; abel, inv_smul_smul₀ hapos.ne']; abel
      have hy1aff : ‖y - x‖⁻¹ • (y - x) + x ∈ affGe {x} {v1, w1} :=
        (mem_affGe_singleton_pair hdisj1 hv1w1).mpr
          ⟨1 - ‖y - x‖⁻¹ + ‖y - x‖⁻¹ * t1, ‖y - x‖⁻¹ * t2, ‖y - x‖⁻¹ * t3,
            mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ht2,
            mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ht3,
            by linear_combination ‖y - x‖⁻¹ * hsum, by rw [hyaff]; module⟩
      have hmem : ‖y - x‖⁻¹ • (y - x) + x ∈
          ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ (affGe {x} {v1, w1} ∩ ballnormFan x) :=
        ⟨hy1z ▸ hz.1, hy1aff, unit_pt_mem_ballnormFan hyx⟩
      exact Set.notMem_empty _ (hh ▸ hmem)
  · intro hy; subst y
    set z0 : V3 := ‖v - x‖⁻¹ • (v - x) + x
    have hz0A : z0 ∈ affGe {x} {v} ∩ ballnormFan x :=
      ⟨unit_pt_mem_affGe hvx, unit_pt_mem_ballnormFan hvx⟩
    exact ⟨⟨0, z0, le_rfl, ⟨⟨z0, by simpa using hh0, hz0A⟩, hz0A.2⟩, by module⟩,
      (mem_affGe_singleton_pair hdisj1 hv1w1).mpr ⟨1, 0, 0, by norm_num, by norm_num,
        by norm_num, by module⟩⟩

theorem subset_by_inequality_fan (_hfan : FAN x V E) (_hv : v ∉ ({v1, w1} : Set V3))
    (_he1 : {v1, w1} ∈ E) (_he : {v, w} ∈ E) (h h1 : ℝ) (hh : h < h1) :
    coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) ∩
      affGe {x} {v1, w1} ⊆
    coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h1 ∩ ballnormFan x) ∩
      affGe {x} {v1, w1} :=
  fun _ ⟨⟨a, z, ha, ⟨⟨p, hpd, hp⟩, hzn⟩, hy⟩, hyB⟩ =>
    ⟨⟨a, z, ha, ⟨⟨p, hpd.trans hh, hp⟩, hzn⟩, hy⟩, hyB⟩

theorem cone_ge_fan_inter_aff_ge_is_empty_fan (hfan : FAN x V E)
    (hv : v ∉ ({v1, w1} : Set V3)) (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) ∩
        affGe {x} {v1, w1} ⊆ {x} := by
  obtain ⟨h, hh0, hh⟩ := cone_ge_fan_inter_aff_ge_is_empty hfan hv he1 he
  rcases le_or_gt 1 h with h1 | h1
  · exact ⟨1 / 2, by norm_num, by norm_num,
      (subset_by_inequality_fan hfan hv he1 he (1 / 2) h (by linarith)).trans hh.subset⟩
  · exact ⟨h, h1, hh0, hh.subset⟩

theorem rcone_subset_cone {h : ℝ} (hfan : FAN x V E) (he : {v, w} ∈ E) (h0 : 0 < h)
    (h1 : h < 1) :
    ∃ h1 : ℝ, 1 > h1 ∧ h1 > 0 ∧
      rconeFan x v h1 ⊆
        coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) := by
  have hvx : v ≠ x := fun he2 => fan_not_collinear hfan he (collinear3_of_eq (v := x) (w := v) (w1
    := w) he2)
  have hnvp : 0 < ‖v - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvx)
  refine ⟨(2 - h ^ 2) / 2, by nlinarith, by nlinarith, fun y hy => ?_⟩
  change (y - x) ⬝ᵥ (v - x) > dist y x * dist v x * ((2 - h ^ 2) / 2) at hy
  have hyx : y ≠ x := fun h => by subst h; rw [sub_self, zero_dot] at hy; simp at hy
  have hnyp : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  refine ⟨‖y - x‖, ‖y - x‖⁻¹ • (y - x) + x, norm_nonneg _, ⟨?_, unit_pt_mem_ballnormFan hyx⟩,
    by rw [add_sub_cancel_right, smul_inv_smul₀ hnyp.ne']; abel⟩
  refine ⟨‖v - x‖⁻¹ • (v - x) + x, ?_, unit_pt_mem_affGe hvx, unit_pt_mem_ballnormFan hvx⟩
  have hdot : (2 - h ^ 2) / 2 < inner ℝ (‖v - x‖⁻¹ • (v - x)) (‖y - x‖⁻¹ • (y - x)) := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_eq_dot, dot_comm]
    rw [dist_eq_norm, dist_eq_norm] at hy
    calc (2 - h ^ 2) / 2
        = ‖v - x‖⁻¹ * (‖y - x‖⁻¹ * (‖y - x‖ * ‖v - x‖ * ((2 - h ^ 2) / 2))) := by
          field_simp [hnvp.ne', hnyp.ne']
      _ < ‖v - x‖⁻¹ * (‖y - x‖⁻¹ * ((y - x) ⬝ᵥ (v - x))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy (inv_pos.mpr hnyp)) (inv_pos.mpr hnvp)
  have hsq : ‖‖v - x‖⁻¹ • (v - x) - ‖y - x‖⁻¹ • (y - x)‖ ^ 2 < h ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnvp.ne', inv_mul_cancel₀ hnyp.ne']
    nlinarith
  rw [dist_eq_norm, show ‖v - x‖⁻¹ • (v - x) + x - (‖y - x‖⁻¹ • (y - x) + x) =
    ‖v - x‖⁻¹ • (v - x) - ‖y - x‖⁻¹ • (y - x) by abel]
  exact (sq_lt_sq₀ (norm_nonneg _) h0.le).mp hsq

theorem origin_not_in_rcone_fan (x v : V3) (h : ℝ) : x ∉ rconeFan x v h := fun hy => by
  change (x - x) ⬝ᵥ (v - x) > dist x x * dist v x * h at hy
  rw [sub_self, zero_dot] at hy; simp at hy

theorem inter_is_empty (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h1 : ℝ, 1 > h1 ∧ h1 > 0 ∧ rconeFan x v h1 ∩ affGe {x} {v1, w1} = ∅ := by
  obtain ⟨h, hh1, hh0, hh⟩ := cone_ge_fan_inter_aff_ge_is_empty_fan hfan hv he1 he
  obtain ⟨h1, hh1', hh0', hsub⟩ := rcone_subset_cone hfan he hh0 hh1
  refine ⟨h1, hh1', hh0', Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
  have hyx : y = x := ((Set.inter_subset_inter_left _ hsub).trans hh) hy
  exact origin_not_in_rcone_fan x v h1 (hyx ▸ hy.1)

/-- Intersection of the dart's fan wedge and a circular cone around its incident vertex. -/
noncomputable def rwDartFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (p : V3 × V3 × V3 × V3) (h : ℝ) : Set V3 :=
  wDartFan x V E p ∩ rconeFan x p.2.1 h

theorem avoids_fan (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) (w2 : V3) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, w2) h ∩ affGe {x} {v1, w1} = ∅ := by
  obtain ⟨h1, hh1, hh0, hh⟩ := inter_is_empty hfan hv he1 he
  exact ⟨h1, hh1, hh0, by rw [rwDartFan, Set.inter_assoc, hh, Set.inter_empty]⟩

theorem avoids1_fan (hfan : FAN x V E) (he : {v, w} ∈ E) (he1 : {v, w1} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩ affGe {x} {v, w1} = ∅ :=
  ⟨1 / 2, by norm_num, by norm_num, Set.eq_empty_of_subset_empty
    ((Set.inter_subset_inter Set.inter_subset_left Set.Subset.rfl).trans (IBZWFFH hfan he
      he1).subset)⟩

theorem finish_avoids_fan (hfan : FAN x V E) (he : {v, w} ∈ E) (he1 : {v1, w1} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩ affGe {x} {v1, w1} = ∅ := by
  by_cases hv : v ∈ ({v1, w1} : Set V3)
  · rcases hv with rfl | rfl
    · exact avoids1_fan hfan he he1
    · obtain ⟨h, hh1, hh0, hh⟩ := avoids1_fan hfan he (Set.pair_comm v1 v ▸ he1)
      exact ⟨h, hh1, hh0, by rwa [Set.pair_comm v1 v]⟩
  · exact avoids_fan hfan hv he1 he (sigmaFan x V E v w)

theorem continuous_set_fan (_hfan : FAN x V E) (_he : {v, w} ∈ E) (h h1 : ℝ)
    (hle : h1 ≤ h) :
    rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ⊆
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h1 :=
  fun _ ⟨hy1, hy2⟩ => ⟨hy1, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hle (mul_nonneg dist_nonneg dist_nonneg)) hy2⟩

theorem CTVTAQA {E1 : Set (Set V3)} (hfan : FAN x V E) (hE1 : E1 ⊆ E) : FAN x V E1 := by
  obtain ⟨hsub, hgraph, hfan1, hfan2, hfan6, hfan7⟩ := hfan
  exact ⟨(Set.sUnion_subset_sUnion hE1).trans hsub, fun e he => hgraph e (hE1 he),
    hfan1, hfan2, fun e he => hfan6 e (hE1 he), fun e1 he1 e2 he2 =>
      hfan7 e1 (he1.elim (fun h => Or.inl (hE1 h)) Or.inr)
        e2 (he2.elim (fun h => Or.inl (hE1 h)) Or.inr)⟩

theorem expand_edge_graph_fan {e : Set V3} (hfan : FAN x V E) (he : e ∈ E) :
    ∃ v w : V3, e = {v, w} := by
  obtain ⟨hfin, hcard⟩ := hfan.2.1 e he
  obtain ⟨v, w, -, hfin'⟩ := Finset.card_eq_two.mp hcard
  exact ⟨v, w, by rw [← hfin.coe_toFinset, hfin']; simp⟩

theorem finish_avoids1_fan {E' : Set (Set V3)} (hfan : FAN x V E) (he : {v, w} ∈ E)
    (hE' : E' ⊆ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩
        {y | ∃ e ∈ E', y ∈ affGe {x} e} = ∅ := by
  have hE'fin : E'.Finite := (setEdgesFiniteFan hfan).subset hE'
  have key : ∀ s : Finset (Set V3), (↑s : Set (Set V3)) ⊆ E →
      ∃ h : ℝ, 1 > h ∧ h > 0 ∧
        rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩
          {y | ∃ e ∈ (↑s : Set (Set V3)), y ∈ affGe {x} e} = ∅ := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    | @insert e t _ ih =>
      intro hsub
      have heE : e ∈ E := hsub (by simp)
      obtain ⟨v', w', he'⟩ := expand_edge_graph_fan hfan heE
      obtain ⟨h', hh1', hh0', hh'⟩ := finish_avoids_fan hfan he (he' ▸ heE)
      obtain ⟨ht', hht1, hht0, hht⟩ := ih (fun e2 he2 => hsub (by simp [he2]))
      refine ⟨max h' ht', max_lt hh1' hht1, lt_max_of_lt_left hh0', ?_⟩
      have hunion : {y : V3 | ∃ e2 ∈ (↑(insert e t) : Set (Set V3)), y ∈ affGe {x} e2} =
          affGe {x} e ∪ {y | ∃ e2 ∈ (↑t : Set (Set V3)), y ∈ affGe {x} e2} := by
        ext y; simp [exists_eq_or_imp]
      rw [hunion, Set.inter_union_distrib_left]
      have h1 : rwDartFan x V E (x, v, w, sigmaFan x V E v w) (max h' ht') ∩ affGe {x} e = ∅ := by
        rw [he']
        exact Set.eq_empty_of_subset_empty
          ((Set.inter_subset_inter_left _ (continuous_set_fan hfan he _ _ (le_max_left _ _))).trans
            hh'.subset)
      have h2 : rwDartFan x V E (x, v, w, sigmaFan x V E v w) (max h' ht') ∩
          {y | ∃ e2 ∈ (↑t : Set (Set V3)), y ∈ affGe {x} e2} = ∅ :=
        Set.eq_empty_of_subset_empty
          ((Set.inter_subset_inter_left _ (continuous_set_fan hfan he _ _ (le_max_right _ _))).trans
            hht.subset)
      rw [h1, h2, Set.union_empty]
  obtain ⟨h, hh1, hh0, hh⟩ := key hE'fin.toFinset (fun e he2 => hE' (hE'fin.mem_toFinset.mp he2))
  exact ⟨h, hh1, hh0, by simpa using hh⟩

theorem rw_dart_avoids_fan (hfan : FAN x V E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ⊆ yfan x V E := by
  obtain ⟨h, hh1, hh0, hh⟩ := finish_avoids1_fan hfan he Set.Subset.rfl
  exact ⟨h, hh1, hh0, Set.subset_sdiff.mpr ⟨Set.subset_univ _, Set.disjoint_iff_inter_eq_empty.mpr
    hh⟩⟩

end Kepler.Text
end

/-! ### Section: `RwDart` -/
section
/-!
# Kepler.Text.Fan.Topology.RwDart

Coordinate halfspace box `rFan`, spherical-coordinate azimuth expansion and
reconstruction, image characterization and connectedness of `rwDartFan`,
`JGIYDLE`, and `dartLeadsInto`.

HOL provenance: `fan/topology.hl:3580-4718`.
-/


namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Complex
open TopologyInternal

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)}

/-! ## Coordinate Halfspaces and `rFan` (`topology.hl:3580-3650`) -/

/--
HOL topology.hl:3580 `r_fan` (HOL `y$1` 1-Indicator `y 0` 30-Indicator).
-/
def rFan (a b c : ℝ) : Set V3 :=
  {y | y (0 : Fin 3) > 0 ∧ y (1 : Fin 3) > a ∧ y (1 : Fin 3) < b ∧
    y (2 : Fin 3) > 0 ∧ y (2 : Fin 3) < c}

/-- HOL topology.hl:3584 `r1_le_fan`. -/
def r1LeFan (a : ℝ) : Set V3 := {y | y (0 : Fin 3) > a}

/-- HOL topology.hl:3587 `r2_le_fan`. -/
def r2LeFan (a : ℝ) : Set V3 := {y | y (1 : Fin 3) > a}

/-- HOL topology.hl:3591 `r3_le_fan`. -/
def r3LeFan (a : ℝ) : Set V3 := {y | y (2 : Fin 3) > a}

/-- HOL topology.hl:3595 `r1_ge_fan`. -/
def r1GeFan (a : ℝ) : Set V3 := {y | y (0 : Fin 3) < a}

/-- HOL topology.hl:3598 `r2_ge_fan`. -/
def r2GeFan (a : ℝ) : Set V3 := {y | y (1 : Fin 3) < a}

/-- HOL topology.hl:3600 `r3_ge_fan`. -/
def r3GeFan (a : ℝ) : Set V3 := {y | y (2 : Fin 3) < a}

/-- HOL topology.hl:3605 `r_fan_is_inter_halfspace`. -/
theorem r_fan_is_inter_halfspace (a b c : ℝ) :
    rFan a b c = r1LeFan 0 ∩ r2LeFan a ∩ r2GeFan b ∩ r3LeFan 0 ∩ r3GeFan c := by
  ext y
  simp only [rFan, r1LeFan, r2LeFan, r2GeFan, r3LeFan, r3GeFan, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  tauto

private theorem convex_isOpen_component_lt (i : Fin 3) (a : ℝ) :
    Convex ℝ {y : V3 | y i < a} ∧ IsOpen {y : V3 | y i < a} :=
  ⟨fun y hy z hz p q hp hq hpq => by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have : q = 1 := by linarith
      subst this; linarith
    · linarith [mul_lt_mul_of_pos_left hy hp', mul_le_mul_of_nonneg_left hz.le hq,
        show p * a + q * a = a by rw [← add_mul, hpq, one_mul]],
   isOpen_Iio.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i)⟩

private theorem convex_isOpen_component_gt (i : Fin 3) (a : ℝ) :
    Convex ℝ {y : V3 | y i > a} ∧ IsOpen {y : V3 | y i > a} :=
  ⟨fun y hy z hz p q hp hq hpq => by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have : q = 1 := by linarith
      subst this; linarith
    · linarith [mul_lt_mul_of_pos_left hy hp', mul_le_mul_of_nonneg_left hz.le hq,
        show p * a + q * a = a by rw [← add_mul, hpq, one_mul]],
   isOpen_Ioi.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i)⟩

/-- HOL topology.hl:3613 `r1_ge_is_convex_fan`. -/
theorem r1_ge_is_convex_fan (a : ℝ) : Convex ℝ (r1GeFan a) ∧ IsOpen (r1GeFan a) :=
  convex_isOpen_component_lt 0 a

/-- HOL topology.hl:3616 `r2_ge_is_convex_fan`. -/
theorem r2_ge_is_convex_fan (a : ℝ) : Convex ℝ (r2GeFan a) ∧ IsOpen (r2GeFan a) :=
  convex_isOpen_component_lt 1 a

/-- HOL topology.hl:3619 `r3_ge_is_convex_fan`. -/
theorem r3_ge_is_convex_fan (a : ℝ) : Convex ℝ (r3GeFan a) ∧ IsOpen (r3GeFan a) :=
  convex_isOpen_component_lt 2 a

/-- HOL topology.hl:3622 `r1_le_is_convex_fan`. -/
theorem r1_le_is_convex_fan (a : ℝ) : Convex ℝ (r1LeFan a) ∧ IsOpen (r1LeFan a) :=
  convex_isOpen_component_gt 0 a

/-- HOL topology.hl:3625 `r2_le_is_convex_fan`. -/
theorem r2_le_is_convex_fan (a : ℝ) : Convex ℝ (r2LeFan a) ∧ IsOpen (r2LeFan a) :=
  convex_isOpen_component_gt 1 a

/-- HOL topology.hl:3628 `r3_le_is_convex_fan`. -/
theorem r3_le_is_convex_fan (a : ℝ) : Convex ℝ (r3LeFan a) ∧ IsOpen (r3LeFan a) :=
  convex_isOpen_component_gt 2 a

/-- HOL topology.hl:3631 `r_is_connected_fan`. -/
theorem r_is_connected_fan (a b c : ℝ) :
    IsPreconnected (rFan a b c) ∧ Convex ℝ (rFan a b c) ∧ IsOpen (rFan a b c) := by
  have hconv : Convex ℝ (rFan a b c) := by
    rw [r_fan_is_inter_halfspace]
    exact ((((convex_isOpen_component_gt 0 0).1.inter (convex_isOpen_component_gt 1 a).1).inter
      (convex_isOpen_component_lt 1 b).1).inter (convex_isOpen_component_gt 2 0).1).inter
      (convex_isOpen_component_lt 2 c).1
  refine ⟨hconv.isPreconnected, hconv, ?_⟩
  rw [r_fan_is_inter_halfspace]
  exact ((((convex_isOpen_component_gt 0 0).2.inter (convex_isOpen_component_gt 1 a).2).inter
    (convex_isOpen_component_lt 1 b).2).inter (convex_isOpen_component_gt 2 0).2).inter
    (convex_isOpen_component_lt 2 c).2

/-- HOL topology.hl:3652 `change_spherical_coordinate_fan`. -/
noncomputable def changeSphericalCoordinateFan (x v u : V3) : V3 → V3 :=
  fun t => x + (t (0 : Fin 3) * Real.cos (t (1 : Fin 3)) * Real.sin (t (2 : Fin 3))) •
      e1Fan x v u +
    (t (0 : Fin 3) * Real.sin (t (1 : Fin 3)) * Real.sin (t (2 : Fin 3))) •
      e2Fan x v u +
    (t (0 : Fin 3) * Real.cos (t (2 : Fin 3))) • e3Fan x v u

/-! ## Spherical-Coordinate Azimuth Expansion (`topology.hl:3666-3814`) -/

/-- The unique edge in a one-edge fan, as in Flyspeck `topology.hl:3692`. -/
theorem one_edge_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : ¬ (1 < (setOfEdge v V E).ncard)) :
    setOfEdge v V E = {u} := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hu_soe)
    (by rw [Set.ncard_singleton]; omega) (remark_finite_fan1 v V E hfan.2.2.1.1)).symm

/-- HOL topology.hl:3724 `azim_fan`. -/
noncomputable def azimFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3) : ℝ :=
  if 1 < (setOfEdge v V E).ncard then azim x v w (sigmaFan x V E v w) else 2 * Real.pi

/--
HOL fan.hl:1197 `e1_cross_e2_dot_e3_fan`: e-poster right hand band.
-/
theorem e1Fan_cross_e2Fan_dot (hnc : ¬ Collinear3 x v u) :
    0 < (cross3 (e1Fan x v u) (e2Fan x v u)) ⬝ᵥ (e3Fan x v u) := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have h : cross3 (e1Fan x v u) (e2Fan x v u) = e3Fan x v u := by
    rw [e1Fan, cross3_cross3, e2Fan_dot_self hnc,
      dot_comm (e3Fan x v u) (e2Fan x v u), e2Fan_dot_e3 hnc]; module
  rw [h, e3Fan_dot_self hvx u]; norm_num

/-- HOL fan.hl:1205 `orthonormal_e1_e2_e3_fan`. -/
theorem orthonormal_e1Fan_e2Fan_e3Fan (hnc : ¬ Collinear3 x v u) :
    Orthonormal3 (e1Fan x v u) (e2Fan x v u) (e3Fan x v u) :=
  ⟨e1Fan_dot_self hnc, e2Fan_dot_self hnc,
   e3Fan_dot_self (fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)) u,
   e1Fan_dot_e2 hnc, e1Fan_dot_e3 hnc, e2Fan_dot_e3 hnc,
   by rw [← coe_cross3]; exact e1Fan_cross_e2Fan_dot hnc⟩

private theorem vxe3_dot (hvx : v ≠ x) : (v - x) ⬝ᵥ e3Fan x v u = ‖v - x‖ := by
  have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
  rw [e3Fan, coe_smul, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dot]; field_simp [hnv]

private theorem inner_on3_combo {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3) (a b c : ℝ) :
    inner ℝ (a • e1 + b • e2 + c • e3) e1 = a ∧
    inner ℝ (a • e1 + b • e2 + c • e3) e2 = b ∧
    inner ℝ (a • e1 + b • e2 + c • e3) e3 = c := by
  obtain ⟨h1, h2, h3, h12, h13, h23, -⟩ := he
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, real_inner_smul_left, inner_eq_dot, h1, h2, h3, h12, h13, h23,
      dot_comm e2 e1, dot_comm e3 e1, dot_comm e3 e2] <;> ring

/--
HOL topology.hl:3729 `expand_elements_by_azim_fan`: azim at the coordinates of the ball.
-/
theorem expand_elements_by_azim_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (x1 x2 x3 : ℝ) (hx1 : 0 < x1) (hx2 : 0 ≤ x2) (hx2' : x2 < 2 * Real.pi)
    (hx3 : 0 < x3) (hx3' : x3 < Real.pi / 2) :
    azim x v u (x + (x1 * Real.cos x2 * Real.sin x3) • e1Fan x v u +
      (x1 * Real.sin x2 * Real.sin x3) • e2Fan x v u +
      (x1 * Real.cos x3) • e3Fan x v u) = x2 := by
  have hnc := fan_not_collinear hfan hvu
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
  have hframe := orthonormal_e1Fan_e2Fan_e3Fan hnc
  have haxf : (v - x : V3) = dist v x • e3Fan x v u := by
    rw [e3Fan, dist_eq_norm, smul_smul, mul_inv_cancel₀ hnv, one_smul]
  set y : V3 := x + (x1 * Real.cos x2 * Real.sin x3) • e1Fan x v u +
    (x1 * Real.sin x2 * Real.sin x3) • e2Fan x v u +
    (x1 * Real.cos x3) • e3Fan x v u with hy
  have hyrep : y - x = ((x1 * Real.sin x3) * Real.cos x2) • e1Fan x v u +
      ((x1 * Real.sin x3) * Real.sin x2) • e2Fan x v u +
      ((x1 * Real.cos x3) * ‖v - x‖⁻¹) • (v - x) := by
    rw [show y - x = (x1 * Real.cos x2 * Real.sin x3) • e1Fan x v u +
        (x1 * Real.sin x2 * Real.sin x3) • e2Fan x v u +
        (x1 * Real.cos x3) • e3Fan x v u from by rw [hy]; module,
      show (x1 * Real.cos x3) • e3Fan x v u = ((x1 * Real.cos x3) * ‖v - x‖⁻¹) • (v - x) from by
        rw [e3Fan, smul_smul]]
    module
  have hurep : u - x = (((u - x) ⬝ᵥ e1Fan x v u) * Real.cos 0) • e1Fan x v u +
      (((u - x) ⬝ᵥ e1Fan x v u) * Real.sin 0) • e2Fan x v u +
      (((u - x) ⬝ᵥ e3Fan x v u) * ‖v - x‖⁻¹) • (v - x) := by
    have hcoord := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc) (u - x)
    rw [dot_e2Fan hnc, zero_smul, add_zero] at hcoord
    rw [Real.cos_zero, Real.sin_zero, mul_zero, zero_smul, add_zero, mul_one,
      show (((u - x) ⬝ᵥ e3Fan x v u) * ‖v - x‖⁻¹) • (v - x) =
        ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u from by rw [e3Fan, smul_smul]]
    exact hcoord
  have hzy_f := zOf_of_rep hframe haxf hyrep
  have hzu_f := zOf_of_rep hframe haxf hurep
  have hr2 : 0 < x1 * Real.sin x3 :=
    mul_pos hx1 (Real.sin_pos_of_pos_of_lt_pi hx3 (by linarith [hx3', Real.pi_pos]))
  have h2 : ¬ Collinear3 x v y := (zOf_ne_zero_iff hframe haxf hvx y).mp <| by
    rw [hzy_f]; exact mul_ne_zero (by exact_mod_cast hr2.ne') (Complex.exp_ne_zero _)
  apply azim_eq_of_spec hnc h2
  refine ⟨hx2, hx2', ((u - x) ⬝ᵥ e3Fan x v u) / dist v x, (x1 * Real.cos x3) / dist v x, ?_⟩
  intro e1 e2 e3 he hax hw
  have he3f : e3 = e3Fan x v u := by
    have hsub : dist v x • (e3 - e3Fan x v u) = 0 := by rw [smul_sub, ← hax, ← haxf, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (dist_ne_zero.mpr hvx))
  obtain ⟨urot, hurot1, hurot⟩ := on3_axis_change he hframe he3f
  set ψ := Complex.arg urot
  have hue : urot = Complex.exp (ψ * I) := by
    have hp := Complex.norm_mul_exp_arg_mul_I urot
    rw [hurot1, Complex.ofReal_one, one_mul] at hp; exact hp.symm
  have hz1e : zOf e1 e2 (u - x) =
      (((u - x) ⬝ᵥ e1Fan x v u : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
    change (u - x : V3) ⬝ᵥ e1 + (u - x : V3) ⬝ᵥ e2 * I = _
    rw [hurot (u - x)]; change urot * zOf _ _ _ = _
    rw [hzu_f, hue]; simp [mul_comm]
  have hz2e : zOf e1 e2 (y - x) =
      ((x1 * Real.sin x3 : ℝ) : ℂ) * Complex.exp (((ψ + x2 : ℝ) : ℂ) * I) := by
    change (y - x : V3) ⬝ᵥ e1 + (y - x : V3) ⬝ᵥ e2 * I = _
    rw [hurot (y - x)]; change urot * zOf _ _ _ = _
    rw [hzy_f, hue, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  refine ⟨ψ, (u - x) ⬝ᵥ e1Fan x v u, x1 * Real.sin x3, ?_, ?_, udot_e1Fan hnc, hr2⟩
  · simpa [he3f] using rep_of_zOf he hax hw u ψ ((u - x) ⬝ᵥ e1Fan x v u) hz1e
  · have hrep := rep_of_zOf he hax hw y (ψ + x2) (x1 * Real.sin x3) hz2e
    have hye3 : (y - x) ⬝ᵥ e3Fan x v u = x1 * Real.cos x3 := by
      rw [← inner_eq_dot, show y - x = (x1 * Real.cos x2 * Real.sin x3) • e1Fan x v u +
        (x1 * Real.sin x2 * Real.sin x3) • e2Fan x v u + (x1 * Real.cos x3) • e3Fan x v u from by
        rw [hy]; module]
      exact (inner_on3_combo hframe _ _ _).2.2
    rw [he3f, hye3] at hrep; exact hrep

private theorem azimFan_le_two_pi (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    azimFan x V E v w ≤ 2 * Real.pi := by
  unfold azimFan; split_ifs
  · exact (azim_lt_two_pi x v w _).le
  · exact le_rfl

/-! ## Spherical Reconstruction and Image Characterization of `rwDartFan` (`topology.hl:3815-4436`)
-/

/-- HOL sphere.hl:375 `arcV`. -/
noncomputable def arcVFan (u v w : V3) : ℝ :=
  Real.arccos (((v - u) ⬝ᵥ (w - u)) / (dist v u * dist w u))

private theorem norm_sq_combo {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3)
    (a b c : ℝ) : ‖a • e1 + b • e2 + c • e3‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨h1, h2, h3, h12, h13, h23, -⟩ := he
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_eq_dot, h1, h2, h3, h12, h13, h23, dot_comm e2 e1, dot_comm e3 e1, dot_comm e3 e2]
  ring

private theorem spherical_coordinates_eFan {y : V3} (hnc1 : ¬ Collinear3 x v u)
    (hnc2 : ¬ Collinear3 x v y) :
    y = x + (dist y x * Real.cos (azim x v u y) * Real.sin (arcVFan x y v)) •
        e1Fan x v u +
      (dist y x * Real.sin (azim x v u y) * Real.sin (arcVFan x y v)) •
        e2Fan x v u +
      (dist y x * Real.cos (arcVFan x y v)) • e3Fan x v u := by
  have hvx : v ≠ x := fun he => hnc1 (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
  have hyx0 : y ≠ x := fun he => hnc2 (collinear3_pair_left he)
  have hny : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx0)
  have hframe := orthonormal_e1Fan_e2Fan_e3Fan hnc1
  have haxf : (v - x : V3) = ‖v - x‖ • e3Fan x v u := by
    rw [e3Fan, smul_smul, mul_inv_cancel₀ hnv, one_smul]
  obtain ⟨-, -, h1, h2, hspec⟩ := azim_master x v u y
  obtain ⟨ψ, r1, r2, hu_rep, hy_rep, hr1, hr2⟩ :=
    hspec (e1Fan x v u) (e2Fan x v u) (e3Fan x v u) hframe (by rw [dist_eq_norm]; exact haxf) hvx
  have haxial_u : h1 • (v - x) = (h1 * ‖v - x‖) • e3Fan x v u := by
    conv_lhs => rw [haxf]
    rw [smul_smul]
  have haxial_y : h2 • (v - x) = (h2 * ‖v - x‖) • e3Fan x v u := by
    conv_lhs => rw [haxf]
    rw [smul_smul]
  have hu_e12 := inner_on3_combo hframe (r1 * Real.cos ψ) (r1 * Real.sin ψ) (h1 * ‖v - x‖)
  rw [← haxial_u, ← hu_rep] at hu_e12
  have hψ0 : Real.sin ψ = 0 := (mul_eq_zero.mp
    (hu_e12.2.1.symm.trans (by rw [inner_eq_dot]; exact dot_e2Fan hnc1))).resolve_left (hr1
      hnc1).ne'
  have hψ1 : Real.cos ψ = 1 := by
    have hcos0 : 0 < Real.cos ψ := pos_of_mul_pos_right
      (hu_e12.1 ▸ (by rw [inner_eq_dot]; exact udot_e1Fan hnc1)) (hr1 hnc1).le
    have hsc := Real.sin_sq_add_cos_sq ψ; rw [hψ0] at hsc
    rcases sq_eq_one_iff.mp (by linarith : Real.cos ψ ^ 2 = 1) with h | h <;> linarith
  have hcos : Real.cos (ψ + azim x v u y) = Real.cos (azim x v u y) := by
    rw [Real.cos_add, hψ0, hψ1]
    ring
  have hsin : Real.sin (ψ + azim x v u y) = Real.sin (azim x v u y) := by
    rw [Real.sin_add, hψ0, hψ1]
    ring
  rw [hcos, hsin] at hy_rep
  have hye3 : inner ℝ (y - x) (e3Fan x v u) = h2 * ‖v - x‖ := by
    rw [hy_rep, haxial_y]; exact (inner_on3_combo hframe _ _ _).2.2
  have hyvx : (y - x) ⬝ᵥ (v - x) = h2 * ‖v - x‖ * ‖v - x‖ := by
    have haxf2 : (WithLp.toLp 2 (v.ofLp - x.ofLp) : V3) = ‖v - x‖ • e3Fan x v u := haxf
    rw [← inner_eq_dot, haxf2, real_inner_smul_right, hye3]; ring
  have hcb : |((y - x) ⬝ᵥ (v - x)) / (dist y x * dist v x)| ≤ 1 := by
    have hdpos : (0 : ℝ) < dist y x * dist v x := mul_pos (dist_pos.mpr hyx0) (dist_pos.mpr hvx)
    rw [abs_div, abs_of_pos hdpos, div_le_one hdpos, dist_eq_norm, dist_eq_norm, ← inner_eq_dot]
    exact abs_real_inner_le_norm _ _
  have hcosφ : Real.cos (arcVFan x y v) = ((y - x) ⬝ᵥ (v - x)) / (dist y x * dist v x) :=
    Real.cos_arccos (abs_le.mp hcb).1 (abs_le.mp hcb).2
  have hrcos : dist y x * Real.cos (arcVFan x y v) = h2 * ‖v - x‖ := by
    rw [hcosφ, hyvx, dist_eq_norm, dist_eq_norm]; field_simp [hny, hnv]
  have hnorm2 : dist y x ^ 2 = r2 ^ 2 + (h2 * ‖v - x‖) ^ 2 := by
    have h := norm_sq_combo hframe (r2 * Real.cos (azim x v u y))
      (r2 * Real.sin (azim x v u y)) (h2 * ‖v - x‖)
    rw [← haxial_y, ← hy_rep, ← dist_eq_norm] at h
    rw [h, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hr2_eq : r2 = dist y x * Real.sin (arcVFan x y v) := by
    have hpos : 0 ≤ dist y x * Real.sin (arcVFan x y v) := mul_nonneg dist_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
    refine (sq_eq_sq₀ (hr2 hnc2).le hpos).mp ?_
    have h1 : (h2 * ‖v - x‖) ^ 2 = (dist y x * Real.cos (arcVFan x y v)) ^ 2 := by rw [hrcos]
    have h2 : (dist y x * Real.sin (arcVFan x y v)) ^ 2 =
        dist y x ^ 2 - (dist y x * Real.cos (arcVFan x y v)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sin_sq]; ring
    linarith [hnorm2]
  have hyfinal : y - x = (dist y x * Real.cos (azim x v u y) * Real.sin (arcVFan x y v)) • e1Fan x v
    u +
      (dist y x * Real.sin (azim x v u y) * Real.sin (arcVFan x y v)) • e2Fan x v u +
      (dist y x * Real.cos (arcVFan x y v)) • e3Fan x v u := by
    rw [hy_rep, haxial_y, hr2_eq, hrcos]; module
  conv_lhs => rw [show y = x + (y - x) from by module, hyfinal]
  module

/-- HOL topology.hl:3815 `rw_dart_is_image_set_spherical_coordinate`. -/
theorem rw_dart_is_image_set_spherical_coordinate {h : ℝ} (hfan : FAN x V E)
    (hvu : {v, u} ∈ E) (h0 : 0 < h) (h1 : h < Real.pi / 2) :
    changeSphericalCoordinateFan x v u ''
        rFan (azim x v u u) (azimFan x V E v u) h =
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h) := by
  have hnc := fan_not_collinear hfan hvu
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hxv : x ≠ v := fan_x_ne_v hfan hvu
  have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
  have hnvpos : 0 < ‖v - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvx)
  have hframe := orthonormal_e1Fan_e2Fan_e3Fan hnc
  have haxf : (v - x : V3) = ‖v - x‖ • e3Fan x v u := by
    rw [e3Fan, smul_smul, mul_inv_cancel₀ hnv, one_smul]
  have hazu : azim x v u u = 0 := azim_self x v u
  have hdisj : Disjoint ({x, v} : Set V3) {u} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he => hnc (collinear3_pair_left he), fun he => hnc (collinear3_pair_right he)⟩
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [rFan, Set.mem_ofPred_eq, hazu] at ht
    obtain ⟨ht0, ht1lo, ht1hi, ht2lo, ht2hi⟩ := ht
    have ht1lt : t 1 < 2 * Real.pi := ht1hi.trans_le (azimFan_le_two_pi x V E v u)
    have hs2 := Real.sin_pos_of_pos_of_lt_pi ht2lo (by linarith [Real.pi_pos])
    have hyrep : changeSphericalCoordinateFan x v u t - x =
        (t 0 * Real.cos (t 1) * Real.sin (t 2)) • e1Fan x v u +
        (t 0 * Real.sin (t 1) * Real.sin (t 2)) • e2Fan x v u +
        (t 0 * Real.cos (t 2)) • e3Fan x v u := by
      unfold changeSphericalCoordinateFan; module
    have hyaz : azim x v u (changeSphericalCoordinateFan x v u t) = t 1 :=
      expand_elements_by_azim_fan hfan hvu (t 0) (t 1) (t 2) ht0 ht1lo.le ht1lt ht2lo (ht2hi.trans
        h1)
    have hy_coords := inner_on3_combo hframe
      (t 0 * Real.cos (t 1) * Real.sin (t 2)) (t 0 * Real.sin (t 1) * Real.sin (t 2))
      (t 0 * Real.cos (t 2))
    rw [← hyrep] at hy_coords
    have hncy : ¬ Collinear3 x v (changeSphericalCoordinateFan x v u t) := fun hc => by
      obtain ⟨c, hc⟩ := (collinear3_iff_smul (w := v) (v := x) hvx).mp hc
      have h1z : t 0 * Real.cos (t 1) * Real.sin (t 2) = 0 := by
        rw [← hy_coords.1, hc, real_inner_smul_left, inner_eq_dot, vdot_e1Fan hnc, mul_zero]
      have h2z : t 0 * Real.sin (t 1) * Real.sin (t 2) = 0 := by
        rw [← hy_coords.2.1, hc, real_inner_smul_left, inner_eq_dot, vdot_e2Fan hnc, mul_zero]
      have hcos0 : Real.cos (t 1) = 0 := by
        have := (mul_eq_zero.mp h1z).resolve_right hs2.ne'
        exact (mul_eq_zero.mp this).resolve_left ht0.ne'
      have hsin0 : Real.sin (t 1) = 0 := by
        have := (mul_eq_zero.mp h2z).resolve_right hs2.ne'
        exact (mul_eq_zero.mp this).resolve_left ht0.ne'
      have hsc := Real.sin_sq_add_cos_sq (t 1); rw [hsin0, hcos0] at hsc; norm_num at hsc
    have hdist : dist (changeSphericalCoordinateFan x v u t) x = t 0 := by
      have h2 := norm_sq_combo hframe (t 0 * Real.cos (t 1) * Real.sin (t 2))
        (t 0 * Real.sin (t 1) * Real.sin (t 2)) (t 0 * Real.cos (t 2))
      rw [← hyrep, ← dist_eq_norm] at h2
      refine (sq_eq_sq₀ dist_nonneg ht0.le).mp (h2.trans ?_)
      have hsc1 := Real.cos_sq_add_sin_sq (t 1)
      have hsc2 := Real.sin_sq_add_cos_sq (t 2)
      nlinarith [sq_nonneg (t 0 * Real.sin (t 2)),
        show (t 0 * Real.cos (t 1) * Real.sin (t 2)) ^ 2 + (t 0 * Real.sin (t 1) * Real.sin (t 2)) ^
          2 =
          (t 0 * Real.sin (t 2)) ^ 2 * (Real.cos (t 1) ^ 2 + Real.sin (t 1) ^ 2) by ring]
    have hyvx : (changeSphericalCoordinateFan x v u t - x) ⬝ᵥ (v - x) =
        ‖v - x‖ * (t 0 * Real.cos (t 2)) := by
      have haxf2 : (WithLp.toLp 2 (v.ofLp - x.ofLp) : V3) = ‖v - x‖ • e3Fan x v u := haxf
      rw [← inner_eq_dot, haxf2, real_inner_smul_right, hy_coords.2.2]
    refine ⟨?_, ?_⟩
    · rw [wDartFan]
      by_cases hcard : 1 < (setOfEdge v V E).ncard
      · simp only [gt_iff_lt, hcard, ↓reduceIte]
        simp only [azimFan, hcard, ↓reduceIte] at ht1hi
        exact ⟨hncy, hyaz ▸ ht1lo, hyaz ▸ ht1hi⟩
      · have hsoe := one_edge_fan hfan hvu hcard
        simp only [gt_iff_lt, hcard, ↓reduceIte]; simp only [hsoe, ↓reduceIte]
        refine ⟨Set.mem_univ _, fun hge => ?_⟩
        obtain ⟨t1, t2, t3, ht3, hsum, hycombo⟩ := (mem_affGe_pair hdisj hxv).mp hge
        rcases eq_or_lt_of_le ht3 with rfl | ht3
        · apply hncy; rw [collinear3_iff_mem_affineSpan hxv, affine_hull_2_fan]
          exact ⟨t1, t2, by linarith, by simpa using hycombo⟩
        · have hgt := affGt_of_triple t1 t2 t3 ht3 hsum hycombo hxv
            (fun he => hnc (collinear3_pair_left he.symm))
            (fun he => hnc (collinear3_pair_right he.symm))
          linarith [(azim_eq_zero_iff_alt hnc hncy).mpr hgt]
    · change (changeSphericalCoordinateFan x v u t - x) ⬝ᵥ (v - x) >
        dist (changeSphericalCoordinateFan x v u t) x * dist v x * Real.cos h
      rw [hyvx, hdist, dist_eq_norm]
      have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi ht2lo.le (by linarith [Real.pi_pos]) ht2hi
      nlinarith [mul_pos ht0 hnvpos]
  · rintro ⟨hyw, hyr⟩
    have hyr' : (y - x) ⬝ᵥ (v - x) > dist y x * dist v x * Real.cos h := hyr
    have hyx : y ≠ x := fun he => by
      rw [he, sub_self, zero_dot, dist_self, zero_mul, zero_mul] at hyr'; exact lt_irrefl 0 hyr'
    have hdy : 0 < dist y x := dist_pos.mpr hyx
    have hdpos : (0 : ℝ) < dist y x * dist v x := mul_pos hdy (dist_pos.mpr hvx)
    have tail : ¬ Collinear3 x v y → azim x v u u < azim x v u y →
        azim x v u y < azimFan x V E v u →
        y ∈ changeSphericalCoordinateFan x v u '' rFan (azim x v u u) (azimFan x V E v u) h := by
      intro hncy hazlo hazhi
      have hzabs : |(y - x) ⬝ᵥ (v - x) / (dist y x * dist v x)| ≤ 1 := by
        rw [abs_div, abs_of_pos hdpos, div_le_one hdpos, dist_eq_norm, dist_eq_norm, ← inner_eq_dot]
        exact abs_real_inner_le_norm _ _
      have hzmem : (y - x) ⬝ᵥ (v - x) / (dist y x * dist v x) ∈ Set.Icc (-1) 1 := abs_le.mp hzabs
      have hzlt : (y - x) ⬝ᵥ (v - x) / (dist y x * dist v x) < 1 := by
        rw [div_lt_one hdpos, dist_eq_norm, dist_eq_norm, ← inner_eq_dot,
          show (WithLp.toLp 2 (v.ofLp - x.ofLp) : V3) = v - x from rfl, inner_lt_norm_mul_iff_real]
        intro heq; apply hncy
        refine (collinear3_iff_smul (w := v) (v := x) hvx).mpr ⟨‖y - x‖ / ‖v - x‖, ?_⟩
        rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← heq, smul_smul, inv_mul_cancel₀ hnv, one_smul]
      have hpos_arc : 0 < arcVFan x y v := by
        simpa [arcVFan, Real.arccos_one] using
          Real.strictAntiOn_arccos hzmem ⟨by norm_num, le_rfl⟩ hzlt
      have harclt : arcVFan x y v < h := by
        have hcoslt : Real.cos h < (y - x) ⬝ᵥ (v - x) / (dist y x * dist v x) :=
          (lt_div_iff₀ hdpos).mpr (by linarith)
        have hanti := Real.strictAntiOn_arccos
          ⟨Real.neg_one_le_cos h, Real.cos_le_one h⟩ hzmem hcoslt
        rwa [Real.arccos_cos h0.le (by linarith [Real.pi_pos])] at hanti
      exact ⟨WithLp.toLp 2 ![dist y x, azim x v u y, arcVFan x y v],
        ⟨hdy, hazlo, hazhi, hpos_arc, harclt⟩, (spherical_coordinates_eFan hnc hncy).symm⟩
    rw [wDartFan] at hyw
    by_cases hcard : 1 < (setOfEdge v V E).ncard
    · simp only [gt_iff_lt, hcard, ↓reduceIte] at hyw
      obtain ⟨hncy, hazlo, hazhi⟩ := hyw
      exact tail hncy (hazu.symm ▸ hazlo) (by simp only [azimFan, hcard, ↓reduceIte]; exact hazhi)
    · have hsoe := one_edge_fan hfan hvu hcard
      simp only [gt_iff_lt, hcard, ↓reduceIte] at hyw; simp only [hsoe, ↓reduceIte] at hyw
      have hncy : ¬ Collinear3 x v y := fun hc =>
        hyw.2 (aff_subset_aff_ge hdisj ((collinear3_iff_mem_affineSpan hxv).mp hc))
      refine tail hncy ?_ (by simp only [azimFan, hcard, ↓reduceIte]; exact azim_lt_two_pi x v u y)
      rw [hazu]
      exact (azim_nonneg x v u y).lt_of_ne' fun h0' =>
        hyw.2 (affGt_subset_affGe _ _ ((azim_eq_zero_iff_alt hnc hncy).mp h0'))

/-! ## Connectedness of `rwDartFan` and `dartLeadsInto` (`topology.hl:4436-4718`) -/

/-- HOL topology.hl:3673 `continuous_change_spherical_coordinate_fan`. -/
theorem continuous_changeSphericalCoordinateFan (x v u : V3) :
    Continuous (changeSphericalCoordinateFan x v u) := by
  have hc : ∀ i : Fin 3, Continuous fun t : V3 => t i :=
    fun i => PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i
  exact (((continuous_const.add
    ((((hc 0).mul (Real.continuous_cos.comp (hc 1))).mul
      (Real.continuous_sin.comp (hc 2))).smul continuous_const)).add
    ((((hc 0).mul (Real.continuous_sin.comp (hc 1))).mul
      (Real.continuous_sin.comp (hc 2))).smul continuous_const)).add
    (((hc 0).mul (Real.continuous_cos.comp (hc 2))).smul continuous_const))

/-- HOL topology.hl:4436 `connected_rw_dart_fan`. -/
theorem connected_rw_dart_fan {h : ℝ} (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (h0 : 0 < h) (h1 : h < Real.pi / 2) :
    IsPreconnected (rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h)) := by
  rw [← rw_dart_is_image_set_spherical_coordinate hfan hvu h0 h1]
  exact (r_is_connected_fan _ _ _).1.image _
    (continuous_changeSphericalCoordinateFan x v u).continuousOn

/-- HOL topology.hl:4477 `not_empty_rw_dart_fan`. -/
theorem not_empty_rw_dart_fan {h : ℝ} (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (h0 : 0 < h) (h1 : h < Real.pi / 2) :
    (rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h)).Nonempty := by
  rw [← rw_dart_is_image_set_spherical_coordinate hfan hvu h0 h1]
  apply Set.Nonempty.image
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · have hσedge : {v, sigmaFan x V E v u} ∈ E :=
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu)).1
    have hazim_pos : 0 < azim x v u (sigmaFan x V E v u) :=
      (azim_nonneg _ _ _ _).lt_of_ne' fun h0' =>
        key_lemma_cyclic x V E hfan hvu 1 (by norm_num) hcard
          (unique_azim0_point_fan hfan hvu hσedge h0').symm
    refine ⟨WithLp.toLp 2 ![1, azim x v u (sigmaFan x V E v u) / 2, h / 2], ?_⟩
    simp only [rFan, azimFan, hcard, ↓reduceIte, azim_self]
    exact ⟨zero_lt_one, half_pos hazim_pos, half_lt_self hazim_pos, half_pos h0, half_lt_self h0⟩
  · refine ⟨WithLp.toLp 2 ![1, Real.pi, h / 2], ?_⟩
    simp only [rFan, azimFan, hcard, ↓reduceIte, azim_self]
    exact ⟨zero_lt_one, Real.pi_pos, lt_two_mul_self Real.pi_pos, half_pos h0, half_lt_self h0⟩

/-- HOL topology.hl:4526 `JGIYDLE`. -/
theorem jgiydle (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (∀ h : ℝ, 0 < h → h < Real.pi / 2 →
      (rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h)).Nonempty) ∧
    (∀ h h1 : ℝ, h1 ≤ h →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) h ⊆
        rwDartFan x V E (x, v, u, sigmaFan x V E v u) h1) ∧
    (∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) h ⊆ yfan x V E) ∧
    (∀ h : ℝ, 0 < h → h < Real.pi / 2 →
      IsPreconnected (rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h))) :=
  ⟨fun _ h0 h1 => not_empty_rw_dart_fan hfan hvu h0 h1,
   fun h h1 hle => continuous_set_fan hfan hvu h h1 hle,
   rw_dart_avoids_fan hfan hvu,
   fun _ h0 h1 => connected_rw_dart_fan hfan hvu h0 h1⟩

/-- HOL topology.hl:4555 `dart_leads_into`. -/
noncomputable def dartLeadsInto (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u : V3) : Set V3 :=
  Classical.epsilon (fun U : Set V3 => ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3),
    0 < s → s < h →
      y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆ U ∧
        connectedComponentIn (yfan x V E) y = U)

private theorem exists_leads_into_component (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    ∃ x' ∈ yfan x V E, ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3),
      0 < s → s < h →
        y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
        rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆
            connectedComponentIn (yfan x V E) x' ∧
          connectedComponentIn (yfan x V E) y = connectedComponentIn (yfan x V E) x' := by
  obtain ⟨hEM, hmono, ⟨h, hh1, hh0, hsuby⟩, hconn⟩ := jgiydle hfan hvu
  have hac0 : 0 < Real.arccos h := Real.arccos_pos.mpr hh1
  have haclt : Real.arccos h < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hh0
  have hcosac : Real.cos (Real.arccos h) = h := Real.cos_arccos (by linarith) hh1.le
  obtain ⟨x', hx'⟩ := hEM (Real.arccos h) hac0 haclt
  rw [hcosac] at hx'
  refine ⟨x', hsuby hx', Real.arccos h, hac0, fun s y hs0 hslt hy => ?_⟩
  have hcos : h < Real.cos s :=
    hcosac ▸ Real.cos_lt_cos_of_nonneg_of_le_pi hs0.le (Real.arccos_le_pi h) hslt
  have hsub1 := hmono _ _ hcos.le
  have hxg : rwDartFan x V E (x, v, u, sigmaFan x V E v u) h ⊆
      connectedComponentIn (yfan x V E) x' :=
    (hcosac ▸ hconn (Real.arccos h) hac0 haclt).subset_connectedComponentIn hx' hsuby
  have hymem := hxg (hsub1 hy)
  exact ⟨(connectedComponentIn_eq hymem) ▸
    (hconn s hs0 (hslt.trans haclt)).subset_connectedComponentIn hy (hsub1.trans hsuby),
    (connectedComponentIn_eq hymem).symm⟩

/-- HOL topology.hl:4565 `exists_leads_into_fan`. -/
theorem exists_leads_into_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    ∃ U : Set V3, ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3),
      0 < s → s < h →
        y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
        rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆ U ∧
          connectedComponentIn (yfan x V E) y = U :=
  let ⟨x', _, h⟩ := exists_leads_into_component hfan hvu; ⟨connectedComponentIn (yfan x V E) x', h⟩

/-- HOL topology.hl:4619 `DART_LEADS_INTO`. -/
theorem dartLeadsInto_spec (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3), 0 < s → s < h →
      y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆
        dartLeadsInto x V E v u ∧
        connectedComponentIn (yfan x V E) y = dartLeadsInto x V E v u :=
  Classical.epsilon_spec (exists_leads_into_fan hfan hvu)

/-- HOL topology.hl:4632 `unique_dart_leads_into`. -/
theorem unique_dart_leads_into (hfan : FAN x V E) (hvu : {v, u} ∈ E) (U : Set V3)
    (hU : ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3), 0 < s → s < h →
      y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆ U ∧
        connectedComponentIn (yfan x V E) y = U) :
    dartLeadsInto x V E v u = U := by
  obtain ⟨h', hh'0, hU'⟩ := hU
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  set s := min (min h h' / 2) (Real.pi / 3)
  have hs0 : 0 < s := lt_min (half_pos (lt_min hh0 hh'0)) (by positivity)
  have hsh : s < h := (min_le_left _ _).trans_lt ((half_lt_self (lt_min hh0 hh'0)).trans_le
    (min_le_left _ _))
  have hsh' : s < h' := (min_le_left _ _).trans_lt ((half_lt_self (lt_min hh0 hh'0)).trans_le
    (min_le_right _ _))
  obtain ⟨x', hx'⟩ := (jgiydle hfan hvu).1 s hs0 ((min_le_right _ _).trans_lt (by linarith
    [Real.pi_pos]))
  exact (hspec s x' hs0 hsh hx').2.symm.trans (hU' s x' hs0 hsh' hx').2

/-- HOL topology.hl:4670 `dart_leads_into_fan_in_topological_component_yfan`. -/
theorem dart_leads_into_mem_topologicalComponentYfan (hfan : FAN x V E)
    (hvu : {v, u} ∈ E) :
    dartLeadsInto x V E v u ∈ topologicalComponentYfan x V E := by
  obtain ⟨x', hx', hprop⟩ := exists_leads_into_component hfan hvu
  exact ⟨x', hx', (unique_dart_leads_into hfan hvu _ hprop).symm⟩

/-- HOL topology.hl:4704 `in_topological_component_yfan_is_connected`. -/
theorem isPreconnected_of_mem_topologicalComponentYfan {U : Set V3}
    (h : U ∈ topologicalComponentYfan x V E) : IsPreconnected U := by
  obtain ⟨_, -, rfl⟩ := h; exact isPreconnected_connectedComponentIn

/-- HOL topology.hl:4711 `connected_dart_leads_into_fan`. -/
theorem connected_dart_leads_into_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    IsPreconnected (dartLeadsInto x V E v u) :=
  isPreconnected_of_mem_topologicalComponentYfan
    (dart_leads_into_mem_topologicalComponentYfan hfan hvu)

end Kepler.Text
end
