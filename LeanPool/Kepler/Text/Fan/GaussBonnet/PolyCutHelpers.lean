/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: VectorBridge, PolyCutHelpers
module

public import LeanPool.Kepler.Geom.Coplanar
public import LeanPool.Kepler.Text.Fan.Fan
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! ### Section: `VectorBridge` -/

@[expose] public section

section

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set
open scoped Topology BigOperators

/-! ## Section 1: 3D Vector Algebra & `azim` ↔ `crossV` Orientation Bridge -/

/-- Euclidean dot product of two three-dimensional vectors. -/
noncomputable def dotV (a b : V3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Oriented cross product of two three-dimensional vectors. -/
noncomputable def crossV (a b : V3) : V3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem dotV_eq_dotProduct (a b : V3) : (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) = dotV a b := by
  simp only [dotProduct, Fin.sum_univ_three, dotV, Fin.isValue]

theorem inner_eq_dotV (a b : V3) : inner ℝ a b = dotV a b := by
  rw [inner_eq_dot, dotV_eq_dotProduct]

theorem crossV_eq_crossProduct (a b : V3) :
    ((crossV a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) := by
  ext i; fin_cases i <;>
    simp [crossV, crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]

theorem crossV_apply0 (a b : V3) : crossV a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
theorem crossV_apply1 (a b : V3) : crossV a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
theorem crossV_apply2 (a b : V3) : crossV a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem dotV_comm (a b : V3) : dotV a b = dotV b a := by simp only [dotV]; ring
theorem dotV_add_left (a b c : V3) : dotV (a + b) c = dotV a c + dotV b c := by
  simp only [dotV, PiLp.add_apply]; ring
theorem dotV_add_right (a b c : V3) : dotV a (b + c) = dotV a b + dotV a c := by
  simp only [dotV, PiLp.add_apply]; ring
theorem dotV_sub_left (a b c : V3) : dotV (a - b) c = dotV a c - dotV b c := by
  simp only [dotV, PiLp.sub_apply]; ring
theorem dotV_sub_right (a b c : V3) : dotV a (b - c) = dotV a b - dotV a c := by
  simp only [dotV, PiLp.sub_apply]; ring
theorem dotV_smul_left (t : ℝ) (a b : V3) : dotV (t • a) b = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]; ring
theorem dotV_smul_right (a : V3) (t : ℝ) (b : V3) : dotV a (t • b) = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]; ring
theorem dotV_neg_left (a b : V3) : dotV (-a) b = -dotV a b := by
  simp only [dotV, PiLp.neg_apply]; ring
theorem dotV_neg_right (a b : V3) : dotV a (-b) = -dotV a b := by
  simp only [dotV, PiLp.neg_apply]; ring
theorem dotV_zero_left (a : V3) : dotV 0 a = 0 := by simp only [dotV, PiLp.zero_apply]; ring
theorem dotV_zero_right (a : V3) : dotV a 0 = 0 := by simp only [dotV, PiLp.zero_apply]; ring

theorem dotV_self_eq_norm_sq (a : V3) : dotV a a = ‖a‖ ^ 2 := by
  rw [norm_sq_eq_dot, dotV_eq_dotProduct]

theorem dotV_self_pos {a : V3} (ha : a ≠ 0) : 0 < dotV a a := by
  rw [dotV_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr ha) 2

theorem dotV_continuous_right (a : V3) : Continuous (fun x : V3 => dotV a x) := by
  have h : (fun x : V3 => dotV a x) = fun x => inner ℝ a x :=
    funext fun x => (inner_eq_dotV a x).symm
  rw [h]; exact continuous_const.inner continuous_id

theorem crossV_anticomm (a b : V3) : crossV a b = -crossV b a := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_self (a : V3) : crossV a a = 0 := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_smul_left (t : ℝ) (a b : V3) : crossV (t • a) b = t • crossV a b := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_smul_right (a : V3) (t : ℝ) (b : V3) : crossV a (t • b) = t • crossV a b := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_add_left (a b c : V3) : crossV (a + b) c = crossV a c + crossV b c := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_add_right (a b c : V3) : crossV a (b + c) = crossV a b + crossV a c := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_dot_self_left (a b : V3) : dotV (crossV a b) a = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_dot_self_right (a b : V3) : dotV (crossV a b) b = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_dot_cycle (a b c : V3) : dotV (crossV a b) c = dotV (crossV b c) a := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_dot_lagrange (a b c d : V3) :
    dotV (crossV a b) (crossV c d) = dotV a c * dotV b d - dotV a d * dotV b c := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_crossV_left (a b c : V3) :
    crossV (crossV a b) c = dotV a c • b - dotV b c • a := by
  ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

private theorem crossV_zero_left (a : V3) : crossV 0 a = 0 := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]

/-- Cramer's rule in `ℝ³` via triple products. -/
theorem cramer_3d (a b c x : V3) :
    dotV (crossV a b) c • x =
      dotV (crossV b c) x • a + dotV (crossV c a) x • b + dotV (crossV a b) x • c := by
  ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

/-- Planar expansion in `span {a, b}` when `dotV (crossV a b) x = 0`. -/
theorem expand_in_plane {a b x : V3} (hab : crossV a b ≠ 0) (hx : dotV (crossV a b) x = 0) :
    x = (dotV (crossV x b) (crossV a b) / dotV (crossV a b) (crossV a b)) • a +
        (dotV (crossV a x) (crossV a b) / dotV (crossV a b) (crossV a b)) • b := by
  have hpos := dotV_self_pos hab
  have hc : dotV (crossV a b) (crossV a b) • x =
      dotV (crossV x b) (crossV a b) • a + dotV (crossV a x) (crossV a b) • b := by
    have h := cramer_3d a b (crossV a b) x
    rw [hx, zero_smul, add_zero, ← crossV_dot_cycle x b (crossV a b),
      crossV_dot_cycle (crossV a b) a x] at h
    exact h
  have hinv := congrArg ((dotV (crossV a b) (crossV a b))⁻¹ • ·) hc
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hinv
  simpa only [div_eq_inv_mul] using hinv

theorem crossV_ne_zero_iff_not_collinear3 {v w : V3} :
    crossV v w ≠ 0 ↔ ¬ Collinear3 0 v w := by
  constructor
  · intro hne hcol
    by_cases hv : v = 0
    · exact hne (hv ▸ crossV_zero_left w)
    · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv).mp hcol
      simp only [sub_zero] at hc
      exact hne (by rw [hc, crossV_smul_right, crossV_self, smul_zero])
  · intro hnc h0
    apply hnc
    have hv : v ≠ 0 := fun h => hnc (h ▸ collinear3_of_eq rfl)
    rw [collinear3_iff_smul hv]
    have hcc := crossV_crossV_left v w v
    rw [h0, crossV_zero_left] at hcc
    have heq : dotV v v • w = dotV w v • v := sub_eq_zero.mp hcc.symm
    have hinv := congrArg ((dotV v v)⁻¹ • ·) heq
    simp only [smul_smul, inv_mul_cancel₀ (dotV_self_pos hv).ne', one_smul] at hinv
    exact ⟨dotV w v / dotV v v, by simpa only [sub_zero, div_eq_inv_mul] using hinv⟩

/-- `Orthonormal3` cross products: `e1 × e2 = e3`, `e3 × e1 = e2`, `e2 × e3 = e1`. -/
theorem on3_crossV {e1 e2 e3 : V3} (hon : Orthonormal3 e1 e2 e3) :
    crossV e1 e2 = e3 ∧ crossV e3 e1 = e2 ∧ crossV e2 e3 = e1 := by
  have h12 : crossV e1 e2 = e3 :=
    WithLp.ofLp_injective 2 ((crossV_eq_crossProduct e1 e2).trans (on3_cross hon))
  obtain ⟨d11, d22, _, d12, _, _, _⟩ := hon
  rw [dotV_eq_dotProduct] at d11 d22 d12
  refine ⟨h12, ?_, ?_⟩
  · rw [← h12, crossV_crossV_left, d11, dotV_comm, d12, one_smul, zero_smul, sub_zero]
  · rw [← h12, crossV_anticomm e2 (crossV e1 e2), crossV_crossV_left, d12, d22,
      zero_smul, one_smul, zero_sub, neg_neg]

/-- Triple product formula in terms of `azim 0 v w u`:
`dotV (crossV v w) u = ‖v‖ * r1 * r2 * sin (azim 0 v w u)` with `‖v‖, r1, r2 > 0`. -/
theorem crossV_dot_eq_mul_sin_azim {v w u : V3}
    (hw : ¬ Collinear3 0 v w) (hu : ¬ Collinear3 0 v u) :
    ∃ c : ℝ, 0 < c ∧ dotV (crossV v w) u = c * Real.sin (azim 0 v w u) := by
  have hv : v ≠ 0 := fun h => hw (h ▸ collinear3_of_eq rfl)
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv)
  have hax : (v - 0 : V3) = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  have hspec : AzimSpec 0 v w u (azim 0 v w u) := by
    have heq : azim 0 v w u = Classical.epsilon (AzimSpec 0 v w u) := by
      unfold azim; simp [hw, hu]
    exact heq ▸ Classical.epsilon_spec (azimSpec_exists hw hu)
  obtain ⟨_, _, h1, h2, hframe⟩ := hspec
  obtain ⟨ψ, r1, r2, hw_eq, hu_eq, hr1, hr2⟩ := hframe e1 e2 e3 hon hax hv
  simp only [sub_zero] at hw_eq hu_eq hax
  have hv_eq : v = ‖v‖ • e3 := by simpa [dist_zero_right] using hax
  obtain ⟨_, h31, h23⟩ := on3_crossV hon
  obtain ⟨d11, d22, d33, d12, d13, d23, _⟩ := hon
  rw [dotV_eq_dotProduct] at d11 d22 d33 d12 d13 d23
  have h32 : crossV e3 e2 = -e1 := by rw [crossV_anticomm, h23]
  have hvw : crossV v w = (‖v‖ * r1 * Real.cos ψ) • e2 - (‖v‖ * r1 * Real.sin ψ) • e1 := by
    conv_lhs => rw [hw_eq, hv_eq]
    simp only [crossV_add_right, crossV_smul_left, crossV_smul_right, h31, h32, crossV_self,
      smul_zero, add_zero, smul_neg, smul_smul, ← sub_eq_add_neg]
    congr 1 <;> congr 1 <;> ring
  refine ⟨‖v‖ * r1 * r2, mul_pos (mul_pos (norm_pos_iff.mpr hv) hr1) hr2, ?_⟩
  set θ := azim 0 v w u
  rw [hvw]; conv_lhs => arg 2; rw [hu_eq, hv_eq]
  simp only [dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
    dotV_comm e2 e1, d11, d22, d12, d13, d23]
  have hsin : Real.sin (ψ + θ) * Real.cos ψ - Real.cos (ψ + θ) * Real.sin ψ = Real.sin θ := by
    rw [← Real.sin_sub]; ring_nf
  linarith [congrArg (‖v‖ * r1 * r2 * ·) hsin]

/-- Core orientation bridge: `(v × w) · u > 0 ↔ 0 < azim 0 v w u < π` (when non-collinear). -/
theorem crossV_dot_pos_iff_azim {v w u : V3}
    (hw : ¬ Collinear3 0 v w) (hu : ¬ Collinear3 0 v u) :
    0 < dotV (crossV v w) u ↔ 0 < azim 0 v w u ∧ azim 0 v w u < Real.pi := by
  obtain ⟨c, hc, hdot⟩ := crossV_dot_eq_mul_sin_azim hw hu
  rw [hdot, mul_pos_iff_of_pos_left hc]
  have h0 := azim_nonneg 0 v w u
  have h2 := azim_lt_two_pi 0 v w u
  refine ⟨fun hsin => ⟨?_, ?_⟩, fun ⟨hpos, hlt⟩ => Real.sin_pos_of_pos_of_lt_pi hpos hlt⟩
  · by_contra hle
    have : azim 0 v w u = 0 := le_antisymm (not_lt.mp hle) h0
    rw [this, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
  · by_contra hge
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := azim 0 v w u - Real.pi)
      (by linarith [not_lt.mp hge]) (by linarith)
    rw [Real.sin_sub_pi] at h; linarith

/-- If `(v × w) · u > 0`, then `¬ Collinear3 0 v u` automatically! -/
theorem not_collinear3_of_crossV_dot_ne_zero {v w u : V3} (h : dotV (crossV v w) u ≠ 0) :
    ¬ Collinear3 0 v u := by
  intro hcol
  by_cases hv : v = 0
  · exact h (by rw [hv, crossV_zero_left, dotV_zero_left])
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv).mp hcol
    simp only [sub_zero] at hc
    exact h (by rw [hc, dotV_smul_right, crossV_dot_self_left, mul_zero])

/-- Angle addition inside a convex wedge: if `0 < azim 0 v w p < azim 0 v w u` (or `≤`),
then `azim 0 v w u = azim 0 v w p + azim 0 v p u`. -/
theorem azim_add_of_le {v w p u : V3}
    (hw : ¬ Collinear3 0 v w) (hp : ¬ Collinear3 0 v p) (hu : ¬ Collinear3 0 v u)
    (hle : azim 0 v w p ≤ azim 0 v w u) :
    azim 0 v w u = azim 0 v w p + azim 0 v p u := by
  have hv : v ≠ 0 := fun h => hw (h ▸ collinear3_of_eq rfl)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv)
  have hax : (v - 0 : V3) = dist v 0 • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ, rw1, rp1, hrw1, hrp1, hzw, hzp⟩ := azim_frame_spec hw hp hon hax hv
  obtain ⟨ψ2, rw2, ru2, hrw2, hru2, hzw2, hzu2⟩ := azim_frame_spec hw hu hon hax hv
  obtain ⟨ψ', rp', ru', hrp', hru', hzp', hzu'⟩ := azim_frame_spec hp hu hon hax hv
  have hψw := exp_pos_mul_eq hrw1 hrw2 (hzw.symm.trans hzw2)
  have hE2 := exp_pos_mul_eq hrp1 hrp' (hzp.symm.trans hzp')
  have hE1' := exp_pos_mul_eq hru2 hru' (hzu2.symm.trans hzu')
  rw [exp_add_I] at hE2
  rw [exp_add_I, exp_add_I, ← hψw, ← hE2, mul_assoc] at hE1'
  conv_rhs at hE1' => rw [← exp_add_I]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (Complex.exp_ne_zero _) hE1')
  have hc3 : azim 0 v w u = azim 0 v w p + azim 0 v p u + (n : ℝ) * (2 * Real.pi) := by
    have hc2 : ((azim 0 v w u : ℝ) : ℂ) * Complex.I =
        ((((azim 0 v w p + azim 0 v p u : ℝ) + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hp0 := azim_nonneg 0 v w p
  have hpu0 := azim_nonneg 0 v p u
  have hu2 := azim_lt_two_pi 0 v w u
  have hpu2 := azim_lt_two_pi 0 v p u
  have hn0 : n = 0 := by
    rcases Int.lt_trichotomy n 0 with hneg | rfl | hpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
    · rfl
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
  rw [hn0] at hc3; simpa using hc3

/-- Convex wedge equals intersection of two open half-spaces when `0 < azim 0 v w z < π`. -/
theorem wedge_eq_inter_halfSpaces {v w z : V3}
    (hw : ¬ Collinear3 0 v w) (hz : ¬ Collinear3 0 v z)
    (hpos : 0 < azim 0 v w z) (hlt : azim 0 v w z < Real.pi) :
    wedge 0 v w z = {p : V3 | 0 < dotV (crossV v w) p ∧ 0 < dotV (crossV z v) p} := by
  ext p
  simp only [wedge, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hp0, hplt⟩
    have hadd := azim_add_of_le hw hp hz hplt.le
    exact ⟨(crossV_dot_pos_iff_azim hw hp).mpr ⟨hp0, hplt.trans hlt⟩,
      (crossV_dot_cycle z v p).symm ▸
        (crossV_dot_pos_iff_azim hp hz).mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩
    have hp := not_collinear3_of_crossV_dot_ne_zero h1.ne'
    have ⟨hp0, hppi⟩ := (crossV_dot_pos_iff_azim hw hp).mp h1
    have ⟨hpu0, _⟩ := (crossV_dot_pos_iff_azim hp hz).mp ((crossV_dot_cycle z v p) ▸ h2)
    refine ⟨hp, hp0, ?_⟩
    by_contra hge
    have hadd := azim_add_of_le hw hz hp (not_lt.mp hge)
    have hcompl := azim_compl hz hp
    rcases eq_or_lt_of_le (azim_nonneg 0 v z p) with hzero | hzp_pos
    · linarith [(azim_eq_zero_symm hz hp).mp hzero.symm]
    · simp only [hzp_pos.ne', ↓reduceIte] at hcompl; linarith

/-! ## Section 2: `xfan`/`yfan` Geometry, Local Half-Disk Obstruction & Arc Exclusion -/

private theorem ne_of_not_collinear3 {v w : V3} (hnc : ¬ Collinear3 0 v w) :
    (0 : V3) ≠ v ∧ (0 : V3) ≠ w ∧ v ≠ w :=
  ⟨fun h => hnc (h ▸ collinear3_of_eq rfl),
   fun h => hnc (by rw [← h]; exact collinear3_pair_left rfl),
   fun h => hnc (by rw [h]; exact collinear3_pair_right rfl)⟩

/-- Explicit cone characterization of `affGe {0} {v, w}` when `¬ Collinear3 0 v w`. -/
theorem mem_affGe_zero_pair_iff {v w y : V3} (hnc : ¬ Collinear3 0 v w) :
    y ∈ affGe ({0} : Set V3) {v, w} ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ y = a • v + b • w := by
  obtain ⟨h0v, h0w, hvw⟩ := ne_of_not_collinear3 hnc
  refine ⟨fun ⟨f, hfin, hsum, hnn, _⟩ => ?_,
    fun ⟨a, b, ha, hb, hy⟩ => Affsign.of_triple a b ha hb (by simp [hy]) h0v h0w hvw⟩
  rw [sum_insert_pair_v hfin h0v h0w hvw, smul_zero, zero_add] at hsum
  exact ⟨f v, f w, hnn v (by simp), hnn w (by simp), hsum⟩

/-- Explicit cone characterization of `affGt {0} {v, w}` when `¬ Collinear3 0 v w`. -/
theorem mem_affGt_zero_pair_iff {v w y : V3} (hnc : ¬ Collinear3 0 v w) :
    y ∈ affGt ({0} : Set V3) {v, w} ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = a • v + b • w := by
  obtain ⟨h0v, h0w, hvw⟩ := ne_of_not_collinear3 hnc
  refine ⟨fun ⟨f, hfin, hsum, hpos, _⟩ => ?_,
    fun ⟨a, b, ha, hb, hy⟩ => Affsign.of_triple a b ha hb (by simp [hy]) h0v h0w hvw⟩
  rw [sum_insert_pair_v hfin h0v h0w hvw, smul_zero, zero_add] at hsum
  exact ⟨f v, f w, hpos v (by simp), hpos w (by simp), hsum⟩

/-- Linear-functional characterization of `affGe {0} {v, w}` (closedness in 3 lines!). -/
theorem mem_affGe_zero_pair_dot_iff {v w y : V3} (hnc : ¬ Collinear3 0 v w) :
    y ∈ affGe ({0} : Set V3) {v, w} ↔
      dotV (crossV v w) y = 0 ∧
      0 ≤ dotV (crossV w (crossV v w)) y ∧
      0 ≤ dotV (crossV (crossV v w) v) y := by
  have hne := crossV_ne_zero_iff_not_collinear3.mpr hnc
  have hpos := dotV_self_pos hne
  rw [mem_affGe_zero_pair_iff hnc]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
        crossV_dot_self_left, crossV_dot_self_right]; ring
    · have h1 : dotV (crossV w (crossV v w)) (a • v + b • w) = a * dotV (crossV v w) (crossV v w) :=
      by
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_cycle w (crossV v w) v, crossV_dot_cycle (crossV v w) v w]; ring
      exact h1 ▸ mul_nonneg ha hpos.le
    · have h2 : dotV (crossV (crossV v w) v) (a • v + b • w) = b * dotV (crossV v w) (crossV v w) :=
      by
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right,
          crossV_dot_cycle (crossV v w) v w]; ring
      exact h2 ▸ mul_nonneg hb hpos.le
  · rintro ⟨h0, h1, h2⟩
    refine ⟨dotV (crossV y w) (crossV v w) / dotV (crossV v w) (crossV v w),
            dotV (crossV v y) (crossV v w) / dotV (crossV v w) (crossV v w), ?_, ?_,
            expand_in_plane hne h0⟩
    · rw [crossV_dot_cycle y w (crossV v w)]; exact div_nonneg h1 hpos.le
    · rw [crossV_dot_cycle v y (crossV v w), crossV_dot_cycle y (crossV v w) v]
      exact div_nonneg h2 hpos.le

theorem isClosed_affGe_zero_pair {v w : V3} (hnc : ¬ Collinear3 0 v w) :
    IsClosed (affGe ({0} : Set V3) {v, w}) := by
  have heq : affGe ({0} : Set V3) {v, w} =
      {y | dotV (crossV v w) y = 0} ∩
      {y | 0 ≤ dotV (crossV w (crossV v w)) y} ∩
      {y | 0 ≤ dotV (crossV (crossV v w) v) y} := by
    ext y; rw [mem_affGe_zero_pair_dot_iff hnc]; simp [and_assoc]
  rw [heq]
  exact ((isClosed_eq (dotV_continuous_right _) continuous_const).inter
    (isClosed_le continuous_const (dotV_continuous_right _))).inter
    (isClosed_le continuous_const (dotV_continuous_right _))

theorem edge_eq_pair {E : Set (Set V3)} (hgraph : Graph E) {e : Set V3} (he : e ∈ E) :
    ∃ v w : V3, v ≠ w ∧ e = {v, w} := by
  obtain ⟨hfin, hcard⟩ := hgraph e he
  obtain ⟨v, w, hne, hfs⟩ := Finset.card_eq_two.mp hcard
  exact ⟨v, w, hne, by ext z; rw [← hfin.mem_toFinset, hfs]; simp⟩

theorem isClosed_xfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    IsClosed (xfan 0 V E) := by
  have heq : xfan 0 V E = ⋃ e ∈ E, affGe ({0} : Set V3) e := by ext y; simp [xfan]
  rw [heq]
  refine Set.Finite.isClosed_biUnion (setEdgesFiniteFan hfan) fun e he => ?_
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 {v, w} he)

theorem isOpen_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    IsOpen (yfan 0 V E) := by
  have heq : yfan 0 V E = (xfan 0 V E)ᶜ := by ext y; simp [yfan]
  exact heq ▸ (isClosed_xfan hfan).isOpen_compl

theorem smul_mem_xfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {y : V3} (hy : y ∈ xfan 0 V E) {c : ℝ} (hc : 0 ≤ c) :
    c • y ∈ xfan 0 V E := by
  obtain ⟨e, he, hye⟩ := hy
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGe_zero_pair_iff hnc).mp hye
  exact ⟨{v, w}, he, (mem_affGe_zero_pair_iff hnc).mpr
    ⟨c * a, c * b, mul_nonneg hc ha, mul_nonneg hc hb, by rw [smul_add, smul_smul, smul_smul]⟩⟩

theorem smul_mem_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {y : V3} (hy : y ∈ yfan 0 V E) {c : ℝ} (hc : 0 < c) :
    c • y ∈ yfan 0 V E := by
  refine ⟨Set.mem_univ _, fun hmem => hy.2 ?_⟩
  have h := smul_mem_xfan hfan hmem (inv_pos.mpr hc).le
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h

theorem isOpen_component_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) : IsOpen U := by
  obtain ⟨_, _, rfl⟩ := hU; exact (isOpen_yfan hfan).connectedComponentIn

theorem smul_mem_component_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {y : V3} (hy : y ∈ U) {c : ℝ} (hc : 0 < c) : c • y ∈ U := by
  obtain ⟨b, _, rfl⟩ := hU
  have hray_sub : (fun t : ℝ => t • y) '' Set.Ioi (0 : ℝ) ⊆ yfan 0 V E := by
    rintro _ ⟨t, ht, rfl⟩
    exact smul_mem_yfan hfan (connectedComponentIn_subset (yfan 0 V E) b hy) ht
  have hconn := (convex_Ioi (0 : ℝ)).isPreconnected.image (fun t : ℝ => t • y)
    (continuous_id.smul continuous_const).continuousOn
  have hsub := hconn.subset_connectedComponentIn ⟨1, zero_lt_one, one_smul ℝ y⟩ hray_sub
  rw [connectedComponentIn_eq hy]; exact hsub ⟨c, hc, rfl⟩

/-- `fullySurrounded` implies every vertex has degree `> 1` and `fan80 0 V E`. -/
theorem fullySurrounded_iff_card_fan80 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    fullySurrounded V E ↔ (∀ v ∈ V, 1 < (setOfEdge v V E).ncard) ∧ fan80 0 V E := by
  have hpi := Real.pi_pos
  constructor
  · intro hfs
    have hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := by
      intro v hv
      have hne_empty : setOfEdge v V E ≠ ∅ := fun hemp => by
        have hlt := hfs (v, v) (Or.inl ⟨rfl, hv, hemp⟩)
        simp [azimDart] at hlt; linarith
      have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
      have hne_one : (setOfEdge v V E).ncard ≠ 1 := fun hone => by
        have he := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
        have hlt := hfs (v, w) (Or.inr he)
        simp [azimDart, azimFan, edge_ne_of_fan hfan he, hone] at hlt; linarith
      have hpos := (Set.ncard_pos hfin).mpr ⟨w, hw⟩
      omega
    refine ⟨hcard, fun v w he => ?_⟩
    have hc1 := hcard v (fan_mem_of_edge hfan he).1
    have hlt := hfs (v, w) (Or.inr he)
    simp only [azimDart, edge_ne_of_fan hfan he, azimFan, gt_iff_lt, hc1, ↓reduceIte] at hlt
    have hw_mem := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
    have hne_sing : setOfEdge v V E ≠ {w} := fun hs => by
      rw [hs, Set.ncard_singleton] at hc1; omega
    obtain ⟨hσmem, hσne, _⟩ := SIGMA_FAN hne_sing hfan hw_mem
    have hσe := (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hσmem
    refine ⟨(azim_nonneg 0 v w _).lt_of_ne' fun h0 =>
      hσne (unique_azim0_point_fan hfan he hσe h0).symm, hlt⟩
  · rintro ⟨hcard, h80⟩ d (⟨_, hv, hemp⟩ | he)
    · have := hcard d.1 hv; rw [hemp, Set.ncard_empty] at this; omega
    · have hc1 := hcard d.1 (fan_mem_of_edge hfan he).1
      simp only [azimDart, edge_ne_of_fan hfan he, azimFan, gt_iff_lt, hc1, ↓reduceIte]
      exact (h80 d.1 d.2 he).2

theorem zero_mem_xfan_of_card {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    (0 : V3) ∈ xfan 0 V E := by
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
  obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp (by have := hcard v hv; omega)
  have he := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
  exact ⟨{v, w}, he, (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 {v, w} he)).mpr
    ⟨0, 0, le_rfl, le_rfl, by simp⟩⟩

theorem ne_zero_of_mem_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {y : V3} (hy : y ∈ yfan 0 V E) : y ≠ 0 :=
  fun h => hy.2 (h ▸ zero_mem_xfan_of_card hfan hcard)

/-- Key local surroundedness lemma: at any vertex `v ∈ V` and any `n ≠ 0` orthogonal to `v`,
some edge `{v, w} ∈ E` enters the open half-space `dotV n w > 0`. -/
theorem exists_edge_dot_pos {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v n : V3} (hv : v ∈ V) (hn : n ≠ 0) (hnv : dotV n v = 0) :
    ∃ w ∈ setOfEdge v V E, 0 < dotV n w := by
  by_contra hall; push Not at hall
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv)
  set e3 : V3 := (‖v‖)⁻¹ • v
  set e1 : V3 := (‖n‖)⁻¹ • n
  set e2 : V3 := crossV e3 e1
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hn_norm : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have de3 : dotV e3 e3 = 1 := by
    rw [dotV_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm),
      inv_mul_cancel₀ hv_norm.ne', one_pow]
  have de1 : dotV e1 e1 = 1 := by
    rw [dotV_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_norm),
      inv_mul_cancel₀ hn_norm.ne', one_pow]
  have de13 : dotV e1 e3 = 0 := by simp only [e1, e3, dotV_smul_left, dotV_smul_right, hnv]; ring
  have de31 : dotV e3 e1 = 0 := dotV_comm e3 e1 ▸ de13
  have de2 : dotV e2 e2 = 1 := by simp only [e2, crossV_dot_lagrange, de3, de1, de31, de13]; ring
  have de12 : dotV e1 e2 = 0 := by
    simp only [e2, dotV_comm e1 (crossV e3 e1), crossV_dot_self_right]
  have de23 : dotV e2 e3 = 0 := by simp only [e2, crossV_dot_self_left]
  have hcross12 : crossV e1 e2 = e3 := by
    rw [show e2 = crossV e3 e1 from rfl, crossV_anticomm e1 (crossV e3 e1),
      crossV_crossV_left, de31, de1, zero_smul, one_smul, zero_sub, neg_neg]
  have hon : Orthonormal3 e1 e2 e3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [← crossV_eq_crossProduct, dotV_eq_dotProduct, hcross12, de1, de2, de3,
        de12, de13, de23]
    norm_num
  have hax : (v - 0 : V3) = dist v 0 • e3 := by
    simp only [sub_zero, dist_zero_right, e3, smul_smul, mul_inv_cancel₀ hv_norm.ne', one_smul]
  have hnc_e1 : ¬ Collinear3 0 v e1 := fun hcol => by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hv0).mp hcol
    simp only [sub_zero] at hc
    have hdot := congrArg (dotV e1) hc
    have hvperp : dotV e1 v = 0 := by simp [e1, dotV_smul_left, hnv]
    rw [de1, dotV_smul_right, hvperp, mul_zero] at hdot
    norm_num at hdot
  have haz_bounds : ∀ w ∈ setOfEdge v V E,
      Real.pi / 2 ≤ azim 0 v e1 w ∧ azim 0 v e1 w ≤ 3 * Real.pi / 2 := by
    intro w hw
    have hncw := hfan.2.2.2.2.1 {v, w} ((properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw)
    obtain ⟨ψ, r1, r2, hr1, hr2, hz1, hz2⟩ := azim_frame_spec hnc_e1 hncw hon hax hv0
    have hz1_val : zOf e1 e2 (e1 - 0) = (1 : ℂ) := by
      simp only [sub_zero, zOf, dotV_eq_dotProduct, de1, de12]; norm_num
    rw [hz1_val] at hz1
    have hψ : Complex.exp ((ψ : ℂ) * Complex.I) = 1 := by
      simpa using exp_pos_mul_eq hr1 zero_lt_one (a := r1) (b := 1) (α := ψ) (β := 0)
        (by simpa using hz1.symm)
    rw [exp_add_I, hψ, one_mul] at hz2
    have hre := congrArg Complex.re hz2
    simp only [zOf, sub_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_re, dotV_eq_dotProduct] at hre
    rw [dotV_comm] at hre
    have hdot_le : dotV e1 w ≤ 0 := by
      simpa only [e1, dotV_smul_left] using mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn_norm).le
        (hall w hw)
    have hcos_le : Real.cos (azim 0 v e1 w) ≤ 0 := by nlinarith
    have h0 := azim_nonneg 0 v e1 w
    have h2 := azim_lt_two_pi 0 v e1 w
    constructor
    · by_contra hlt; push Not at hlt
      linarith [Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨by linarith [Real.pi_pos], hlt⟩)]
    · by_contra hgt; push Not at hgt
      have hpos : 0 < Real.cos (azim 0 v e1 w) := by
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩)
      linarith
  have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp (by have := hcard v hv; omega)
    exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  obtain ⟨wmax, hwmax_fs, hwmax_ge⟩ :=
    Finset.exists_max_image hfin.toFinset (fun w => azim 0 v e1 w) hne
  have hwmax := hfin.mem_toFinset.mp hwmax_fs
  have hne_sing : setOfEdge v V E ≠ {wmax} := fun hs => by
    have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega
  obtain ⟨hσmem, hσne, _⟩ := SIGMA_FAN hne_sing hfan hwmax
  set w' := sigmaFan 0 V E v wmax
  have he_max := (properties_of_setOfEdge_fan 0 V E v wmax hfan).mpr hwmax
  have he_w' := (properties_of_setOfEdge_fan 0 V E v w' hfan).mpr hσmem
  have hnc_max := hfan.2.2.2.2.1 _ he_max
  have hnc_w' := hfan.2.2.2.2.1 _ he_w'
  have hadd := azim_add_of_le hnc_e1 hnc_w' hnc_max (hwmax_ge w' (hfin.mem_toFinset.mpr hσmem))
  have hne_zero : azim 0 v w' wmax ≠ 0 := fun h0 =>
    hσne (unique_azim0_point_fan hfan he_w' he_max h0)
  have hcompl := azim_compl hnc_w' hnc_max
  simp only [hne_zero, ↓reduceIte] at hcompl
  linarith [(haz_bounds wmax hwmax).2, (haz_bounds w' hσmem).1, (h80 v wmax he_max).2]

/-- Core local obstruction (Part 1): a vertex ray cannot have an empty open half-disk in `yfan`. -/
theorem no_empty_half_disk_at_vertex {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v n : V3} (hv : v ∈ V) (hn : n ≠ 0) (hnv : dotV n v = 0)
    {c : ℝ} (hc : 0 < c) {W : Set V3} (hW : IsOpen W) (hcv : c • v ∈ W)
    (hempty : ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E) : False := by
  obtain ⟨w, hw, hnw⟩ := exists_edge_dot_pos hfan hcard h80 hv hn hnv
  have he := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (c • v) hcv
  have hw0 : w ≠ 0 := fun h => hnw.ne' (by rw [h, dotV_zero_right])
  set t : ℝ := ε / (2 * ‖w‖)
  have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hw0))
  have hyW : c • v + t • w ∈ W := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, show t * ‖w‖ = ε / 2 by simp only [t]; field_simp]; linarith
  have hny : 0 < dotV n (c • v + t • w) := by
    simp only [dotV_add_right, dotV_smul_right, hnv, mul_zero, zero_add]; exact mul_pos ht hnw
  exact (hempty _ hyW hny).2
    ⟨{v, w}, he, (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 {v, w} he)).mpr ⟨c, t, hc.le, ht.le, rfl⟩⟩

/-- Core local obstruction (Part 2): an edge interior point with an empty open half-disk forces
the entire edge `{v, w}` into `n^⊥`. -/
theorem edge_in_plane_of_empty_half_disk {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w n z : V3} (he : {v, w} ∈ E)
    (hz : z ∈ affGt ({0} : Set V3) {v, w}) (hnz : dotV n z = 0)
    {W : Set V3} (hW : IsOpen W) (hzW : z ∈ W)
    (hempty : ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E) :
    dotV n v = 0 ∧ dotV n w = 0 := by
  have hnc := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hz
  have hlin : a * dotV n v + b * dotV n w = 0 := by
    simpa [dotV_add_right, dotV_smul_right] using hnz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (a • v + b • w) hzW
  have hside : ∀ {u u' : V3} {r r' : ℝ}, 0 < r → 0 < r' → {u, u'} ∈ E →
      r • u + r' • u' = a • v + b • w → dotV n u ≤ 0 := by
    intro u u' r r' hr hr' heu heq
    by_contra hpos; push Not at hpos
    have hu0 : u ≠ 0 := fun h => hpos.ne' (by rw [h, dotV_zero_right])
    set t : ℝ := ε / (2 * ‖u‖)
    have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hu0))
    have hyW : (r + t) • u + r' • u' ∈ W := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, ← heq,
        show (r + t) • u + r' • u' - (r • u + r' • u') = t • u by rw [add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        show t * ‖u‖ = ε / 2 by simp only [t]; field_simp]; linarith
    have hny : 0 < dotV n ((r + t) • u + r' • u') := by
      have : dotV n ((r + t) • u + r' • u') = dotV n (a • v + b • w) + t * dotV n u := by
        rw [← heq]; simp only [dotV_add_right, dotV_smul_right]; ring
      rw [this, hnz, zero_add]; exact mul_pos ht hpos
    exact (hempty _ hyW hny).2
      ⟨{u, u'}, heu, (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 {u, u'} heu)).mpr
        ⟨r + t, r', by linarith, hr'.le, rfl⟩⟩
  have hnv_le := hside ha hb he rfl
  have hnw_le := hside hb ha (Set.pair_comm v w ▸ he) (add_comm _ _)
  constructor <;> nlinarith

/-- Universal Arc Exclusion Lemma (handles both triangle sweeps and semicircle sweeps via 1D IVT!).
-/
theorem no_xfan_on_arc_with_empty_side {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {n : V3} (hn : n ≠ 0) {γ : ℝ → V3}
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hplane : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV n (γ t) = 0)
    (hne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0)
    (h0 : γ 0 ∈ yfan 0 V E) (h1 : γ 1 ∈ yfan 0 V E)
    (hempty : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ W : Set V3, IsOpen W ∧ γ t ∈ W ∧ ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ yfan 0 V E := by
  by_contra hnot; push Not at hnot
  obtain ⟨t0, ht0_icc, ht0_not⟩ := hnot
  have ht0_ioo : t0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht0_icc.1.lt_of_ne' fun h => ht0_not (h ▸ h0),
     ht0_icc.2.lt_of_ne fun h => ht0_not (h ▸ h1)⟩
  obtain ⟨e, he, hmem_e⟩ : γ t0 ∈ xfan 0 V E := by_contra fun h => ht0_not ⟨Set.mem_univ _, h⟩
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc := hfan.2.2.2.2.1 {v, w} he
  have hvV : v ∈ V := (fan_mem_of_edge hfan he).1
  have hwV : w ∈ V := (fan_mem_of_edge hfan he).2
  have hray_absurd : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → ∀ {u : V3} {c : ℝ},
      u ∈ V → 0 < c → γ t = c • u → False := by
    intro t ht u c hu hc hγu
    obtain ⟨W, hW, hγW, hE⟩ := hempty t ht
    have hnu : dotV n u = 0 := by
      have := hplane t ⟨ht.1.le, ht.2.le⟩
      rw [hγu, dotV_smul_right] at this
      exact (mul_eq_zero.mp this).resolve_left hc.ne'
    exact no_empty_half_disk_at_vertex hfan hcard h80 hu hn hnu hc hW (hγu ▸ hγW) hE
  obtain ⟨a0, b0, ha0, hb0, hγt0⟩ := (mem_affGe_zero_pair_iff hnc).mp hmem_e
  rcases eq_or_lt_of_le ha0 with rfl | ha0_pos
  · exact hray_absurd ht0_ioo hwV
      (hb0.lt_of_ne' fun h => hne0 t0 ht0_icc (by simp [hγt0, h])) (by simpa using hγt0)
  rcases eq_or_lt_of_le hb0 with rfl | hb0_pos
  · exact hray_absurd ht0_ioo hvV ha0_pos (by simpa using hγt0)
  obtain ⟨W0, hW0, hγW0, hE0⟩ := hempty t0 ht0_ioo
  have ⟨hnv, hnw⟩ := edge_in_plane_of_empty_half_disk hfan he
    ((mem_affGt_zero_pair_iff hnc).mpr ⟨a0, b0, ha0_pos, hb0_pos, hγt0⟩)
    (hplane t0 ht0_icc) hW0 hγW0 hE0
  have hvw_ne := crossV_ne_zero_iff_not_collinear3.mpr hnc
  have hDpos := dotV_self_pos hvw_ne
  set D := dotV (crossV v w) (crossV v w)
  have hcross_par : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV (crossV v w) (γ t) = 0 := by
    have hc : D • n = dotV (crossV v w) n • crossV v w := by
      have h3 := cramer_3d v w (crossV v w) n
      have h1 : dotV (crossV w (crossV v w)) n = 0 := by
        rw [crossV_anticomm w (crossV v w), dotV_neg_left, crossV_crossV_left,
          dotV_sub_left, dotV_smul_left, dotV_smul_left, dotV_comm w n, dotV_comm v n, hnv, hnw]
        ring
      have h2 : dotV (crossV (crossV v w) v) n = 0 := by
        rw [crossV_crossV_left, dotV_sub_left, dotV_smul_left, dotV_smul_left,
          dotV_comm w n, dotV_comm v n, hnv, hnw]; ring
      simpa [D, h1, h2] using h3
    have hndot : dotV (crossV v w) n ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hc
      exact hn ((smul_eq_zero.mp hc).resolve_left hDpos.ne')
    intro t ht
    have hdot_eq := congrArg (fun u => dotV u (γ t)) hc
    simp only [dotV_smul_left, hplane t ht, mul_zero] at hdot_eq
    exact (mul_eq_zero.mp hdot_eq.symm).resolve_left hndot
  set α : ℝ → ℝ := fun t => dotV (crossV w (crossV v w)) (γ t) / D
  set β : ℝ → ℝ := fun t => dotV (crossV (crossV v w) v) (γ t) / D
  have hγ_rep : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = α t • v + β t • w := fun t ht => by
    have h := expand_in_plane hvw_ne (hcross_par t ht)
    have h1 : dotV (crossV (γ t) w) (crossV v w) = dotV (crossV w (crossV v w)) (γ t) :=
      crossV_dot_cycle _ _ _
    have h2 : dotV (crossV v (γ t)) (crossV v w) = dotV (crossV (crossV v w) v) (γ t) := by
      rw [crossV_dot_cycle v (γ t) (crossV v w), crossV_dot_cycle (γ t) (crossV v w) v]
    simpa only [α, β, D, h1, h2] using h
  have hα_t0 : α t0 = a0 := by
    simp only [α, hγt0, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
      crossV_dot_cycle w (crossV v w) v, crossV_dot_cycle (crossV v w) v w, mul_zero, add_zero]
    exact mul_div_cancel_right₀ a0 hDpos.ne'
  have hβ_t0 : β t0 = b0 := by
    simp only [β, hγt0, dotV_add_right, dotV_smul_right, crossV_dot_self_right,
      crossV_dot_cycle (crossV v w) v w, mul_zero, zero_add]
    exact mul_div_cancel_right₀ b0 hDpos.ne'
  have hmin0 : min (α 0) (β 0) < 0 := by
    by_contra hnn; push Not at hnn
    exact h0.2 ⟨{v, w}, he, (mem_affGe_zero_pair_iff hnc).mpr
      ⟨α 0, β 0, hnn.trans (min_le_left _ _), hnn.trans (min_le_right _ _),
        hγ_rep 0 ⟨le_rfl, zero_le_one⟩⟩⟩
  have hmint0 : 0 < min (α t0) (β t0) := by rw [hα_t0, hβ_t0]; exact lt_min ha0_pos hb0_pos
  have hmin_cont : ContinuousOn (fun t => min (α t) (β t)) (Set.Icc 0 t0) :=
    (((dotV_continuous_right _).comp_continuousOn hcont).div_const D |>.inf
     (((dotV_continuous_right _).comp_continuousOn hcont).div_const D)).mono
      (Set.Icc_subset_Icc_right ht0_icc.2)
  obtain ⟨t1, ht1_sub, hm1⟩ := intermediate_value_Icc ht0_ioo.1.le hmin_cont ⟨hmin0.le, hmint0.le⟩
  have ht1_ioo : t1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht1_sub.1.lt_of_ne' fun h => hmin0.ne (h ▸ hm1),
     (ht1_sub.2.lt_of_ne fun h => hmint0.ne' (h ▸ hm1)).trans ht0_ioo.2⟩
  have ht1_icc : t1 ∈ Set.Icc (0 : ℝ) 1 := ⟨ht1_ioo.1.le, ht1_ioo.2.le⟩
  rcases min_choice (α t1) (β t1) with hαm | hβm
  · have hα0 : α t1 = 0 := hαm.symm.trans hm1
    have hβ_nn : 0 ≤ β t1 := hm1.symm.le.trans (min_le_right _ _)
    have hγ1 : γ t1 = β t1 • w := by rw [hγ_rep t1 ht1_icc, hα0, zero_smul, zero_add]
    exact hray_absurd ht1_ioo hwV (hβ_nn.lt_of_ne' fun h => hne0 t1 ht1_icc (by simp [hγ1, h])) hγ1
  · have hβ0 : β t1 = 0 := hβm.symm.trans hm1
    have hα_nn : 0 ≤ α t1 := hm1.symm.le.trans (min_le_left _ _)
    have hγ1 : γ t1 = α t1 • v := by rw [hγ_rep t1 ht1_icc, hβ0, zero_smul, add_zero]
    exact hray_absurd ht1_ioo hvV (hα_nn.lt_of_ne' fun h => hne0 t1 ht1_icc (by simp [hγ1, h])) hγ1

end Kepler.Text.Fan.GaussBonnet
end

/-! ### Section: `PolyCutHelpers` -/
section

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Kepler.Text.Fan.GaussBonnet
open scoped Topology BigOperators

/-! ## 1. Elementary set, topology, and angle helpers -/

/-- Every connected component of `yfan` is a subset of `yfan`. -/
theorem topological_component_subset_yfan {x : V3} {V : Set V3} {E : Set (Set V3)}
    {U : Set V3} (hU : U ∈ topologicalComponentYfan x V E) :
    U ⊆ yfan x V E := by
  obtain ⟨y, _, rfl⟩ := hU
  exact connectedComponentIn_subset (yfan x V E) y

/-- Each edge blade `affGe {x} {u, w}` is contained in `xfan x V E`. -/
theorem AFF_GE_SUBSET_XFAN (x : V3) (V : Set V3) (E : Set (Set V3)) (u w : V3)
    (huw : {u, w} ∈ E) :
    affGe ({x} : Set V3) ({u, w} : Set V3) ⊆ xfan x V E :=
  fun _ hy => ⟨{u, w}, huw, hy⟩

private theorem collinear3_zero_sub' {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha; rw [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]; simp only [sub_zero]

private theorem azimSpec_sub' {x a b c : V3} {θ : ℝ} :
    AzimSpec x a b c θ ↔ AzimSpec 0 (a - x) (b - x) (c - x) θ := by
  unfold AzimSpec; simp only [sub_zero, dist_eq_norm, sub_ne_zero]

/-- Translation invariance of `azim`. -/
theorem azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [collinear3_zero_sub' (x := x) (a := a) (b := b),
    collinear3_zero_sub' (x := x) (a := a) (b := c),
    show AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) from funext fun _ => propext
      azimSpec_sub']

/-! ## 2. Generic `Affsign` finite-tuple characterizations -/

private theorem affsign_mk3 {sgn : ℝ → Prop} {S T : Set V3} {a b c : V3} {t1 t2 t3 : ℝ}
    (hU : S ∪ T = {a, b, c}) (hone : t1 + t2 + t3 = 1)
    (hsgn : ∀ z ∈ T, sgn ((if z = a then t1 else 0) + (if z = b then t2 else 0) +
      (if z = c then t3 else 0))) :
    Affsign sgn S T (t1 • a + t2 • b + t3 • c) := by
  have hfin : (S ∪ T).Finite := by rw [hU]; simp
  let f : V3 → ℝ := fun z => (if z = a then t1 else 0) + (if z = b then t2 else 0) + (if z = c then
    t3 else 0)
  have hmem : ∀ z, z ∈ hfin.toFinset ↔ z = a ∨ z = b ∨ z = c := fun z => by simp [hU]
  refine ⟨f, hfin, ?_, hsgn, ?_⟩
  · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      hmem, true_or, or_true, ↓reduceIte]
  · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem, true_or, or_true, ↓reduceIte,
    hone]

private theorem affsign_mk4 {sgn : ℝ → Prop} {S T : Set V3} {a b c d : V3} {t1 t2 t3 t4 : ℝ}
    (hU : S ∪ T = {a, b, c, d}) (hone : t1 + t2 + t3 + t4 = 1)
    (hsgn : ∀ z ∈ T, sgn ((if z = a then t1 else 0) + (if z = b then t2 else 0) +
      (if z = c then t3 else 0) + (if z = d then t4 else 0))) :
    Affsign sgn S T (t1 • a + t2 • b + t3 • c + t4 • d) := by
  have hfin : (S ∪ T).Finite := by rw [hU]; simp
  let f : V3 → ℝ := fun z => (if z = a then t1 else 0) + (if z = b then t2 else 0) +
    (if z = c then t3 else 0) + (if z = d then t4 else 0)
  have hmem : ∀ z, z ∈ hfin.toFinset ↔ z = a ∨ z = b ∨ z = c ∨ z = d := fun z => by simp [hU]
  refine ⟨f, hfin, ?_, hsgn, ?_⟩
  · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      hmem, true_or, or_true, ↓reduceIte]
  · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem, true_or, or_true, ↓reduceIte,
    hone]

private theorem finset_pair_decomp {sgn : ℝ → Prop}
    (hsplit : ∀ c, sgn c → ∃ a b, sgn a ∧ sgn b ∧ a + b = c)
    (f : V3 → ℝ) (v w : V3) (hv : sgn (f v)) (hw : sgn (f w)) :
    ∃ t1 t2 : ℝ, sgn t1 ∧ sgn t2 ∧
      (∑ z ∈ ({v, w} : Finset V3), f z) = t1 + t2 ∧
      (∑ z ∈ ({v, w} : Finset V3), f z • z) = t1 • v + t2 • w := by
  by_cases hvw : v = w
  · subst hvw
    obtain ⟨t1, t2, h1, h2, h12⟩ := hsplit (f v) hv
    exact ⟨t1, t2, h1, h2, by simp [h12], by simp [← add_smul, h12]⟩
  · exact ⟨f v, f w, hv, hw, Finset.sum_pair hvw, Finset.sum_pair hvw⟩

private theorem finset_triple_decomp_free (f : V3 → ℝ) (a b c : V3) :
    ∃ t1 t2 t3 : ℝ,
      (∑ z ∈ ({a, b, c} : Finset V3), f z) = t1 + t2 + t3 ∧
      (∑ z ∈ ({a, b, c} : Finset V3), f z • z) = t1 • a + t2 • b + t3 • c := by
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac; exact ⟨f a, 0, 0, by simp, by simp⟩
    · have hS : ({a, a, c} : Finset V3) = {a, c} := by ext; simp
      rw [hS, Finset.sum_pair hac, Finset.sum_pair hac]
      exact ⟨f a, 0, f c, by ring, by module⟩
  · by_cases hac : a = c
    · subst hac
      have hS : ({a, b, a} : Finset V3) = {a, b} := by ext; simp [or_comm]
      rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
      exact ⟨f a, f b, 0, by ring, by module⟩
    · by_cases hbc : b = c
      · subst hbc
        have hS : ({a, b, b} : Finset V3) = {a, b} := by ext; simp
        rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
        exact ⟨f a, f b, 0, by ring, by module⟩
      · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
          Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
        exact ⟨f a, f b, f c, by ring, by abel⟩

private theorem finset_triple_decomp_pos (f : V3 → ℝ) (a b c : V3)
    (ha : 0 < f a) (hb : 0 < f b) (hc : 0 < f c) :
    ∃ t1 t2 t3 : ℝ, 0 < t1 ∧ 0 < t2 ∧ 0 < t3 ∧
      (∑ z ∈ ({a, b, c} : Finset V3), f z) = t1 + t2 + t3 ∧
      (∑ z ∈ ({a, b, c} : Finset V3), f z • z) = t1 • a + t2 • b + t3 • c := by
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have hS : ({a, a, a} : Finset V3) = {a} := by ext; simp
      rw [hS, Finset.sum_singleton, Finset.sum_singleton]
      exact ⟨f a / 3, f a / 3, f a / 3, by linarith, by linarith, by linarith, by ring, by module⟩
    · have hS : ({a, a, c} : Finset V3) = {a, c} := by ext; simp
      rw [hS, Finset.sum_pair hac, Finset.sum_pair hac]
      exact ⟨f a / 2, f a / 2, f c, by linarith, by linarith, hc, by ring, by module⟩
  · by_cases hac : a = c
    · subst hac
      have hS : ({a, b, a} : Finset V3) = {a, b} := by ext; simp [or_comm]
      rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
      exact ⟨f a / 2, f b, f a / 2, by linarith, hb, by linarith, by ring, by module⟩
    · by_cases hbc : b = c
      · subst hbc
        have hS : ({a, b, b} : Finset V3) = {a, b} := by ext; simp
        rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
        exact ⟨f a, f b / 2, f b / 2, ha, by linarith, by linarith, by ring, by module⟩
      · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
          Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
        exact ⟨f a, f b, f c, ha, hb, hc, by ring, by abel⟩

private theorem affsign_1_2 {sgn : ℝ → Prop}
    (hadd : ∀ a b, sgn a → sgn b → sgn (a + b))
    (hsplit : ∀ c, sgn c → ∃ a b, sgn a ∧ sgn b ∧ a + b = c)
    {x v w : V3} (hdis : Disjoint ({x} : Set V3) {v, w}) :
    {y | Affsign sgn {x} {v, w} y} =
      {y | ∃ t1 t2 t3 : ℝ, sgn t2 ∧ sgn t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hx : x ∈ hfin.toFinset := by simp
    have her : hfin.toFinset.erase x = ({v, w} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨by rintro rfl; rcases h with rfl | rfl
        <;> contradiction, Or.inr h⟩⟩
    rw [← Finset.add_sum_erase _ _ hx, her] at hsum hone
    obtain ⟨t2, t3, ht2, ht3, hs, hv⟩ := finset_pair_decomp hsplit f v w (hsgn v (by simp)) (hsgn w
      (by simp))
    exact ⟨f x, t2, t3, ht2, ht3, by linarith, by rw [hsum, hv]; abel⟩
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    refine affsign_mk3 (by ext; simp; tauto) hone fun z hz => ?_
    have hzx : z ≠ x := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton_iff.mpr h) hz
    simp only [hzx, ↓reduceIte, zero_add]
    rcases hz with hzv | hzw
    · subst hzv; by_cases h : z = w <;> simp [h, ht2, hadd t2 t3 ht2 ht3]
    · subst hzw; by_cases h : z = v <;> simp [h, ht3, hadd t2 t3 ht2 ht3]

/-- Explicit 1+2 strict affine cone characterization. -/
theorem aff_gt_1_2 {x v w : V3} (hdis : Disjoint ({x} : Set V3) {v, w}) :
    affGt {x} {v, w} =
      {y | ∃ t1 t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} :=
  affsign_1_2 (fun _ _ => add_pos) (fun c hc => ⟨c / 2, c / 2, by linarith, by linarith, by ring⟩)
    hdis

/-- Explicit 1+2 non-strict affine cone characterization. -/
theorem aff_ge_1_2 {x v u : V3} (hdis : Disjoint ({x} : Set V3) {v, u}) :
    affGe {x} {v, u} =
      {y | ∃ t1 t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • u} :=
  affsign_1_2 (fun _ _ => add_nonneg) (fun c hc => ⟨c, 0, hc, le_rfl, by ring⟩) hdis

/-- Explicit 1+3 open solid-cone characterization. -/
theorem AFF_GT_1_3 (x v u w : V3) (hdis : Disjoint ({x} : Set V3) {v, u, w}) :
    affGt ({x} : Set V3) {v, u, w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t2 ∧ 0 < t3 ∧ 0 < t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ y = t1 • x + t2 • v + t3 • u + t4 • w} := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxu : x ≠ u := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hx : x ∈ hfin.toFinset := by simp
    have her : hfin.toFinset.erase x = ({v, u, w} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨by rintro rfl; rcases h with rfl | rfl |
        rfl <;> contradiction, Or.inr h⟩⟩
    rw [← Finset.add_sum_erase _ _ hx, her] at hsum hone
    obtain ⟨t2, t3, t4, ht2, ht3, ht4, hs, hv⟩ := finset_triple_decomp_pos f v u w
      (hsgn v (by simp)) (hsgn u (by simp)) (hsgn w (by simp))
    exact ⟨f x, t2, t3, t4, ht2, ht3, ht4, by linarith, by rw [hsum, hv]; abel⟩
  · rintro ⟨t1, t2, t3, t4, ht2, ht3, ht4, hone, rfl⟩
    refine affsign_mk4 (by ext; simp; tauto) hone fun z hz => ?_
    have hzx : z ≠ x := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton_iff.mpr h) hz
    have h2 : 0 ≤ (if z = v then t2 else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if z = u then t3 else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if z = w then t4 else 0) := by split_ifs <;> linarith
    simp only [hzx, ↓reduceIte, zero_add]
    rcases hz with rfl | rfl | rfl <;> simp only [↓reduceIte] <;> linarith

/-- Explicit 2+2 open affine wedge characterization. -/
theorem affGt2_2 {x v u w : V3} (hdis : Disjoint ({x, u} : Set V3) {v, w}) :
    affGt {x, u} {v, w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t3 ∧ 0 < t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • u + t3 • v + t4 • w} := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hdisS : Disjoint ({x, u} : Finset V3) ({v, w} : Finset V3) :=
      Finset.disjoint_left.mpr fun z h1 h2 => Set.disjoint_left.mp hdis (by simpa using h1) (by
        simpa using h2)
    have hfin' : hfin.toFinset = ({x, u} : Finset V3) ∪ {v, w} := by ext; simp; tauto
    rw [hfin', Finset.sum_union hdisS] at hsum hone
    obtain ⟨t1, t2, -, -, hAs, hAv⟩ := finset_pair_decomp (sgn := fun _ => True)
      (fun c _ => ⟨c, 0, trivial, trivial, by ring⟩) f x u trivial trivial
    obtain ⟨t3, t4, ht3, ht4, hBs, hBv⟩ := finset_pair_decomp
      (fun c hc => ⟨c / 2, c / 2, by linarith, by linarith, by ring⟩) f v w (hsgn v (by simp)) (hsgn
        w (by simp))
    exact ⟨t1, t2, t3, t4, ht3, ht4, by linarith, by rw [hsum, hAv, hBv]; abel⟩
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, hone, rfl⟩
    refine affsign_mk4 (by ext; simp; tauto) hone fun z hz => ?_
    have hzx : z ≠ x := fun h => Set.disjoint_left.mp hdis (by simp [h]) hz
    have hzu : z ≠ u := fun h => Set.disjoint_left.mp hdis (by simp [h]) hz
    have h3 : 0 ≤ (if z = v then t3 else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if z = w then t4 else 0) := by split_ifs <;> linarith
    simp only [hzx, hzu, ↓reduceIte, zero_add]
    rcases hz with rfl | rfl <;> simp only [↓reduceIte] <;> linarith

/-- Explicit 3+1 open half-space characterization. -/
theorem AFF_GT_3_1 (x v u w : V3) (hdis : Disjoint ({x, v, u} : Set V3) {w}) :
    affGt ({x, v, u} : Set V3) {w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • u + t4 • w} := by
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert x {v, u}) (by simp [h])
  have hvw : v ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x (Set.mem_insert v
    {u})) (by simp [h])
  have huw : u ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x
    (Set.mem_insert_of_mem v rfl)) (by simp [h])
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hw : w ∈ hfin.toFinset := by simp
    have her : hfin.toFinset.erase w = ({x, v, u} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨by rintro rfl; rcases h with rfl | rfl |
        rfl <;> contradiction, Or.inl h⟩⟩
    rw [← Finset.add_sum_erase _ _ hw, her] at hsum hone
    obtain ⟨t1, t2, t3, hs, hv⟩ := finset_triple_decomp_free f x v u
    exact ⟨t1, t2, t3, f w, hsgn w rfl, by linarith, by rw [hsum, hv]; abel⟩
  · rintro ⟨t1, t2, t3, t4, ht4, hone, rfl⟩
    refine affsign_mk4 (by ext; simp; tauto) hone fun z hz => ?_
    rw [Set.mem_singleton_iff] at hz; subst hz
    simpa [hxw.symm, hvw.symm, huw.symm] using ht4

/-- `affGt {x} {v, u} ⊆ affGe {x} {v, u}`. -/
theorem aff_gt_subset_aff_ge {x v u : V3} (hdis : Disjoint ({x} : Set V3) {v, u}) :
    affGt {x} {v, u} ⊆ affGe {x} {v, u} := by
  rw [aff_gt_1_2 hdis, aff_ge_1_2 hdis]
  rintro _ ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
  exact ⟨t1, t2, t3, ht2.le, ht3.le, hone, rfl⟩

private theorem disjoint_of_not_collinear3' {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    Disjoint ({x} : Set V3) {v, w} :=
  Set.disjoint_singleton_left.mpr <| by
    rintro (rfl | rfl)
    · exact hnc (collinear3_of_eq rfl)
    · exact hnc (collinear3_pair_left rfl)

private theorem affGe_singleton_eq {x v : V3} (hxv : x ≠ v) :
    affGe ({x} : Set V3) {v} = {y | ∃ t1 t2 : ℝ, 0 ≤ t2 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • v} := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by ext; simp; tauto
    rw [hfin', Finset.sum_pair hxv] at hsum hone
    exact ⟨f x, f v, hsgn v rfl, hone, hsum⟩
  · rintro ⟨t1, t2, ht2, hone, rfl⟩
    have hfin : ({x} ∪ ({v} : Set V3)).Finite := by simp
    have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by ext; simp; tauto
    refine ⟨fun z => if z = x then t1 else t2, hfin, ?_, ?_, ?_⟩
    · rw [hfin', Finset.sum_pair hxv]; simp [hxv.symm]
    · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [hxv.symm, ht2]
    · rw [hfin', Finset.sum_pair hxv]; simp [hxv.symm, hone]

/-- Non-collinear decomposition `affGe {x} {v, w} = affGt {x} {v, w} ∪ affGe {x} {v} ∪ affGe {x}
{w}`. -/
theorem aff_ge_eq_aff_gt_union_aff_ge {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGe {x} {v, w} = affGt {x} {v, w} ∪ affGe {x} {v} ∪ affGe {x} {w} := by
  have hdis := disjoint_of_not_collinear3' hnc
  have hxv : x ≠ v := fun h => hnc (by rw [h]; exact collinear3_of_eq rfl)
  have hxw : x ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_left rfl)
  ext y
  rw [aff_ge_1_2 hdis, Set.mem_union, Set.mem_union, aff_gt_1_2 hdis,
    affGe_singleton_eq hxv, affGe_singleton_eq hxw]
  refine ⟨?_, ?_⟩
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    rcases lt_or_eq_of_le ht2 with h2 | rfl
    · rcases lt_or_eq_of_le ht3 with h3 | rfl
      · exact Or.inl (Or.inl ⟨t1, t2, t3, h2, h3, hone, rfl⟩)
      · exact Or.inl (Or.inr ⟨t1, t2, ht2, by linarith, by simp⟩)
    · exact Or.inr ⟨t1, t3, ht3, by linarith, by simp⟩
  · rintro ((⟨t1, t2, t3, h2, h3, hone, rfl⟩ | ⟨t1, t2, ht2, hone, rfl⟩) | ⟨t1, t3, ht3, hone, rfl⟩)
    · exact ⟨t1, t2, t3, h2.le, h3.le, hone, rfl⟩
    · exact ⟨t1, t2, 0, ht2, le_rfl, by linarith, by simp⟩
    · exact ⟨t1, 0, t3, le_rfl, ht3, by linarith, by simp⟩

/-- `affGt {x} {v, u}` is nonempty when `Disjoint {x} {v, u}`. -/
theorem exists_in_aff_gt_disjoint (x v u : V3) (hdis : Disjoint ({x} : Set V3) {v, u}) :
    ∃ y : V3, y ∈ affGt {x} {v, u} :=
  ⟨(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • u, (aff_gt_1_2 hdis).symm ▸
    ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩⟩

/-- `affGt {x} {v, u}` is nonempty when `¬ Collinear3 x v u`. -/
theorem exists_in_aff_gt {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    ∃ y : V3, y ∈ affGt {x} {v, u} :=
  exists_in_aff_gt_disjoint x v u (disjoint_of_not_collinear3' hnc)

/-- `v ∈ closure (affGt {x} {v, u})` for pairwise distinct `x, v, u`. -/
theorem POINT_IN_CLOSURE_AFF_GT_1_2 (x v u : V3)
    (hxv : x ≠ v) (hxu : x ≠ u) (hvu : v ≠ u) :
    v ∈ closure (affGt ({x} : Set V3) ({v, u} : Set V3)) := by
  have hdis : Disjoint ({x} : Set V3) {v, u} :=
    Set.disjoint_singleton_left.mpr (by rintro (rfl | rfl) <;> contradiction)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvu.symm)
  set t3 : ℝ := min (ε / (2 * ‖u - v‖)) (1 / 2)
  have ht3pos : 0 < t3 := lt_min (div_pos hε (by linarith)) (by norm_num)
  have ht3le : t3 ≤ ε / (2 * ‖u - v‖) := min_le_left _ _
  have ht3half : t3 ≤ 1 / 2 := min_le_right _ _
  refine ⟨(1 - t3) • v + t3 • u, (aff_gt_1_2 hdis).symm ▸
    ⟨0, 1 - t3, t3, by linarith, ht3pos, by ring, by simp⟩, ?_⟩
  rw [dist_eq_norm, show v - ((1 - t3) • v + t3 • u) = t3 • (v - u) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht3pos, norm_sub_rev]
  have hle : t3 * ‖u - v‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right ht3le (norm_nonneg _)).trans_eq (by field_simp [huv_pos.ne'])
  linarith

/-! ## 3. Non-coplanarity, cross-product, `OPEN_AFF_GT_1_3`, and `JBDNJJB` -/

/-- Non-coplanar 4 points are pairwise distinct. -/
theorem notcoplanar_disjoint (x v u w : V3) (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w := by
  have aux : ∀ {a b c d : V3}, ({a, b, c, d} : Set V3) = {x, v, u, w} → a ≠ b :=
    fun {a b c d} heq hab => by
      subst hab; apply hcop; rw [← heq]
      exact ⟨a, c, d, fun _ hz => by
        rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)⟩
  exact ⟨aux (c := u) (d := w) rfl, aux (c := v) (d := w) (by ext; simp; tauto),
    aux (c := v) (d := u) (by ext; simp; tauto), aux (c := x) (d := w) (by ext; simp; tauto),
    aux (c := x) (d := u) (by ext; simp; tauto), aux (c := x) (d := v) (by ext; simp; tauto)⟩

/-- Non-coplanar 4 points have no collinear triple through `x`. -/
theorem notcoplanar_imp_notcollinear_fan {x v u w : V3}
    (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    ¬ Collinear3 x u w ∧ ¬ Collinear3 x v u ∧ ¬ Collinear3 x v w := by
  have aux : ∀ {a b c : V3}, ({x, a, b, c} : Set V3) = {x, v, u, w} → ¬ Collinear3 x a b := by
    intro a b c heq hcol
    apply hcop; rw [← heq]
    by_cases hxa : x = a
    · subst hxa
      exact ⟨x, b, c, fun _ hz => by
        rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)⟩
    · obtain ⟨t, ht⟩ := (collinear3_iff_smul (Ne.symm hxa)).mp hcol
      refine ⟨x, a, c, fun z hz => ?_⟩
      rcases hz with rfl | rfl | rfl | rfl
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
      · have hmem := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, a, c} : Set V3)) t
          (subset_affineSpan ℝ _ (by simp : a ∈ ({x, a, c} : Set V3)))
          (subset_affineSpan ℝ _ (by simp : x ∈ ({x, a, c} : Set V3)))
          (subset_affineSpan ℝ _ (by simp : x ∈ ({x, a, c} : Set V3)))
        rwa [show t • (a -ᵥ x) +ᵥ x = z by simp only [vsub_eq_sub, vadd_eq_add]; rw [← ht]; abel] at
          hmem
      · exact subset_affineSpan ℝ _ (by simp)
  exact ⟨aux (c := v) (by ext; simp; tauto), aux (c := w) rfl, aux (c := u) (by ext; simp; tauto)⟩

/-- Non-coplanar 4 points have nonzero triple product. -/
theorem coplanar_cross_dot (x v u v1 : V3) (hcop : ¬ Coplanar ({x, v, u, v1} : Set V3)) :
    crossProduct ((v - x : V3) : Fin 3 → ℝ) ((u - x : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((v1 - x : V3) : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  have hnc0 : ¬ Collinear3 0 (v - x) (u - x) :=
    fun h => (notcoplanar_imp_notcollinear_fan hcop).2.1 (collinear3_zero_sub'.mpr h)
  have hdot : dotV (crossV (v - x) (u - x)) (v1 - x) = 0 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact hzero
  have hcomb := expand_in_plane (crossV_ne_zero_iff_not_collinear3.mpr hnc0) hdot
  apply hcop; refine ⟨x, v, u, fun z hz => ?_⟩
  rcases hz with rfl | rfl | rfl | rfl
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · set c1 := dotV (crossV (z - x) (u - x)) (crossV (v - x) (u - x)) /
        dotV (crossV (v - x) (u - x)) (crossV (v - x) (u - x))
    set c2 := dotV (crossV (v - x) (z - x)) (crossV (v - x) (u - x)) /
        dotV (crossV (v - x) (u - x)) (crossV (v - x) (u - x))
    have hx_m : x ∈ affineSpan ℝ ({x, v, u} : Set V3) := subset_affineSpan ℝ _ (by simp)
    have hm1 := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v, u} : Set V3)) c1
      (subset_affineSpan ℝ _ (by simp : v ∈ ({x, v, u} : Set V3))) hx_m hx_m
    have hm2 := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v, u} : Set V3)) c2
      (subset_affineSpan ℝ _ (by simp : u ∈ ({x, v, u} : Set V3))) hx_m hm1
    rwa [show c2 • (u -ᵥ x) +ᵥ (c1 • (v -ᵥ x) +ᵥ x) = z by
      simp only [vsub_eq_sub, vadd_eq_add]; rw [show z = x + (z - x) by abel, hcomb]; abel] at hm2

/-- `affGt {x} {v, u, w}` is open whenever `{x, v, u, w}` is not coplanar. -/
theorem OPEN_AFF_GT_1_3 (x v u w : V3) (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    IsOpen (affGt ({x} : Set V3) ({v, u, w} : Set V3)) := by
  have hd := notcoplanar_disjoint x v u w hcop
  have hdis : Disjoint ({x} : Set V3) {v, u, w} := Set.disjoint_singleton_left.mpr <| by
    rintro (rfl | rfl | rfl)
    · exact hd.1 rfl
    · exact hd.2.1 rfl
    · exact hd.2.2.1 rfl
  set a := v - x; set b := u - x; set c := w - x
  have hdet_ne : dotV (crossV a b) c ≠ 0 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact coplanar_cross_dot x v u w hcop
  have heq : affGt ({x} : Set V3) ({v, u, w} : Set V3) =
      {y | 0 < dotV (crossV b c) (y - x) / dotV (crossV a b) c} ∩
      {y | 0 < dotV (crossV c a) (y - x) / dotV (crossV a b) c} ∩
      {y | 0 < dotV (crossV a b) (y - x) / dotV (crossV a b) c} := by
    rw [AFF_GT_1_3 x v u w hdis]; ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨t1, t2, t3, t4, ht2, ht3, ht4, hone, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [show t1 • x + t2 • v + t3 • u + t4 • w - x = t2 • a + t3 • b + t4 • c by
        rw [show t1 = 1 - t2 - t3 - t4 by linarith]; simp only [a, b, c]; module]
      have h1 : dotV (crossV b c) (t2 • a + t3 • b + t4 • c) = t2 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, add_zero]; rw [crossV_dot_cycle a b c]
      have h2 : dotV (crossV c a) (t2 • a + t3 • b + t4 • c) = t3 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, add_zero, zero_add]; rw [crossV_dot_cycle c a b]
      have h3 : dotV (crossV a b) (t2 • a + t3 • b + t4 • c) = t4 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, zero_add]
      rw [h1, h2, h3, mul_div_cancel_right₀ _ hdet_ne, mul_div_cancel_right₀ _ hdet_ne,
        mul_div_cancel_right₀ _ hdet_ne]
      exact ⟨⟨ht2, ht3⟩, ht4⟩
    · rintro ⟨⟨ht2, ht3⟩, ht4⟩
      set t2 := dotV (crossV b c) (y - x) / dotV (crossV a b) c
      set t3 := dotV (crossV c a) (y - x) / dotV (crossV a b) c
      set t4 := dotV (crossV a b) (y - x) / dotV (crossV a b) c
      refine ⟨1 - t2 - t3 - t4, t2, t3, t4, ht2, ht3, ht4, by ring, ?_⟩
      have hsc := congrArg ((dotV (crossV a b) c)⁻¹ • ·) (cramer_3d a b c (y - x))
      rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul] at hsc
      have hy : y - x = t2 • (v - x) + t3 • (u - x) + t4 • (w - x) := by
        simpa only [t2, t3, t4, div_eq_inv_mul] using hsc
      rw [show y = x + (y - x) by abel, hy]; module
  rw [heq]
  have hcont : ∀ n : V3, Continuous (fun y : V3 => dotV n (y - x) / dotV (crossV a b) c) :=
    fun n => ((dotV_continuous_right n).comp (continuous_id.sub continuous_const)).div_const _
  exact ((isOpen_lt continuous_const (hcont (crossV b c))).inter
    (isOpen_lt continuous_const (hcont (crossV c a)))).inter
    (isOpen_lt continuous_const (hcont (crossV a b)))

/-- HOL `JBDNJJB`: `sin (azim 0 u v w) = t * ((u × v) · w)` for some `t > 0`. -/
theorem JBDNJJB {u v w : V3} (h1 : ¬ Collinear3 0 u v) (h2 : ¬ Collinear3 0 u w) :
    ∃ t : ℝ, 0 < t ∧ Real.sin (azim 0 u v w) =
      t * (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ) := by
  obtain ⟨c, hc, hformula⟩ := crossV_dot_eq_mul_sin_azim h1 h2
  exact ⟨c⁻¹, inv_pos.mpr hc, by
    rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hformula,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]⟩

end Kepler.Text
end
