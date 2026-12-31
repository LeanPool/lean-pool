/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometry of the candidate boxes and their connections to the curve anchors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

variable {μ : PtNorm 1} {t r α δ₀ : ℝ} {L ℓ K : ℕ} {i₀ y₀ : ℤ}

private theorem shortCut_col (j : ℕ) :
    shortCut i₀ ℓ K j * L = i₀ * L + (j : ℤ) * (shortLen L ℓ K : ℤ) := by
  simp only [shortCut, shortLen, Nat.cast_mul]
  ring

theorem tubes_shortCut_mono (i₀ : ℤ) (ℓ K : ℕ) :
    Monotone (shortCut i₀ ℓ K) := by
  intro i j hij
  unfold shortCut
  exact add_le_add_right (by exact_mod_cast Nat.mul_le_mul_right (ℓ / K) hij) _

theorem tubes_anchor_eq_cut (hK : 0 < K) (hs : (shortLen L ℓ K : ℝ) * K = α * r)
    (f : ℝ → ℝ) (j : ℕ) :
    let a := (j : ℝ) * α / K
    channelAnchor μ t r L i₀ y₀ a (f a) =
      cutSite L (shortCut i₀ ℓ K j)
        (y₀ + round (t * ((j : ℝ) * shortLen L ℓ K) + f a * scaleW μ r t)) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  intro a
  have ha : a * r = (j : ℝ) * shortLen L ℓ K := by
    dsimp [a]
    field_simp
    linear_combination -(j : ℝ) * hs
  have hround : round (a * r) = (j : ℤ) * (shortLen L ℓ K : ℤ) := by
    rw [ha, ← Int.cast_natCast j, ← Int.cast_natCast (shortLen L ℓ K), ← Int.cast_mul,
      round_intCast]
  simp only [channelAnchor, cutSite, shortCut_col, hround, Int.cast_mul, Int.cast_natCast]

theorem tubes_walk_support_cols (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (hu : i * L ≤ u.1 ∧ u.1 ≤ j * L)
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {z : Vertex 1} (hz : z ∈ p.support) : i * L ≤ z.1 ∧ z.1 ≤ j * L := by
  have bounds (d : (latticeGraph 1).Dart) (hd : d ∈ p.darts) (z : Vertex 1) (hz : z ∈ d.edge) :
      i * L ≤ z.1 ∧ z.1 ≤ j * L := by
    obtain ⟨hn, hlo, hhi⟩ := hp.1 d hd
    have hc := ((inLayer_iff_mem_stripEdgeSet hL _ _).mp ⟨hn, rfl⟩).1 z hz
    have hL' : 0 ≤ (L : ℤ) := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right hlo hL').trans hc.1,
      hc.2.trans (mul_le_mul_of_nonneg_right (by omega) hL')⟩
  clear hp
  induction p with
  | nil => simpa only [Walk.support_nil, List.mem_singleton.mp hz] using hu
  | @cons u x v h p ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (bounds ⟨(u, x), h⟩ List.mem_cons_self _ (Sym2.mem_mk_right _ _)) hz
        (fun d hd => bounds d (List.mem_cons_of_mem _ hd))

theorem tubes_edge_short_layer {w R : ℝ} {j : ℕ} {g : ℤ} (hL : 1 ≤ L)
    (hs : 8 ≤ shortLen L ℓ K) {e : Edge 1}
    (he : e ∈ edgesWithin L (candidateBox t L i₀ y₀ ℓ K j g w R)) :
    shortCut i₀ ℓ K j ≤ layerOf L e ∧ layerOf L e < shortCut i₀ ℓ K (j + 1) := by
  have hL' : 0 < (L : ℤ) := by exact_mod_cast hL
  have hnext : shortCut i₀ ℓ K (j + 1) * L =
      shortCut i₀ ℓ K j * L + shortLen L ℓ K := by
    simp only [shortCut_col, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨e, heG⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    have hu := he.2 u (Sym2.mem_mk_left _ _)
    have hv := he.2 v (Sym2.mem_mk_right _ _)
    have hlo (z : Vertex 1) (hz : z ∈ candidateBox t L i₀ y₀ ℓ K j g w R) :
        shortCut i₀ ℓ K j * L ≤ z.1 := by
      have hh := hz.1
      unfold boxLo at hh
      omega
    have hhi (z : Vertex 1) (hz : z ∈ candidateBox t L i₀ y₀ ℓ K j g w R) :
        z.1 < shortCut i₀ ℓ K (j + 1) * L := by
      have hh := hz.2.1
      unfold boxHi at hh
      omega
    exact ⟨(Int.le_ediv_iff_mul_le hL').mpr (le_min (hlo u hu) (hlo v hv)),
      (Int.ediv_lt_iff_lt_mul hL').mpr ((min_le_left _ _).trans_lt (hhi u hu))⟩

private theorem offset_vtx (y col : ℤ) :
    chanOffset t L i₀ y₀ (vtx col y) =
      ((y - y₀ : ℤ) : ℝ) - t * ((col - i₀ * L : ℤ) : ℝ) := by
  simp only [chanOffset, lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    sub_zero]

theorem tubes_gridSite_offset (g : ℤ) (w : ℝ) (col : ℤ) :
    |chanOffset t L i₀ y₀ (gridSite t L i₀ y₀ g w col) - g * ⌊w⌋| ≤ 1 / 2 := by
  rw [gridSite, offset_vtx, add_sub_cancel_left]
  convert abs_sub_round (t * ((col - i₀ * L : ℤ) : ℝ) + g * ⌊w⌋) using 1
  rw [← abs_neg]
  congr 1
  ring

theorem tubes_anchor_offset (a : ℝ) (f : ℝ → ℝ) :
    |chanOffset t L i₀ y₀ (channelAnchor μ t r L i₀ y₀ a (f a)) - f a * scaleW μ r t| ≤ 1 / 2 := by
  rw [channelAnchor, offset_vtx, add_sub_cancel_left, add_sub_cancel_left]
  convert abs_sub_round (t * (round (a * r) : ℝ) + f a * scaleW μ r t) using 1
  rw [← abs_neg]
  congr 1
  ring

theorem tubes_channelTime_mem {j : ℕ} {v : Vertex 1} (hr : 0 < r) (hK : 0 < K)
    (hs : (shortLen L ℓ K : ℝ) * K = α * r)
    (hlo : shortCut i₀ ℓ K j * L ≤ v.1)
    (hhi : v.1 ≤ shortCut i₀ ℓ K (j + 1) * L) :
    channelTime L r i₀ v ∈ Set.Icc ((j : ℝ) * α / K) (((j + 1 : ℕ) : ℝ) * α / K) := by
  have hK' : 0 < (K : ℝ) := by positivity
  have hlen (m : ℕ) : (m : ℝ) * α / K * r = m * shortLen L ℓ K := by
    field_simp
    linear_combination -(m : ℝ) * hs
  rw [shortCut_col] at hlo hhi
  constructor
  · apply (le_div_iff₀ hr).2
    rw [hlen]
    exact_mod_cast (show (j : ℤ) * shortLen L ℓ K ≤ v.1 - i₀ * L by omega)
  · apply (div_le_iff₀ hr).2
    rw [hlen]
    exact_mod_cast (show v.1 - i₀ * L ≤ ((j + 1 : ℕ) : ℤ) * shortLen L ℓ K by omega)

theorem tubes_nearestGrid_error {w W : ℝ} (hw : 1 ≤ w) (f : ℝ → ℝ) (j : ℕ) :
    let m := (2 * j + 1) * α / (2 * K)
    |(nearestGrid α K j f w W : ℝ) * ⌊w⌋ - f m * W| ≤ w / 2 := by
  let d : ℝ := (⌊w⌋ : ℤ)
  have hd₁ : (1 : ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by simpa only [Int.cast_one] using hw)
  have hd : 0 < d := Int.cast_pos.mpr (by omega)
  have hdw : d ≤ w := Int.floor_le _
  intro m
  have hm := abs_sub_round (f m * W / d)
  rw [abs_sub_comm] at hm
  have hmul := mul_le_mul_of_nonneg_right hm hd.le
  have hmul' : |((round (f m * W / d) : ℝ) - f m * W / d) * d| ≤ 1 / 2 * d := by
    rw [abs_mul, abs_of_pos hd]
    exact hmul
  rw [sub_mul, div_mul_cancel₀ _ hd.ne'] at hmul'
  exact hmul'.trans (by linarith only [hdw])

theorem tubes_grid_mem {w W D : ℝ} (hw : 1 ≤ w) (hwW : w ≤ W) {f : ℝ → ℝ} {j : ℕ}
    (hf : |f ((2 * j + 1) * α / (2 * K))| ≤ D) :
    nearestGrid α K j f w W ∈ candGrid w W D := by
  let g := nearestGrid α K j f w W
  let m := (2 * j + 1) * α / (2 * K)
  have hW : 0 ≤ W := by linarith only [hw, hwW]
  have h := tubes_nearestGrid_error (α := α) (K := K) (W := W) hw f j
  change |(g : ℝ) * (⌊w⌋ : ℤ) - f m * W| ≤ w / 2 at h
  have habs : |(g : ℝ) * (⌊w⌋ : ℤ)| ≤ (D + 1 / 2) * W := calc
    _ ≤ |(g : ℝ) * (⌊w⌋ : ℤ) - f m * W| + |f m * W| := by
      linarith only [abs_sub_abs_le_abs_sub ((g : ℝ) * (⌊w⌋ : ℤ)) (f m * W)]
    _ ≤ w / 2 + D * W := by rw [abs_mul, abs_of_nonneg hW]; gcongr
    _ ≤ (D + 1 / 2) * W := by linarith only [hwW]
  have hd₁ : (1 : ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by simpa only [Int.cast_one] using hw)
  have hd : (1 : ℝ) ≤ (⌊w⌋ : ℤ) := by exact_mod_cast hd₁
  have hg : |(g : ℝ)| ≤ ((⌈(D + 1) * W⌉ : ℤ) : ℝ) := calc
    _ ≤ |(g : ℝ) * (⌊w⌋ : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (⌊w⌋ : ℤ) by linarith only [hd])]
      exact le_mul_of_one_le_right (abs_nonneg _) hd
    _ ≤ (D + 1 / 2) * W := habs
    _ ≤ (D + 1) * W := by
      gcongr
      norm_num
    _ ≤ _ := Int.le_ceil _
  rw [abs_le] at hg
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by exact_mod_cast hg.1, by exact_mod_cast hg.2⟩, habs⟩

theorem tubes_midpoint_bounds {j : ℕ} (hj : j < K) (hα : 0 < α) :
    let m := (2 * j + 1) * α / (2 * K)
    (j : ℝ) * α / K ≤ m ∧ m ≤ ((j + 1 : ℕ) : ℝ) * α / K ∧
      ((j + 1 : ℕ) : ℝ) * α / K ≤ α := by
  have hK : 0 < (K : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hjK : ((j + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hj
  intro m
  have hm : m = (j + 1 / 2 : ℝ) * α / K := by dsimp [m]; ring
  rw [hm]
  constructor
  · gcongr
    linarith
  constructor
  · gcongr
    push_cast
    linarith
  · apply (div_le_iff₀ hK).2
    simpa only [mul_comm α] using mul_le_mul_of_nonneg_right hjK hα.le

theorem tubes_curve_displacement {w W D : ℝ} {f : ℝ → ℝ} {j : ℕ} (hj : j < K)
    (hα : 0 < α) (hD : 0 ≤ D) (hW : 0 ≤ W) (hw : α * W / K ≤ w)
    (hf : LipschitzOnWith (Real.toNNReal D) f (Set.Icc (0 : ℝ) α)) {a : ℝ}
    (ha : a ∈ Set.Icc ((j : ℝ) * α / K) (((j + 1 : ℕ) : ℝ) * α / K)) :
    |f a * W - f ((2 * j + 1) * α / (2 * K)) * W| ≤ D * w := by
  let m := (2 * j + 1) * α / (2 * K)
  have hlo : 0 ≤ (j : ℝ) * α / K := by positivity
  obtain ⟨hmlo, hmhi, hhi⟩ := tubes_midpoint_bounds hj hα
  have ham := lipschitzOnWith_iff_dist_le_mul.mp hf a ⟨hlo.trans ha.1, ha.2.trans hhi⟩
    m ⟨hlo.trans hmlo, hmhi.trans hhi⟩
  change dist (f a) (f m) ≤ _ at ham
  simp only [Real.dist_eq, Real.coe_toNNReal _ hD] at ham
  have hlen : ((j + 1 : ℕ) : ℝ) * α / K - (j : ℝ) * α / K = α / K := by
    push_cast
    ring
  have has : |a - m| ≤ α / K := by
    rw [← hlen, abs_le]
    exact ⟨by linarith only [ha.1, hmhi], by linarith only [ha.2, hmlo]⟩
  rw [← sub_mul, abs_mul, abs_of_nonneg hW]
  calc
    _ ≤ D * (α / K) * W :=
      mul_le_mul_of_nonneg_right (ham.trans (mul_le_mul_of_nonneg_left has hD)) hW
    _ = D * (α * W / K) := by ring
    _ ≤ D * w := by gcongr

theorem tubes_anchor_time_eq (hK : 0 < K) (hr : 0 < r)
    (hs : (shortLen L ℓ K : ℝ) * K = α * r) (f : ℝ → ℝ) (j : ℕ) :
    let a := (j : ℝ) * α / K
    channelTime L r i₀ (channelAnchor μ t r L i₀ y₀ a (f a)) = a := by
  intro a
  rw [tubes_anchor_eq_cut hK hs f j]
  have hK' : (K : ℝ) ≠ 0 := by positivity
  simp only [channelTime, cutSite, vtx, shortCut_col, add_sub_cancel_left, Int.cast_mul,
    Int.cast_natCast]
  dsimp only [a]
  field_simp
  linear_combination (j : ℝ) * hs

theorem tubes_anchor_close_to_grid {w D : ℝ} {j : ℕ} (hj : j < K)
    (hα : 0 < α) (hD : 0 ≤ D) (hw : 1 ≤ w) (hw' : α * scaleW μ r t / K ≤ w)
    {f : ℝ → ℝ} (hf : LipschitzOnWith (Real.toNNReal D) f (Set.Icc (0 : ℝ) α)) {a : ℝ}
    (ha : a ∈ Set.Icc ((j : ℝ) * α / K) (((j + 1 : ℕ) : ℝ) * α / K)) :
    |chanOffset t L i₀ y₀ (channelAnchor μ t r L i₀ y₀ a (f a)) -
      (nearestGrid α K j f w (scaleW μ r t) : ℝ) * ⌊w⌋| ≤ (2 * D + 3) * w := by
  let W := scaleW μ r t
  let m := (2 * j + 1) * α / (2 * K)
  let g : ℝ := (nearestGrid α K j f w W : ℝ) * ⌊w⌋
  let z := chanOffset t L i₀ y₀ (channelAnchor μ t r L i₀ y₀ a (f a))
  have h₁ : |z - f a * W| ≤ 1 / 2 := tubes_anchor_offset a f
  have h₂ : |f a * W - f m * W| ≤ D * w :=
    tubes_curve_displacement hj hα hD (sq_nonneg _) hw' hf ha
  have h₃ : |f m * W - g| ≤ w / 2 := by
    rw [abs_sub_comm]
    exact tubes_nearestGrid_error (W := W) hw f j
  change |z - g| ≤ _
  calc
    _ ≤ |z - f a * W| + (|f a * W - f m * W| + |f m * W - g|) :=
      (abs_sub_le z (f a * W) g).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ ≤ 1 / 2 + (D * w + w / 2) := add_le_add h₁ (add_le_add h₂ h₃)
    _ ≤ (2 * D + 3) * w := by nlinarith only [hw, mul_nonneg hD (show 0 ≤ w by linarith only [hw])]

theorem tubes_near_grid_in_tube {w M D : ℝ} {j : ℕ} (hj : j < K)
    (hα : 0 < α) (hD : 0 ≤ D) (hw : 1 ≤ w) (hW : 0 < scaleW μ r t)
    (hw' : α * scaleW μ r t / K ≤ w) (hb : (M + D + 1 / 2) * w ≤ δ₀ / 10 * scaleW μ r t)
    {f : ℝ → ℝ} (hf : LipschitzOnWith (Real.toNNReal D) f (Set.Icc (0 : ℝ) α)) {v : Vertex 1}
    (ha : channelTime L r i₀ v ∈
      Set.Icc ((j : ℝ) * α / K) (((j + 1 : ℕ) : ℝ) * α / K))
    (hv : |chanOffset t L i₀ y₀ v -
      (nearestGrid α K j f w (scaleW μ r t) : ℝ) * ⌊w⌋| ≤ M * w) :
    |channelHeight μ t r L i₀ y₀ v - f (channelTime L r i₀ v)| ≤ δ₀ / 10 := by
  let W := scaleW μ r t
  let m := (2 * j + 1) * α / (2 * K)
  let g : ℝ := (nearestGrid α K j f w W : ℝ) * ⌊w⌋
  let z := chanOffset t L i₀ y₀ v
  let a := channelTime L r i₀ v
  have h₂ : |g - f m * W| ≤ w / 2 := tubes_nearestGrid_error (W := W) hw f j
  have h₃ : |f m * W - f a * W| ≤ D * w := by
    rw [abs_sub_comm]
    exact tubes_curve_displacement hj hα hD hW.le hw' hf ha
  change |z / W - f a| ≤ _
  rw [div_sub' hW.ne', mul_comm W (f a), abs_div, abs_of_pos hW]
  apply (div_le_iff₀ hW).2
  calc
    _ ≤ |z - g| + (|g - f m * W| + |f m * W - f a * W|) :=
      (abs_sub_le z g (f a * W)).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ ≤ M * w + (w / 2 + D * w) := add_le_add hv (add_le_add h₂ h₃)
    _ = (M + D + 1 / 2) * w := by ring
    _ ≤ _ := hb

theorem tubes_tube_offset_bound {f : ℝ → ℝ} {v : Vertex 1} {D : ℝ} (hδ : δ₀ ≤ 1)
    (hW : 0 < scaleW μ r t) (hf : |f (channelTime L r i₀ v)| ≤ D)
    (hv : |channelHeight μ t r L i₀ y₀ v - f (channelTime L r i₀ v)| ≤ δ₀ / 10) :
    |chanOffset t L i₀ y₀ v| ≤ (D + 1) * scaleW μ r t := by
  let W := scaleW μ r t
  let a := channelTime L r i₀ v
  let z := chanOffset t L i₀ y₀ v
  change |z / W - f a| ≤ _ at hv
  change |z| ≤ _
  rw [div_sub' hW.ne', mul_comm W (f a), abs_div, abs_of_pos hW, div_le_iff₀ hW] at hv
  calc
    _ ≤ |z - f a * W| + |f a * W| := by linarith only [abs_sub_abs_le_abs_sub z (f a * W)]
    _ ≤ δ₀ / 10 * W + D * W := by
      rw [abs_mul, abs_of_pos hW]
      exact add_le_add hv (mul_le_mul_of_nonneg_right hf hW.le)
    _ ≤ (D + 1) * W := by
      have hδBound : 0 ≤ 1 - δ₀ / 10 := by linarith only [hδ]
      nlinarith only [mul_nonneg hδBound hW.le]

end FPPCurvature
