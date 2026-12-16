/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.ConfinementCore
import LeanPool.FPPFluctuations.Direction.StripRoute
import LeanPool.FPPFluctuations.Tube.Probability
import LeanPool.FPPFluctuations.Tube.Tails
import LeanPool.FPPFluctuations.Tube.Detour
import LeanPool.FPPFluctuations.Tube.Path
import LeanPool.FPPFluctuations.Tube.Cover
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic

/-! # Confinement of all near-optimal free-terminal strip routes -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Record
open FPPFluctuations.Cells FPPFluctuations.Exp FPPFluctuations.Tube FPPFluctuations.Direction
open scoped ENNReal

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flat_normalized_row {z : Pt 1} {x W d u : ℝ} {j : ℤ} (hW : 0 < W)
    (hu : u = trv z / W) (hz : z ∈ tubeRect x ((j : ℝ) * W) d (W / 2)) :
    (j : ℝ) ^ 2 ≤ 2 * u ^ 2 + 1 := by
  have he : |u - (j : ℝ)| ≤ 1 / 2 := by
    rw [hu, show trv z / W - (j : ℝ) = (trv z - (j : ℝ) * W) / W by
      rw [sub_div, mul_div_cancel_right₀ _ hW.ne'], abs_div, abs_of_pos hW]
    exact (div_le_iff₀ hW).mpr (by simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using
      hz.2)
  have hj := (abs_sub _ _ : |u - (u - (j : ℝ))| ≤ |u| + |u - (j : ℝ)|)
  rw [sub_sub_cancel] at hj
  have hb := pow_le_pow_left₀ (abs_nonneg (j : ℝ)) (hj.trans (add_le_add_right he _)) 2
  nlinarith only [hb, sq_abs (j : ℝ), sq_abs u, sq_nonneg (|u| - 1 / 2)]

private theorem flat_normalized_excess {n W Q D y : ℝ} (hn : 0 < n) (hW : 0 < W)
    (hWQ : W ^ 2 = n * Q) (hD : 0 < D) :
    y ^ 2 / (2 * (D * n)) = ((y / W) ^ 2 / (2 * D)) * Q := by
  rw [div_pow, div_div, hWQ]
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hWQ
    exact (pow_pos hW 2).ne' hWQ
  field_simp

private theorem flat_endpoint_height {D H u j : ℝ} (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hj : j ^ 2 ≤ 2 * u ^ 2 + 1)
    (h : u ^ 2 / (2 * D) ≤ (1 / (100 * D)) * (3 * H ^ 2 + j ^ 2) + 2) :
    u ^ 2 ≤ 10 * D * H ^ 2 := by
  have hd : 0 < D := by linarith
  have h' := (div_le_iff₀ (by positivity : 0 < 2 * D)).mp h
  have h₁ : (1 / (100 * D) * (3 * H ^ 2 + j ^ 2) + 2) * (2 * D) =
      (3 * H ^ 2 + j ^ 2) / 50 + 4 * D := by field_simp; ring
  rw [h₁] at h'
  have hH₂ := one_le_pow₀ hH (n := 2)
  nlinarith only [h', hj, hH₂, hD, mul_le_mul_of_nonneg_left hH₂ hd.le,
    mul_le_mul_of_nonneg_right hD (sq_nonneg H)]

private theorem flat_interior_height {D H u j : ℝ} (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hj : j ^ 2 ≤ 2 * u ^ 2 + 1)
    (h : u ^ 2 / (2 * D) ≤ (1 / (100 * D)) * (5 * H ^ 2 + 20 * D * H ^ 2 + 2 * j ^ 2 + 1) +
      10 * D * H ^ 2 + 2) :
    |u| ≤ (10 * D) * H := by
  have hd : 0 < D := by linarith
  have h' := (div_le_iff₀ (by positivity : 0 < 2 * D)).mp h
  have h₁ : (1 / (100 * D) * (5 * H ^ 2 + 20 * D * H ^ 2 + 2 * j ^ 2 + 1) +
      10 * D * H ^ 2 + 2) * (2 * D) =
      (5 * H ^ 2 + 20 * D * H ^ 2 + 2 * j ^ 2 + 1) / 50 + 20 * D ^ 2 * H ^ 2 + 4 * D := by
    field_simp; ring
  rw [h₁] at h'
  have hH₂ := one_le_pow₀ hH (n := 2)
  have hD₂ : D ≤ D ^ 2 := le_self_pow₀ hD (by norm_num)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 10 * D * H)).mp
  rw [sq_abs, mul_pow, mul_pow]
  nlinarith only [h', hj, hH₂, mul_le_mul_of_nonneg_right hD (sq_nonneg H),
    mul_le_mul_of_nonneg_right hD₂ (sq_nonneg H), mul_le_mul_of_nonneg_left hH₂ hd.le]

private theorem flat_no_escape_of_cell_bounds (X : Setting.{u} 1) {m M n a H Q W : ℝ}
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hW : 0 < W)
    (hWQ : W ^ 2 = n * Q) (hWs : W ≤ n / 4096) (ω : X.Ω) :
    let R := 2 + (max M 0 + 1) / m
    let D := 8 * R + 8
    let δ := 1 / (100 * D)
    let g := AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt 0 a)
    let axis (b : Bool) : ℝ := if b then n + 2 * R * n else -(2 * R * n)
    let p (b : Bool) := g (pt (axis b) 0)
    let box (i j : ℤ) :=
      g '' tubeRect ((i : ℝ) * tubeMesh n j) ((j : ℝ) * W) (tubeMesh n j / 2) (W / 2)
    let good (i j : ℤ) :=
      |(i : ℝ) * tubeMesh n j| ≤ (R + 1) * n ∧ |(j : ℝ) * W| ≤ (R + 1) * n
    let U (ω : X.Ω) := stripDist M (X.ρ ω) n (pt 0 a) (pt n a) - n
    U ω < (δ * H ^ 2) * Q →
    (∀ (i j : ℤ) (b : Bool), good i j → ∀ z ∈ box i j, dist (p b) z ≤ D * n) →
    (∀ (i j : ℤ) (b : Bool), good i j → ∀ {z}, z ∈ box i j →
      |X.passTime ω (p b) z - dist (p b) z| < δ * (H ^ 2 + (j : ℝ) ^ 2) * Q) →
    ω ∉ flatEscape X M n a ((10 * D * H) * W) := by
  intro R D δ g axis p box good U hcomp' hDist hDev
  rintro ⟨γ, hγ, t, ht, hbad⟩
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hR : 2 ≤ R := le_add_of_nonneg_right (by positivity)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hg (x y : ℝ) : g (pt x y) = pt x (a + y) := flat_vert_translate_pt a x y
  have hsrc : g (pt 0 0) = pt 0 a := by rw [hg, add_zero]
  have hsrcbox : pt 0 a ∈ box 0 0 := by
    refine ⟨pt 0 0, ?_, hsrc⟩
    constructor
    · simp only [tube_lon_pt, Int.cast_zero, zero_mul, sub_zero, abs_zero]
      exact div_nonneg (tube_mesh_pos hn₀ 0).le (by norm_num)
    · simp only [tube_trv_pt, Int.cast_zero, zero_mul, sub_zero, abs_zero]
      positivity
  have hsGood : good 0 0 := by
    dsimp [good]
    simp only [Int.cast_zero, zero_mul, abs_zero]
    constructor <;> positivity
  have hsrcDist : dist (p false) (pt 0 a) = -(axis false) := by
    rw [← hsrc, g.dist_map, tube_dist_axis, sub_zero, abs_of_nonpos]
    dsimp [axis]
    have h := mul_le_mul_of_nonneg_right hR hn₀.le
    linarith
  have hsrcCost := (abs_lt.mp (hDev 0 0 false hsGood hsrcbox)).2
  rw [hsrcDist] at hsrcCost
  norm_num only [Int.cast_zero, zero_pow, add_zero] at hsrcCost
  have hcoord (z : Pt 1) : Pt.lon (g z) = Pt.lon z ∧ trv (g z) = a + trv z := by
    have he := hg (Pt.lon z) (trv z)
    rw [tube_pt_eta] at he
    rw [he, tube_lon_pt, tube_trv_pt]
    exact ⟨rfl, rfl⟩
  have hcover (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ i j : ℤ, g.symm (γ.toFun s) ∈ tubeRect ((i : ℝ) * tubeMesh n j) ((j : ℝ) * W)
        (tubeMesh n j / 2) (W / 2) ∧ good i j := by
    let z := g.symm (γ.toFun s)
    have hz : dist z (pt 0 0) ≤ R * n := by
      rw [← g.dist_map, g.apply_symm_apply, hsrc]
      refine (direction_strip_radius_le (flat_densityBounds X hm hX ω) hn₀.le zero_le_one hγ
        hs).trans ?_
      rw [div_le_iff₀ hm]
      dsimp [R]
      rw [add_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hm.ne']
      nlinarith only [hn, le_max_left M 0, mul_le_mul_of_nonneg_right (le_max_left M 0) hn₀.le,
        mul_nonneg hm.le hn₀.le]
    have hl := (tube_dist_bounds z (pt 0 0)).1.trans hz
    have hv := (tube_dist_bounds z (pt 0 0)).2.1.trans hz
    simp only [tube_lon_pt, tube_trv_pt, sub_zero] at hl hv
    obtain ⟨i, j, hj, hi, hJ⟩ := tube_cover hn₀ hW (hWs.trans (by linarith)) hl hv
    exact ⟨i, j, hj, hi, hJ⟩
  let y := γ.toFun 1
  let z' := g.symm y
  let u' := trv z' / W
  obtain ⟨i', j', hb', hj'⟩ := hcover 1 ⟨zero_le_one, le_rfl⟩
  have hbY : y ∈ box i' j' := ⟨z', hb', g.apply_symm_apply y⟩
  have hzl : Pt.lon z' = n := by rw [← (hcoord z').1, g.apply_symm_apply]; exact hγ.2.1
  have hJL := flat_normalized_row hW rfl hb'
  have hline₀ : axis false < n := by
    change -(2 * R * n) < n
    have hne : 0 ≤ 2 * R * n := by positivity
    linarith
  have hline₁ : n < axis true := by
    change n < n + 2 * R * n
    have hpos : 0 < 2 * R * n := by positivity
    linarith
  have hradY := hDist i' j' false hj' y hbY
  have hgeomY := tube_lon_add_le_dist (p := pt (axis false) 0) (q := z') (D := D * n)
    (by rw [tube_lon_pt, hzl]; exact sub_pos.mpr hline₀) (by
      rw [← g.dist_map, g.apply_symm_apply]
      exact hradY)
  rw [tube_lon_pt, tube_trv_pt, hzl, sub_zero, flat_normalized_excess hn₀ hW hWQ hD₀,
    ← g.dist_map, g.apply_symm_apply] at hgeomY
  have hroute := flat_route_free_cost X hm hX hn₀ ω hγ ht
  have hrouteY := flat_route_free_cost X hm hX hn₀ ω hγ (t := 1) ⟨zero_le_one, le_rfl⟩
  have htriY := Profiles.passTime_triangle (fun ω x => (hX ω x).2) ω (p false) (pt 0 a) y
  have hnon := Profiles.passTime_nonneg (X := X) ω y y
  have hYdev := (abs_lt.mp (hDev i' j' false hj' hbY)).1
  have hEnd : u' ^ 2 ≤ 10 * D * H ^ 2 := by
    apply flat_endpoint_height hD hH hJL
    apply le_of_mul_le_mul_right _ hQ₀
    change n - axis false + (u' ^ 2 / (2 * D)) * Q ≤ dist (p false) y at hgeomY
    have hrouteY' : X.passTime ω (pt 0 a) y + X.passTime ω y y ≤ n + U ω + 2 := by
      dsimp [U, y]
      linarith only [hrouteY]
    nlinarith only [hgeomY, hrouteY', htriY, hnon, hYdev, hsrcCost, hcomp', hQ,
      show (δ * (3 * H ^ 2 + (j' : ℝ) ^ 2) + 2) * Q =
        δ * H ^ 2 * Q + δ * H ^ 2 * Q + δ * (H ^ 2 + (j' : ℝ) ^ 2) * Q + 2 * Q by ring]
  let z := g.symm (γ.toFun t)
  let u := trv z / W
  obtain ⟨i, j, hbox, hj⟩ := hcover t ht
  have hbZ : γ.toFun t ∈ box i j := ⟨z, hbox, g.apply_symm_apply _⟩
  have hJ := flat_normalized_row hW rfl hbox
  have hz0 : 0 ≤ Pt.lon z := by rw [← (hcoord z).1, g.apply_symm_apply]; exact (hγ.2.2.1 t ht).1
  have haxis : axis false < Pt.lon z := by
    change -(2 * R * n) < Pt.lon z
    have hp : 0 < 2 * R * n := by positivity
    linarith only [hp, hz0]
  have hGeom := tube_detour_lower (b := axis true) (z := z) haxis
    (show dist (pt (axis false) 0) z ≤ D * n by
      rw [← g.dist_map, g.apply_symm_apply]
      exact hDist i j false hj _ hbZ)
  rw [flat_normalized_excess hn₀ hW hWQ hD₀, ← g.dist_map, ← g.dist_map z,
    g.apply_symm_apply] at hGeom
  have hRight := tube_dist_sub_lon_le (p := z') (q := pt (axis true) 0)
    (by rw [tube_lon_pt, hzl]; exact sub_pos.mpr hline₁)
  rw [tube_lon_pt, tube_trv_pt, hzl, zero_sub, neg_sq, ← g.dist_map, g.apply_symm_apply] at hRight
  have hRight' : dist y (p true) ≤ axis true - n + (u' ^ 2) * Q := by
    have hd : n ≤ axis true - n := by
      change n ≤ n + 2 * R * n - n
      nlinarith only [mul_le_mul_of_nonneg_right hR hn₀.le, hn₀]
    have hc := div_le_div_of_nonneg_left (sq_nonneg (trv z')) (by positivity : 0 < 2 * n)
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2))
    rw [show 2 * n = 2 * (1 * n) by ring, flat_normalized_excess hn₀ hW hWQ (by norm_num : (0 : ℝ)
      < 1)] at hc
    change dist y (p true) - (axis true - n) ≤ _ at hRight
    change trv z' ^ 2 / (2 * (axis true - n)) ≤ (u' ^ 2 / (2 * 1)) * Q at hc
    nlinarith only [hc, hRight, mul_nonneg (sq_nonneg u') hQ₀.le]
  have hsym (x y : Pt 1) := Profiles.passTime_comm (X := X) ω x y
  have htri₁ := Profiles.passTime_triangle (fun ω x => (hX ω x).2) ω (p false) (pt 0 a) (γ.toFun t)
  have htri₂ := Profiles.passTime_triangle (fun ω x => (hX ω x).2) ω (γ.toFun t) y (p true)
  have hdl := (abs_lt.mp (hDev i j false hj hbZ)).1
  have hdr := (abs_lt.mp (hDev i j true hj hbZ)).1
  have hdy := (abs_lt.mp (hDev i' j' true hj' hbY)).2
  rw [hsym (p true), dist_comm (p true)] at hdr hdy
  have hFinal : |u| ≤ (10 * D) * H := by
    apply flat_interior_height hD hH hJ
    apply le_of_mul_le_mul_right _ hQ₀
    change axis true - axis false + (u ^ 2 / (2 * D)) * Q ≤
      dist (p false) (γ.toFun t) + dist (γ.toFun t) (p true) at hGeom
    have hroute' : X.passTime ω (pt 0 a) (γ.toFun t) + X.passTime ω (γ.toFun t) y ≤ n + U ω + 2 :=
      by
      dsimp [U, y]
      linarith only [hroute]
    have hj2 := mul_le_mul_of_nonneg_left hJL (show 0 ≤ δ * Q by positivity)
    have hEnd₁ := mul_le_mul_of_nonneg_right hEnd hQ₀.le
    have hEnd₂ := mul_le_mul_of_nonneg_left hEnd (show 0 ≤ δ * Q by positivity)
    nlinarith only [hGeom, hroute', hRight', htri₁, htri₂, hdl, hdr, hdy, hsrcCost, hcomp', hQ,
      hj2, hEnd₁, hEnd₂, show (δ * (5 * H ^ 2 + 20 * D * H ^ 2 + 2 * (j : ℝ) ^ 2 + 1) +
        10 * D * H ^ 2 + 2) * Q =
        (2 * δ * H ^ 2) * Q + (δ * (2 * H ^ 2 + 2 * (j : ℝ) ^ 2)) * Q +
        (δ * (H ^ 2 + (j' : ℝ) ^ 2)) * Q + 10 * D * H ^ 2 * Q + 2 * Q +
        (20 * D * H ^ 2 - 2 * u' ^ 2) * (δ * Q) +
        (2 * u' ^ 2 + 1 - (j' : ℝ) ^ 2) * (δ * Q) by ring]
  have hco := (hcoord z).2
  rw [g.apply_symm_apply] at hco
  change (10 * D * H) * W < |trv (γ.toFun t) - a| at hbad
  rw [hco, add_sub_cancel_left] at hbad
  have hheight : |trv z| / W ≤ (10 * D) * H := by
    simpa only [u, abs_div, abs_of_pos hW] using hFinal
  exact (not_lt_of_ge ((div_le_iff₀ hW).mp hheight)) hbad

private theorem flat_escape_bound_at_scale (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C c A N : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < A ∧ ∀ n : ℝ, N ≤ n → IsRecord X n →
      ∀ a H : ℝ, 1 ≤ H → X.P (flatEscape X M n a ((A * H) * wScale X n)) ≤
        ENNReal.ofReal (C * Real.exp (-(c * H ^ 2))) := by
  let R := 2 + (max M 0 + 1) / m
  have hR : 2 ≤ R := le_add_of_nonneg_right (by positivity)
  let D := 8 * R + 8
  have hD : 1 ≤ D := by dsimp [D]; linarith
  let δ := 1 / (100 * D)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let K := 1024 * (R + 1)
  have hK : 0 < K := by dsimp [K]; linarith
  obtain ⟨k₁, hk₁, hcomp⟩ := flat_competitor_tail M X hnorm (fun ω x => (hX ω x).2)
  obtain ⟨k₂, C₂, N, hk₂, hC₂, hrect⟩ := flat_rectangle_tail m M X hnorm hm hX hD
  let k := min k₁ k₂
  have hk : 0 < k := lt_min hk₁ hk₂
  let C := max 2 C₂
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  obtain ⟨N', hN'⟩ := eventually_atTop.mp
    (flat_eventually_envelope_le X hnorm hm hX (e := 1 / 4096 ^ 2) (by positivity))
  refine ⟨tubeCoverConstant C k δ K, k * δ, 10 * D, max (max 3 N) N', ?_, mul_pos hk hδ,
    by positivity, ?_⟩
  · have h₁ : 0 < 1 - Real.exp (-(k * δ / (4 * K ^ 2))) := by
      apply sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    have h₂ : 0 < 1 - Real.exp (-(k * δ / 2)) := by
      apply sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    unfold tubeCoverConstant
    positivity
  intro n hn hrec a H hH
  have hn₀ : 0 < n := zero_lt_one.trans_le hrec.1
  let Q := envelope X n
  let W := wScale X n
  have hQ : 1 ≤ Q := flat_envelope_one_le X hrec.1
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hW : 0 < W := flat_width_pos X hrec.1
  have hWQ : W ^ 2 = n * Q := flat_wScale_sq X hrec.1
  have hWs : W ≤ n / 4096 := by
    apply (sq_le_sq₀ hW.le (by positivity)).mp
    rw [hWQ, div_pow]
    have h := mul_le_mul_of_nonneg_left (hN' n ((le_max_right _ _).trans hn)) hn₀.le
    change n * Q ≤ _
    linarith only [h, show n * (1 / 4096 ^ 2 * n) = n ^ 2 / (4096 : ℝ) ^ 2 by ring]
  let g := AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt 0 a)
  let axis (b : Bool) : ℝ := if b then n + 2 * R * n else -(2 * R * n)
  let p (b : Bool) := g (pt (axis b) 0)
  let center (i j : ℤ) := g (pt ((i : ℝ) * tubeMesh n j) ((j : ℝ) * W))
  let box (i j : ℤ) := g '' tubeRect ((i : ℝ) * tubeMesh n j) ((j : ℝ) * W) (tubeMesh n j / 2) (W /
    2)
  let good (i j : ℤ) := |(i : ℝ) * tubeMesh n j| ≤ (R + 1) * n ∧ |(j : ℝ) * W| ≤ (R + 1) * n
  let dev (i j : ℤ) (b : Bool) := cellDev X {p b} (box i j)
  let U (ω : X.Ω) := stripDist M (X.ρ ω) n (pt 0 a) (pt n a) - n
  let Upper (_ : Fin 3) : Set X.Ω := {ω | δ * H ^ 2 ≤ U ω / Q}
  let Lower (i j : ℤ) (b : Bool) : Set X.Ω := {ω | good i j ∧ δ * (H ^ 2 + (j : ℝ) ^ 2) ≤
    dev i j b ω / Q}
  have hrow (i j : ℤ) (b : Bool) (hij : good i j) :=
    tube_row_connector (r := n) (i := i) (j := j) g hn₀ hW.le hWs hR le_rfl (by linarith)
      (a := axis b) (by
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl) hij.1 hij.2
  have hUpper (b : Fin 3) : X.P (Upper b) ≤ ENNReal.ofReal (C * Real.exp (-(k * δ) * H ^ 2)) := by
    have h := hcomp n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hrec a (δ * H ^ 2) (by
      positivity)
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) hC))
    have h' := mul_le_mul_of_nonneg_right (min_le_left k₁ k₂) (show 0 ≤ δ * H ^ 2 by positivity)
    linarith only [h', show -(k * δ) * H ^ 2 = -k * (δ * H ^ 2) by ring]
  have hLower (i j : ℤ) (b : Bool) :
      X.P (Lower i j b) ≤ ENNReal.ofReal (C * Real.exp (-k * (δ * (H ^ 2 + (j : ℝ) ^ 2) - 5))) := by
    by_cases hij : good i j
    · obtain ⟨hl, hh, hJ, hdiam, hline, hpair⟩ := hrow i j b hij
      have hb := hrect n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hrec.1
        (p b) (center i j) (box i j) hl hh hJ hdiam hline hpair (δ * (H ^ 2 + (j : ℝ) ^ 2))
      have h' := mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) (show 0 ≤ δ * (H ^ 2 + (j : ℝ) ^
        2) by positivity)
      exact (by simpa only [Lower, hij, true_and, dev, Q] using hb :
        X.P (Lower i j b) ≤ ENNReal.ofReal (C₂ * Real.exp (-k₂ * (δ * (H ^ 2 + (j : ℝ) ^
          2))))).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by
          linarith only [h', hk, show -k * (δ * (H ^ 2 + (j : ℝ) ^ 2) - 5) =
            -(k * (δ * (H ^ 2 + (j : ℝ) ^ 2))) + 5 * k by ring])) (Real.exp_nonneg _) hC))
    · simp [Lower, hij]
  refine (measure_mono (t := (⋃ b, Upper b) ∪ ⋃ (i : ℤ) (j : ℤ) (b : Bool)
    (_ : |(i : ℝ)| ≤ K * (|(j : ℝ)| + 1)), Lower i j b) ?_).trans
      (by simpa only [neg_mul] using tube_measure_cover X.P hC hk hδ hK H Upper Lower hUpper hLower)
  intro ω hEsc
  by_contra hb
  have hcomp' : U ω < (δ * H ^ 2) * Q := by
    apply (div_lt_iff₀ hQ₀).mp
    exact lt_of_not_ge fun h => hb (Or.inl (mem_iUnion_of_mem (0 : Fin 3) h))
  have hM : 0 ≤ M := hm.le.trans ((hX ω 0).1.trans (hX ω 0).2)
  have hΩ (i j : ℤ) (b : Bool) (hij : good i j) :
      dev i j b ω < δ * (H ^ 2 + (j : ℝ) ^ 2) * Q := by
    apply (div_lt_iff₀ hQ₀).mp
    exact lt_of_not_ge fun h => hb (Or.inr (mem_iUnion_of_mem i (mem_iUnion_of_mem j
      (mem_iUnion_of_mem b
      (mem_iUnion_of_mem (tube_grid_index_bound hn₀ hij.1) ⟨hij, h⟩)))))
  have hDev (i j : ℤ) (b : Bool) (hij : good i j) {z : Pt 1} (hz : z ∈ box i j) :
      |X.passTime ω (p b) z - dist (p b) z| < δ * (H ^ 2 + (j : ℝ) ^ 2) * Q :=
    (tube_abs_passTime_sub_dist_le_cellDev X hM (fun ω x => (hX ω x).2) ω
      (I := {p b}) (J := box i j) (fun z hz y hy => by
        rw [mem_singleton_iff.mp hz]
        exact (hrow i j b hij).2.2.2.2.2 y hy) (mem_singleton _) hz).trans_lt
      (hΩ i j b hij)
  exact flat_no_escape_of_cell_bounds X hm hX hrec.1 hH hQ hW hWQ hWs ω hcomp'
    (fun i j b hij z hz => (hrow i j b hij).2.2.2.2.2 z hz)
    (fun i j b hij {z} hz => hDev i j b hij (z := z) hz) hEsc

/-- **Lemma `flat`, confinement** (l.425–426, R2-3). -/
theorem measure_flatEscape_le (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C c₀ H₀ : ℝ, 0 < c₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n →
      IsRecord X n → ∀ a : ℝ,
        X.P (flatEscape X M n a (H * wScale X n)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₀ * H ^ 2)) + ε) := by
  obtain ⟨C, c, A, N, _, hc, hA, h⟩ := flat_escape_bound_at_scale m M X hnorm hm hX
  refine ⟨C, c / A ^ 2, A, by positivity, fun H hH ε hε => ⟨N, fun n hn hrec a => ?_⟩⟩
  have hb := h n hn hrec a (H / A) ((le_div_iff₀ hA).mpr (by simpa only [one_mul] using hH))
  have he : A * (H / A) = H := by field_simp
  have he' : c * (H / A) ^ 2 = c / A ^ 2 * H ^ 2 := by rw [div_pow]; ring
  rw [he, he'] at hb
  exact hb.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le))

end FPPFluctuations.Flat
