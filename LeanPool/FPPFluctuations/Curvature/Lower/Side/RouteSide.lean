/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Side.RouteLine
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Transversal
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! The projected transversal distinguishes the side of the original walk, accounting for
the extensions at both strip faces (pl:1504–1506). -/

public section

namespace FPPCurvature

open AhlbergHoffman.Planar CurvatureVariance FPPLattice SimpleGraph

private theorem side_gridPoint_sub (u v : ℤ × ℤ) :
    powPatchGridPoint u - powPatchGridPoint v = pt2 ((u.1 : ℝ) - v.1) ((u.2 : ℝ) - v.2) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    fin_cases i
    rfl

/-- Beyond the terminal face the signed vertical steps increase the support projection.
An extension vertex near the switch has an endpoint at most three times as far away. -/
private theorem side_terminal_extension {n j y : ℤ} {Q : squareLattice.Walk (0, j) (n, y)}
    {m : ℤ} (hm : (Q.length : ℤ) < m) {q : Pt 1} {z : Vertex 1} (hz : z.1 ≤ n)
    {T : ℝ} (hT : ‖powPatchGridPoint (sideGridLine (decide (q.snd 0 < 0)) Q m) - point z‖ ≤ T)
    (hq : 0 ≤ q.fst) :
    ‖point (vtx n y) - point z‖ ≤ 3 * T ∧
      inner ℝ q (point (vtx n y) - point z) ≤
        inner ℝ q (powPatchGridPoint (sideGridLine (decide (q.snd 0 < 0)) Q m) - point z) := by
  let a := (m - (Q.length : ℤ) + 1) / 2
  let b := (m - (Q.length : ℤ)) / 2
  let down := decide (q.snd 0 < 0)
  let d := sideTailHeight down b
  have ha : 0 ≤ a := by dsimp only [a]; omega
  have hb : 0 ≤ b := by dsimp only [b]; omega
  have hba : b ≤ a := by dsimp only [b, a]; omega
  have hd : |d| = b := by
    dsimp only [d, sideTailHeight]
    split_ifs <;> simp only [abs_neg, abs_of_nonneg hb]
  have hdy : 0 ≤ q.snd 0 * (d : ℝ) := by
    by_cases h : q.snd 0 < 0
    · have hbn : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have he : d = -b := by simp only [d, sideTailHeight, down, decide_eq_true h, ite_true]
      rw [he, Int.cast_neg]
      exact mul_nonneg_of_nonpos_of_nonpos h.le (neg_nonpos.mpr hbn)
    · have hbn : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have he : d = b := by simp only [d, sideTailHeight, down, decide_eq_false h,
      Bool.false_eq_true, ite_false]
      rw [he]
      exact mul_nonneg (le_of_not_gt h) hbn
  let p := sideGridLine down Q m
  have hp : p = (n + a, y + d) := by
    simp only [p, sideGridLine, not_lt.mpr (by omega : 0 ≤ m), ite_false,
      ite_eq_right hm.not_ge, a, d, b]
  have hdiff : powPatchGridPoint p - point (vtx n y) = pt2 a d := by
    rw [← side_gridPoint_grid (vtx n y), side_gridPoint_sub, hp]
    have he : sideGrid (vtx n y) = (n, y) := rfl
    rw [he]
    simp only [Int.cast_add, add_sub_cancel_left]
  have hcol : |(n : ℝ) + a - z.1| ≤ T := by
    have hh := (stripCompare_abs_fst_le_norm (powPatchGridPoint p - point z)).trans hT
    rw [hp] at hh
    change |((↑(n + a) : ℝ) - z.1)| ≤ T at hh
    push_cast at hh
    exact hh
  have haT : (a : ℝ) ≤ T := by
    have hh : (z.1 : ℝ) ≤ n := by exact_mod_cast hz
    linarith only [(abs_le.mp hcol).2, hh]
  have hbT : |(d : ℝ)| ≤ T := by
    rw [← Int.cast_abs, hd]
    exact (by exact_mod_cast hba : (b : ℝ) ≤ a).trans haT
  constructor
  · have hh := norm_sub_le_norm_sub_add_norm_sub (point (vtx n y)) (powPatchGridPoint p) (point z)
    rw [norm_sub_rev (point (vtx n y)) (powPatchGridPoint p), hdiff] at hh
    have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hpt := pow_norm_pt2_le a d
    rw [abs_of_nonneg ha'] at hpt
    linarith only [hh, hpt, haT, hbT, hT]
  · have he : inner ℝ q (powPatchGridPoint p - point z) -
        inner ℝ q (point (vtx n y) - point z) = q.fst * a + q.snd 0 * d := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right, hdiff, powPatch_inner_coords]
      rfl
    have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    linarith only [he, hdy, mul_nonneg hq ha']

/-- Capture the incoming cut crossings and exclude both the outgoing route and the extensions. -/
theorem side_band_lower_prefix_meets {n : ℕ} {j y : ℤ}
    (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (hpath : Q.IsPath) (hQ : IsStripWalk 0 n Q)
    {k r : ℕ} (hkr : k ≤ r) (hr : r < Q.length) {x : Vertex 1} {q v : Pt 1}
    {B C S δ A Λ θ : ℝ} (hB : 1 ≤ B) (hC : 0 < C) (hS : 1 ≤ S) (hCs : 8 * C ≤ S)
    (hδ : 0 < δ) (hδS : 16 * C * B < δ * S)
    (hΛ : 20 * B ≤ Λ) (hA : 60 * B ≤ A) (hθ : θ ≤ 1 / 8)
    (hqmin : 1 / B ≤ ‖q‖) (hqmax : ‖q‖ ≤ C) (hv : inner ℝ q v = 1) (hvB : ‖v‖ ≤ B)
    (hxB : ‖point x - point (Q.getVert r)‖ ≤ 5 * B * S)
    (hξx : -(9 / 4) * S ≤ inner ℝ q (point x - point (Q.getVert r)) ∧
      inner ℝ q (point x - point (Q.getVert r)) ≤ -(3 / 4) * S)
    (hdx : δ * S / 2 ≤ inner ℝ (ccwNormal q) (point x - point (Q.getVert r)) -
      inner ℝ q (point x - point (Q.getVert r)) * inner ℝ (ccwNormal q) v)
    (hstart : inner ℝ q (point (Q.getVert k) - point (Q.getVert r)) <
      inner ℝ q (point x - point (Q.getVert r)))
    (hleft : 20 * B * S ≤ ((Q.getVert r).1 : ℝ))
    (hforward : (n : ℝ) - (Q.getVert r).1 ≤ Λ * S → 0 ≤ q.fst)
    (hearly : ∀ m < k, 20 * B * S < ‖point (Q.getVert m) - point (Q.getVert r)‖)
    (hout : ∀ m, r < m → m ≤ Q.length → ‖point (Q.getVert m) - point (Q.getVert r)‖ ≤ A * S →
      -(θ * S) ≤ inner ℝ q (point (Q.getVert m) - point (Q.getVert r)))
    (hprefix : ∀ m, k ≤ m → m ≤ r →
      |inner ℝ q (point (Q.getVert m) - point (Q.getVert r)) -
        inner ℝ q (point x - point (Q.getVert r))| ≤ 2 * C →
      ‖point (Q.getVert m) - point (Q.getVert r)‖ ≤ B * S ∧
      inner ℝ (ccwNormal q) (point (Q.getVert m) - point (Q.getVert r)) ≤
        inner ℝ q (point (Q.getVert m) - point (Q.getVert r)) * inner ℝ (ccwNormal q) v) :
    ∀ i < j, ∀ P : (latticeGraph 1).Walk (vtx 0 i) x, IsStripWalk 0 n P →
      ∃ w ∈ P.support, w ∈ Q.support := by
  let down := decide (q.snd 0 < 0)
  let R : squareLattice.Walk (0, j) ((n : ℤ), y) := Q.map sideGridHom
  let ℓ := sideGridLine down R
  let z := Q.getVert r
  let W (m : ℤ) := powPatchGridPoint (ℓ m) - point z
  let ξ (m : ℤ) := inner ℝ q (W m)
  let X := point x - point z
  have hR : R.length = Q.length := Walk.length_map sideGridHom Q
  have hat (m : ℕ) (hm : m ≤ Q.length) : powPatchGridPoint (ℓ m) = point (Q.getVert m) :=
    side_gridLine_at down Q m hm
  have hat' (m : ℤ) (hm : 0 ≤ m) (hm' : m ≤ Q.length) :
      powPatchGridPoint (ℓ m) = point (Q.getVert m.toNat) := by
    have hh := hat m.toNat (by omega)
    rwa [Int.toNat_of_nonneg hm] at hh
  have hz : InStrip 0 n z := contact_support_inStrip Q hQ
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support Q r)
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hθS : θ * S ≤ S / 8 := by
    have hh := mul_le_mul_of_nonneg_right hθ hS₀
    linarith only [hh]
  have hnotout {m : ℤ} (hξ : |ξ m - inner ℝ q X| ≤ 2 * C) :
      ξ m < -(θ * S) := by
    have hx' : inner ℝ q X ≤ -(3 / 4) * S := hξx.2
    linarith only [(abs_le.mp hξ).2, hx', hθS, hCs, hS]
  have hlocal (m : ℤ) (hnorm : ‖W m‖ ≤ 20 * B * S) (hξ : |ξ m - inner ℝ q X| ≤ 2 * C) :
      (k : ℤ) ≤ m ∧ m ≤ r := by
    have hxcoord : |((ℓ m).1 : ℝ) - z.1| ≤ 20 * B * S :=
      (stripCompare_abs_fst_le_norm (W m)).trans hnorm
    by_cases hm : m < 0
    · have hneg : (ℓ m).1 < 0 := by
        dsimp only [ℓ]
        rw [sideGridLine, ite_eq_left hm]
        omega
      have hneg' : ((ℓ m).1 : ℝ) < 0 := by exact_mod_cast hneg
      exact False.elim (by linarith only [(abs_le.mp hxcoord).1, hleft, hneg'])
    by_cases hm' : m ≤ Q.length
    · have he := hat' m (le_of_not_gt hm) hm'
      have hn : ‖point (Q.getVert m.toNat) - point z‖ ≤ 20 * B * S := by
        rwa [← he]
      have hA' : 20 * B ≤ A := by linarith only [hA, hB]
      constructor
      · by_contra ht
        exact (hearly m.toNat (by omega)).not_ge hn
      · by_contra ht
        have hh := hout m.toNat (by omega) (by omega)
          (hn.trans (mul_le_mul_of_nonneg_right hA' hS₀))
        have hh' := hnotout hξ
        change inner ℝ q (powPatchGridPoint (ℓ m) - point z) < _ at hh'
        rw [he] at hh'
        exact hh'.not_ge hh
    · have hmR : (R.length : ℤ) < m := by rw [hR]; omega
      have hxR : (n : ℤ) ≤ (ℓ m).1 := by
        dsimp only [ℓ]
        rw [sideGridLine, ite_eq_right hm, ite_eq_right hmR.not_ge]
        omega
      have hxR' : (n : ℝ) ≤ (ℓ m).1 := by exact_mod_cast hxR
      have hnear : (n : ℝ) - z.1 ≤ Λ * S := by
        linarith only [hxR', (abs_le.mp hxcoord).2, mul_le_mul_of_nonneg_right hΛ hS₀]
      obtain ⟨ht, hmono⟩ := side_terminal_extension hmR hz.2 hnorm (hforward hnear)
      have ht' : ‖point (vtx n y) - point z‖ ≤ A * S := by
        linarith only [ht, mul_le_mul_of_nonneg_right hA hS₀]
      have hout' := hout Q.length hr le_rfl (by simpa only [Walk.getVert_length] using ht')
      rw [Walk.getVert_length] at hout'
      exact False.elim ((hnotout hξ).not_ge (hout'.trans hmono))
  have hstrip := side_grid_support_in_strip Q hQ
  have hℓ := sideGridLine_isLine down R (hpath.map side_grid_injective) hstrip
  have hfin (b : ℤ) := sideGridLine_coordinateFinite down R b
  have hside : IsLeftOf ℓ (sideGrid x) := by
    have he := side_gridPoint_grid x
    have hz' := side_gridPoint_grid z
    have hk' := hat k (hkr.trans hr.le)
    have hr' := hat r hr.le
    refine side_transversal_left_any_direction hℓ (fun b => (hfin b).1) (fun b => (hfin b).2)
      (by omega : (k : ℤ) ≤ r) (z := sideGrid z) hB hC hS hCs hδ hδS hqmin hqmax hv hvB
      (by rwa [he, hz']) (by rwa [he, hz']) (by rwa [he, hz']) (by rwa [hk', he, hz']) ?_ ?_ ?_
    · rw [hr', he, hz', sub_self, inner_zero_right]
      linarith only [hξx.2, hCs, hS]
    · simpa only [he, hz'] using hlocal
    · intro m hm hm' hh
      rw [he] at hh
      rw [hz', hat' m (by omega) (by omega)] at hh ⊢
      exact hprefix m.toNat (by omega) (by omega) hh
  exact side_lower_prefix_meets down Q hpath hQ hside

end FPPCurvature
