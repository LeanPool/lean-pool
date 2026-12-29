/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPatch.Transversal
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Traversal
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Face
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import Mathlib.Algebra.Order.Round

/-! A transversal perpendicular to the support, with a lattice cut in its place for
the signed crossing count (pl:1504–1506). -/

public section

namespace FPPCurvature

open AhlbergHoffman.Planar CurvatureVariance FPPLattice

private theorem side_gridPoint_dist (u v : ℤ × ℤ) :
    ‖powPatchGridPoint u - powPatchGridPoint v‖ ≤ |(u.1 : ℝ) - v.1| + |(u.2 : ℝ) - v.2| := by
  have he : powPatchGridPoint u - powPatchGridPoint v =
      pt2 ((u.1 : ℝ) - v.1) ((u.2 : ℝ) - v.2) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      fin_cases i
      rfl
  rw [he]
  exact pow_norm_pt2_le _ _

private theorem side_ccw_decompose (q v W : Pt 1) (hq : q ≠ 0) (hv : inner ℝ q v = 1) :
    W = inner ℝ q W • v +
      (inner ℝ (ccwNormal q) W - inner ℝ q W * inner ℝ (ccwNormal q) v) • ccwNormal q := by
  let e := ‖q‖⁻¹ • q
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hq
  have hn : pt2 (-(e.snd 0)) e.fst = ccwNormal q := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change -(‖q‖⁻¹ * q.snd 0) = ‖q‖⁻¹ * -q.snd 0
      ring
    · apply PiLp.ext
      intro i
      fin_cases i
      rfl
  have decomp (u : Pt 1) : u =
      (‖q‖⁻¹ * inner ℝ q u) • e + inner ℝ (ccwNormal q) u • ccwNormal q := by
    nth_rw 1 [powPatch_coord_decompose u e he]
    rw [hn, real_inner_comm (ccwNormal q) u]
    have hc : inner ℝ u e = ‖q‖⁻¹ * inner ℝ q u := by
      exact (real_inner_comm e u).trans (real_inner_smul_left _ _ _)
    rw [hc]
  have hv' : v = ‖q‖⁻¹ • e + inner ℝ (ccwNormal q) v • ccwNormal q := by
    simpa only [hv, mul_one] using decomp v
  let s := inner ℝ q W
  let t := inner ℝ (ccwNormal q) v
  let d := inner ℝ (ccwNormal q) W
  have he' : s • (‖q‖⁻¹ • e) = (‖q‖⁻¹ * s) • e := by
    rw [smul_smul, mul_comm s]
  have hd' : s • (t • ccwNormal q) + (d - s * t) • ccwNormal q = d • ccwNormal q := by
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  calc
    W = (‖q‖⁻¹ * s) • e + d • ccwNormal q := decomp W
    _ = s • (‖q‖⁻¹ • e + t • ccwNormal q) + (d - s * t) • ccwNormal q := by
      rw [smul_add, add_assoc, he', hd']
    _ = _ := by rw [← hv']

private theorem side_transversal_left_part1 {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (hfin : ColumnFinite ℓ) (hrow : ∀ (a : ℤ), {j : ℤ | (ℓ j).2 = a}.Finite) {k r : ℤ}
    (hkr : k ≤ r) {z x : ℤ × ℤ} {q v : Pt 1} {B C S δ : ℝ} (hB : 1 ≤ B) (hC : 0 < C) (hS : 1 ≤ S)
    (hCs : 8 * C ≤ S) (hd : 0 < δ) (hδ : 16 * C * B < δ * S) (hqmin : 1 / B ≤ ‖q‖)
    (hqmax : ‖q‖ ≤ C) (hqfst : |(WithLp.snd q).ofLp 0| ≤ WithLp.fst q) (hv : inner ℝ q v = 1)
    (hvB : ‖v‖ ≤ B) (hxB : ‖powPatchGridPoint x - powPatchGridPoint z‖ ≤ 5 * B * S)
    (hdx : δ * S / 2 ≤ inner ℝ (ccwNormal q) (powPatchGridPoint x - powPatchGridPoint z) - inner ℝ
        q (powPatchGridPoint x - powPatchGridPoint z) * inner ℝ (ccwNormal q) v)
    (hlocal : ∀ (j : ℤ), ‖powPatchGridPoint (ℓ j) - powPatchGridPoint z‖ ≤ 20 * B * S → |inner ℝ q
        (powPatchGridPoint (ℓ j) - powPatchGridPoint z) - inner ℝ q (powPatchGridPoint x -
        powPatchGridPoint z)| ≤ 2 * C → k ≤ j ∧ j ≤ r)
    (hprefix : ∀ (j : ℤ), k ≤ j → j ≤ r → |inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint
        z) - inner ℝ q (powPatchGridPoint x - powPatchGridPoint z)| ≤ 2 * C → ‖powPatchGridPoint
        (ℓ j) - powPatchGridPoint z‖ ≤ B * S ∧ inner ℝ (ccwNormal q) (powPatchGridPoint (ℓ j) -
        powPatchGridPoint z) ≤ inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint z) * inner ℝ
        (ccwNormal q) v) :
    let W : ℤ × ℤ → Pt 1 := fun (p : ℤ × ℤ) ↦ powPatchGridPoint p - powPatchGridPoint z
    let ξ : ℤ × ℤ → ℝ := fun (p : ℤ × ℤ) ↦ inner ℝ q (W p)
    let ν : Pt 1 := ccwNormal q
    let _d : ℤ × ℤ → ℝ := fun (p : ℤ × ℤ) ↦ inner ℝ ν (W p) - ξ p * inner ℝ ν v
    ∀ (_hξx : -(9 / 4) * S ≤ ξ x ∧ ξ x ≤ -(3 / 4) * S) (_hstart : ξ (ℓ k) < ξ x)
      (_hfinish : ξ x + C < ξ (ℓ r)) (_hBp : 0 < B) (_hqpos : 0 < ‖q‖) (_hq₀ : q ≠ 0)
      (_hqx : 0 ≤ WithLp.fst q) (_hqnorm : ‖q‖ ≤ 2 * WithLp.fst q) (_hqxp : 0 < WithLp.fst q)
      (_hqxc : WithLp.fst q ≤ C) (_hνy : 1 / 2 ≤ (WithLp.snd ν).ofLp 0),
    IsLeftOf ℓ x := by
  intro W ξ ν d hξx hstart hfinish hBp hqpos hq₀ hqx hqnorm hqxp hqxc hνy
  let t := ξ x + q.fst / 2
  let a (j : ℤ) : ℤ := ⌊(t - q.snd 0 * ((j : ℝ) - z.2)) / q.fst + z.1⌋
  let b := z.2 - ⌈6 * B * S⌉
  let c := x.2
  have hcoords (p : ℤ × ℤ) : ξ p =
      q.fst * ((p.1 : ℝ) - z.1) + q.snd 0 * ((p.2 : ℝ) - z.2) := by
    exact powPatch_inner_coords _ _
  have hcut (p : ℤ × ℤ) : colRight (a p.2, 0) p = if t < ξ p then 1 else 0 := by
    have he : a p.2 + 1 ≤ p.1 ↔ t < ξ p := by
      rw [show a p.2 + 1 ≤ p.1 ↔ a p.2 < p.1 by omega]
      dsimp only [a]
      rw [Int.floor_lt, hcoords]
      rw [← lt_sub_iff_add_lt, div_lt_iff₀ hqxp]
      constructor <;> intro h <;> linarith only [h]
    simp only [colRight, he]
  have hbot₁ : 6 * B * S ≤ (z.2 : ℝ) - b := by
    dsimp only [b]
    push_cast
    linarith only [Int.le_ceil (6 * B * S)]
  have hbot₂ : (z.2 : ℝ) - b ≤ 6 * B * S + 1 := by
    dsimp only [b]
    push_cast
    linarith only [Int.ceil_lt_add_one (6 * B * S)]
  have hxrow : |(x.2 : ℝ) - z.2| ≤ 5 * B * S :=
    (stripCompare_abs_snd_le_norm (W x)).trans hxB
  have hBS : 1 ≤ B * S := one_le_mul_of_one_le_of_one_le hB hS
  have hbc : b < c := by
    have hc' : (b : ℝ) < x.2 := by linarith only [(abs_le.mp hxrow).1, hbot₁, hBS]
    exact_mod_cast hc'
  have hatop : a c = x.1 := by
    have he : (t - q.snd 0 * ((x.2 : ℝ) - z.2)) / q.fst + z.1 = (x.1 : ℝ) + 1 / 2 := by
      dsimp only [t]
      rw [hcoords]
      field_simp
      ring
    dsimp only [a, c]
    rw [he, add_comm, Int.floor_add_intCast]
    norm_num
  have habot : |ξ (a (b + 1), b) - ξ x| ≤ 2 * C := by
    let u := (t - q.snd 0 * (((b + 1 : ℤ) : ℝ) - z.2)) / q.fst + z.1
    have hu : a (b + 1) = ⌊u⌋ := rfl
    have h₁ := Int.floor_le u
    have h₂ := Int.lt_floor_add_one u
    rw [← hu] at h₁ h₂
    have hue : q.fst * (u - z.1) = t - q.snd 0 * (((b + 1 : ℤ) : ℝ) - z.2) := by
      dsimp only [u]
      field_simp
      ring
    rw [hcoords]
    push_cast at hue
    have h₁' := mul_le_mul_of_nonneg_left h₁ hqx
    have h₂' := mul_le_mul_of_nonneg_left h₂.le hqx
    obtain ⟨hl, hh⟩ := abs_le.mp hqfst
    dsimp only [t] at hue
    exact abs_le.mpr ⟨by linarith only [hue, h₂', hh, hqxc, hC],
      by linarith only [hue, h₁', hl, hqxc, hC]⟩
  have hnear (p : ℤ × ℤ) (hp : b ≤ p.2 ∧ p.2 ≤ c) (hξ : |ξ p - ξ x| ≤ 2 * C) :
      ‖W p‖ ≤ 20 * B * S := by
    have hp₁ : (b : ℝ) ≤ p.2 := by exact_mod_cast hp.1
    have hp₂ : (p.2 : ℝ) ≤ x.2 := by exact_mod_cast hp.2
    have hrow' : |(p.2 : ℝ) - z.2| ≤ (7 * B) * S := abs_le.mpr
      ⟨by linarith only [hp₁, hbot₂, hBS], by linarith only [hp₂, (abs_le.mp hxrow).2, hBS]⟩
    have hξ' : |ξ p| ≤ 3 * S := abs_le.mpr
      ⟨by linarith only [(abs_le.mp hξ).1, hξx.1, hCs, hS],
        by linarith only [(abs_le.mp hξ).2, hξx.2, hCs, hS]⟩
    have hcoef : 1 ≤ (2 * B) * q.fst := by
      have hh := (div_le_iff₀ hBp).mp (hqmin.trans hqnorm)
      linarith only [hh]
    have hcol : |(p.1 : ℝ) - z.1| ≤ (13 * B) * S := by
      apply le_of_mul_le_mul_left _ hqxp
      calc
        q.fst * |(p.1 : ℝ) - z.1| = |q.fst * ((p.1 : ℝ) - z.1)| := by
          rw [abs_mul, abs_of_nonneg hqx]
        _ ≤ |ξ p| + |q.snd 0 * ((p.2 : ℝ) - z.2)| := by
          rw [show q.fst * ((p.1 : ℝ) - z.1) =
              ξ p - q.snd 0 * ((p.2 : ℝ) - z.2) by rw [hcoords]; ring]
          exact abs_sub _ _
        _ ≤ 3 * S + q.fst * ((7 * B) * S) := by
          rw [abs_mul]
          exact add_le_add hξ' (mul_le_mul hqfst hrow' (abs_nonneg _) hqx)
        _ ≤ q.fst * ((13 * B) * S) := by
          have hh := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ 3 * S by positivity)
          linarith only [hh]
    exact (side_gridPoint_dist p z).trans (by linarith only [hcol, hrow'])
  have hrows (j : ℤ) (hkj : k ≤ j) (hjr : j ≤ r) (htj : |ξ (ℓ j) - ξ x| ≤ 2 * C) :
      b < (ℓ j).2 ∧ (ℓ j).2 < c := by
    obtain ⟨hnorm, hd'⟩ := hprefix j hkj hjr htj
    have hrowj : |((ℓ j).2 : ℝ) - z.2| ≤ B * S :=
      (stripCompare_abs_snd_le_norm (W (ℓ j))).trans hnorm
    have hh (p : ℤ × ℤ) : (p.2 : ℝ) - z.2 = ξ p * v.snd 0 + d p * ν.snd 0 :=
      congrArg (fun w : Pt 1 => w.snd 0) (side_ccw_decompose q v (W p) hq₀ hv)
    have hmargin : 2 * C * B < (δ * S / 2) * ν.snd 0 := by
      have hh' := mul_le_mul_of_nonneg_left hνy (show 0 ≤ δ * S / 2 by positivity)
      linarith only [hh', hδ, mul_pos hC hBp]
    have hv' := (stripCompare_abs_snd_le_norm v).trans hvB
    have hdist : (ξ (ℓ j) - ξ x) * v.snd 0 ≤ 2 * C * B := by
      calc
        _ ≤ |(ξ (ℓ j) - ξ x) * v.snd 0| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul htj hv' (abs_nonneg _) (by positivity)
    have hjd : d (ℓ j) ≤ 0 := by dsimp only [d, ξ, ν, W]; linarith only [hd']
    have hxd : δ * S / 2 ≤ d x := hdx
    have hprod := mul_le_mul_of_nonneg_right (sub_le_sub hjd hxd)
      (show 0 ≤ ν.snd 0 by linarith only [hνy])
    constructor
    · have hlt : (b : ℝ) < (ℓ j).2 := by
        linarith only [hbot₁, (abs_le.mp hrowj).1, hBS]
      exact_mod_cast hlt
    · have hlt : ((ℓ j).2 : ℝ) < x.2 := by
        linarith only [hh (ℓ j), hh x, hprod, hdist, hmargin]
      exact_mod_cast hlt
  have hends : (a (b + 1), b) ∉ Set.range ℓ ∧ (a c, c) ∉ Set.range ℓ := by
    constructor
    · rintro ⟨j, hj⟩
      have htj : |ξ (ℓ j) - ξ x| ≤ 2 * C := hj ▸ habot
      obtain ⟨hkj, hjr⟩ := hlocal j (hnear _ (hj ▸ ⟨le_rfl, hbc.le⟩) htj) htj
      have hh := (hrows j hkj hjr htj).1
      rw [hj] at hh
      exact lt_irrefl _ hh
    · rw [hatop, show (x.1, c) = x from rfl]
      rintro ⟨j, hj⟩
      have htj : |ξ (ℓ j) - ξ x| ≤ 2 * C := by rw [hj, sub_self, abs_zero]; positivity
      obtain ⟨hkj, hjr⟩ := hlocal j (hj ▸ hxB.trans (by nlinarith only [hBS])) htj
      have hh := (hrows j hkj hjr htj).2
      rw [hj] at hh
      exact lt_irrefl _ hh
  suffices IsLeftOf ℓ (a c, c) by simpa only [hatop] using this
  refine side_isLeftOf_of_cut_crossing hℓ hfin hrow hkr hbc ?_ ?_ hends ?_
  · rw [hcut, ite_eq_right (by dsimp only [t]; linarith only [hstart, hqxp])]
  · rw [hcut, ite_eq_left (by dsimp only [t]; linarith only [hfinish, hqxc, hC])]
  intro j
  have hclose : |ξ (ℓ (j + 1)) - ξ (ℓ j)| ≤ C := by
    dsimp only [ξ, W]
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
    have hg : ‖powPatchGridPoint (ℓ (j + 1)) - powPatchGridPoint (ℓ j)‖ ≤ 1 := by
      have ha := squareLattice_adj_iff.mp (hℓ.adj j)
      apply (side_gridPoint_dist _ _).trans
      rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        simp only [h₁, h₂, Int.cast_add, Int.cast_one] <;> ring_nf <;> norm_num
    exact (abs_real_inner_le_norm q _).trans
      ((mul_le_mul_of_nonneg_left hg (norm_nonneg q)).trans (by rwa [mul_one]))
  simp only [sideCutCrossing, hcut]
  by_cases hsame : (if t < ξ (ℓ (j + 1)) then (1 : ℤ) else 0) = if t < ξ (ℓ j) then 1 else 0
  · rw [hsame, sub_self]
    split_ifs <;> rfl
  · have hcut' (s : ℝ) (hs : ξ x - C ≤ s ∧ s ≤ ξ x + 2 * C) : |s - ξ x| ≤ 2 * C :=
      abs_le.mpr ⟨by linarith only [hs.1, hC], by linarith only [hs.2]⟩
    have hclose' : |ξ (ℓ j) - ξ x| ≤ 2 * C ∧ |ξ (ℓ (j + 1)) - ξ x| ≤ 2 * C := by
      obtain ⟨hl, hu⟩ := abs_le.mp hclose
      dsimp only [t] at hsame
      split_ifs at hsame with h₁ h₂ h₂
      · exact (hsame rfl).elim
      · exact ⟨hcut' _ ⟨by linarith only [h₁, hu, hqxp], by linarith only [h₂, hqxc, hC]⟩,
          hcut' _ ⟨by linarith only [h₁, hqxp, hC], by linarith only [h₂, hu, hqxc, hC]⟩⟩
      · exact ⟨hcut' _ ⟨by linarith only [h₂, hqxp, hC], by linarith only [h₁, hl, hqxc, hC]⟩,
          hcut' _ ⟨by linarith only [h₂, hl, hqxp], by linarith only [h₁, hqxc, hC]⟩⟩
      · exact (hsame rfl).elim
    have hw : (b < (ℓ j).2 ∧ (ℓ j).2 ≤ c ∧ b < (ℓ (j + 1)).2 ∧ (ℓ (j + 1)).2 ≤ c) ↔
        k ≤ j ∧ j < r := by
      constructor
      · intro h
        have h₁ := hlocal j (hnear _ ⟨h.1.le, h.2.1⟩ hclose'.1) hclose'.1
        have h₂ := hlocal (j + 1) (hnear _ ⟨h.2.2.1.le, h.2.2.2⟩ hclose'.2) hclose'.2
        omega
      · intro h
        have h₁ := hrows j h.1 h.2.le hclose'.1
        have h₂ := hrows (j + 1) (by omega) (by omega) hclose'.2
        exact ⟨h₁.1, h₁.2.le, h₂.1, h₂.2.le⟩
    simp only [hw]

/-- The oblique crossing count when the first coordinate of the support dominates
the second. The local bounds are imposed on vertices within one edge of the cut. -/
theorem side_transversal_left {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (hfin : ColumnFinite ℓ) (hrow : ∀ a : ℤ, {j : ℤ | (ℓ j).2 = a}.Finite)
    {k r : ℤ} (hkr : k ≤ r) {z x : ℤ × ℤ} {q v : Pt 1} {B C S δ : ℝ}
    (hB : 1 ≤ B) (hC : 0 < C) (hS : 1 ≤ S) (hCs : 8 * C ≤ S)
    (hd : 0 < δ) (hδ : 16 * C * B < δ * S)
    (hqmin : 1 / B ≤ ‖q‖) (hqmax : ‖q‖ ≤ C) (hqfst : |q.snd 0| ≤ q.fst)
    (hv : inner ℝ q v = 1) (hvB : ‖v‖ ≤ B)
    (hxB : ‖powPatchGridPoint x - powPatchGridPoint z‖ ≤ 5 * B * S)
    (hξx : -(9 / 4) * S ≤ inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) ∧
      inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) ≤ -(3 / 4) * S)
    (hdx : δ * S / 2 ≤ inner ℝ (ccwNormal q) (powPatchGridPoint x - powPatchGridPoint z) -
      inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) * inner ℝ (ccwNormal q) v)
    (hstart : inner ℝ q (powPatchGridPoint (ℓ k) - powPatchGridPoint z) <
      inner ℝ q (powPatchGridPoint x - powPatchGridPoint z))
    (hfinish : inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) + C <
      inner ℝ q (powPatchGridPoint (ℓ r) - powPatchGridPoint z))
    (hlocal : ∀ j, ‖powPatchGridPoint (ℓ j) - powPatchGridPoint z‖ ≤ 20 * B * S →
      |inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint z) -
        inner ℝ q (powPatchGridPoint x - powPatchGridPoint z)| ≤ 2 * C → k ≤ j ∧ j ≤ r)
    (hprefix : ∀ j, k ≤ j → j ≤ r →
      |inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint z) -
        inner ℝ q (powPatchGridPoint x - powPatchGridPoint z)| ≤ 2 * C →
      ‖powPatchGridPoint (ℓ j) - powPatchGridPoint z‖ ≤ B * S ∧
      inner ℝ (ccwNormal q) (powPatchGridPoint (ℓ j) - powPatchGridPoint z) ≤
        inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint z) * inner ℝ (ccwNormal q) v) :
    IsLeftOf ℓ x := by
  let W (p : ℤ × ℤ) := powPatchGridPoint p - powPatchGridPoint z
  let ξ (p : ℤ × ℤ) := inner ℝ q (W p)
  let ν := ccwNormal q
  let d (p : ℤ × ℤ) := inner ℝ ν (W p) - ξ p * inner ℝ ν v
  change -(9 / 4) * S ≤ ξ x ∧ ξ x ≤ -(3 / 4) * S at hξx
  change ξ (ℓ k) < ξ x at hstart
  change ξ x + C < ξ (ℓ r) at hfinish
  have hBp : 0 < B := by linarith only [hB]
  have hqpos : 0 < ‖q‖ := (by positivity : 0 < 1 / B).trans_le hqmin
  have hq₀ := norm_pos_iff.mp hqpos
  have hqx : 0 ≤ q.fst := (abs_nonneg _).trans hqfst
  have hqnorm : ‖q‖ ≤ 2 * q.fst := by
    have hpt : q = pt2 q.fst (q.snd 0) := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · rfl
      · apply PiLp.ext
        intro i
        fin_cases i
        rfl
    calc
      ‖q‖ = ‖pt2 q.fst (q.snd 0)‖ := congrArg norm hpt
      _ ≤ |q.fst| + |q.snd 0| := pow_norm_pt2_le _ _
      _ ≤ 2 * q.fst := by rw [abs_of_nonneg hqx]; linarith only [hqfst]
  have hqxp : 0 < q.fst := by linarith only [hqnorm, hqpos]
  have hqxc : q.fst ≤ C := ((le_abs_self _).trans (stripCompare_abs_fst_le_norm q)).trans hqmax
  have hνy : 1 / 2 ≤ ν.snd 0 := by
    change 1 / 2 ≤ ‖q‖⁻¹ * q.fst
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hqpos).mpr (by linarith only [hqnorm])
  exact side_transversal_left_part1 hℓ hfin hrow hkr hB hC hS hCs hd hδ hqmin hqmax hqfst hv hvB
    hxB hdx hlocal hprefix hξx hstart hfinish hBp hqpos hq₀ hqx hqnorm hqxp hqxc hνy

private def side_turn (v : Pt 1) : Pt 1 := pt2 (-(v.snd 0)) v.fst

private theorem side_turn_gridPoint (x : ℤ × ℤ) :
    powPatchGridPoint (rot90 x) = side_turn (powPatchGridPoint x) := by
  change pt2 (↑(-x.2 : ℤ)) x.1 = pt2 (-(x.2 : ℝ)) x.1
  rw [Int.cast_neg]

private theorem side_turn_add (u v : Pt 1) : side_turn (u + v) = side_turn u + side_turn v := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change -(u.snd 0 + v.snd 0) = -u.snd 0 + -v.snd 0
    ring
  · apply PiLp.ext
    intro j
    rfl

private theorem side_turn_sub (u v : Pt 1) : side_turn (u - v) = side_turn u - side_turn v := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change -(u.snd 0 - v.snd 0) = -u.snd 0 - -v.snd 0
    ring
  · apply PiLp.ext
    intro j
    rfl

private theorem side_turn_smul (t : ℝ) (v : Pt 1) : side_turn (t • v) = t • side_turn v := by
  rw [show t • side_turn v = pt2 (t * (-v.snd 0)) (t * v.fst) from apGeom_pt2_smul ..]
  change pt2 (-(t * v.snd 0)) (t * v.fst) = _
  rw [mul_neg]

private theorem side_turn_inner (u v : Pt 1) : inner ℝ (side_turn u) (side_turn v) = inner ℝ u v :=
by
  rw [powPatch_inner_coords, powPatch_inner_coords u v]
  change (-u.snd 0) * (-v.snd 0) + u.fst * v.fst = _
  ring

private theorem side_turn_norm (v : Pt 1) : ‖side_turn v‖ = ‖v‖ := by
  have h := side_turn_inner v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem side_isLine_turn {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ) :
    IsLine squareLattice (rot90 ∘ ℓ) :=
  ⟨fun k => rot90_adj_iff.mpr (hℓ.adj k), rot90_injective.comp hℓ.injective⟩

private theorem side_finite_turn {ℓ : ℤ → ℤ × ℤ}
    (hfin : ColumnFinite ℓ) (hfin' : ∀ a : ℤ, {k : ℤ | (ℓ k).2 = a}.Finite) :
    ColumnFinite (rot90 ∘ ℓ) ∧ ∀ a : ℤ, {k : ℤ | ((rot90 ∘ ℓ) k).2 = a}.Finite := by
  refine ⟨?_, hfin⟩
  intro a
  apply (hfin' (-a)).subset
  intro k hk
  change -(ℓ k).2 = a at hk
  change (ℓ k).2 = -a
  omega

/-- Rotate the lattice so that the transversal can be indexed by grid row. -/
theorem side_transversal_left_any_direction {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (hfin : ColumnFinite ℓ) (hrow : ∀ a : ℤ, {j : ℤ | (ℓ j).2 = a}.Finite)
    {k r : ℤ} (hkr : k ≤ r) {z x : ℤ × ℤ} {q v : Pt 1} {B C S δ : ℝ}
    (hB : 1 ≤ B) (hC : 0 < C) (hS : 1 ≤ S) (hCs : 8 * C ≤ S)
    (hd : 0 < δ) (hδ : 16 * C * B < δ * S)
    (hqmin : 1 / B ≤ ‖q‖) (hqmax : ‖q‖ ≤ C)
    (hv : inner ℝ q v = 1) (hvB : ‖v‖ ≤ B)
    (hxB : ‖powPatchGridPoint x - powPatchGridPoint z‖ ≤ 5 * B * S)
    (hξx : -(9 / 4) * S ≤ inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) ∧
      inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) ≤ -(3 / 4) * S)
    (hdx : δ * S / 2 ≤ inner ℝ (ccwNormal q) (powPatchGridPoint x - powPatchGridPoint z) -
      inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) * inner ℝ (ccwNormal q) v)
    (hstart : inner ℝ q (powPatchGridPoint (ℓ k) - powPatchGridPoint z) <
      inner ℝ q (powPatchGridPoint x - powPatchGridPoint z))
    (hfinish : inner ℝ q (powPatchGridPoint x - powPatchGridPoint z) + C <
      inner ℝ q (powPatchGridPoint (ℓ r) - powPatchGridPoint z))
    (hlocal : ∀ j, ‖powPatchGridPoint (ℓ j) - powPatchGridPoint z‖ ≤ 20 * B * S →
      |inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint z) -
        inner ℝ q (powPatchGridPoint x - powPatchGridPoint z)| ≤ 2 * C → k ≤ j ∧ j ≤ r)
    (hprefix : ∀ j, k ≤ j → j ≤ r →
      |inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint z) -
        inner ℝ q (powPatchGridPoint x - powPatchGridPoint z)| ≤ 2 * C →
      ‖powPatchGridPoint (ℓ j) - powPatchGridPoint z‖ ≤ B * S ∧
      inner ℝ (ccwNormal q) (powPatchGridPoint (ℓ j) - powPatchGridPoint z) ≤
        inner ℝ q (powPatchGridPoint (ℓ j) - powPatchGridPoint z) * inner ℝ (ccwNormal q) v) :
    IsLeftOf ℓ x := by
  let step := side_turn
  let R (k : ℕ) := rot90^[k]
  let T (k : ℕ) := step^[k]
  have hnorm (k : ℕ) (u : Pt 1) : ‖T k u‖ = ‖u‖ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [show step = side_turn from rfl, side_turn_norm, ih]
  have hsub (k : ℕ) (u v : Pt 1) : T k (u - v) = T k u - T k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [ih, show step = side_turn from rfl, side_turn_sub]
  have hsmul (k : ℕ) (a : ℝ) (v : Pt 1) : T k (a • v) = a • T k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [ih, show step = side_turn from rfl, side_turn_smul]
  have hinner (k : ℕ) (u v : Pt 1) : inner ℝ (T k u) (T k v) = inner ℝ u v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply'] at ih ⊢
      rw [show step = side_turn from rfl, side_turn_inner, ih]
  have hP (k : ℕ) (u : ℤ × ℤ) : powPatchGridPoint (R k u) = T k (powPatchGridPoint u) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [R, T, Function.iterate_succ_apply'] at ih ⊢
      rw [side_turn_gridPoint, ih]
  have hLine (k : ℕ) : IsLine squareLattice (R k ∘ ℓ) ∧ ColumnFinite (R k ∘ ℓ) ∧
      ∀ a : ℤ, {i : ℤ | ((R k ∘ ℓ) i).2 = a}.Finite := by
    induction k with
    | zero => exact ⟨hℓ, hfin, hrow⟩
    | succ k ih =>
      have heq : R (k + 1) ∘ ℓ = rot90 ∘ (R k ∘ ℓ) := by
        funext i
        exact Function.iterate_succ_apply' rot90 k (ℓ i)
      rw [heq]
      exact ⟨side_isLine_turn ih.1, side_finite_turn ih.2.1 ih.2.2⟩
  have hside (k : ℕ) : IsLeftOf (R k ∘ ℓ) (R k x) → IsLeftOf ℓ x := by
    induction k with
    | zero => exact id
    | succ k ih =>
      have heq : R (k + 1) ∘ ℓ = rot90 ∘ (R k ∘ ℓ) := by
        funext i
        exact Function.iterate_succ_apply' rot90 k (ℓ i)
      rw [heq, show R (k + 1) x = rot90 (R k x) from Function.iterate_succ_apply' rot90 k x]
      exact fun h => ih ((isLeftOf_rot90_iff (hLine k).1.adj).mp h)
  have hex : ∃ k : ℕ, |(T k q).snd 0| ≤ (T k q).fst := by
    rcases le_or_gt |q.snd 0| |q.fst| with hs | hs
    · rcases le_or_gt 0 q.fst with hf | hf
      · exact ⟨0, (abs_of_nonneg hf) ▸ hs⟩
      · refine ⟨2, ?_⟩
        change |-(q.snd 0)| ≤ -(q.fst)
        rwa [abs_neg, ← abs_of_neg hf]
    · rcases le_or_gt 0 (q.snd 0) with hx | hx
      · refine ⟨3, ?_⟩
        change |-q.fst| ≤ -(-q.snd 0)
        simpa only [abs_neg, neg_neg, abs_of_nonneg hx] using hs.le
      · refine ⟨1, ?_⟩
        change |q.fst| ≤ -(q.snd 0)
        exact hs.le.trans_eq (abs_of_neg hx)
  obtain ⟨m, hm⟩ := hex
  have hor (u w : ℤ × ℤ) :
      powPatchGridPoint (R m u) - powPatchGridPoint (R m w) =
        T m (powPatchGridPoint u - powPatchGridPoint w) := by rw [hP, hP, hsub]
  have hnormal (m : ℕ) (u : Pt 1) : ccwNormal (T m u) = T m (ccwNormal u) := by
    have hc (w : Pt 1) : ccwNormal w = ‖w‖⁻¹ • side_turn w := rfl
    have hh : side_turn (T m u) = T m (side_turn u) :=
      (Function.iterate_succ_apply' step m u).symm.trans (Function.iterate_succ_apply step m u)
    rw [hc, hc, hnorm, hh, hsmul]
  apply hside m
  refine side_transversal_left (hLine m).1 (hLine m).2.1 (hLine m).2.2 hkr
    (z := R m z) (x := R m x) (q := T m q) (v := T m v)
    hB hC hS hCs hd hδ (by rwa [hnorm]) (by rwa [hnorm]) hm (by rwa [hinner])
    (by rwa [hnorm]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [hor, hnorm] using hxB
  · simpa only [hor, hinner] using hξx
  · simpa only [hor, hnormal, hinner] using hdx
  · simpa only [Function.comp_apply, hor, hinner] using hstart
  · simpa only [Function.comp_apply, hor, hinner] using hfinish
  · intro j
    simp only [Function.comp_apply, hor, hinner, hnorm]
    exact hlocal j
  · intro j
    simp only [Function.comp_apply, hor, hinner, hnormal, hnorm]
    exact hprefix j

end FPPCurvature
