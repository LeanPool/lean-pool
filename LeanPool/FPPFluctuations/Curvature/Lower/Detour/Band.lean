/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Face
import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! The staircase and its unit neighborhood lie in the detour band (pl:1519–1520). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

private theorem detour_ccw_decompose (q v W : Pt 1) (hq : q ≠ 0) (hv : inner ℝ q v = 1) :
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

/-- Physical errors of at most three units fit within the transverse and longitudinal margins. -/
theorem detour_mem_band_of_close {z x : Vertex 1} {q v : Pt 1} {S δ B C s : ℝ}
    (hq : q ≠ 0) (hv : inner ℝ q v = 1) (hS : 0 < S)
    (hqC : ‖q‖ ≤ C) (hvB : ‖v‖ ≤ B)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hSbig : 12 * C ≤ S) (hδbig : 6 + 6 * C * B ≤ δ * S)
    (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hx : ‖point x - (point z + (δ * S) • ccwNormal q - (s * S) • v)‖ ≤ 3) :
    x ∈ detourBand z q v S δ := by
  let e := point x - (point z + (δ * S) • ccwNormal q - (s * S) • v)
  let α := inner ℝ q e
  let ξ := inner ℝ (ccwNormal q) e - α * inner ℝ (ccwNormal q) v
  have he : ‖e‖ ≤ 3 := hx
  have hα : |α| ≤ 3 * C := by
    exact (abs_real_inner_le_norm q e).trans
      ((mul_le_mul hqC he (norm_nonneg _) hC).trans_eq (mul_comm C 3))
  have hinner : |inner ℝ (ccwNormal q) v| ≤ B := by
    simpa only [side_norm_ccwNormal hq, one_mul] using
      (abs_real_inner_le_norm (ccwNormal q) v).trans
        (mul_le_mul_of_nonneg_left hvB (norm_nonneg _))
  have hξ : |ξ| ≤ 3 + 3 * C * B := by
    dsimp only [ξ]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa only [side_norm_ccwNormal hq, one_mul] using
        (abs_real_inner_le_norm (ccwNormal q) e).trans
          (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    · rw [abs_mul]
      exact mul_le_mul hα hinner (abs_nonneg _) (by positivity)
  have hα' : |α / S| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hS]
    apply (div_le_iff₀ hS).mpr
    linarith only [hα, hSbig]
  have hξ' : |ξ / S| ≤ δ / 2 := by
    rw [abs_div, abs_of_pos hS]
    apply (div_le_iff₀ hS).mpr
    linarith only [hξ, hδbig]
  refine ⟨s - α / S, δ + ξ / S, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hs, (abs_le.mp hα').2]
  · linarith only [hs', (abs_le.mp hα').1]
  · linarith only [(abs_le.mp hξ').1]
  · linarith only [hδ, (abs_le.mp hξ').2]
  have hd : e = α • v + ξ • ccwNormal q := detour_ccw_decompose q v e hq hv
  have heq : point x - point z = e + (δ * S) • ccwNormal q - (s * S) • v := by
    dsimp only [e]
    abel
  rw [heq, hd, smul_add, smul_neg, smul_smul, smul_smul]
  have hαS : S * (s - α / S) = s * S - α := by field_simp
  have hξS : S * (δ + ξ / S) = δ * S + ξ := by field_simp
  rw [hαS, hξS]
  module

/-- A unit neighborhood in the strip excludes edges on a face. -/
theorem detour_strip_of_band_margin {n : ℕ} {u w : Vertex 1}
    (p : (latticeGraph 1).Walk u w)
    (h : ∀ x ∈ p.support, ∀ y : Vertex 1, ‖point y - point x‖ ≤ 1 → InStrip 0 n y) :
    IsStripWalk 0 n p := by
  have hinterior (x : Vertex 1) (hx : x ∈ p.support) : 0 < x.1 ∧ x.1 < n := by
    let xl := vtx (x.1 - 1) (x.2 0)
    let xr := vtx (x.1 + 1) (x.2 0)
    have hl : (latticeGraph 1).Adj xl x := by
      rw [latticeGraph_adj_iff]
      change |x.1 - 1 - x.1| + |x.2 0 - x.2 0| = 1
      rw [show x.1 - 1 - x.1 = -1 by omega, sub_self]
      norm_num
    have hr : (latticeGraph 1).Adj xr x := by
      rw [latticeGraph_adj_iff]
      change |x.1 + 1 - x.1| + |x.2 0 - x.2 0| = 1
      rw [show x.1 + 1 - x.1 = 1 by omega, sub_self]
      norm_num
    have hh := (h x hx xl (norm_point_sub_point_of_adj hl).le).1
    have hh' := (h x hx xr (norm_point_sub_point_of_adj hr).le).2
    change 0 ≤ x.1 - 1 at hh
    change x.1 + 1 ≤ n at hh'
    omega
  intro d hd
  have h₁ := hinterior d.fst (p.dart_fst_mem_support_of_mem_darts hd)
  have h₂ := hinterior d.snd (p.dart_snd_mem_support_of_mem_darts hd)
  refine ⟨fun x hx => (Sym2.mem_iff.mp hx).elim (fun e => e ▸ ⟨h₁.1.le, h₁.2.le⟩)
    (fun e => e ▸ ⟨h₂.1.le, h₂.2.le⟩), ?_⟩
  rintro ⟨k, hk, hface⟩
  have he := hface _ (Sym2.mem_mk_left _ _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  omega

end FPPCurvature
