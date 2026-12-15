/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Confinement of nonpositive reduced-cost crossings using the linear interval test (pl:3849). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem trial_support_columns {L : ℕ} (hL : 1 ≤ L) {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (hne : ¬π.Nil)
    {v : Vertex 1} (hv : v ∈ π.support) :
    a * L ≤ v.1 ∧ v.1 ≤ b * L := by
  obtain ⟨e, he, hv'⟩ := (π.mem_support_iff_exists_mem_edges_of_not_nil hne).mp hv
  rw [Walk.edges_eq_map_darts, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  obtain ⟨hn, ha, hb⟩ := hπ.1 d hd
  let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
  let i := layerOf L e
  have he := (inLayer_iff_mem_stripEdgeSet hL i e).mp ⟨hn, rfl⟩
  have hvb := he.1 v hv'
  exact ⟨(mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans hvb.1,
    hvb.2.trans (mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hb) (Nat.cast_nonneg _))⟩

private theorem trial_reducedCost_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y w : Vertex 1} (π : (latticeGraph 1).Walk x y) (hw : w ∈ π.support) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (π.takeUntil w hw) +
      reducedCost μ t (deriv (slopeCost μ) t) ω (π.dropUntil w hw) =
        reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  have hc := walkCost_append ω (π.takeUntil w hw) (π.dropUntil w hw)
  rw [Walk.take_spec] at hc
  simp only [reducedCost, tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  rw [hc, NNReal.coe_add]
  ring

private theorem trial_log_bound {z C M H : ℝ} (hz : 0 ≤ z) (hC : 0 < C) (hM : 0 ≤ M)
    (hH : 2 ≤ H) (hH' : H ≤ 3 * (1 + M)) :
    (z + Real.log 3 + Real.log H) ^ C ≤
      (z + 2 * Real.log 3 + 2 * C) ^ C * (1 + M) ^ (1 / 2 : ℝ) := by
  let δ : ℝ := (2 * C)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbase : 1 ≤ 1 + M := by linarith
  have hpow : 1 ≤ (1 + M) ^ δ := Real.one_le_rpow hbase hδ.le
  have hlog := Real.log_le_log (show 0 < H by linarith) hH'
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by linarith : 1 + M ≠ 0)] at hlog
  have hlog' := Real.log_le_rpow_div (show 0 ≤ 1 + M by positivity) hδ
  rw [show (1 + M) ^ δ / δ = 2 * C * (1 + M) ^ δ by
    dsimp [δ]; rw [div_inv_eq_mul, mul_comm]] at hlog'
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have he : δ * C = 1 / 2 := by dsimp [δ]; field_simp
  rw [← he, Real.rpow_mul (by positivity : 0 ≤ 1 + M), ← Real.mul_rpow (by positivity) (by
    positivity)]
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  apply Real.rpow_le_rpow (by positivity) _ hC.le
  nlinarith only [hlog, hlog', mul_nonneg (show 0 ≤ z + 2 * Real.log 3 by positivity)
    (sub_nonneg.mpr hpow)]

/-- The linear test confines a nonpositive reduced-cost crossing whose endpoints are within one
unit of the reference line, provided the width scale is at least one. -/
theorem trial_exists_confinement {c C z : ℝ} (hc : 0 < c) (hC : 0 < C) (hz : 0 ≤ z) :
    ∃ B : ℝ, 0 < B ∧ ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ), 1 ≤ L →
      ∀ (a b : ℤ), a < b → ∀ u ε : ℝ, ∀ ω : Config 1,
      IntervalTests μ t h L a b c u ε C z ω →
      0 < scaleR μ ((b - a) * L) t → 1 ≤ scaleW μ ((b - a) * L) t →
      ∀ y w : ℤ, ∀ π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w),
      IsLayeredWalk L a b π → |lineOffset t h (cutSite L a y)| ≤ 1 →
      |lineOffset t h (cutSite L b w)| ≤ 1 →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ 0 →
      ∀ v ∈ π.support, |lineOffset t h v| ≤ B * scaleW μ ((b - a) * L) t := by
  let E := (z + 2 * Real.log 3 + 2 * C) ^ C
  let K := 1 + 2 * C * E / c
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨1 + K ^ 2, by positivity, ?_⟩
  intro μ t h L hL a b hab u ε ω hTest hQ hW y w π hπ hx hy hcost v hv
  let l : ℝ := (b - a) * L
  let Q := scaleR μ l t
  let W := scaleW μ l t
  let f := lineOffset t h
  let x := cutSite L a y
  let y' := cutSite L b w
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hab₁ : (1 : ℝ) ≤ b - a := by
    exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)
  have hLl : (L : ℝ) ≤ l := by
    dsimp [l]
    calc
      (L : ℝ) = 1 * L := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hab₁ hL₀.le
  have hl := hL₀.trans_le hLl
  have hface : (a : ℝ) * L + l = b * L := by dsimp [l]; ring
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hQ₀ : 0 < Q := hQ
  have hWQ : W = Q ^ 2 := rfl
  have hn : ¬π.Nil := by
    intro hn
    have he : a * (L : ℤ) = b * L := congrArg Prod.fst hn.eq
    exact (ne_of_lt (mul_lt_mul_of_pos_right hab (by exact_mod_cast hL₀ : 0 < (L : ℤ)))) he
  let M := |f v| / W
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) hW₀.le
  have hMW : M * W = |f v| := div_mul_cancel₀ _ hW₀.ne'
  have hlin {p q : Vertex 1} (σ : (latticeGraph 1).Walk p q)
      (hσ : IsLayeredWalk L a b σ) (hsub : σ.support ⊆ π.support) :
      c * |lineOffset t 0 (q - p)| / Q - testError μ t h C z l l p q ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω σ := by
    have hh := hTest.1 l ((a : ℝ) * L) hLl le_rfl hface.le p q σ hσ
      (fun r hr => by
        obtain ⟨hlo, hhi⟩ := trial_support_columns hL π hπ hn (hsub hr)
        exact ⟨by exact_mod_cast hlo, by rw [hface]; exact_mod_cast hhi⟩)
    exact hh
  have hErr {p q : Vertex 1} (hpq : |f p| + |f q| ≤ 1 + |f v|) :
      testError μ t h C z l l p q ≤ C * E * (1 + M) ^ (1 / 2 : ℝ) * Q := by
    have hlo : 2 ≤ profileH μ t h l p q :=
      le_add_of_nonneg_right (div_nonneg (by positivity) hW₀.le)
    have hhi : profileH μ t h l p q ≤ 3 * (1 + M) := by
      have hh := div_le_div_of_nonneg_right hpq hW₀.le
      rw [add_div 1] at hh
      have hi : 1 / W ≤ 1 := (div_le_one hW₀).mpr hW
      change 2 + (|f p| + |f q|) / W ≤ _
      linarith only [hh, hi, hM, show |f v| / W = M from rfl]
    unfold testError
    rw [div_self hl.ne']
    norm_num only
    have he := trial_log_bound hz hC hM hlo hhi
    calc
      _ ≤ C * (E * (1 + M) ^ (1 / 2 : ℝ)) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) hQ₀.le
      _ = _ := by ring
  have hA := hlin _ (hπ.takeUntil hv) (π.support_takeUntil_subset_support hv)
  have hB := hlin _ (hπ.dropUntil hv) (π.support_dropUntil_subset_support hv)
  have hEA := hErr (p := x) (q := v) (by linarith only [show |f x| ≤ 1 from hx])
  have hEB := hErr (p := v) (q := y') (by linarith only [show |f y'| ≤ 1 from hy])
  have hd : |f v| - W ≤ |lineOffset t 0 (v - x)| := by
    rw [← lineOffset_sub]
    linarith only [abs_sub_abs_le_abs_sub (f v) (f x), show |f x| ≤ 1 from hx, show 1 ≤ W from hW]
  have hD := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le) hQ₀.le
  have hN : 0 ≤ c * |lineOffset t 0 (y' - v)| / Q := by positivity
  have htotal := trial_reducedCost_split μ t ω π hv
  have hineq : c * (|f v| - W) / Q ≤ 2 * (C * E * (1 + M) ^ (1 / 2 : ℝ) * Q) := by
    linarith only [hA, hB, hEA, hEB, hD, hN, htotal, hcost]
  rw [← hMW, ← sub_one_mul, hWQ] at hineq
  rw [show c * ((M - 1) * Q ^ 2) / Q = c * (M - 1) * Q by field_simp] at hineq
  have hnorm := (mul_le_mul_iff_left₀ hQ₀).mp (show c * (M - 1) * Q ≤
    (2 * C * E * (1 + M) ^ (1 / 2 : ℝ)) * Q by linarith only [hineq])
  let s := Real.sqrt (1 + M)
  have hsEq : s ^ 2 = 1 + M := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hle : M - 1 ≤ (2 * C * E / c) * s := by
    rw [show (2 * C * E / c) * s = (2 * C * E * s) / c by ring]
    apply (le_div_iff₀ hc).mpr
    rw [show s = (1 + M) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
    linarith only [hnorm]
  have hlinear : M ≤ K * s := by dsimp [K]; nlinarith only [hle, hs1]
  have hsq := pow_le_pow_left₀ hM hlinear 2
  rw [mul_pow, hsEq] at hsq
  have hbound : M ≤ 1 + K ^ 2 := by
    by_contra! h
    nlinarith only [hsq, mul_pos (sub_pos.mpr h) (show 0 < 1 + M by positivity)]
  rw [← hMW]
  exact mul_le_mul_of_nonneg_right hbound hW₀.le

end FPPCurvature
