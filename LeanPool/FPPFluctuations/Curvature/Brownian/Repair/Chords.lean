/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.RegCancel.Prefix
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Slope control and deterministic layer repair along a minimizing walk (pl:3071). -/

public section

open scoped NNReal ENNReal
open Set CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

namespace FPPCurvature

private theorem repair_remainder_le (μ : PtNorm 1) {t b u v : ℝ}
    (hb : ∀ s, slopeCost μ t + b * (s - t) ≤ slopeCost μ s)
    (huv : u ∈ segment ℝ t v) :
    slopeCost μ u - (slopeCost μ t + b * (u - t)) ≤
      slopeCost μ v - (slopeCost μ t + b * (v - t)) := by
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := huv
  simp only [smul_eq_mul]
  have h := (slopeCost_convexOn μ).2 (mem_univ t) (mem_univ v) ha hc hac
  simp only [smul_eq_mul] at h
  have he : a * t + c * v - t = c * (v - t) := by
    linear_combination t * hac
  rw [he]
  have hc' : c ≤ 1 := by linarith only [ha, hac]
  have hg := mul_le_of_le_one_left (sub_nonneg.mpr (hb v)) hc'
  have hsum := congrArg (fun z : ℝ => slopeCost μ t * z) hac
  nlinarith only [h, hg, hsum]

private theorem repair_slope_gap (μ : PtNorm 1) (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t b : ℝ, |t| ≤ 2 →
      (∀ s, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) →
      ∀ s, 3 ≤ |s| → δ ≤ slopeCost μ s - (slopeCost μ t + b * (s - t)) := by
  obtain ⟨δ, hδ, hmin⟩ := exists_le_secondDiff_of_strictConvex μ hS (5 / 2) (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun t b ht hb s hs => ?_⟩
  let g (u : ℝ) := slopeCost μ u - (slopeCost μ t + b * (u - t))
  have hg (u : ℝ) : 0 ≤ g u := sub_nonneg.mpr (hb u)
  have ht' := abs_le.mp ht
  have hplus : δ ≤ (g 3 + g 2) / 2 - g (5 / 2) := by
    have h := hmin (5 / 2) (by norm_num)
    norm_num [secondDiff] at h
    dsimp [g]
    linarith only [h]
  have hminus : δ ≤ (g (-2) + g (-3)) / 2 - g (-5 / 2) := by
    have h := hmin (-5 / 2) (by norm_num)
    norm_num [secondDiff] at h
    dsimp [g]
    linarith only [h]
  change δ ≤ g s
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    have h₂ : g 2 ≤ g 3 := repair_remainder_le μ hb (by
      rw [segment_eq_Icc (by linarith only [ht'.2])]
      exact ⟨ht'.2, by norm_num⟩)
    have h₃ : g 3 ≤ g s := repair_remainder_le μ hb (by
      rw [segment_eq_Icc (by linarith only [hs, ht'.2])]
      exact ⟨by linarith only [ht'.2], hs⟩)
    linarith only [hplus, h₂, h₃, hg (5 / 2)]
  · rw [abs_of_nonpos h] at hs
    have h₂ : g (-2) ≤ g (-3) := repair_remainder_le μ hb (by
      rw [segment_symm, segment_eq_Icc (by linarith only [ht'.1])]
      exact ⟨by norm_num, ht'.1⟩)
    have h₃ : g (-3) ≤ g s := repair_remainder_le μ hb (by
      rw [segment_symm, segment_eq_Icc (by linarith only [hs, ht'.1])]
      exact ⟨by linarith only [hs], by linarith only [ht'.1]⟩)
    linarith only [hminus, h₂, h₃, hg (-5 / 2)]

private theorem repair_norm_chord (μ : PtNorm 1) (a a' y w : ℤ)
    (hd : 0 < (a' : ℝ) - a) :
    μ.val (point (vtx a' w) - point (vtx a y)) =
      ((a' : ℝ) - a) * slopeCost μ (((w : ℝ) - y) / ((a' : ℝ) - a)) := by
  rw [powTree_point_vtx_sub]
  generalize (a' : ℝ) - a = d at hd ⊢
  generalize (w : ℝ) - y = z
  have he : pt2 d z = d • pt2 1 (z / d) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change d = d * 1
      rw [mul_one]
    · apply PiLp.ext
      intro q
      change z = d * (z / d)
      rw [mul_div_cancel₀ _ hd.ne']
  rw [he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hd]
  rfl

private theorem repair_cut_exists {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (a : ℤ)
    (hx : x.1 ≤ a) (hy : a ≤ y.1) :
    ∃ z : ℤ, vtx a z ∈ p.support := by
  have hsite (u : Vertex 1) (hu : a = u.1) : vtx a (u.2 0) = u :=
    Prod.ext hu (funext fun q => congrArg u.2 (Subsingleton.elim 0 q))
  induction p with
  | @nil u =>
    exact ⟨u.2 0, (hsite u (le_antisymm hy hx)).symm ▸ Walk.start_mem_support _⟩
  | @cons u v y h p ih =>
    by_cases hu : u.1 = a
    · exact ⟨u.2 0, (hsite u hu.symm).symm ▸ Walk.start_mem_support (p.cons h)⟩
    · have hv : v.1 ≤ u.1 + 1 := by
        rcases latticeGraph_adj.mp h with rfl | rfl | ⟨_, rfl | rfl⟩ <;>
          simp only [Prod.fst_add, Prod.fst_sub, add_zero, sub_zero] <;> omega
      obtain ⟨z, hz⟩ := ih (by omega) hy
      exact ⟨z, p.support_subset_support_cons h hz⟩

private theorem repair_cast_cut_gap (L : ℕ) (i j : ℤ) :
    ((j * (L : ℤ) : ℤ) : ℝ) - ((i * (L : ℤ) : ℤ) : ℝ) = ((j - i : ℤ) : ℝ) * L := by
  push_cast
  ring

/-- On the free-cost tests, each width-L subchord of a geodesic between the cuts
has slope at most three. The repaired strips can then be concatenated. -/
theorem exists_layeredTime_repair_bound (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L : ℕ} (_hL : 2 ≤ L) {i j y w : ℤ} (_hij : i < j)
      (_hs : |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * L))
      (ω : Config 1)
      (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w))
      (_hp : walkCost ω p = passageTime ω (cutSite L i y) (cutSite L j w))
      (E : ℝ) (_hE : 4 * E < δ * L) (v : ℝ≥0∞)
      (_htest : ∀ x ∈ p.support, ∀ z ∈ p.support,
        |(passageTime ω x z : ℝ) - μ.val (point z - point x)| ≤ E)
      (_hstrip : ∀ x ∈ p.support, ∀ z ∈ p.support,
        x.1 + (L : ℤ) = z.1 → |((z.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * L →
        stripTime x.1 z.1 ω x z ≤ (passageTime ω x z : ℝ≥0∞) + v),
      layeredTime L i j ω y w ≤ (passageTime ω (cutSite L i y) (cutSite L j w) : ℝ≥0∞) +
        ((j - i).toNat : ℝ≥0∞) * v := by
  obtain ⟨δ, hδ, hgap⟩ := repair_slope_gap μ hS
  refine ⟨δ, hδ, ?_⟩
  intro L hL i j y w hij hs ω p hp E hE v htest hstrip
  have hL₁ : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let d : ℝ := ((j - i : ℤ) : ℝ) * L
  have hd : 0 < d := mul_pos (by exact_mod_cast sub_pos.mpr hij) hLpos
  let t : ℝ := ((w - y : ℤ) : ℝ) / d
  have ht : |t| ≤ 2 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hs
  obtain ⟨b, hb⟩ := reg_exists_supporting_slope μ t
  let S := regLinear μ t b
  let x := cutSite L i y
  let z := cutSite L j w
  have hsupport (c c' a a' : ℤ) : S (cutSite L c a) (cutSite L c' a') ≤
      μ.val (point (cutSite L c' a') - point (cutSite L c a)) :=
    regLinear_le_timeConstant μ t b hb _ _ _ _
  have hfull : μ.val (point z - point x) = S x z := by
    change μ.val (point (vtx (j * L) w) - point (vtx (i * L) y)) = _
    rw [repair_norm_chord μ _ _ _ _ (by rw [repair_cast_cut_gap]; exact hd)]
    change _ = regLinear μ t b (vtx (i * L) y) (vtx (j * L) w)
    rw [regLinear_vtx, repair_cast_cut_gap, ← Int.cast_sub]
    change d * slopeCost μ t = (slopeCost μ t - b * t) * d + b * (↑(w - y) : ℝ)
    have he : t * d = (↑(w - y) : ℝ) := div_mul_cancel₀ _ hd.ne'
    linear_combination b * he
  have hpiece {c a a' : ℤ}
      (l : (latticeGraph 1).Walk x (cutSite L c a))
      (q : (latticeGraph 1).Walk (cutSite L c a) (cutSite L (c + 1) a'))
      (r : (latticeGraph 1).Walk (cutSite L (c + 1) a') z)
      (he : (l.append q).append r = p) :
      layeredTime L c (c + 1) ω a a' ≤ (walkCost ω q : ℝ≥0∞) + v := by
    let u := cutSite L c a
    let u' := cutSite L (c + 1) a'
    have hu : u ∈ p.support := he ▸
      (l.append q).support_subset_support_append_left r
        (l.support_subset_support_append_left q (l.end_mem_support))
    have hu' : u' ∈ p.support := he ▸
      (l.append q).support_subset_support_append_left r ((l.append q).end_mem_support)
    have hc := congrArg (walkCost ω) he
    rw [hp, walkCost_append, walkCost_append] at hc
    have hcost : (walkCost ω l : ℝ) + walkCost ω q + walkCost ω r = passageTime ω x z := by
      exact_mod_cast hc
    have hnorm {u₁ u₂ : Vertex 1} (q' : (latticeGraph 1).Walk u₁ u₂)
        (h₁ : u₁ ∈ p.support) (h₂ : u₂ ∈ p.support) :
        μ.val (point u₂ - point u₁) ≤ (walkCost ω q' : ℝ) + E := by
      have h := (abs_le.mp (htest _ h₁ _ h₂)).1
      have hc' : (passageTime ω u₁ u₂ : ℝ) ≤ walkCost ω q' := by
        exact_mod_cast passageTime_le_walkCost ω q'
      linarith only [h, hc']
    have h₁ := (hsupport i c y a).trans (hnorm l p.start_mem_support hu)
    have h₂ := hnorm q hu hu'
    have h₃ := (hsupport (c + 1) j a' w).trans (hnorm r hu' p.end_mem_support)
    have h₄ := (abs_le.mp (htest x p.start_mem_support z p.end_mem_support)).2
    have hsum : S x u + S u u' + S u' z = S x z := by
      dsimp only [S]
      rw [regCancel_linear_add μ t b x u u', regCancel_linear_add μ t b x u' z]
    have hdef : μ.val (point u' - point u) - S u u' ≤ 4 * E := by
      linarith only [h₁, h₂, h₃, h₄, hfull, hsum, hcost]
    have hwidth : u.1 + (L : ℤ) = u'.1 := by
      change c * (L : ℤ) + L = (c + 1) * L
      ring
    have hwidthR : (((c + 1) * (L : ℤ) : ℤ) : ℝ) - ((c * (L : ℤ) : ℤ) : ℝ) = (L : ℝ) := by
      push_cast
      ring
    have hslope : |((a' - a : ℤ) : ℝ)| ≤ 3 * L := by
      by_contra! hbad
      let s : ℝ := ((a' - a : ℤ) : ℝ) / L
      have hs' : 3 ≤ |s| := by
        rw [abs_div, abs_of_pos hLpos, le_div_iff₀ hLpos]
        exact hbad.le
      have heq : μ.val (point u' - point u) - S u u' =
          (L : ℝ) * (slopeCost μ s - (slopeCost μ t + b * (s - t))) := by
        change μ.val (point (vtx ((c + 1) * L) a') - point (vtx (c * L) a)) -
          regLinear μ t b (vtx (c * L) a) (vtx ((c + 1) * L) a') = _
        rw [repair_norm_chord μ _ _ _ _ (by rw [hwidthR]; exact hLpos), regLinear_vtx,
          hwidthR, ← Int.cast_sub]
        change (L : ℝ) * slopeCost μ s - ((slopeCost μ t - b * t) * L + b * ↑(a' - a)) = _
        have he : s * L = (↑(a' - a) : ℝ) := div_mul_cancel₀ _ hLpos.ne'
        linear_combination b * he
      rw [heq] at hdef
      have hh := mul_le_mul_of_nonneg_left (hgap t b ht hb s hs') hLpos.le
      linarith only [hh, hdef, hE]
    rw [layeredTime_succ hL₁]
    exact (hstrip u hu u' hu' hwidth hslope).trans
      (add_le_add_left (ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω q)) v)
  have hrun (n : ℕ) (hn : 0 < n) :
      ∀ (c a : ℤ), j = c + n →
      ∀ (l : (latticeGraph 1).Walk x (cutSite L c a))
        (r : (latticeGraph 1).Walk (cutSite L c a) z), l.append r = p →
        layeredTime L c j ω a w ≤ (walkCost ω r : ℝ≥0∞) + (n : ℝ≥0∞) * v := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro c a hc l r hr
      by_cases hn' : 0 < n
      · have hc' : c + 1 < j := by omega
        have hLz : (0 : ℤ) ≤ L := by omega
        obtain ⟨a', ha'⟩ := repair_cut_exists r ((c + 1) * L)
          (mul_le_mul_of_nonneg_right (by omega : c ≤ c + 1) hLz)
          (mul_le_mul_of_nonneg_right hc'.le hLz)
        let q : (latticeGraph 1).Walk (cutSite L c a) (cutSite L (c + 1) a') :=
          r.takeUntil _ ha'
        let r' : (latticeGraph 1).Walk (cutSite L (c + 1) a') z := r.dropUntil _ ha'
        have hqr : q.append r' = r := r.take_spec ha'
        have hlqr : (l.append q).append r' = p := by rw [← Walk.append_assoc, hqr, hr]
        have hq := hpiece l q r' hlqr
        have htail := ih hn' (c + 1) a' (by omega) (l.append q) r' hlqr
        rw [layeredTime_eq_iInf_add hL₁ (lt_add_one c) hc']
        refine (iInf_le _ a').trans ((add_le_add hq htail).trans_eq ?_)
        rw [← hqr, walkCost_append, ENNReal.coe_add]
        simp only [Nat.cast_succ, add_mul, one_mul]
        ac_rfl
      · have hc' : j = c + 1 := by omega
        have h : layeredTime L c j ω a w ≤ (walkCost ω r : ℝ≥0∞) + v := by
          -- Transport the final segment to its successor cut.
          cases hc'
          exact hpiece l r Walk.nil (by simpa only [Walk.append_nil] using hr)
        simpa only [show n = 0 by omega, Nat.zero_add, Nat.cast_one, one_mul] using h
  have hn : 0 < (j - i).toNat := by omega
  rw [← hp]
  exact hrun _ hn i y (by omega) Walk.nil p (Walk.nil_append p)

end FPPCurvature
