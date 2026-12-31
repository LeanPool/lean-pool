/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Face
import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Uniform forwardness of approximate supporting directions near the terminal face (pl:1479). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice Set

private theorem side_pt2_ext {u v : Pt 1} (h₁ : u.fst = v.fst)
    (h₂ : u.snd 0 = v.snd 0) : u = v := by
  apply WithLp.ofLp_injective
  apply Prod.ext h₁
  apply PiLp.ext
  intro i
  fin_cases i
  exact h₂

private theorem side_norm_reflect_fst (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (a b : ℝ) :
    μ.val (pt2 (-a) b) = μ.val (pt2 a b) := by
  have he : pt2 (-a) (-b) = -pt2 a b := side_pt2_ext rfl rfl
  rw [hrefl (-a) b, he, map_neg_eq_map]

private theorem side_fst_pos_of_exact_support (μ : PtNorm 1)
    (hdiff : ∀ v : Pt 1, v ≠ 0 → DifferentiableAt ℝ (fun v => μ.val v) v)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) {q v : Pt 1}
    (hq : 0 < q.fst) (hs : ∀ w : Pt 1, inner ℝ q w ≤ μ.val w)
    (he : inner ℝ q v = 1) (hv : μ.val v = 1) : 0 < v.fst := by
  by_contra! h
  have hre : pt2 v.fst (v.snd 0) = v := side_pt2_ext rfl rfl
  have href := hs (pt2 (-v.fst) (v.snd 0))
  rw [side_norm_reflect_fst μ hrefl, hre, hv, powPatch_inner_coords] at href
  rw [powPatch_inner_coords] at he
  change q.fst * (-v.fst) + q.snd 0 * v.snd 0 ≤ 1 at href
  have hv₀ : v.fst = 0 := by
    by_contra hne
    have hh := mul_neg_of_pos_of_neg hq (lt_of_le_of_ne h hne)
    linarith only [href, he, hh]
  let e := pt2 1 0
  let f (t : ℝ) := μ.val (v + t • e)
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hv
    norm_num at hv
  have hchart : HasDerivAt (fun t : ℝ => v + t • e) e 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v)
  have hd : HasDerivAt f (fderiv ℝ (fun v => μ.val v) v e) 0 := by
    have H := (hdiff v hvne).hasFDerivAt
    have H' : HasFDerivAt (fun v => μ.val v) (fderiv ℝ (fun v => μ.val v) v) (v + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using H
    exact H'.comp_hasDerivAt 0 hchart
  have hfneg (t : ℝ) : f (-t) = f t := by
    have hpt (s : ℝ) : v + s • e = pt2 s (v.snd 0) := by
      apply side_pt2_ext
      · change v.fst + s * 1 = s
        rw [hv₀, mul_one, zero_add]
      · change v.snd 0 + s * 0 = v.snd 0
        ring
    simp only [f, hpt, side_norm_reflect_fst μ hrefl]
  have hdn : HasDerivAt f (fderiv ℝ (fun v => μ.val v) v e) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hd
  have hdneg := hdn.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hdneg' : HasDerivAt f (-fderiv ℝ (fun v => μ.val v) v e) 0 := by
    simpa only [Function.comp_def, neg_zero, mul_neg, mul_one, hfneg] using hdneg
  have hd₀ : fderiv ℝ (fun v => μ.val v) v e = 0 := by
    have hc := hd.unique hdneg'
    linarith only [hc]
  have hmin : IsMinOn (fun t : ℝ => f t - t * q.fst) univ 0 := by
    intro t _
    have ht := hs (v + t • e)
    rw [inner_add_right, real_inner_smul_right, powPatch_inner_coords q v, he,
      powPatch_inner_coords q e] at ht
    change 1 + t * (q.fst * 1 + q.snd 0 * 0) ≤ f t at ht
    have hzero : f 0 = 1 := by simpa only [f, zero_smul, add_zero] using hv
    change f 0 - 0 * q.fst ≤ f t - t * q.fst
    rw [hzero, zero_mul, sub_zero]
    linarith only [ht]
  have hz := (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero
    (hd.sub ((hasDerivAt_id (0 : ℝ)).mul_const q.fst))
  rw [hd₀, one_mul, zero_sub, neg_eq_zero] at hz
  exact hq.ne' hz

/-- Domination and approximate equality force a uniform horizontal margin whenever the
support has positive horizontal component. -/
theorem side_exists_fst_pos_of_approximate_support (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) {β : ℝ} (hβ : 0 < β) :
    ∃ b θ₀ : ℝ, 0 < b ∧ 0 < θ₀ ∧ ∀ {q v : Pt 1} {θ : ℝ}, β ≤ q.fst → ‖q‖ ≤ 1 / β →
      (∀ w : Pt 1, inner ℝ q w ≤ μ.val w) → inner ℝ q v = 1 → μ.val v ≤ 1 + 2 * θ →
      θ ≤ θ₀ → b ≤ v.fst := by
  obtain ⟨lo, _, hlo, _, hμ⟩ := PtNorm.exists_bounds μ
  let H : Set (Pt 1 × Pt 1) :=
    {p | β ≤ p.1.fst ∧ ‖p.1‖ ≤ 1 / β ∧ ‖p.2‖ ≤ 2 / lo ∧
      (∀ w : Pt 1, inner ℝ p.1 w ≤ μ.val w) ∧ inner ℝ p.1 p.2 = 1}
  have hfst : Continuous (fun p : Pt 1 × Pt 1 => p.1.fst) :=
    (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp continuous_fst
  have hsnd : Continuous (fun p : Pt 1 × Pt 1 => p.2.fst) :=
    (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp continuous_snd
  have hsupport : IsClosed {p : Pt 1 × Pt 1 | ∀ w : Pt 1, inner ℝ p.1 w ≤ μ.val w} := by
    rw [show {p : Pt 1 × Pt 1 | ∀ w : Pt 1, inner ℝ p.1 w ≤ μ.val w} =
      ⋂ w : Pt 1, {p : Pt 1 × Pt 1 | inner ℝ p.1 w ≤ μ.val w} by ext p; simp]
    exact isClosed_iInter fun w =>
      isClosed_le (continuous_fst.inner continuous_const) continuous_const
  have hclosed : IsClosed H := (isClosed_le continuous_const hfst).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter
        (hsupport.inter (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))))
  have hcompact : IsCompact H := Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_closedBall (x := (0 : Pt 1 × Pt 1)) (r := max (1 / β) (2 / lo))).subset
      fun p hp => mem_closedBall_zero_iff.mpr (max_le
        (hp.2.1.trans (le_max_left _ _)) (hp.2.2.1.trans (le_max_right _ _))))
  let g (p : Pt 1 × Pt 1) := max p.2.fst (μ.val p.2 - 1)
  have hg : Continuous g := hsnd.max (((side_continuous_norm μ).comp continuous_snd).sub
  continuous_const)
  have hpos (p : Pt 1 × Pt 1) (hp : p ∈ H) : 0 < g p := by
    obtain ⟨hp₁, _, _, hsup, heq⟩ := hp
    have hge := hsup p.2
    rw [heq] at hge
    rcases hge.eq_or_lt with he | hlt
    · exact (side_fst_pos_of_exact_support μ hC1.1 hrefl (hβ.trans_le hp₁) hsup heq
    he.symm).trans_le
        (le_max_left _ _)
    · exact (sub_pos.mpr hlt).trans_le (le_max_right _ _)
  have hmem {q v : Pt 1} {θ : ℝ} (hq : β ≤ q.fst) (hqb : ‖q‖ ≤ 1 / β)
      (hs : ∀ w : Pt 1, inner ℝ q w ≤ μ.val w) (he : inner ℝ q v = 1)
      (hv : μ.val v ≤ 1 + 2 * θ) (ht : θ ≤ 1 / 2) : (q, v) ∈ H := by
    refine ⟨hq, hqb, (le_div_iff₀ hlo).mpr ?_, hs, he⟩
    rw [mul_comm]
    exact (hμ v).1.trans (hv.trans (by linarith only [ht]))
  by_cases hn : H.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hn hg.continuousOn
    let b := g p
    have hb : 0 < b := hpos p hp
    refine ⟨b, min (1 / 2) (b / 4), hb, lt_min (by norm_num) (by positivity), ?_⟩
    intro q v θ hq hqb hs he hv ht
    have h := hmin (hmem hq hqb hs he hv (ht.trans (min_le_left _ _)))
    change b ≤ max v.fst (μ.val v - 1) at h
    have ht' := ht.trans (min_le_right (1 / 2) (b / 4))
    exact (le_max_iff.mp h).resolve_right (by linarith only [hb, ht', hv])
  · refine ⟨1, 1 / 2, one_pos, by norm_num, ?_⟩
    intro q v θ hq hqb hs he hv ht
    exact (hn ⟨(q, v), hmem hq hqb hs he hv ht⟩).elim

end FPPCurvature
