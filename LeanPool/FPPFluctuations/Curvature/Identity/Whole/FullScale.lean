/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Errors
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Full-scale confinement from the linear interval test. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At the full length, the normalized error grows at most as the square root of the
largest normalized endpoint offset. -/
theorem whole_full_error_bound {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : PtNorm 1) (t h l z : ℝ) (x y : Vertex 1) (M : ℝ),
      0 < l → 0 ≤ z → 0 ≤ M →
      |lineOffset t h x / scaleW μ l t| ≤ M →
      |lineOffset t h y / scaleW μ l t| ≤ M →
      testError μ t h T z l l x y ≤
        (K * (1 + z + Real.log 3) ^ T * (1 + M) ^ (1 / 2 : ℝ)) * scaleR μ l t := by
  obtain ⟨K, hK, hlog⟩ := compact_log_error_bound hT (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨T * K, by positivity, ?_⟩
  intro μ t h l z x y M hl hz hM hx hy
  have hQ := (Provider.scaleR_spec μ hl t).1
  have hW : 0 < scaleW μ l t := sq_pos_of_pos hQ
  rw [abs_div, abs_of_pos hW] at hx hy
  have hP : profileH μ t h l x y ≤ 2 * (1 + M) := by
    unfold profileH
    rw [add_div]
    linarith only [hx, hy]
  have hP₀ : 1 ≤ profileH μ t h l x y := by
    have hh : 0 ≤ (|lineOffset t h x| + |lineOffset t h y|) / scaleW μ l t := by positivity
    unfold profileH
    linarith only [hh]
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have he := hlog (z + Real.log 3) M _ (add_nonneg hz hlog3) hM hP₀ hP
  unfold testError
  rw [div_self hl.ne']
  norm_num only
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a := T) he hT.le) hQ.le using 1
  rw [add_assoc 1 z]
  ring

private theorem whole_walk_in_columns {L : ℕ} (hL : 1 ≤ L) {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    (hx : a * (L : ℤ) ≤ x.1 ∧ x.1 ≤ b * (L : ℤ)) :
    ∀ z ∈ π.support, a * (L : ℤ) ≤ z.1 ∧ z.1 ≤ b * (L : ℤ) := by
  by_cases hn : π.Nil
  · cases hn
    intro z hz
    obtain rfl : z = x := by simpa using hz
    exact hx
  · exact compact_walk_columns hL π hπ hn

/-- Applying the linear test to the two pieces at each visit bounds the whole walk. -/
theorem whole_full_visits
    {μ : PtNorm 1} {t h c u ε T z B D : ℝ} {L : ℕ} {a b : ℤ} {ω : Config 1}
    (hL : 1 ≤ L) (hab : a < b) (hc : 0 < c) (hB : 0 ≤ B)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (herr : ∀ x y : Vertex 1, ∀ M : ℝ, 0 ≤ M →
      |lineOffset t h x / scaleW μ ((b - a) * L) t| ≤ M →
      |lineOffset t h y / scaleW μ ((b - a) * L) t| ≤ M →
      testError μ t h T z ((b - a) * L) ((b - a) * L) x y ≤
        (D * (1 + M) ^ (1 / 2 : ℝ)) * scaleR μ ((b - a) * L) t)
    {x y : ℤ} (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y))
    (hπ : IsLayeredWalk L a b π) (hh : h = (x : ℝ) - t * (a * L))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ ((b - a) * L) t) :
    ∀ v ∈ π.support, |lineOffset t h v / scaleW μ ((b - a) * L) t| ≤
      1 + 2 * (B + B / c) + (2 * D / c) ^ 2 := by
  let l := ((b : ℝ) - a) * L
  let Q := scaleR μ l t
  let W := scaleW μ l t
  let Y := fun v : Vertex 1 => lineOffset t h v / W
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLr : (L : ℝ) ≤ l := by
    have hgap : (1 : ℝ) ≤ (b : ℝ) - a :=
      le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + a ≤ b by omega))
    exact le_mul_of_one_le_left (by positivity) hgap
  have hl : 0 < l := (zero_lt_one.trans_le hL₁).trans_le hLr
  have hQ : 0 < Q := (Provider.scaleR_spec μ hl t).1
  have hW : 0 < W := sq_pos_of_pos hQ
  have hspan : (a : ℝ) * L + l = b * L := by dsimp [l]; ring
  have hcols := whole_walk_in_columns hL π hπ
    (show a * (L : ℤ) ≤ a * L ∧ a * (L : ℤ) ≤ b * L by
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right hab.le (by positivity)⟩)
  have hlinear {p q : Vertex 1} (γ : (latticeGraph 1).Walk p q)
      (hγ : IsLayeredWalk L a b γ)
      (hsub : γ.support ⊆ π.support) (M : ℝ) (hM : 0 ≤ M)
      (hp : |Y p| ≤ M) (hq : |Y q| ≤ M) :
      c * |Y q - Y p| - D * (1 + M) ^ (1 / 2 : ℝ) ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω γ / Q := by
    have ht := htest.1 l ((a : ℝ) * L) hLr le_rfl hspan.le p q γ hγ (fun v hv => by
      obtain ⟨hlo, hhi⟩ := hcols v (hsub hv)
      rw [hspan]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩)
    have hY : |Y q - Y p| = |lineOffset t 0 (q - p)| / W := by
      dsimp [Y]
      rw [← sub_div, lineOffset_sub, abs_div, abs_of_pos hW]
    have he := herr p q M hM hp hq
    apply (le_div_iff₀ hQ).mpr
    rw [sub_mul, hY]
    have hnorm : c * (|lineOffset t 0 (q - p)| / W) * Q =
        c * |lineOffset t 0 (q - p)| / Q := by
      change c * (|lineOffset t 0 (q - p)| / Q ^ 2) * Q = _
      field_simp [hQ.ne']
    rw [hnorm]
    linarith only [ht, he]
  have hx : |Y (cutSite L a x)| ≤ B := by
    have hzero : lineOffset t h (cutSite L a x) = 0 := by
      simp only [lineOffset, cutSite, vtx, hh, Int.cast_mul, Int.cast_natCast]
      ring
    simp only [Y, hzero, zero_div, abs_zero, hB]
  classical
  have hnonempty : π.support.toFinset.Nonempty := ⟨_, List.mem_toFinset.mpr π.start_mem_support⟩
  obtain ⟨v, hv, hmax⟩ := π.support.toFinset.exists_max_image (fun w => |Y w|) hnonempty
  have hmax' : ∀ w ∈ π.support, |Y w| ≤ |Y v| := fun w hw => hmax w (List.mem_toFinset.mpr hw)
  have hv' := List.mem_toFinset.mp hv
  let p := π.takeUntil v hv'
  let q := π.dropUntil v hv'
  have hp := hlinear p (hπ.takeUntil hv') (π.support_takeUntil_subset_support hv') _
    (abs_nonneg _) (hmax' _ π.start_mem_support) le_rfl
  have hq := hlinear q (hπ.dropUntil hv') (π.support_dropUntil_subset_support hv') _
    (abs_nonneg _) le_rfl (hmax' _ π.end_mem_support)
  have hadd := reducedCost_append μ t (deriv (slopeCost μ) t) ω p q
  rw [Walk.take_spec] at hadd
  have htotal := (div_le_iff₀ hQ).mpr hcost
  rw [hadd, add_div] at htotal
  have hdis := (abs_sub_abs_le_abs_sub (Y v) (Y (cutSite L a x)))
  have hb : |Y v| ≤ B + B / c + (2 * D / c) * (1 + |Y v|) ^ (1 / 2 : ℝ) := by
    apply le_of_mul_le_mul_right _ hc
    rw [add_mul, add_mul, div_mul_cancel₀ _ hc.ne']
    rw [mul_assoc, mul_comm ((1 + |Y v|) ^ (1 / 2 : ℝ)), ← mul_assoc, div_mul_cancel₀ _ hc.ne']
    linarith only [hp, hq, htotal, mul_nonneg hc.le (abs_nonneg (Y (cutSite L b y) - Y v)),
      mul_le_mul_of_nonneg_left (show |Y v| - B ≤ |Y v - Y (cutSite L a x)| by linarith only [hdis,
      hx]) hc.le]
  exact fun w hw => (hmax' w hw).trans (compact_absorb_height (abs_nonneg _) hb)

end FPPCurvature
