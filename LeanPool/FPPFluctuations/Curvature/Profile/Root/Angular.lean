/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Root.AngularGeometry
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Direction
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Coarse
import LeanPool.FPPFluctuations.Curvature.Profile.Root.AngularBounds
import LeanPool.FPPFluctuations.Lattice.Dirs.Induction
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton

/-! A large visit must have small angular offset on the cell and radial good events. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

open CurvatureVariance.Infra.FPP

private theorem profileRoot_sublinear_eventually {C d p : ℝ} (hd : 0 < d) (hp : p < 1) :
    ∀ᶠ x : ℝ in atTop, C * x ^ p ≤ d * x := by
  filter_upwards [dirs_eventually_mul_rpow_le (C := C) (a := -1) (b := -p) hd
    (by linarith), eventually_ge_atTop (1 : ℝ)] with x h _
  simpa only [neg_neg, Real.rpow_one] using h

/-- Under polynomially sublinear width bounds, the angular tolerance can be enforced
at a growing test level without losing a uniform radius cutoff. -/
theorem exists_profileRoot_angle_control (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 2)) {a A D G β K e : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hD : 0 < D) (hG : 0 < G)
    (hβ : 0 ≤ β) (hβ' : β < 1) (hK : 0 < K) (he : 0 < e)
    (hg : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      scaleR μ N t ≤ G * (N : ℝ) ^ β ∧ scaleW μ N t ≤ G * (N : ℝ) ^ β) :
    ∃ η M : ℝ, 0 < η ∧ 1 ≤ M ∧ ∀ (m N : ℕ), M ≤ m → 2 ≤ N →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ω : Config 1,
      ProfileRootCellsGood μ t N a A ((m : ℝ) ^ η) ω →
      ProfileRootRadialGood μ N m K (vtx 0 0) ω →
      ∀ j (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
        IsProfileRootMinimizer μ t N ω π →
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ D * (m : ℝ) ^ η * scaleR μ N t →
        ∀ z ∈ π.support, (m : ℝ) ≤ ‖point z‖ → |lineOffset t 0 z| ≤ e * ‖point z‖ := by
  obtain ⟨κ, _, hκ, _, hnorm⟩ := PtNorm.exists_bounds μ
  obtain ⟨R₀, _, hdir⟩ := exists_profileRoot_curve_direction μ hS (by norm_num)
    (by norm_num) hC1 hK (show 0 < e / 6 by positivity)
  let η := (1 - β) / 2
  let γ := β + η
  have hη : 0 < η := by dsimp [η]; linarith
  have hγ : 0 ≤ γ := add_nonneg hβ hη.le
  have hγ' : γ < 1 := by dsimp [γ, η]; linarith
  let U := |slopeCost μ 0| + (5 / 4) * μ.val (pt2 0 1)
  have hV : 0 ≤ μ.val (pt2 0 1) := apply_nonneg μ.val _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let L := 2 * (D + 2 * A) / a
  have hL : 0 < L := by dsimp [L]; positivity
  let V := (D + μ.val (pt2 0 1) * L) * G
  let H := 1 + 4 * U / κ
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  let J := H + 2 * (U + κ / 4 * H) / κ
  have hHJ : H ≤ J := le_add_of_nonneg_right (by positivity)
  have hJ : 0 < J := hH₀.trans_le hHJ
  have hΓ (m n : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
      m ^ η * n ^ β ≤ (max m n) ^ γ := by
    rw [show γ = η + β by dsimp [γ]; ring,
      Real.rpow_add (show 0 < max m n from zero_lt_one.trans_le (hm.trans (le_max_left _ _)))]
    exact mul_le_mul (Real.rpow_le_rpow (by linarith) (le_max_left _ _) hη.le)
      (Real.rpow_le_rpow (by linarith) (le_max_right _ _) hβ) (by positivity) (by positivity)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (profileRoot_sublinear_eventually
    (C := V) (show 0 < κ / 4 by positivity) hγ')
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (profileRoot_sublinear_eventually
    (C := K) (show 0 < κ / 2 by positivity) (show (9 / 10 : ℝ) < 1 by norm_num))
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp (profileRoot_sublinear_eventually
    (C := 10 * (2 * J) ^ (9 / 10 : ℝ)) zero_lt_one (show (9 / 10 : ℝ) < 1 by norm_num))
  obtain ⟨n₄, hn₄⟩ := eventually_atTop.mp (profileRoot_sublinear_eventually
    (C := L * G * H ^ γ) (show 0 < e / 2 by positivity) hγ')
  let M := max (max (max 1 R₀) (max m₁ m₂)) (H * max n₃ n₄)
  have hM : 1 ≤ M :=
    (le_max_left 1 R₀).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨η, M, hη, hM, fun m N hm hN t ht ω hcell hrad j π hπ hcost z hz hzR => ?_⟩
  let Γ := max (m : ℝ) N
  let b := (m : ℝ) ^ η
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm' := hM.trans hm
  have hΓm : (m : ℝ) ≤ Γ := le_max_left _ _
  have hΓN : (N : ℝ) ≤ Γ := le_max_right _ _
  have hbot := profileRoot_cells_bot_lt μ t N (by omega) ha.le ω hcell
  have hoff := profileRoot_abs_offset_le_of_cells μ t N (by omega) ha ω hcell π hcost
    π.end_mem_support (show 0 ≤ (vtx N j).1 from Int.natCast_nonneg N) le_rfl
  have hsize := hg t ht N (by omega)
  have hW : b * scaleW μ N t ≤ G * Γ ^ γ := calc
    _ ≤ b * (G * (N : ℝ) ^ β) := mul_le_mul_of_nonneg_left hsize.2 (by positivity)
    _ = G * (b * (N : ℝ) ^ β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hΓ m N hm' hn) hG.le
  have hQ : b * scaleR μ N t ≤ G * Γ ^ γ := calc
    _ ≤ b * (G * (N : ℝ) ^ β) := mul_le_mul_of_nonneg_left hsize.1 (by positivity)
    _ = G * (b * (N : ℝ) ^ β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hΓ m N hm' hn) hG.le
  have hoff' : |lineOffset t 0 (vtx N j)| ≤ L * G * Γ ^ γ := by
    calc
      _ ≤ L * b * scaleW μ N t := hoff
      _ = L * (b * scaleW μ N t) := by ring
      _ ≤ L * (G * Γ ^ γ) := mul_le_mul_of_nonneg_left hW hL.le
      _ = _ := by ring
  have hraw : (walkCost ω π : ℝ) ≤ U * N + V * Γ ^ γ := by
    have hc := profileRoot_walkCost_le_of_reduced μ t ht N ω π
    have h₁ := mul_le_mul_of_nonneg_left hQ hD.le
    have h₂ := mul_le_mul_of_nonneg_left hoff' hV
    change reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ D * b * scaleR μ N t at hcost
    dsimp only [U, V] at *
    nlinarith only [hc, h₁, h₂, hcost]
  have hraw' : (walkCost ω π : ℝ) ≤ U * N + κ / 4 * Γ := by
    refine hraw.trans (add_le_add_right (hm₁ Γ ?_) _)
    exact (le_max_left m₁ m₂).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hm.trans
    hΓm)))
  have hfar (y : Vertex 1) (hy : y ∈ π.support) (hyR : (m : ℝ) ≤ ‖point y‖) :
      κ / 2 * ‖point y‖ ≤ (walkCost ω π : ℝ) := by
    obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have hr := (hrad (vtx 0 0) (π.getVert i)).1
    rw [sub_self, norm_zero, zero_add, profileRoot_point_origin, sub_zero, max_eq_right hyR] at hr
    have hh := hm₂ ‖point (π.getVert i)‖
      ((le_max_right m₁ m₂).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hm.trans
      hyR))))
    have hp := passageTime_le_walkCost ω (π.take i)
    have hpre : (passageTime ω (vtx 0 0) (π.getVert i) : ℝ) ≤ walkCost ω π := by
      exact_mod_cast hp.trans (by
        rw [← walkCost_take_add_drop ω π i]
        exact le_add_of_nonneg_right (by positivity))
    linarith only [(abs_le.mp hr).1, hh, hpre, (hnorm (point (π.getVert i))).1]
  have hmN : (m : ℝ) ≤ H * N := by
    by_cases hmn : (m : ℝ) ≤ N
    · exact hmn.trans (le_mul_of_one_le_left (by linarith) hH)
    · have h := (mul_le_mul_of_nonneg_left hzR (half_pos hκ).le).trans (hfar z hz hzR)
      have hd' := h.trans hraw'
      have hg' : Γ = m := max_eq_left (le_of_not_ge hmn)
      rw [hg'] at hd'
      have hd'' : (m : ℝ) ≤ (4 * U * N) / κ := (le_div_iff₀ hκ).2 (by linarith only [hd'])
      exact hd''.trans (by dsimp [H]; rw [add_mul, one_mul, div_mul_eq_mul_div]; linarith)
  have hΓ' : Γ ≤ H * N := max_le hmN (le_mul_of_one_le_left (by linarith) hH)
  have hR (y : Vertex 1) (hy : y ∈ π.support) : ‖point y‖ ≤ J * N := by
    by_cases hyR : (m : ℝ) ≤ ‖point y‖
    · have hh := (hfar y hy hyR).trans (hraw'.trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hΓ' (by positivity : 0 ≤ κ / 4)) _))
      have hh' : ‖point y‖ ≤ (U * N + κ / 4 * (H * N)) / (κ / 2) :=
        (le_div_iff₀ (half_pos hκ)).2 (by linarith only [hh])
      apply hh'.trans
      have hid : (U * (N : ℝ) + κ / 4 * (H * N)) / (κ / 2) =
          (2 * (U + κ / 4 * H) / κ) * N := by
        field_simp [hκ.ne']
      rw [hid]
      change _ ≤ (H + 2 * (U + κ / 4 * H) / κ) * N
      rw [add_mul]
      exact le_add_of_nonneg_left (mul_nonneg hH₀.le (by linarith))
    · exact (le_of_not_ge hyR).trans (hmN.trans (mul_le_mul_of_nonneg_right hHJ (by linarith)))
  have hn34 : max n₃ n₄ ≤ N := (le_of_mul_le_mul_left
    ((le_max_right _ _).trans (hm.trans hmN)) hH₀)
  let v (i : ℕ) := point (π.getVert i)
  have hv (i : ℕ) : v i = point (π.getVert i) - point (vtx 0 0) := by
    rw [profileRoot_point_origin, sub_zero]
  have hwidth (i : ℕ) : 10 * (2 * max (m : ℝ) ‖v i‖) ^ (9 / 10 : ℝ) ≤ N := by
    have hh := max_le (hmN.trans (mul_le_mul_of_nonneg_right hHJ (by linarith)))
      (hR _ (π.getVert_mem_support i))
    have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh' (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 10)).trans ?_
    rw [show 2 * (J * (N : ℝ)) = (2 * J) * N by ring, Real.mul_rpow (by positivity : 0 ≤ 2 * J) (by
    linarith : 0 ≤ (N : ℝ)),
      ← mul_assoc]
    simpa only [one_mul] using hn₃ N ((le_max_left _ _).trans hn34)
  have hterm : (N : ℝ) ≤ ‖point (vtx N j)‖ := by
    have h := stripCompare_abs_fst_le_norm (point (vtx N j))
    exact (le_abs_self (N : ℝ)).trans h
  have hnormEnd : 0 < ‖point (vtx N j)‖ := (zero_lt_one.trans_le hn).trans_le hterm
  have htermAngle : |lineOffset t 0 (vtx N j)| / ‖point (vtx N j)‖ ≤ e / 2 := by
    apply (div_le_iff₀ hnormEnd).2
    have hh := Real.rpow_le_rpow (show 0 ≤ Γ by positivity) hΓ' hγ
    rw [Real.mul_rpow hH₀.le (by linarith : 0 ≤ (N : ℝ))] at hh
    calc
      _ ≤ L * G * Γ ^ γ := hoff'
      _ ≤ (L * G * H ^ γ) * (N : ℝ) ^ γ := by
        rw [mul_assoc (L * G)]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ (e / 2) * N := hn₄ N ((le_max_right _ _).trans hn34)
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hend : v π.length = point (vtx N j) := by simp [v]
  have hstep (i : ℕ) (hi : i < π.length) : ‖v (i + 1) - v i‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (norm_point_sub_point_of_adj (π.adj_getVert_succ hi)).le
  have hc := hdir v π.length m ((le_max_right 1 R₀).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans hm)))
    (hend ▸ norm_pos_iff.mp hnormEnd) hstep
    (fun i k hik _ => profileRoot_nested_defect μ t N m hN ω π hπ hbot hK.le hrad v hv hik (hwidth
    k))
    i hi hzR
  rw [hend] at hc
  have hpos := (zero_lt_one.trans_le hm').trans_le hzR
  have hangle := profileRoot_abs_offset_le_of_normalized t ht _ _ hpos hnormEnd hc
  apply (div_le_iff₀ hpos).mp
  linarith only [hangle, htermAngle]

end FPPCurvature
