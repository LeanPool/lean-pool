/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
import LeanPool.FPPFluctuations.Lattice.PowPatch.LastApproach
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Compact approximate support faces and the choice of their extreme direction (pl:1475). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph Set

theorem side_norm_ccwNormal {q : Pt 1} (hq : q ≠ 0) : ‖ccwNormal q‖ = 1 := by
  let e := ‖q‖⁻¹ • q
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hq
  have heq : ccwNormal q = pt2 (-(e.snd 0)) e.fst := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change ‖q‖⁻¹ * (-q.snd 0) = -(‖q‖⁻¹ * q.snd 0)
      ring
    · apply PiLp.ext
      intro i
      fin_cases i
      rfl
  rw [heq, powPatch_perp_unit e he]

theorem side_inner_ccwNormal (q : Pt 1) : inner ℝ q (ccwNormal q) = 0 := by
  rw [ccwNormal, real_inner_smul_right, powPatch_inner_perp, mul_zero]

theorem side_continuous_norm (μ : PtNorm 1) : Continuous μ.val := by
  obtain ⟨_, L, _, hL, h⟩ := PtNorm.exists_bounds μ
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub μ.val x y).trans (h _).2

/-- A sufficiently long chord with small support deficit gives a point of the approximate face. -/
theorem side_exists_extreme_of_chord (μ : PtNorm 1) {q W : Pt 1} {θ S : ℝ}
    (hθ : 0 ≤ θ) (hS : 0 < S) (hW : S / 2 ≤ inner ℝ q W)
    (hgap : μ.val W - inner ℝ q W ≤ θ * S) :
    ∃ v : Pt 1, μ.val v ≤ 1 + 2 * θ ∧ inner ℝ q v = 1 ∧
      ∀ v' : Pt 1, μ.val v' ≤ 1 + 2 * θ → inner ℝ q v' = 1 →
        inner ℝ (ccwNormal q) v ≤ inner ℝ (ccwNormal q) v' := by
  let F : Set (Pt 1) := {v | μ.val v ≤ 1 + 2 * θ ∧ inner ℝ q v = 1}
  obtain ⟨lo, _, hlo, _, hbounds⟩ := PtNorm.exists_bounds μ
  have hclosed : IsClosed F := (isClosed_le (side_continuous_norm μ) continuous_const).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hcompact : IsCompact F := Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_closedBall (x := (0 : Pt 1)) (r := (1 + 2 * θ) / lo)).subset fun v hv =>
      mem_closedBall_zero_iff.mpr ((le_div_iff₀ hlo).mpr (by
        rw [mul_comm]
        exact (hbounds v).1.trans hv.1)))
  have ht : 0 < inner ℝ q W := (by positivity : 0 < S / 2).trans_le hW
  have hne : F.Nonempty := by
    refine ⟨(inner ℝ q W)⁻¹ • W, ?_, ?_⟩
    · rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul]
      apply (div_le_iff₀ ht).mpr
      linarith only [hgap, mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * θ by positivity)]
    · rw [real_inner_smul_right, inv_mul_cancel₀ ht.ne']
  obtain ⟨v, hv, hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_const.inner continuous_id : Continuous (fun v => inner ℝ (ccwNormal q)
      v)).continuousOn
  exact ⟨v, hv.1, hv.2, fun v' hv' hq' => hmin (show v' ∈ F from ⟨hv', hq'⟩)⟩

/-- The last approach starts within one lattice step of the requested radius (pl:1506). -/
theorem side_exists_last_approach {u w : Vertex 1} (Q : (latticeGraph 1).Walk u w)
    {r k₂ : ℕ} (hr : r ≤ Q.length) (hk₂ : k₂ ≤ r) {T : ℝ} (hT : 0 < T)
    (hfar : T ≤ ‖point (Q.getVert k₂) - point (Q.getVert r)‖) :
    ∃ k, k₂ ≤ k ∧ k ≤ r ∧ T ≤ ‖point (Q.getVert k) - point (Q.getVert r)‖ ∧
      ‖point (Q.getVert k) - point (Q.getVert r)‖ ≤ T + 1 ∧
      ∀ m, k < m → m ≤ r → ‖point (Q.getVert m) - point (Q.getVert r)‖ < T := by
  let X (j : ℕ) := point (Q.getVert (r - j)) - point (Q.getVert r)
  have hstart : X 0 = 0 := by simp only [X, Nat.sub_zero, sub_self]
  have hend : T ≤ ‖X (r - k₂)‖ := by simpa only [X, Nat.sub_sub_self hk₂] using hfar
  obtain ⟨j, hj, hjfar, hjnear, hjfirst⟩ := powPatch_first_radius X hT hstart hend (fun i hi => by
    have ha := Q.adj_getVert_succ (i := r - (i + 1)) (by omega)
    rw [show r - (i + 1) + 1 = r - i by omega] at ha
    dsimp only [X]
    rw [sub_sub_sub_cancel_right]
    exact (norm_point_sub_point_of_adj ha).le)
  refine ⟨r - j, by omega, Nat.sub_le _ _, hjfar, hjnear, fun m hm hmr => ?_⟩
  simpa only [X, Nat.sub_sub_self hmr] using hjfirst (r - m) (by omega)

end FPPCurvature
