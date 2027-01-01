/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Direction
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Free time-constant tests control the direction of long displacements along a geodesic. -/

public section

open scoped NNReal
open Filter

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- Two nested prefixes of a minimizing walk minimize between their respective endpoints. -/
private theorem stripCompare_passageTime_eq_add {ω : Config 1} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : walkCost ω p = passageTime ω x y)
    {i j : ℕ} (hij : i ≤ j) :
    passageTime ω x (p.getVert i) + passageTime ω (p.getVert i) (p.getVert j) =
      passageTime ω x (p.getVert j) := by
  let pre := p.take i
  let tail := p.drop i
  let mid := (tail.take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij])
  let post := (tail.drop (j - i)).copy (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij]) rfl
  have hpre : (walkCost ω pre) + walkCost ω tail = passageTime ω x y := by
    rw [← walkCost_append, p.append_take_drop_eq, hp]
  have htail : walkCost ω mid + walkCost ω post = walkCost ω tail := by
    dsimp [mid, post]
    have hcopy {a b a' b' : Vertex 1} (q : (latticeGraph 1).Walk a b)
        (ha : a = a') (hb : b = b') : walkCost ω (q.copy ha hb) = walkCost ω q := by
      subst_vars
      rw [Walk.copy_rfl_rfl]
    rw [hcopy, hcopy, ← walkCost_append, tail.append_take_drop_eq]
  have hcost : (walkCost ω pre : ℝ) + walkCost ω mid + walkCost ω post = passageTime ω x y := by
    exact_mod_cast (add_assoc (walkCost ω pre) (walkCost ω mid) (walkCost ω post)).trans
      ((congrArg (walkCost ω pre + ·) htail).trans hpre)
  have h1 : (passageTime ω x (p.getVert i) : ℝ) ≤ walkCost ω pre := by
    exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω pre
  have h2 : (passageTime ω (p.getVert i) (p.getVert j) : ℝ) ≤ walkCost ω mid := by
    exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω mid
  have h4 : (passageTime ω x y : ℝ) ≤ passageTime ω x (p.getVert j) + walkCost ω post := by
    exact_mod_cast (CurvatureVariance.Infra.FPP.passageTime_triangle ω x (p.getVert j) y).trans
      (add_le_add_right (CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω post) _)
  have h5 : (passageTime ω x (p.getVert j) : ℝ) ≤
      passageTime ω x (p.getVert i) + passageTime ω (p.getVert i) (p.getVert j) := by
    exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_triangle ω x (p.getVert i) (p.getVert j)
  exact_mod_cast (show (passageTime ω x (p.getVert i) : ℝ) +
    passageTime ω (p.getVert i) (p.getVert j) = passageTime ω x (p.getVert j) by
      linarith only [h1, h2, h4, h5, hcost])

/-- If the free passage-time test holds for every pair on a minimizing walk, all displacements
from its start of length at least the cutoff have direction within `ε` of the total displacement. -/
theorem exists_stripCompare_geodesic_direction (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC1 : IsC1HolderOnCircle μ α)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ), R₀ ≤ R →
      ∀ (ω : Config 1) {x y : Vertex 1}, point y - point x ≠ 0 →
      ∀ (p : (latticeGraph 1).Walk x y), walkCost ω p = passageTime ω x y →
        (∀ u ∈ p.support, ∀ v ∈ p.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ)) →
        ∀ z ∈ p.support, R ≤ ‖point z - point x‖ →
          ‖(‖point z - point x‖ : ℝ)⁻¹ • (point z - point x) -
            (‖point y - point x‖ : ℝ)⁻¹ • (point y - point x)‖ ≤ ε := by
  obtain ⟨A, β, hA, hβ, htrack⟩ := exists_stripCompare_norm_fderiv_sub_le μ hα hα₁ hC1 K hK
  obtain ⟨η, hη, hinv⟩ := exists_norm_sub_le_of_norm_fderiv_sub_le μ hS hC1.1 hε
  have hlim : Tendsto (fun r : ℝ => A * r ^ (-β)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hβ).const_mul A
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hη))
  refine ⟨max 1 r₀, le_max_left _ _, fun R hR ω x y hxy p hp htest z hz hzR => ?_⟩
  let v (k : ℕ) := point (p.getVert k) - point x
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hvN : v p.length = point y - point x := by simp [v]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hstep (i : ℕ) (hi : i < p.length) : ‖v (i + 1) - v i‖ ≤ 1 := by
    rw [show v (i + 1) - v i = point (p.getVert (i + 1)) - point (p.getVert i) by dsimp [v]; abel,
      norm_sub_rev]
    exact (norm_point_sub_point_of_adj (p.adj_getVert_succ hi)).le
  have hdef (i j : ℕ) (hij : i ≤ j) (_hj : j ≤ p.length) :
      μ.val (v i) + μ.val (v j - v i) - μ.val (v j) ≤
        3 * K * (max R (‖v i‖ + ‖v j‖)) ^ (3 / 4 : ℝ) := by
    let W := (max R (‖v i‖ + ‖v j‖)) ^ (3 / 4 : ℝ)
    have hbound {s : ℝ} (hs : s ≤ ‖v i‖ + ‖v j‖) : K * (max R s) ^ (3 / 4 : ℝ) ≤ K * W :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        ((by linarith only [hR₁] : 0 ≤ R).trans (le_max_left _ _))
        (max_le_max_left _ hs) (by norm_num)) hK.le
    have h1 := (htest x p.start_mem_support (p.getVert i) (p.getVert_mem_support i)).trans
      (hbound (le_add_of_nonneg_right (norm_nonneg (v j))))
    have h2 := htest (p.getVert i) (p.getVert_mem_support i) (p.getVert j) (p.getVert_mem_support j)
    have hdiff : point (p.getVert j) - point (p.getVert i) = v j - v i := by dsimp [v]; abel
    rw [hdiff] at h2
    have h2' := h2.trans (hbound ((norm_sub_le _ _).trans_eq (add_comm _ _)))
    have h3 := (htest x p.start_mem_support (p.getVert j) (p.getVert_mem_support j)).trans
      (hbound (le_add_of_nonneg_left (norm_nonneg (v i))))
    have hT : (passageTime ω x (p.getVert i) : ℝ) + passageTime ω (p.getVert i) (p.getVert j) =
        passageTime ω x (p.getVert j) := by
      exact_mod_cast stripCompare_passageTime_eq_add p hp hij
    change μ.val (v i) + μ.val (v j - v i) - μ.val (v j) ≤ 3 * K * W
    linarith only [(abs_le.mp h1).1, (abs_le.mp h2').1, (abs_le.mp h3).2, hT]
  have hd := htrack v p.length R hR₁ (hvN ▸ hxy) hstep hdef i hi hzR
  rw [hvN] at hd
  have hz₀ : point (p.getVert i) - point x ≠ 0 := norm_pos_iff.mp (by linarith only [hR₁, hzR])
  let e : Pt 1 := (‖point (p.getVert i) - point x‖ : ℝ)⁻¹ • (point (p.getVert i) - point x)
  let e' : Pt 1 := (‖point y - point x‖ : ℝ)⁻¹ • (point y - point x)
  change ‖e - e'‖ ≤ ε
  apply hinv e e' (norm_smul_inv_norm (𝕜 := ℝ) hz₀) (norm_smul_inv_norm (𝕜 := ℝ) hxy)
  dsimp only [e, e']
  rw [fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hz₀)),
    fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hxy))]
  exact hd.trans (hr₀ R ((le_max_right _ _).trans hR)).le

end FPPLattice

end
