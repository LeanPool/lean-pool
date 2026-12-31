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
public import LeanPool.FPPFluctuations.Lattice.Dual
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Endpoint-centered power tests control chord directions along a free geodesic. The
direction argument adapts the nested-chord estimates in `Lattice/StripCompare` to errors
of order radius to the power 9/10. -/

public section

open scoped NNReal
open Filter

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph FPPLattice

private theorem profileStrip_exists_double_radius {E : Type*} [SeminormedAddCommGroup E]
    (v : ℕ → E) {N i : ℕ} (hi : i ≤ N)
    (hstep : ∀ j < N, ‖v (j + 1) - v j‖ ≤ 1) (hr : 1 ≤ ‖v i‖)
    (hN : 2 * ‖v i‖ ≤ ‖v N‖) :
    ∃ j, i < j ∧ j ≤ N ∧ 2 * ‖v i‖ ≤ ‖v j‖ ∧ ‖v j‖ ≤ 3 * ‖v i‖ := by
  classical
  have hex : ∃ k, i ≤ k ∧ 2 * ‖v i‖ ≤ ‖v k‖ := ⟨N, hi, hN⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hjN : j ≤ N := Nat.find_min' hex ⟨hi, hN⟩
  have hij : i < j := by
    refine hj.1.lt_of_ne ?_
    intro h
    rw [← h] at hj
    linarith only [hj.2, hr]
  have hprev : ¬ (i ≤ j - 1 ∧ 2 * ‖v i‖ ≤ ‖v (j - 1)‖) :=
    Nat.find_min hex (by omega)
  have hlt : ‖v (j - 1)‖ < 2 * ‖v i‖ := lt_of_not_ge fun h => hprev ⟨by omega, h⟩
  have hst := hstep (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hst
  refine ⟨j, hij, hjN, hj.2, ?_⟩
  linarith only [hr, hlt, hst, norm_le_norm_sub_add (v j) (v (j - 1))]

private theorem profileStrip_norm_sub_le_of_double_radius {E G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (v : ℕ → E) (D : E → G) (N : ℕ) {R B β : ℝ} (hR : 1 ≤ R)
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hstep : ∀ j < N, ‖v (j + 1) - v j‖ ≤ 1)
    (hclose : ∀ i j, i ≤ j → j ≤ N → R ≤ ‖v i‖ → ‖v j‖ ≤ 3 * ‖v i‖ →
      2 * ‖v i‖ ≤ ‖v j‖ → ‖D (v i) - D (v j)‖ ≤ B * ‖v i‖ ^ (-β))
    (hterminal : ∀ i ≤ N, R ≤ ‖v i‖ → ‖v N‖ < 2 * ‖v i‖ →
      ‖D (v i) - D (v N)‖ ≤ B * ‖v i‖ ^ (-β)) :
    ∀ i ≤ N, R ≤ ‖v i‖ →
      ‖D (v i) - D (v N)‖ ≤ (B / (1 - (2 : ℝ) ^ (-β))) * ‖v i‖ ^ (-β) := by
  let q := (2 : ℝ) ^ (-β)
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)
  let A := B / (1 - q)
  have hA₀ : 0 ≤ A := div_nonneg hB (by linarith)
  have hAid : B + A * q = A := by
    have h := div_mul_cancel₀ B (sub_ne_zero.mpr hq₁.ne')
    change A * (1 - q) = B at h
    linarith only [h]
  intro i hi hir
  induction hd : N - i using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have hri : 0 < ‖v i‖ := by linarith only [hR, hir]
    by_cases hsmall : ‖v N‖ < 2 * ‖v i‖
    · exact (hterminal i hi hir hsmall).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hAid, mul_nonneg hA₀ hq₀.le])
          (Real.rpow_nonneg (norm_nonneg _) _))
    obtain ⟨j, hij, hj, hjr, hjr'⟩ := profileStrip_exists_double_radius v hi hstep
      (hR.trans hir) (le_of_not_gt hsmall)
    have hjR : R ≤ ‖v j‖ := by linarith only [hjr, hir, hri]
    have hdecay : ‖v j‖ ^ (-β) ≤ q * ‖v i‖ ^ (-β) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hri.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hjr (neg_nonpos.mpr hβ.le)
    have hji := ih (N - j) (by omega) j hj hjR rfl
    calc
      _ ≤ ‖D (v i) - D (v j)‖ + ‖D (v j) - D (v N)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B * ‖v i‖ ^ (-β) + A * (q * ‖v i‖ ^ (-β)) :=
        add_le_add (hclose i j hij.le hj hir hjr' hjr)
          (hji.trans (mul_le_mul_of_nonneg_left hdecay hA₀))
      _ = _ := by
        change _ = A * _
        rw [← mul_assoc, ← add_mul, hAid]

private theorem profileStrip_error_ratio {r K M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    (3 * K * (M * r) ^ (9 / 10 : ℝ)) / r =
      (3 * K * M ^ (9 / 10 : ℝ)) * r ^ (-1 / 10 : ℝ) := by
  rw [Real.mul_rpow hM hr.le, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub_one hr.ne']
  congr 2
  norm_num

/-- Supporting vectors along a curve whose nested chords have small triangle defects.
The distance from the initial endpoint doubles until it is comparable to the final chord. -/
private theorem exists_profileStrip_norm_fderiv_sub_le (μ : PtNorm 1) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC1 : IsC1HolderOnCircle μ α)
    (K : ℝ) (hK : 0 < K) :
    ∃ A β : ℝ, 0 < A ∧ 0 < β ∧
      ∀ (v : ℕ → Pt 1) (N : ℕ) (R : ℝ), 1 ≤ R → v N ≠ 0 →
        (∀ i < N, ‖v (i + 1) - v i‖ ≤ 1) →
        (∀ i j, i ≤ j → j ≤ N →
          μ.val (v i) + μ.val (v j - v i) - μ.val (v j) ≤
            3 * K * (max R (‖v i‖ + ‖v j‖)) ^ (9 / 10 : ℝ)) →
        ∀ i ≤ N, R ≤ ‖v i‖ →
          ‖fderiv ℝ (fun z => μ.val z) (v i) - fderiv ℝ (fun z => μ.val z) (v N)‖ ≤
            A * R ^ (-β) := by
  obtain ⟨C, hC, hdual⟩ := exists_norm_fderiv_sub_le_triangle μ hα hα₁ hC1
  let γ := α / (1 + α)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let β := γ / 10
  have hβ : 0 < β := by positivity
  let B := C * (3 * K * (4 : ℝ) ^ (9 / 10 : ℝ)) ^ γ
  have hB : 0 < B := by dsimp [B]; positivity
  let A := B / (1 - (2 : ℝ) ^ (-β))
  have hA : 0 < A := div_pos hB (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)))
  refine ⟨A, β, hA, hβ, fun v N R hR hN hstep hdef i hi hir => ?_⟩
  let D := fderiv ℝ (fun z => μ.val z)
  have hlocal (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) (hir : R ≤ ‖v i‖)
      (hj₀ : v j ≠ 0) (hjr : ‖v j‖ ≤ 3 * ‖v i‖) :
      ‖D (v i) - D (v j)‖ ≤ B * ‖v i‖ ^ (-β) := by
    have hri : 0 < ‖v i‖ := by linarith only [hR, hir]
    have hsum : max R (‖v i‖ + ‖v j‖) ≤ 4 * ‖v i‖ := by
      apply max_le <;> linarith only [hri, hir, hjr]
    have hdef' := (hdef i j hij hj).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_trans (by linarith) (le_max_left _ _)) hsum (by norm_num))
      (by positivity))
    have hratio := div_le_div_of_nonneg_right hdef' hri.le
    rw [profileStrip_error_ratio hri (by norm_num : (0 : ℝ) ≤ 4)] at hratio
    have hnon : 0 ≤ μ.val (v i) + μ.val (v j - v i) - μ.val (v j) := by
      rw [sub_nonneg]
      simpa only [add_sub_cancel] using map_add_le_add μ.val (v i) (v j - v i)
    refine (hdual _ _ (norm_pos_iff.mp hri) hj₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hnon hri.le) hratio hγ.le) hC.le |>.trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hri.le _), ← Real.rpow_mul hri.le,
      ← mul_assoc]
    congr 2
    dsimp [β]
    ring
  have htrack := profileStrip_norm_sub_le_of_double_radius v D N hR hB.le hβ hstep
    (fun j k hjk hk hjR hkr hd => hlocal j k hjk hk hjR
      (norm_pos_iff.mp (by linarith only [hR, hjR, hd])) hkr)
    (fun j hj hjR hs => hlocal j N hj le_rfl hjR hN (by linarith only [hR, hjR, hs]))
    i hi hir
  exact htrack.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hir (neg_nonpos.mpr hβ.le)) hA.le)

/-- Two nested prefixes of a minimizing walk minimize between their respective endpoints. -/
private theorem profileStrip_passageTime_eq_add {ω : Config 1} {x y : Vertex 1}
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

/-- If free passage-time errors are controlled in expanding balls about a geodesic's start,
its displacements beyond the cutoff have direction within `ε` of its total displacement. -/
theorem exists_profileStrip_geodesic_direction (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC1 : IsC1HolderOnCircle μ α)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ), R₀ ≤ R →
      ∀ (ω : Config 1) {x y : Vertex 1}, point y - point x ≠ 0 →
      ∀ (p : (latticeGraph 1).Walk x y), walkCost ω p = passageTime ω x y →
        (∀ u ∈ p.support, ∀ v ∈ p.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R (‖point u - point x‖ + ‖point v - point x‖)) ^ (9 / 10 : ℝ)) →
        ∀ z ∈ p.support, R ≤ ‖point z - point x‖ →
          ‖(‖point z - point x‖ : ℝ)⁻¹ • (point z - point x) -
            (‖point y - point x‖ : ℝ)⁻¹ • (point y - point x)‖ ≤ ε := by
  obtain ⟨A, β, hA, hβ, htrack⟩ := exists_profileStrip_norm_fderiv_sub_le μ hα hα₁ hC1 K hK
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
        3 * K * (max R (‖v i‖ + ‖v j‖)) ^ (9 / 10 : ℝ) := by
    have h1 := htest x p.start_mem_support (p.getVert i) (p.getVert_mem_support i)
    have h2 := htest (p.getVert i) (p.getVert_mem_support i) (p.getVert j) (p.getVert_mem_support j)
    have h3 := htest x p.start_mem_support (p.getVert j) (p.getVert_mem_support j)
    rw [sub_self, norm_zero, zero_add] at h1 h3
    have hdiff : point (p.getVert j) - point (p.getVert i) = v j - v i := by dsimp [v]; abel
    rw [hdiff] at h2
    have h1' := h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      ((by linarith only [hR₁] : 0 ≤ R).trans (le_max_left _ _))
      (max_le_max_left _ (le_add_of_nonneg_right (norm_nonneg (v j)))) (by norm_num)) hK.le)
    have h3' := h3.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      ((by linarith only [hR₁] : 0 ≤ R).trans (le_max_left _ _))
      (max_le_max_left _ (le_add_of_nonneg_left (norm_nonneg (v i)))) (by norm_num)) hK.le)
    have hT : (passageTime ω x (p.getVert i) : ℝ) + passageTime ω (p.getVert i) (p.getVert j) =
        passageTime ω x (p.getVert j) := by
      exact_mod_cast profileStrip_passageTime_eq_add p hp hij
    linarith only [(abs_le.mp h1').1, (abs_le.mp h2).1, (abs_le.mp h3').2, hT]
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

end FPPCurvature

end
