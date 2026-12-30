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
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Angle
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel

/-! Dyadic comparison of supporting functionals along free geodesics (pl:1323). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP SimpleGraph

namespace FPPCurvature

private theorem strip_exists_double_radius {E : Type*} [SeminormedAddCommGroup E]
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

private theorem strip_norm_sub_le_of_double_radius {E G : Type*}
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
    obtain ⟨j, hij, hj, hjr, hjr'⟩ := strip_exists_double_radius v hi hstep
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

private theorem strip_support_close_of_triangle_excess (μ : PtNorm 1)
    {K B C δ₀ R : ℝ} (hK : 0 < K) (hB : 4 ≤ B)
    (hBK : 3 * K * (4 : ℝ) ^ (3 / 4 : ℝ) ≤ B)
    (hangle : ∀ (r δ : ℝ) (a b : Pt 1), 0 < r → 0 < δ → δ ≤ δ₀ →
      1 ≤ δ * r → r ≤ ‖a‖ → ‖a‖ ≤ B * r → ‖b‖ ≤ B * r →
      μ.val a + μ.val b - μ.val (a + b) ≤ B * δ * r + 3 →
      a + b ≠ 0 ∧
      ‖fderiv ℝ (fun w => μ.val w) a - fderiv ℝ (fun w => μ.val w) (a + b)‖ ≤
        C * δ ^ ((1 : ℝ) / 5))
    {u v : Pt 1} (hR : 1 ≤ R) (hu : R ≤ ‖u‖) (hv : ‖v‖ ≤ 3 * ‖u‖)
    (hdef : μ.val u + μ.val (v - u) - μ.val v ≤ 3 * K * (max R (‖u‖ + ‖v‖)) ^ (3 / 4 : ℝ))
    (hδ : ‖u‖ ^ (-(1 / 4) : ℝ) ≤ δ₀) :
    ‖fderiv ℝ (fun w => μ.val w) u - fderiv ℝ (fun w => μ.val w) v‖ ≤
      C * ‖u‖ ^ (-(1 / 20) : ℝ) := by
  let r := ‖u‖
  let δ := r ^ (-(1 / 4) : ℝ)
  have hro : 1 ≤ r := hR.trans hu
  have hr : 0 < r := zero_lt_one.trans_le hro
  have hδr : δ * r = r ^ (3 / 4 : ℝ) := by
    rw [show δ = r ^ (-(1 / 4) : ℝ) from rfl, ← Real.rpow_add_one hr.ne']
    norm_num
  have hsum : max R (‖u‖ + ‖v‖) ≤ 4 * r := by
    apply max_le <;> linarith only [hu, hv, hr]
  have hdiff : ‖v - u‖ ≤ B * r :=
    (norm_sub_le _ _).trans ((by linarith only [hv] : ‖v‖ + r ≤ 4 * r).trans
      (mul_le_mul_of_nonneg_right hB hr.le))
  have hadd : u + (v - u) = v := by abel
  have hexcess : μ.val u + μ.val (v - u) - μ.val (u + (v - u)) ≤ B * δ * r + 3 := by
    rw [hadd, mul_assoc B δ r, hδr]
    have hpow := Real.rpow_le_rpow
      (le_trans (zero_le_one.trans hR) (le_max_left _ _)) hsum (by norm_num : 0 ≤ (3 / 4 : ℝ))
    have hbound := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 3 * K by positivity)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le, ← mul_assoc] at hbound
    exact (hdef.trans (hbound.trans
      (mul_le_mul_of_nonneg_right hBK (Real.rpow_nonneg hr.le _)))).trans
      (le_add_of_nonneg_right (by norm_num))
  have hδr_one : 1 ≤ δ * r := by
    rw [hδr]
    exact Real.one_le_rpow hro (by norm_num)
  have hBu : ‖u‖ ≤ B * r :=
    le_mul_of_one_le_left hr.le ((by norm_num : (1 : ℝ) ≤ 4).trans hB)
  have hclose := (hangle r δ u (v - u) hr (Real.rpow_pos_of_pos hr _) hδ
    hδr_one le_rfl hBu hdiff hexcess).2
  rw [hadd] at hclose
  change _ ≤ C * (r ^ (-(1 / 4) : ℝ)) ^ (1 / 5 : ℝ) at hclose
  rw [← Real.rpow_mul hr.le, show (-(1 / 4) : ℝ) * (1 / 5) = -(1 / 20) by norm_num] at hclose
  exact hclose

private theorem exists_strip_support_tracking (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) (K : ℝ) (hK : 0 < K) :
    ∃ A R₁ : ℝ, 0 < A ∧ 1 ≤ R₁ ∧
      ∀ (v : ℕ → Pt 1) (N : ℕ) (R : ℝ), R₁ ≤ R →
        (∀ i < N, ‖v (i + 1) - v i‖ ≤ 1) →
        (∀ i j, i ≤ j → j ≤ N →
          μ.val (v i) + μ.val (v j - v i) - μ.val (v j) ≤
            3 * K * (max R (‖v i‖ + ‖v j‖)) ^ (3 / 4 : ℝ)) →
        ∀ i ≤ N, R ≤ ‖v i‖ →
          ‖fderiv ℝ (fun w => μ.val w) (v i) - fderiv ℝ (fun w => μ.val w) (v N)‖ ≤
            A * R ^ (-(1 / 20) : ℝ) := by
  let B := max 4 (3 * K * (4 : ℝ) ^ (3 / 4 : ℝ))
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨C, δ₀, hC, hδ₀, hangle⟩ := norm_fderiv_sub_le_of_triangle_excess μ hC1 B hB
  have hlim : Tendsto (fun r : ℝ => r ^ (-(1 / 4) : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hδ₀))
  let β := (1 / 20 : ℝ)
  have hβ : 0 < β := by norm_num [β]
  let A := C / (1 - (2 : ℝ) ^ (-β))
  have hA : 0 < A := div_pos hC (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)))
  refine ⟨A, max 1 r₀, hA, le_max_left _ _, fun v N R hR hstep hdef i hi hir => ?_⟩
  let D := fderiv ℝ (fun w => μ.val w)
  have hRone : 1 ≤ R := (le_max_left _ _).trans hR
  have hlocal (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) (hir : R ≤ ‖v i‖)
      (hjr : ‖v j‖ ≤ 3 * ‖v i‖) :
      ‖D (v i) - D (v j)‖ ≤ C * ‖v i‖ ^ (-β) := by
    exact strip_support_close_of_triangle_excess μ hK (le_max_left _ _) (le_max_right _ _)
      hangle hRone hir hjr (hdef i j hij hj)
      (hr₀ _ (((le_max_right _ _).trans hR).trans hir)).le
  have htrack := strip_norm_sub_le_of_double_radius v D N hRone hC.le hβ hstep
    (fun j k hjk hk hjR hkr _ => hlocal j k hjk hk hjR hkr)
    (fun j hj hjR hs => hlocal j N hj le_rfl hjR (by
      have hpos : 0 ≤ ‖v j‖ := norm_nonneg _
      linarith only [hs, hpos]))
    i hi hir
  exact htrack.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hRone) hir (neg_nonpos.mpr hβ.le)) hA.le)

/-- Two nested prefixes of a minimizing walk minimize between their respective endpoints. -/
private theorem strip_prefix_passageTime_eq_add {ω : Config 1} {x y : Vertex 1}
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

/-- Uniform closeness of supports from an endpoint of a minimizing walk to the full chord,
given the free passage time tests at the cutoff (pl:1323). -/
theorem exists_strip_geodesic_support_close (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) {K η : ℝ} (hK : 0 < K) (hη : 0 < η) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ), R₀ ≤ R →
      ∀ (ω : Config 1) {x y : Vertex 1},
      ∀ (p : (latticeGraph 1).Walk x y), walkCost ω p = passageTime ω x y →
        (∀ u ∈ p.support, ∀ v ∈ p.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ)) →
        ∀ z ∈ p.support, R ≤ ‖point z - point x‖ →
          ‖fderiv ℝ (fun w => μ.val w) (point z - point x) -
            fderiv ℝ (fun w => μ.val w) (point y - point x)‖ ≤ η := by
  obtain ⟨A, R₁, _hA, hR₁, htrack⟩ := exists_strip_support_tracking μ hC1 K hK
  have hlim : Tendsto (fun r : ℝ => A * r ^ (-(1 / 20) : ℝ)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).const_mul A
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hη))
  refine ⟨max R₁ r₀, hR₁.trans (le_max_left _ _), fun R hR ω x y p hp htest z hz hzR => ?_⟩
  let v (k : ℕ) := point (p.getVert k) - point x
  have hRone : 1 ≤ R := hR₁.trans ((le_max_left _ _).trans hR)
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
        ((by linarith only [hRone] : 0 ≤ R).trans (le_max_left _ _))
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
      exact_mod_cast strip_prefix_passageTime_eq_add p hp hij
    change μ.val (v i) + μ.val (v j - v i) - μ.val (v j) ≤ 3 * K * W
    linarith only [(abs_le.mp h1).1, (abs_le.mp h2').1, (abs_le.mp h3).2, hT]
  have hd := htrack v p.length R ((le_max_left _ _).trans hR) hstep hdef i hi hzR
  rw [hvN] at hd
  exact hd.trans (hr₀ R ((le_max_right _ _).trans hR)).le

end FPPCurvature
