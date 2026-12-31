/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Support
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitHeight
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import Mathlib.Algebra.Order.Round

/-! The terminal slope support controls local ordered chords near the terminal face (pl:1468). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal

private theorem cone_rounded_displacement (x : Vertex 1) (n : ℕ) (t : ℝ) :
    let W := (n : ℝ) - x.1
    let b := round (W * t + (x.2 0 : ℝ))
    let e := (b : ℝ) - x.2 0 - W * t
    point (vtx n b) - point x = W • pt2 1 t + e • pt2 0 1 := by
  intro W b e
  rw [powPatch_vtx_sub_point, Int.cast_natCast]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change W = W * 1 + e * 0
    ring
  · apply PiLp.ext
    intro i
    fin_cases i
    change (b : ℝ) - x.2 0 = W * t + e * 1
    dsimp only [e]
    ring

private theorem cone_rounded_support_gap (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {x : Vertex 1} {n : ℕ} (t : ℝ) (hW : 0 ≤ (n : ℝ) - x.1) :
    let W := (n : ℝ) - x.1
    let b := round (W * t + (x.2 0 : ℝ))
    let D := fderiv ℝ (fun v => μ.val v) (pt2 1 t)
    μ.val (point (vtx n b) - point x) - D (point (vtx n b) - point x) ≤ μ.val (pt2 0 1) := by
  intro W b D
  let e := (b : ℝ) - x.2 0 - W * t
  have he : |e| ≤ 1 / 2 := by
    rw [show e = (b : ℝ) - (W * t + x.2 0) by dsimp only [e]; ring, abs_sub_comm]
    exact abs_sub_round _
  have hD := fderiv_apply_le_norm μ (cone_pt2_one_ne_zero t) (hC1.1 _ (cone_pt2_one_ne_zero t))
  have hself : D (pt2 1 t) = μ.val (pt2 1 t) :=
    fderiv_apply_self μ (cone_pt2_one_ne_zero t) (hC1.1 _ (cone_pt2_one_ne_zero t))
  have ht := map_add_le_add μ.val (W • pt2 1 t) (e • pt2 0 1)
  have hl := hD (-(e • pt2 0 1))
  rw [map_neg, map_neg_eq_map, map_smul, smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs] at hl
  simp only [map_smul_eq_mul, Real.norm_eq_abs] at ht
  have hW' : 0 ≤ W := hW
  rw [abs_of_nonneg hW'] at ht
  have hd : point (vtx n b) - point x = W • pt2 1 t + e • pt2 0 1 :=
    cone_rounded_displacement x n t
  change μ.val (point (vtx n b) - point x) - D (point (vtx n b) - point x) ≤ _
  rw [hd, D.map_add, D.map_smul, D.map_smul, smul_eq_mul, smul_eq_mul, hself]
  linarith only [ht, hl, mul_le_mul_of_nonneg_right he (apply_nonneg μ.val (pt2 0 1))]

private theorem cone_terminal_price_lipschitz {μ : PtNorm 1} {κ η p : ℝ} {ψ : ℤ → ℝ}
    (hη : η ≤ κ) (hp : |p| ≤ μ.val (pt2 0 1) - 2 * κ)
    (hψ : ∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) (a b : ℤ) :
    |(-p * a + ψ a) - (-p * b + ψ b)| ≤ (μ.val (pt2 0 1) - κ) * |(a : ℝ) - b| := by
  rw [show (-p * a + ψ a) - (-p * b + ψ b) =
    -p * ((a : ℝ) - b) + (ψ a - ψ b) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_neg]
    have h := mul_le_mul_of_nonneg_right (show |p| + η ≤ μ.val (pt2 0 1) - κ by linarith only [hη,
      hp])
      (abs_nonneg ((a : ℝ) - b))
    rw [add_mul] at h
    linarith only [h, hψ a b])

/-- For all routes with the same price and near-optimality allowance, the same
price-selected derivative approximately supports each bounded chord. -/
theorem cone_exists_terminal_chord_bound (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {A₀ a κ B Λ T ε : ℝ} (hA₀ : 0 < A₀) (ha : 0 < a) (hκ : 0 < κ)
    (hB : 1 ≤ B) (hΛ : 2 ≤ Λ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ η M N : ℝ, 0 < η ∧ 1 ≤ M ∧ 1 ≤ N ∧
    ∀ {S : ℝ} {n K : ℕ} {z : Vertex 1} {ω : Config 1}
      {t p : ℝ} {ψ : ℤ → ℝ}, M ≤ S → N * S ≤ (n : ℝ) → 2 ≤ n →
      InStrip 0 n z → (n : ℝ) - z.1 ≤ Λ * S →
      PowRegularFrom μ n z K A₀ a (Real.sqrt S) ω →
      |t| ≤ T → deriv (slopeCost μ) t = p → |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      ∀ {i y : ℤ} (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) {j k : ℕ},
      PowNearTerminal n ω (fun y : ℤ => -p * y + ψ y) i y q 3 →
      j ≤ k → ‖point (q.getVert j) - point z‖ ≤ B * S →
      ‖point (q.getVert k) - point z‖ ≤ B * S →
      μ.val (point (q.getVert k) - point (q.getVert j)) -
        fderiv ℝ (fun v => μ.val v) (pt2 1 t) (point (q.getVert k) - point (q.getVert j)) ≤ ε * S :=
        by
  obtain ⟨B₀, M₀, hB₀, hM₀, hheight⟩ := powPatch_exists_exitHeight_bound μ A₀ a κ hA₀ ha hκ
  let V := max B Λ
  let Y := B₀ * V
  let W₀ := Λ + B
  let P := Y + W₀ * T + 1
  let H := B + W₀ + P
  let η := min κ (ε / (4 * P))
  let d := ε / (16 * A₀ * H)
  have hV : 1 ≤ V := hB.trans (le_max_left _ _)
  have hW₀ : 0 < W₀ := by dsimp only [W₀]; linarith only [hB, hΛ]
  have hY : 0 < Y := mul_pos hB₀ (zero_lt_one.trans_le hV)
  have hP : 0 < P := by dsimp only [P]; positivity
  have hH : B ≤ H := by dsimp only [H]; linarith only [hW₀, hP]
  have hHp : 0 < H := (zero_lt_one.trans_le hB).trans_le hH
  have hη : 0 < η := lt_min hκ (by positivity)
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨M₁, hM₁, hlocal⟩ := powPatch_local_estimates A₀ a d hA₀ ha hd
  let m := μ.val (pt2 0 1)
  let M := max M₀ (max M₁ (4 * (m + 3) / ε))
  let N := max 1 (10 * d * H)
  refine ⟨η, M, N, hη, hM₀.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro S n K z ω t p ψ hMS hNS hn hz hface hreg ht htp hp hψ i y q j k hroute hjk hj hk
  let x := q.getVert j
  let W := (n : ℝ) - x.1
  let b := round (W * t + (x.2 0 : ℝ))
  let e := (b : ℝ) - x.2 0 - W * t
  let D := fderiv ℝ (fun v => μ.val v) (pt2 1 t)
  have hS : 1 ≤ S := (hM₀.trans (le_max_left _ _)).trans hMS
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hS)
  have hx : InStrip 0 n x := contact_support_inStrip q hroute.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q j)
  have hb : InStrip 0 n (vtx n b) := ⟨Int.natCast_nonneg n, le_rfl⟩
  have hW : 0 ≤ W := sub_nonneg.mpr (by exact_mod_cast hx.2)
  have hWS : W ≤ W₀ * S := by
    have hh := (stripCompare_abs_fst_le_norm (point x - point z)).trans hj
    change |(x.1 : ℝ) - z.1| ≤ _ at hh
    dsimp only [W, W₀]
    linarith only [hface, (abs_le.mp hh).1]
  have hlarge : S ≤ V * S := le_mul_of_one_le_left hSp.le hV
  have hy : |(y : ℝ) - x.2 0| ≤ Y * S := by
    rw [show Y * S = B₀ * (V * S) by dsimp only [Y]; ring]
    have hnonneg : 0 ≤ V * S := by linarith only [hlarge, hS]
    exact hheight hz hreg (((le_max_left M₀ _).trans hMS).trans hlarge) (hsqrt.trans hlarge)
      (hface.trans ((mul_le_mul_of_nonneg_right (le_max_right B Λ) hSp.le).trans
        (by linarith only [hnonneg])))
      (hj.trans ((mul_le_mul_of_nonneg_right (le_max_left B Λ) hSp.le).trans
        (by linarith only [hnonneg])))
      (cone_terminal_price_lipschitz (min_le_left _ _) hp hψ) hroute
  have he : |e| ≤ 1 / 2 := by
    rw [show e = (b : ℝ) - (W * t + x.2 0) by dsimp only [e]; ring, abs_sub_comm]
    exact abs_sub_round _
  have hvert : |(b : ℝ) - x.2 0| ≤ (W₀ * T + 1) * S := by
    rw [show (b : ℝ) - x.2 0 = W * t + e by dsimp only [e]; ring]
    have hh := abs_add_le (W * t) e
    rw [abs_mul, abs_of_nonneg hW] at hh
    have hprod := mul_le_mul hWS ht (abs_nonneg _) (by positivity : 0 ≤ W₀ * S)
    linarith only [hh, hprod, he, hS]
  have hyb : |(y : ℝ) - b| ≤ P * S := by
    rw [show (y : ℝ) - b = ((y : ℝ) - x.2 0) - ((b : ℝ) - x.2 0) by ring]
    exact (abs_sub _ _).trans (by dsimp only [P]; linarith only [hy, hvert])
  have hexit (c : ℤ) (hc : |(c : ℝ) - x.2 0| ≤ P * S) :
      ‖point (vtx n c) - point z‖ ≤ H * S := by
    have h := norm_sub_le_norm_sub_add_norm_sub (point (vtx n c)) (point x) (point z)
    have hc' : point (vtx n c) - point x = pt2 W ((c : ℝ) - x.2 0) := by
      rw [powPatch_vtx_sub_point, Int.cast_natCast]
    rw [hc'] at h
    have hnorm := pow_norm_pt2_le W ((c : ℝ) - x.2 0)
    rw [abs_of_nonneg hW] at hnorm
    dsimp only [H]
    linarith only [h, hnorm, hWS, hj, hc]
  have hYz := hexit y (hy.trans (by dsimp only [P]; nlinarith only [mul_pos hW₀ hT, hSp]))
  have hBz := hexit b (hvert.trans (by dsimp only [P]; nlinarith only [hY, hSp]))
  have hHS : S ≤ H * S := le_mul_of_one_le_left hSp.le (hB.trans hH)
  have hbound {u v : Vertex 1} (hu : ‖point u - point z‖ ≤ H * S)
      (hv : ‖point v - point z‖ ≤ H * S) := hlocal hz hreg
    ((((le_max_left M₁ _).trans (le_max_right M₀ _)).trans hMS).trans hHS) (hsqrt.trans hHS) hu hv
  have hBH := mul_le_mul_of_nonneg_right hH hSp.le
  have hwidth : 10 * d * (H * S) ≤ (n : ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hSp.le).trans hNS
  have hupper := (abs_le.mp ((hbound (hj.trans hBH) hBz).2.1 hx hb hwidth)).2
  have hcmp := powPatch_suffix_cost_le_stripTime hroute j
    (contact_stripTime_lt_top (by exact_mod_cast hn) ω hx hb).ne
  have hround := cone_rounded_support_gap μ hC1 t hW
  change μ.val (point (vtx n b) - point x) - D (point (vtx n b) - point x) ≤ m at hround
  have hdiff : D (point (vtx n y) - point x) - D (point (vtx n b) - point x) =
      p * ((y : ℝ) - b) := by
    have hchart (c : ℤ) :
        D (point (vtx n c) - point x) = W * D (pt2 1 0) + ((c : ℝ) - x.2 0) * p := by
      have hh := cone_support_apply_pt2 μ hC1 t W ((c : ℝ) - x.2 0)
      rw [htp] at hh
      rw [powPatch_vtx_sub_point, Int.cast_natCast]
      exact hh
    rw [hchart y, hchart b]
    ring
  have hpert := (le_abs_self _).trans ((hψ b y).trans
    (mul_le_mul_of_nonneg_left ((abs_sub_comm (b : ℝ) y).symm ▸ hyb) hη.le))
  have hrest : (walkCost ω (q.drop j) : ℝ) - D (point (vtx n y) - point x) ≤
      m + A₀ * d * (H * S) + η * (P * S) + 3 := by
    change (walkCost ω (q.drop j) : ℝ) + (-p * y + ψ y) ≤
      (stripTime 0 n ω x (vtx n b)).toReal + (-p * b + ψ b) + 3 at hcmp
    linarith only [hcmp, hupper, hround, hdiff, hpert]
  have hgap := powPatch_support_gap_of_suffix
    (fun hu hv => (hbound hu hv).1) q hjk (hj.trans hBH) (hk.trans hBH) hYz D
    (fderiv_apply_le_norm μ (cone_pt2_one_ne_zero t) (hC1.1 _ (cone_pt2_one_ne_zero t))) hrest
  have herr : A₀ * d * (H * S) = ε * S / 16 := by dsimp only [d]; field_simp
  have hpert' := mul_le_mul_of_nonneg_right (min_le_right κ (ε / (4 * P)))
    (by positivity : 0 ≤ P * S)
  have heq : ε / (4 * P) * (P * S) = ε * S / 4 := by field_simp
  rw [heq] at hpert'
  have hm := (div_le_iff₀ hε).mp (((le_max_right M₁ _).trans (le_max_right M₀ _)).trans hMS)
  rw [herr] at hgap
  change _ - D _ ≤ _
  linarith only [hgap, hpert', hm, mul_pos hε hSp]

end FPPCurvature
