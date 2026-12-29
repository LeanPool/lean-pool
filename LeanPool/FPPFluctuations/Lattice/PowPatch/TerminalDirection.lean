/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.PowPatch.Direction
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitCost
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitHeight
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.PowPatch.Terminal
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! The two rays when the switch is within `10S` of the terminal face. -/

public section

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- A cut at distance at most one from the switch shares its half-lines at an absolute cost of
one in the distance tolerance. -/
theorem powPatch_halfLineNear_of_chords {u v z : Vertex 1} {q : (latticeGraph 1).Walk u v}
    {r : ℕ} {e : Pt 1} {ε S : ℝ} (hcut : ‖point (q.getVert r) - point z‖ ≤ 1)
    (hεS : 2 ≤ ε ^ 2 * S)
    (hfirst : ∀ j ≤ r, ‖point (q.getVert j) - point z‖ ≤ 5 * S →
      let w := point (q.getVert r) - point (q.getVert j)
      ‖w - ‖w‖ • e‖ ≤ ε ^ 2 / 2 * S)
    (hsecond : ∀ j, r ≤ j → j ≤ q.length → ‖point (q.getVert j) - point z‖ ≤ 5 * S →
      let w := point (q.getVert j) - point (q.getVert r)
      ‖w - ‖w‖ • e‖ ≤ ε ^ 2 / 2 * S) : PowHalfLineNear q r z e S ε := by
  constructor
  · intro j hj hnear
    let w := point (q.getVert r) - point (q.getVert j)
    refine ⟨‖w‖, norm_nonneg _, ?_⟩
    have he : point (q.getVert j) - (point z - ‖w‖ • e) =
        (point (q.getVert r) - point z) - (w - ‖w‖ • e) := by dsimp [w]; abel
    rw [he]
    have h := (norm_sub_le _ _).trans (add_le_add hcut (hfirst j hj hnear))
    linarith only [h, hεS]
  · intro j hj hjq hnear
    let w := point (q.getVert j) - point (q.getVert r)
    refine ⟨‖w‖, norm_nonneg _, ?_⟩
    have he : point (q.getVert j) - (point z + ‖w‖ • e) =
        (point (q.getVert r) - point z) + (w - ‖w‖ • e) := by dsimp [w]; abel
    rw [he]
    have h := (norm_add_le _ _).trans (add_le_add hcut (hsecond j hj hjq hnear))
    linarith only [h, hεS]

/-- Near the terminal face every eligible route uses the tangent-slope direction, with the
same error parameters for any cut at distance at most one from the switch. -/
theorem powPatch_terminal_halfLines (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (A a ε : ℝ) (hA : 0 < A) (ha : 0 < a) (hε : 0 < ε) :
    ∃ η S₀ : ℝ, 0 < η ∧ 1 ≤ S₀ ∧ ∀ {n K : ℕ} {z : Vertex 1} {S t p : ℝ} {ω : Config 1}
      (ψ : ℤ → ℝ), S₀ ≤ S → 2 ≤ n → InStrip 0 n z → 20 * S < (z.1 : ℝ) →
      (n : ℝ) - z.1 ≤ 10 * S → PowRegularFrom μ n z K A a (Real.sqrt S) ω →
      |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let e := ‖pt2 1 t‖⁻¹ • pt2 1 t
      ‖e‖ = 1 ∧ 1 / 2 ≤ e.fst ∧ ∀ {i y : ℤ} (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
        (r : ℕ), ‖point (q.getVert r) - point z‖ ≤ 1 →
        PowNearTerminal n ω (fun y : ℤ => -p * y + ψ y) i y q 3 → PowHalfLineNear q r z e S ε := by
  obtain ⟨δ, hδ, hray⟩ := powPatch_ray_of_support_excess μ hstrict hC1
    (by positivity : 0 < ε ^ 2 / 2) (by norm_num : (0 : ℝ) < 6)
  obtain ⟨k, hk, hpen⟩ := powPatch_exists_penalty_gap μ hstrict hC1
  obtain ⟨B, M₁, hB, hM₁, hheight⟩ := powPatch_exists_exitHeight_bound μ A a k hA ha hk
  let R₀ := B + 40
  let d := min (1 / 50) (δ / (4 * A * (45 + 2 * R₀)))
  let η := min (k / 2) (δ / (8 * (B + 23)))
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith only [hB]
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨M₂, _, hcost⟩ := powPatch_exit_reduced_cost_le μ hC1 A a d B hA ha hd
  obtain ⟨M₃, _, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  let C := μ.val (pt2 0 1) + 3
  let S₀ := max M₁ (max M₂ (max M₃ (max (2 * C / δ) (2 / ε ^ 2))))
  have hM₁S : M₁ ≤ S₀ := le_max_left _ _
  have hM₂S : M₂ ≤ S₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃S : M₃ ≤ S₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hmax : max (2 * C / δ) (2 / ε ^ 2) ≤ S₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨η, S₀, hη, hM₁.trans hM₁S, ?_⟩
  intro n K z S t p ω ψ hS₀ hn hz hzleft hface hreg ht hp hψ e
  have hS : 1 ≤ S := (hM₁.trans hM₁S).trans hS₀
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hl : Real.sqrt S ≤ S := Real.sqrt_le_self_iff.mpr (Or.inr hS)
  have hεS : 2 ≤ ε ^ 2 * S := by
    have h := (le_max_right (2 * C / δ) (2 / ε ^ 2)).trans (hmax.trans hS₀)
    exact (by simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp h)
  have hCs : C ≤ δ / 2 * S := by
    have h := (le_max_left (2 * C / δ) (2 / ε ^ 2)).trans (hmax.trans hS₀)
    have h' := (div_le_iff₀ hδ).mp h
    linarith only [h']
  have htv : pt2 1 t ≠ 0 := by
    intro he
    have h := congrArg (fun w : Pt 1 => w.fst) he
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  have het : ‖pt2 1 t‖ ≤ 2 := by
    rw [apGeom_pt2_norm]
    have ht₂ : t ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := (sq_le_sq).mpr (by
      simpa only [abs_of_pos (by norm_num : 0 < (3 / 2 : ℝ))] using ht)
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith only [ht₂]⟩
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) htv
  have hev : 1 / 2 ≤ e.fst := by
    change 1 / 2 ≤ ‖pt2 1 t‖⁻¹ * 1
    rw [mul_one, ← one_div]
    exact one_div_le_one_div_of_le (norm_pos_iff.mpr htv) het
  refine ⟨he, hev, ?_⟩
  intro i y q r hcut hroute
  let L := fderiv ℝ (fun w => μ.val w) (pt2 1 t)
  let R := R₀ * S
  have hLs : fderiv ℝ (fun w => μ.val w) e = L := fderiv_smul_eq μ
    (inv_pos.mpr (norm_pos_iff.mpr htv))
  have hL : ∀ w, L w ≤ μ.val w := fderiv_apply_le_norm μ htv (hC1.1 _ htv)
  have hwin : 450 * d * S ≤ (n : ℝ) := by
    have hd' := mul_le_mul_of_nonneg_right
      (min_le_left (1 / 50 : ℝ) (δ / (4 * A * (45 + 2 * R₀)))) hSpos.le
    have hz' : (z.1 : ℝ) ≤ n := by exact_mod_cast hz.2
    linarith only [hd', hz', hzleft, hS]
  have hsmall : 45 * A * d * S + (2 * η) * ((B + 23) * S) + 2 * (A * d * R) ≤ δ / 2 * S := by
    have hd' := (le_div_iff₀ (by positivity : 0 < 4 * A * (45 + 2 * R₀))).mp (min_le_right _ _ :
      d ≤ δ / (4 * A * (45 + 2 * R₀)))
    have hη' := (le_div_iff₀ (by positivity : 0 < 8 * (B + 23))).mp (min_le_right _ _ :
      η ≤ δ / (8 * (B + 23)))
    have hdS := mul_le_mul_of_nonneg_right hd' hSpos.le
    have hηS := mul_le_mul_of_nonneg_right hη' hSpos.le
    dsimp [R]
    linarith only [hdS, hηS]
  have hcut' : ‖point (q.getVert r) - point z‖ ≤ 5 * S := hcut.trans (by linarith only [hS])
  have hpen' := hpen t p η ψ ht (min_le_left _ _) hp hψ
  have hheight' (j : ℕ) (hj : ‖point (q.getVert j) - point z‖ ≤ 5 * S) :
      |(y : ℝ) - (q.getVert j).2 0| ≤ B * S :=
    hheight hz hreg (hM₁S.trans hS₀) hl hface hj (fun b b' => (hpen' b b').1) hroute
  have hS_R : S ≤ R := le_mul_of_one_le_left hSpos.le hR₀
  have hball : 5 * S ≤ R := by
    have h : 5 ≤ R₀ := by dsimp [R₀]; linarith only [hB]
    exact mul_le_mul_of_nonneg_right h hSpos.le
  have hy : ‖point (vtx n y) - point z‖ ≤ R := by
    let x := q.getVert r
    have ht₁ := (stripCompare_abs_fst_le_norm (point x - point z)).trans hcut'
    change |(x.1 : ℝ) - z.1| ≤ _ at ht₁
    have hD₁ : (n : ℝ) - x.1 ≤ 15 * S := by linarith only [hface, (abs_le.mp ht₁).1]
    have hx : InStrip 0 n x := contact_support_inStrip q hroute.1
      ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
    have hD₀ : 0 ≤ (n : ℝ) - x.1 := sub_nonneg.mpr (by exact_mod_cast hx.2)
    have hD := pow_norm_pt2_le ((n : ℝ) - x.1) ((y : ℝ) - x.2 0)
    rw [abs_of_nonneg hD₀] at hD
    have hch := powPatch_vtx_sub_point x (n : ℤ) y
    rw [Int.cast_natCast] at hch
    rw [← hch] at hD
    have htri := norm_sub_le_norm_sub_add_norm_sub (point (vtx n y)) (point x) (point z)
    have hh := hheight' r hcut'
    change ‖point x - point z‖ ≤ 5 * S at hcut'
    change |(y : ℝ) - x.2 0| ≤ B * S at hh
    dsimp [R, R₀]
    linarith only [htri, hD, hD₁, hh, hcut', hS]
  have hchord (j m : ℕ) (hjm : j ≤ m) (hj : ‖point (q.getVert j) - point z‖ ≤ 5 * S)
      (hm : ‖point (q.getVert m) - point z‖ ≤ 5 * S) :
      let w := point (q.getVert m) - point (q.getVert j)
      ‖w‖ ≤ 6 * S → ‖w - ‖w‖ • e‖ ≤ ε ^ 2 / 2 * S := by
    intro w hw
    have hcost' := hcost hn hz hreg (hM₂S.trans hS₀) hl hface hj ht hη.le hwin
      (hheight' j hj) (fun b b' => (hpen' b b').2) hroute
    have hlocal' {u v : Vertex 1} (hu : ‖point u - point z‖ ≤ R)
        (hv : ‖point v - point z‖ ≤ R) :=
      (hlocal hz hreg (hM₃S.trans (hS₀.trans hS_R)) (hl.trans hS_R) hu hv).1
    have hgap :=
      powPatch_support_gap_of_suffix hlocal' q hjm (hj.trans hball) (hm.trans hball) hy L hL hcost'
    apply hray w e S he hSpos hw
    rw [hLs]
    linarith only [hgap, hsmall, hCs]
  apply powPatch_halfLineNear_of_chords hcut hεS
  · intro j hj hnear
    apply hchord j r hj hnear hcut'
    have h := norm_sub_le_norm_sub_add_norm_sub (point (q.getVert r)) (point z) (point (q.getVert
    j))
    rw [norm_sub_rev (point z)] at h
    linarith only [h, hcut, hnear, hS]
  · intro j hj _ hnear
    apply hchord r j hj hcut' hnear
    have h := norm_sub_le_norm_sub_add_norm_sub (point (q.getVert j)) (point z) (point (q.getVert
    r))
    rw [norm_sub_rev (point z)] at h
    linarith only [h, hcut, hnear, hS]

end FPPLattice
