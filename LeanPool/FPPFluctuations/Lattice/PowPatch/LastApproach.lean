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
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The last approach to the switch contains the whole prefix in its `3S` ball. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- The first point outside the given radius is at most one unit beyond it. -/
theorem powPatch_first_radius {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E)
    {N : ℕ} {R : ℝ} (hR : 0 < R) (hstart : x 0 = 0) (hend : R ≤ ‖x N‖)
    (hstep : ∀ i < N, ‖x (i + 1) - x i‖ ≤ 1) :
    ∃ i ≤ N, R ≤ ‖x i‖ ∧ ‖x i‖ ≤ R + 1 ∧ ∀ j < i, ‖x j‖ < R := by
  classical
  have hex : ∃ i, R ≤ ‖x i‖ := ⟨N, hend⟩
  let i := Nat.find hex
  have hi : R ≤ ‖x i‖ := Nat.find_spec hex
  have hiN := Nat.find_min' hex hend
  have hprev (j : ℕ) (hj : j < i) : ‖x j‖ < R := lt_of_not_ge (Nat.find_min hex hj)
  have hip : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega, hstart, norm_zero] at hi
    exact hR.not_ge hi
  have hs := hstep (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at hs
  have ht := norm_le_norm_sub_add (x i) (x (i - 1))
  exact ⟨i, hiN, hi, by linarith only [hs, ht, hprev (i - 1) (by omega)], hprev⟩

private theorem powPatch_cost_near_ray (μ : PtNorm 1) {L α E : ℝ} {w e : Pt 1}
    (hL : 0 ≤ L) (hb : ∀ x, μ.val x ≤ L * ‖x‖) (he : ‖e‖ = 1) (hα : 0 ≤ α)
    (hw : ‖w - α • e‖ ≤ E) :
    |μ.val w - μ.val e * ‖w‖| ≤ 2 * L * E := by
  have h₁ := (μ.val.norm_sub_map_le_sub w (α • e)).trans (hb _)
  have h₂ := (μ.val.norm_sub_map_le_sub (α • e) w).trans (hb _)
  have h₃ := abs_norm_sub_norm_le w (α • e)
  have hαμ : μ.val (α • e) = α * μ.val e := by rw [map_smul_eq_mul, Real.norm_eq_abs,
                                                 abs_of_nonneg hα]
  rw [hαμ] at h₁ h₂
  rw [norm_sub_rev (α • e) w] at h₂
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, he, mul_one] at h₃
  have hμ₀ : 0 ≤ μ.val e := apply_nonneg μ.val _
  have hμ₁ : μ.val e ≤ L := by simpa only [he, mul_one] using hb e
  have hLE := mul_le_mul_of_nonneg_left hw hL
  have h₁' := (le_abs_self (μ.val w - α * μ.val e)).trans (by simpa only [Real.norm_eq_abs] using
                                                                h₁)
  have h₂' := (le_abs_self (α * μ.val e - μ.val w)).trans (by simpa only [Real.norm_eq_abs] using
                                                                h₂)
  have hE : 0 ≤ E := (norm_nonneg _).trans hw
  have h₄ := mul_le_mul_of_nonneg_left ((abs_le.mp (h₃.trans hw)).1) hμ₀
  have h₅ := mul_le_mul_of_nonneg_left ((abs_le.mp (h₃.trans hw)).2) hμ₀
  have h₆ := mul_le_mul_of_nonneg_right hμ₁ hE
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁', h₂', h₄, h₅, h₆, hLE]

/-- The terminal piece of the incoming prefix starts at radius `4S` up to one step. No vertex
before it can be in the `3S` ball once the route follows the incoming ray. -/
theorem powPatch_last_approach (μ : PtNorm 1) (A a : ℝ) (hA : 0 < A) (ha : 0 < a) :
    ∃ ε₀ S₀ : ℝ, 0 < ε₀ ∧ 12 ≤ S₀ ∧ ∀ {ε S : ℝ} {n K : ℕ} {ω : Config 1}
      {f : ℤ → ℝ} {j y : ℤ} {q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)} {r : ℕ} {e : Pt 1},
      0 < ε → ε ≤ ε₀ → S₀ ≤ S → r ≤ q.length →
      let z := q.getVert r
      20 * S < (z.1 : ℝ) → ‖e‖ = 1 → PowHalfLineNear q r z e S ε →
      PowRegularFrom μ n z K A a (Real.sqrt S) ω → PowNearTerminal n ω f j y q 3 →
      ∃ s ≤ r, 4 * S ≤ ‖point (q.getVert s) - point z‖ ∧
        ‖point (q.getVert s) - point z‖ ≤ 4 * S + 1 ∧
        (∀ k, s < k → k ≤ r → ‖point (q.getVert k) - point z‖ < 4 * S) ∧
        ∀ k < s, 3 * S < ‖point (q.getVert k) - point z‖ := by
  obtain ⟨b, L, hb, hL, hμ⟩ := PtNorm.exists_bounds μ
  let ε₀ := min 1 (b / (16 * L))
  let d := min (1 / 10) (b / (60 * A))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM, htriangle⟩ := powPatch_triangle_of_regularFrom μ A a d hA ha hd
  let S₀ := max 12 (max M (12 / b))
  refine ⟨ε₀, S₀, lt_min one_pos (by positivity), le_max_left _ _, ?_⟩
  intro ε S n K ω f j y q r e hε hε₀ hS₀ hr z hzleft he hray hreg hroute
  have hS : 12 ≤ S := (le_max_left _ _).trans hS₀
  have hSp : 0 < S := by linarith only [hS]
  have hz : InStrip 0 n z := contact_support_inStrip q hroute.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
  have hstart : 4 * S ≤ ‖point (q.getVert (r - r)) - point z‖ := by
    rw [Nat.sub_self, Walk.getVert_zero]
    have h := stripCompare_abs_fst_le_norm (point (vtx 0 j) - point z)
    change |((0 : ℤ) : ℝ) - z.1| ≤ _ at h
    rw [Int.cast_zero] at h
    linarith only [h, neg_abs_le ((0 : ℝ) - z.1), hzleft, hS]
  obtain ⟨k, hk, hk₁, hk₂, hafter⟩ := powPatch_first_radius
    (fun k : ℕ => point (q.getVert (r - k)) - point z) (by positivity : 0 < 4 * S)
    (by simp [z]) hstart (fun k hk => by
      have h := q.adj_getVert_succ (i := r - (k + 1)) (by omega)
      rw [show r - (k + 1) + 1 = r - k by omega] at h
      rw [sub_sub_sub_cancel_right]
      exact (norm_point_sub_point_of_adj h).le)
  let s := r - k
  have hsr : s ≤ r := Nat.sub_le _ _
  refine ⟨s, hsr, hk₁, hk₂, ?_, ?_⟩
  · intro j hjs hjr
    simpa only [Nat.sub_sub_self hjr] using hafter (r - j) (by omega)
  · intro j hjs
    by_contra! hj
    have hn (m : ℕ) (hm : m ≤ r) (hnear : ‖point (q.getVert m) - point z‖ ≤ 5 * S) :
        |μ.val (point z - point (q.getVert m)) - μ.val e * ‖point z - point (q.getVert m)‖| ≤
          2 * L * (ε ^ 2 * S) := by
      obtain ⟨α, hα, hclose⟩ := hray.1 m hm hnear
      have heq : point z - point (q.getVert m) - α • e = -(point (q.getVert m) - (point z - α • e))
      := by abel
      exact powPatch_cost_near_ray μ hL.le (fun x => (hμ x).2) he hα
        (by rwa [heq, norm_neg])
    have hs₅ : ‖point (q.getVert s) - point z‖ ≤ 5 * S := hk₂.trans (by linarith only [hS])
    have hj₅ : ‖point (q.getVert j) - point z‖ ≤ 5 * S := hj.trans (by linarith only [hS])
    have hMR : M ≤ 5 * S := (le_max_left M _).trans ((le_max_right 12 _).trans
      (hS₀.trans (by linarith only [hS])))
    have hl : Real.sqrt S ≤ 5 * S := (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only
    [hS]))).trans
      (by linarith only [hS])
    have hnwidth : 10 * d * (5 * S) ≤ (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (min_le_left (1 / 10 : ℝ) (b / (60 * A))) hSp.le
      have hz' : (z.1 : ℝ) ≤ n := by exact_mod_cast hz.2
      linarith only [h, hzleft, hz', hS]
    have her : 3 * (A * d * (5 * S)) + 3 ≤ b * S / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 60 * A)).mp (min_le_right (1 / 10 : ℝ) (b / (60 *
      A)))
      have h' := (div_le_iff₀ hb).mp ((le_max_right M (12 / b)).trans
        ((le_max_right 12 _).trans hS₀))
      linarith only [mul_le_mul_of_nonneg_right h hSp.le, h']
    have ht := htriangle hz hreg hMR hl hnwidth hroute hjs.le hsr hj₅ hs₅
      (by simp [z, hSp.le])
    have hcost_s := (abs_le.mp (hn s hsr hs₅)).1
    have hcost_j := (abs_le.mp (hn j (hjs.le.trans hsr) hj₅)).2
    rw [norm_sub_rev (point z)] at hcost_s hcost_j
    have hμe : b ≤ μ.val e := by simpa only [he, mul_one] using (hμ e).1
    have hδscale : 4 * L * (ε ^ 2 * S) ≤ b * S / 4 := by
      have hε1 := hε₀.trans (min_le_left _ _)
      have hεb := (le_div_iff₀ (by positivity : 0 < 16 * L)).mp (hε₀.trans (min_le_right _ _))
      have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε1, hε]
      have hsq' := mul_le_mul_of_nonneg_right hsq (show 0 ≤ L * S by positivity)
      linarith only [hsq', mul_le_mul_of_nonneg_right hεb hSp.le]
    have hμ₀ : 0 ≤ μ.val e := apply_nonneg μ.val _
    have hmul₁ := mul_le_mul_of_nonneg_left hk₁ hμ₀
    have hmul₂ := mul_le_mul_of_nonneg_left hj hμ₀
    have hmul₃ := mul_le_mul_of_nonneg_right hμe hSp.le
    have hbp := mul_pos hb hSp
    have hnon := apply_nonneg μ.val (point (q.getVert s) - point (q.getVert j))
    nlinarith only [ht, hcost_s, hcost_j, hnon, hmul₁, hmul₂, hmul₃, her, hδscale, hbp]

end FPPLattice
