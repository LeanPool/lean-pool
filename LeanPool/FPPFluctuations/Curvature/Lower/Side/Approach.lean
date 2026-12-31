/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm

/-! No earlier part of the minimizing route enters the transversal window (pl:1506). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph Set

theorem side_exists_no_early_visit (μ : PtNorm 1) {A₀ a lo L B A : ℝ}
    (hA₀ : 0 < A₀) (ha : 0 < a) (hlo : 0 < lo) (hL : 0 < L)
    (hμ : ∀ u : Pt 1, lo * ‖u‖ ≤ μ.val u ∧ μ.val u ≤ L * ‖u‖)
    (hB : 0 < B) (hA : B ≤ A) (hfar : L * B + 4 ≤ lo * (3 * A - 5) / 4) :
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ {n K : ℕ} {S : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {j y : ℤ} {Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)} {k r : ℕ},
      S₀ ≤ S → (A + 1) * S ≤ (n : ℝ) → k ≤ r →
      let z := Q.getVert r
      PowRegularFrom μ n z K A₀ a (Real.sqrt S) ω →
      PowNearTerminal n ω f j y Q 3 →
      (A - 1) * S ≤ ‖point (Q.getVert k) - point z‖ →
      ‖point (Q.getVert k) - point z‖ ≤ A * S →
      ∀ m < k, B * S < ‖point (Q.getVert m) - point z‖ := by
  let d := min (lo / (12 * A₀)) (1 / 10)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨M, hM, htriangle⟩ := powPatch_triangle_of_regularFrom μ A₀ a d hA₀ ha hd
  refine ⟨M, hM, ?_⟩
  intro n K S ω f j y Q k r hS hn hkr z hreg hnear hdist hdist' m hm
  by_contra! hclose
  have hS' := hM.trans hS
  have hS₀ : 0 ≤ S := zero_le_one.trans hS'
  have hR : S ≤ (A + 1) * S := by nlinarith only [hB, hA, hS₀]
  have hcut : Real.sqrt S ≤ S := Real.sqrt_le_self_iff.mpr (Or.inr hS')
  have hwidth : 10 * d * ((A + 1) * S) ≤ (n : ℝ) := by
    apply le_trans _ hn
    have hh := min_le_right (lo / (12 * A₀)) (1 / 10)
    nlinarith only [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ (A + 1) * S by linarith only [hR, hS₀])]
  have hz : InStrip 0 n z := contact_support_inStrip Q hnear.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support Q r)
  have hA' : A * S ≤ (A + 1) * S := by linarith only [hS₀]
  have htri := htriangle hz hreg (hS.trans hR) (hcut.trans hR) hwidth hnear hm.le hkr
    (hclose.trans ((mul_le_mul_of_nonneg_right hA hS₀).trans hA')) (hdist'.trans hA')
    (by rw [sub_self, norm_zero]; exact hS₀.trans hR)
  have hup := (hμ (point z - point (Q.getVert m))).2
  have hlo' := (hμ (point z - point (Q.getVert k))).1
  rw [norm_sub_rev (point z)] at hup hlo'
  have hsum : lo * ((A - 1) * S) - L * (B * S) ≤ 3 * (A₀ * d * ((A + 1) * S)) + 3 := by
    linarith only [htri, hup, hlo', mul_le_mul_of_nonneg_left hdist hlo.le,
      mul_le_mul_of_nonneg_left hclose hL.le,
      apply_nonneg μ.val (point (Q.getVert k) - point (Q.getVert m))]
  have herr : 3 * (A₀ * d * ((A + 1) * S)) ≤ lo * ((A + 1) * S) / 4 := by
    have hd' := (le_div_iff₀ (by positivity : 0 < 12 * A₀)).mp (min_le_left (lo / (12 * A₀)) (1 /
      10))
    nlinarith only [mul_le_mul_of_nonneg_right hd' (hS₀.trans hR)]
  have hh := mul_le_mul_of_nonneg_right hfar hS₀
  nlinarith only [hsum, herr, hh, hS']

end FPPCurvature
