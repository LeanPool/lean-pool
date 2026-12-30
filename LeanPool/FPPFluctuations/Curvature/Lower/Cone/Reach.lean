/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Estimate
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Interior
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm

/-! Reaching bounded displacements from the last approach to a switch (pl:1508–1514). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph
open scoped ENNReal

/-- The gap estimate on an incoming route gives the reach estimate from its last
approach. The Taylor constant comes before the approach radius. -/
theorem cone_exists_reach_bound (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {A₀ a R : ℝ} (hA₀ : 0 < A₀) (ha : 0 < a) (hR : 1 ≤ R) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ {A θ : ℝ}, 2 ≤ A → 0 < θ →
      ∃ δ M N : ℝ, 0 < δ ∧ 1 ≤ M ∧ 1 ≤ N ∧
      ∀ {S : ℝ} {n K : ℕ} {ω : Config 1} {z : Vertex 1} {i : ℤ} {u : Vertex 1}
        (q : (latticeGraph 1).Walk (vtx 0 i) u) {r : ℕ} {w : Pt 1},
        M ≤ S → N * S ≤ (n : ℝ) → A * S ≤ (z.1 : ℝ) →
        InStrip 0 n z → PowRegularFrom μ n z K A₀ a (Real.sqrt S) ω →
        IsStripWalk 0 n q → r ≤ q.length → w ≠ 0 →
        ‖point (q.getVert r) - point z‖ ≤ 1 →
        (∀ k, k ≤ r → ‖point (q.getVert k) - point z‖ ≤ A * S →
          μ.val (point (q.getVert r) - point (q.getVert k)) -
            fderiv ℝ (fun v => μ.val v) w (point (q.getVert r) - point (q.getVert k)) ≤ δ * S) →
        ∃ k ≤ r, (A - 1) * S ≤ ‖point (q.getVert k) - point z‖ ∧
          (∀ j, k ≤ j → j ≤ r → ‖point (q.getVert j) - point z‖ ≤ (A + 1) * S) ∧
          ∀ x : Vertex 1, InStrip 0 n x → ‖point x - point z‖ ≤ R * S →
            (stripTime 0 n ω (q.getVert k) x).toReal ≤
              (stripTime 0 n ω (q.getVert k) (q.getVert r)).toReal +
                fderiv ℝ (fun v => μ.val v) w (point x - point z) +
                (Cr * A ^ (-(1 : ℝ) / 4) + θ) * S := by
  obtain ⟨_, L, _, hL, hμ⟩ := PtNorm.exists_bounds μ
  obtain ⟨C, hC, hTaylor⟩ := cone_exists_taylor_bound μ hC1
  let R₁ := R + 1
  have hR₁ : 0 < R₁ := by dsimp only [R₁]; linarith only [hR]
  let Cr := C * (8 * R₁) ^ (1 / 4 : ℝ) * R₁
  refine ⟨Cr, by dsimp only [Cr]; positivity, ?_⟩
  intro A θ hA hθ
  let H := max A R
  let d := θ / (8 * A₀ * H)
  have hHp : 0 < H := (by linarith only [hA] : 0 < A).trans_le (le_max_left _ _)
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨M₀, hM₀, hlocal⟩ := powPatch_local_estimates A₀ a d hA₀ ha hd
  obtain ⟨δ, hδ, hclose⟩ := cone_exists_deriv_close μ hC1
    (show 0 < θ / (4 * R₁) by positivity)
  let M := max M₀ (max 2 (2 * L / θ))
  let N := max 1 (10 * d * H)
  refine ⟨δ, M, N, hδ, hM₀.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro S n K ω z i u q r w hMS hNS hleft hz hreg hq hr hw hcut hgap
  have hS : 2 ≤ S := ((le_max_left (2 : ℝ) _).trans (le_max_right M₀ _)).trans hMS
  have hSp : 0 < S := by linarith only [hS]
  have hAS : (A - 1) * S + 1 ≤ A * S := by linarith only [hS]
  have hρ : 1 < (A - 1) * S := by nlinarith only [hS, hA, hSp]
  obtain ⟨k, hk, hkL, hkU, hlast⟩ := cone_last_radius q hr
    (hcut.trans_lt hρ) (by linarith only [hleft, cone_radius_ge_column (z := z) i, hS])
  have hkA := hkU.trans hAS
  refine ⟨k, hk, hkL, ?_, ?_⟩
  · intro j hkj hjr
    rcases hkj.eq_or_lt with rfl | hkj
    · exact hkA.trans (by linarith only [hS])
    · exact (hlast j hkj hjr).le.trans (by linarith only [hS])
  intro x hx hxR
  let b := q.getVert k
  let c := q.getVert r
  let v := point c - point b
  let h := point x - point c
  let D := fderiv ℝ (fun v => μ.val v) w
  let F := fderiv ℝ (fun v => μ.val v) v
  have hv : A * S / 4 ≤ ‖v‖ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (point b) (point c) (point z)
    rw [norm_sub_rev (point b) (point c)] at hh
    change _ ≤ ‖v‖ + _ at hh
    have hprod := mul_le_mul_of_nonneg_right hA hSp.le
    linarith only [hh, hkL, hcut, hprod, hS]
  have hv' : S / 4 ≤ ‖v‖ := (by nlinarith only [hA, hSp] : S / 4 ≤ A * S / 4).trans hv
  have hvp : 0 < ‖v‖ := (by positivity : 0 < S / 4).trans_le hv'
  have hv₀ := norm_pos_iff.mp hvp
  have hh : ‖h‖ ≤ R₁ * S := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (point x) (point z) (point c)
    rw [norm_sub_rev (point z) (point c)] at htri
    dsimp only [R₁]
    linarith only [htri, hxR, hcut, hS]
  have hDF : ‖F - D‖ ≤ θ / (4 * R₁) := hclose hSp hv' hw (hgap k hk hkA)
  have herror : (F - D) h ≤ θ * S / 4 := calc
    _ ≤ ‖F - D‖ * ‖h‖ := (le_abs_self _).trans ((F - D).le_opNorm h)
    _ ≤ θ / (4 * R₁) * (R₁ * S) := mul_le_mul hDF hh (norm_nonneg _) (by positivity)
    _ = _ := by field_simp
  have hratio : 2 * ‖h‖ / ‖v‖ ≤ 8 * R₁ * A⁻¹ := by
    have hAp : 0 < A := by linarith only [hA]
    apply (div_le_iff₀ hvp).mpr
    have hmult := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 8 * R₁ * A⁻¹)
    have he : 8 * R₁ * A⁻¹ * (A * S / 4) = 2 * (R₁ * S) := by field_simp; norm_num
    linarith only [hmult, he, hh]
  have hTaylor' : μ.val (v + h) - μ.val v - F h ≤ Cr * A ^ (-(1 : ℝ) / 4) * S := by
    have hb := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * ‖h‖ / ‖v‖) hratio
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine (hTaylor hv₀).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hb hC.le) hh
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity : 0 ≤ 8 * R₁) (by positivity : 0 ≤ A⁻¹),
      Real.inv_rpow (by positivity : 0 ≤ A)]
    rw [show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring, Real.rpow_neg (by positivity : 0 ≤ A)]
    dsimp only [Cr]
    ring
  have hD := fderiv_apply_le_norm μ hw (hC1.1 _ hw) (point z - point c)
  change D (point z - point c) ≤ _ at hD
  have hshift : D (point z - point c) ≤ L := hD.trans ((hμ _).2.trans (by
    rw [norm_sub_rev]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcut hL.le))
  have hshift' : L ≤ θ * S / 2 := by
    have hlarge := ((le_max_right 2 (2 * L / θ)).trans (le_max_right M₀ _)).trans hMS
    linarith only [(div_le_iff₀ hθ).mp hlarge]
  have hb : InStrip 0 n b := contact_support_inStrip q hq
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q k)
  have hc : InStrip 0 n c := contact_support_inStrip q hq
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
  have hHS : S ≤ H * S := le_mul_of_one_le_left hSp.le (hR.trans (le_max_right _ _))
  have hwidth : 10 * d * (H * S) ≤ (n : ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hSp.le).trans hNS
  have hball : ‖point b - point z‖ ≤ H * S :=
    hkA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hSp.le)
  have hloc {y : Vertex 1} (hy : ‖point y - point z‖ ≤ H * S) (hys : InStrip 0 n y) :=
    (hlocal hz hreg (((le_max_left M₀ _).trans hMS).trans hHS)
      ((Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [hS]))).trans hHS) hball hy).2.1 hb hys
      hwidth
  have hupper := (abs_le.mp (hloc (hxR.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hSp.le))
  hx)).2
  have hlower := (abs_le.mp (hloc (hcut.trans ((by linarith only [hS] : 1 ≤ S).trans hHS)) hc)).1
  have hcost : A₀ * d * (H * S) = θ * S / 8 := by dsimp only [d]; field_simp
  rw [hcost] at hupper hlower
  have hchord : v + h = point x - point b := by dsimp only [v, h]; abel
  have hDcomp : D h = D (point x - point z) + D (point z - point c) := by
    rw [← map_add]
    congr 1
    dsimp only [h]
    abel
  rw [sub_apply, hDcomp] at herror
  rw [hchord] at hTaylor'
  change (stripTime 0 n ω b x).toReal ≤ (stripTime 0 n ω b c).toReal +
    D (point x - point z) + _
  linarith only [hupper, hlower, hTaylor', herror, hshift, hshift']

end FPPCurvature
