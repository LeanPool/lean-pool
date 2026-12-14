/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Partition
public import LeanPool.FPPFluctuations.Lattice.RegStop.Witness
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.RegLocal.Norm
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A walk violating the all-walk estimate yields many disjoint bad pieces. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- Violation of the lower bound with the first site in a fixed rectangle. -/
noncomputable def allWalkFailure (μ : PtNorm 1) (t m a b c C v : ℝ) : Set (Config 1) :=
  {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
    (x.1 : ℝ) ∈ Icc a (a + m) ∧
    regTransverse t 0 x ∈ Icc b (b + scaleR μ m t ^ 2) ∧
    regStopCost μ t (deriv (slopeCost μ) t) ω p <
      c * |regTransverse t x y| / scaleR μ m t +
      c * (max (-regStopDx x y) 0 / m) * scaleR μ m t -
      C * (v + max (regStopDx x y) 0 / m) * scaleR μ m t}

private theorem allWalk_stop_balance {j g B v A c d : ℝ}
    (hj : 0 ≤ j) (hv : 1 ≤ v) (hA : 0 < A) (hcA : c ≤ A)
    (hcount : j ≤ d + (2 * g + 2 * B + 2)) (hB : 100 * B ≤ j + v) :
    A * j + c * max (-d) 0 - 20 * A * (v + max d 0) ≤
      10 * A * g - 2 * A * (j - g) := by
  have h₁ : 3 * j - 6 * d - 13 * v ≤ 12 * g - 2 * j := by
    linarith only [hj, hv, hcount, hB]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hA.le
  rcases le_total d 0 with hd | hd
  · rw [max_eq_left (neg_nonneg.mpr hd), max_eq_right hd, add_zero]
    nlinarith only [h₂, mul_nonneg hA.le hj, mul_nonneg hA.le (by linarith : 0 ≤ v),
      mul_le_mul_of_nonneg_right hcA (neg_nonneg.mpr hd), mul_nonneg hA.le (neg_nonneg.mpr hd)]
  · rw [max_eq_right (neg_nonpos.mpr hd), max_eq_left hd, mul_zero, add_zero]
    nlinarith only [h₂, mul_nonneg hA.le hj, mul_nonneg hA.le hd,
      mul_nonneg hA.le (by linarith : 0 ≤ v)]

theorem allWalk_failure_disjoint_pieces {μ : PtNorm 1} {t θ D : ℝ}
    (ht : |t| ≤ 5 / 4) (hθ : 0 < θ) (hD : 1 ≤ D) {m : ℕ} (hm : 1 ≤ m)
    (hq₂ : 3 ≤ scaleR μ m t ^ 2) (hEdge : allWalkEdgeBound μ ≤ D ^ (4 / 5 : ℝ) * scaleR μ m t)
    {a b v : ℝ} (hv : 1 ≤ v) {ω : Config 1}
    (hfail : ω ∈ allWalkFailure μ t m a b (D ^ (4 / 5 : ℝ) / (D + 1)) (20 * D ^ (4 / 5 : ℝ)) v) :
    ∃ (j : ℕ) (cells : Fin (j + 1) → ℤ × ℤ) (J : Finset (Fin j)),
      (j : ℝ) + v < 100 * J.card ∧
      (∃ x : Vertex 1, (x.1 : ℝ) ∈ Icc a (a + m) ∧
        regTransverse t 0 x ∈ Icc b (b + scaleR μ m t ^ 2) ∧ regInCell m μ t θ (cells 0) x) ∧
      (∀ l : Fin j,
        |((cells l.succ).1 : ℝ) - (cells l.castSucc).1| ≤ 1 + 1 / θ ∧
        |((cells l.succ).2 : ℝ) - (cells l.castSucc).2| ≤ 1 + (D + 1) / θ) ∧
      ω ∈ disjointWitnessEvent (fun l : Fin J.card =>
        regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m
          (cells ((J.orderIsoOfFin rfl l).val).castSucc)) := by
  classical
  let k := D ^ (4 / 5 : ℝ)
  let q := scaleR μ m t
  let A := k * q
  let p₀ := deriv (slopeCost μ) t
  have hm₀ : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hq : 0 < q := (Provider.scaleR_spec μ hmR t).1
  have hk : 0 < k := Real.rpow_pos_of_pos hD₀ _
  have hA : 0 < A := mul_pos hk hq
  have hD₁ : 1 ≤ D + 1 := by linarith
  obtain ⟨x, y, p, hx, hxt, hp⟩ := hfail
  let γ : (latticeGraph 1).Walk x y := p.toPath
  have hγp : regStopCost μ t p₀ ω γ ≤ regStopCost μ t p₀ ω p := by
    apply sub_le_sub_right
    exact_mod_cast walkCost_toPath_le ω p
  obtain ⟨T⟩ := allWalk_partition μ ht (regLocal_deriv_bound μ t) ω hm₀ hD₀ hq₂ hA hEdge
    γ p.toPath.property
  obtain ⟨g, hcount, hcost, htrans⟩ := regStop_partition_bounds T hmR
  have hbad : (T.size : ℝ) + v < 100 * (regStopBadIndices T).card := by
    by_contra! hB
    let d := regStopDx x y / m
    have hcA : k / (D + 1) * q ≤ A :=
      mul_le_mul_of_nonneg_right (div_le_self hk.le hD₁) hq.le
    have hcount' : (T.size : ℝ) ≤ d + (2 * g + 2 * (regStopBadIndices T).card + 2) := by
      have hh := (le_div_iff₀ hmR).2 hcount
      rwa [add_div, mul_div_cancel_right₀ _ hmR.ne'] at hh
    have hlow := allWalk_stop_balance (Nat.cast_nonneg T.size) hv hA hcA hcount' hB
    have hdisp : k / (D + 1) * |regTransverse t x y| / q ≤ A * T.size := by
      calc
        _ ≤ k / (D + 1) * ((T.size : ℝ) * (D + 1) * q ^ 2) / q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htrans (by positivity)) hq.le
        _ = _ := by dsimp [A]; field_simp
    have hn : max (-regStopDx x y) 0 / m = max (-d) 0 := by
      rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hmR.le), zero_mul,
        ← div_eq_mul_inv, neg_div]
    have hf : max (regStopDx x y) 0 / m = max d 0 := by
      rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hmR.le), zero_mul,
        ← div_eq_mul_inv]
    change regStopCost μ t p₀ ω p <
      k / (D + 1) * |regTransverse t x y| / q +
      k / (D + 1) * (max (-regStopDx x y) 0 / m) * q -
      20 * k * (v + max (regStopDx x y) 0 / m) * q at hp
    rw [hn, hf] at hp
    have heq : A = k * q := rfl
    nlinarith only [hp, hγp, hcost, hlow, hdisp, heq,
      show 20 * k * (v + max d 0) * q = 20 * A * (v + max d 0) by dsimp [A]; ring]
  obtain ⟨cells, hstart, hstep, hwitness⟩ := regStop_partition_witnesses T hmR hq hθ hA
  exact ⟨T.size, cells, regStopBadIndices T, hbad, ⟨x, hx, hxt, hstart⟩, hstep, hwitness⟩

end FPPCurvature
