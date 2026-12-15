/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Deterministic comparisons between layered and ordinary strip profiles. -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem join_layeredWalk_isStripWalk {L m : ℕ} (hL : 0 < (L : ℤ))
    {u v : Vertex 1} {π : (latticeGraph 1).Walk u v} (hπ : IsLayeredWalk L 0 m π) :
    IsStripWalk 0 (m * (L : ℤ)) π := by
  intro d hd
  obtain ⟨hv, hlo, hhi⟩ := hπ.1 d hd
  change 0 ≤ min d.fst.1 d.snd.1 / (L : ℤ) at hlo
  change min d.fst.1 d.snd.1 / (L : ℤ) < (m : ℤ) at hhi
  have ha := (Int.le_ediv_iff_mul_le hL).mp hlo
  have hb := (Int.ediv_lt_iff_lt_mul hL).mp hhi
  have hadj := latticeGraph_adj.mp d.adj
  have hstep : d.fst.1 ≤ d.snd.1 + 1 ∧ d.snd.1 ≤ d.fst.1 + 1 := by
    rcases hadj with h | h | ⟨j, h | h⟩ <;>
      have he := congrArg Prod.fst h <;>
      simp only [Prod.fst_add, Prod.fst_sub] at he <;> omega
  change (∀ z ∈ s(d.fst, d.snd), 0 ≤ z.1 ∧ z.1 ≤ m * (L : ℤ)) ∧ _
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> omega
  · rintro ⟨c, hc, he⟩
    have h₁ := he d.fst (Sym2.mem_mk_left _ _)
    have h₂ := he d.snd (Sym2.mem_mk_right _ _)
    change d.fst.1 = c at h₁
    change d.snd.1 = c at h₂
    have hcz : c = 0 ∨ c = m * (L : ℤ) := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff]
      using hc
    apply hv
    change d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1
    rw [h₁, h₂, min_self]
    rcases hcz with rfl | rfl
    · exact ⟨rfl, dvd_zero _⟩
    · exact ⟨rfl, dvd_mul_left _ _⟩

theorem join_corLinearExit_eq_iInf (N : ℤ) (q : ℝ) (ω : Config 1) (y : ℤ) :
    corLinearExit 0 N q y ω =
      ⨅ w : ℤ, (stripTime 0 N ω (vtx 0 y) (vtx N w) : EReal) +
        ((-(q * ((w : ℝ) - y)) : ℝ) : EReal) := by
  unfold corLinearExit corExit
  simp only [corVtx, zero_mul, sub_zero, corTime_zero_chart]

theorem join_corLinearExit_le_layeredProfile {L m : ℕ} (hL : 0 < L)
    (q : ℝ) (ω : Config 1) (y : ℤ) :
    corLinearExit 0 ((m * L : ℕ) : ℤ) q y ω ≤ layeredProfile L m q ω y := by
  rw [join_corLinearExit_eq_iInf, layeredProfile]
  refine le_iInf fun w => (iInf_le _ w).trans (add_le_add_left ?_ _)
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  unfold layeredTime
  refine le_iInf₂ fun π hπ => ?_
  have hs : IsStripWalk 0 ((m * L : ℕ) : ℤ) π := by
    rw [Nat.cast_mul]
    exact join_layeredWalk_isStripWalk (by exact_mod_cast hL) hπ
  have h := stripTime_le_walkCost 0 ((m * L : ℕ) : ℤ) ω π hs
  simpa only [cutSite, zero_mul, Nat.cast_mul] using h

theorem join_layeredProfile_le_walk_add {L m : ℕ} (q : ℝ) (ω : Config 1)
    (y w : ℤ) {a : ℝ} (ha : 0 ≤ a)
    (π : (latticeGraph 1).Walk (vtx 0 y) (vtx ((m * L : ℕ) : ℤ) w))
    (hrepair : layeredTime L 0 m ω y w ≤
      (passageTime ω (cutSite L 0 y) (cutSite L m w) : ℝ≥0∞) + ENNReal.ofReal a) :
    layeredProfile L m q ω y ≤
      (((walkCost ω π : ℝ) - q * ((w : ℝ) - y) + a : ℝ) : EReal) := by
  have hp : (passageTime ω (cutSite L 0 y) (cutSite L m w) : ℝ≥0∞) ≤
      (walkCost ω π : ℝ≥0∞) := by
    apply ENNReal.coe_le_coe.mpr
    simpa only [cutSite, zero_mul, Nat.cast_mul] using passageTime_le_walkCost ω π
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hrepair.trans (add_le_add_left hp _))
  have ha' : ENNReal.ofReal a = (Real.toNNReal a : ℝ≥0∞) := rfl
  rw [ha', ← ENNReal.coe_add] at h
  change _ ≤ (((↑(walkCost ω π + Real.toNNReal a) : ℝ)) : EReal) at h
  rw [NNReal.coe_add, Real.coe_toNNReal _ ha] at h
  refine (iInf_le _ w).trans ?_
  rw [show (walkCost ω π : ℝ) - q * ((w : ℝ) - y) + a =
    ((walkCost ω π : ℝ) + a) + -(q * ((w : ℝ) - y)) by ring, EReal.coe_add]
  exact add_le_add_left h _

end FPPCurvature
