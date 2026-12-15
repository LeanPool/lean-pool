/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Interval.Finset.Basic

/-! Finite minimization of coercive terminal offers and finite families. -/

public section

open Set
open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance

theorem crude_termCost_le_walkCost (N : ℤ) (ω : Config 1) (f : ℤ → ℝ)
    {p : Vertex 1} {j : ℤ} (γ : (latticeGraph 1).Walk p (vtx N j)) (hγ : IsStripWalk 0 N γ) :
    termCost N ω f p ≤ (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  refine (iInf_le _ j : termCost N ω f p ≤ _).trans ?_
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  exact add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (stripTime_le_walkCost _ _ _ _ hγ)) _

theorem crude_inStrip_vtx_right {N : ℤ} (hN : 0 ≤ N) (j : ℤ) : InStrip 0 N (vtx N j) :=
  ⟨hN, le_rfl⟩

theorem crude_inStrip_vtx_left {N : ℤ} (hN : 0 ≤ N) (j : ℤ) : InStrip 0 N (vtx 0 j) :=
  ⟨le_rfl, hN⟩

theorem crude_exists_termCost_eq {N : ℤ} (hN : 2 ≤ N) (ω : Config 1)
    (f : ℤ → ℝ) (p : Vertex 1) (hp : InStrip 0 N p)
    {q : ℝ} (hq : 0 < q) (L : ℝ)
    (hl : ∀ j : ℤ, q * |(j : ℝ) - vtxY p| - L ≤
      (stripTime 0 N ω p (vtx N j)).toReal + f j)
    (hg : ∀ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (vtx N j),
      IsStripWalk 0 N γ ∧ γ.IsPath ∧ (walkCost ω γ : ℝ≥0∞) = stripTime 0 N ω p (vtx N j)) :
    ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (vtx N j),
      IsStripWalk 0 N γ ∧ γ.IsPath ∧
        termCost N ω f p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  classical
  let g (j : ℤ) := (stripTime 0 N ω p (vtx N j)).toReal + f j
  let R : ℕ := ⌈(g (vtxY p) + L) / q⌉₊
  let J := Finset.Icc (vtxY p - (R : ℤ)) (vtxY p + (R : ℤ))
  have hmem : vtxY p ∈ J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image g ⟨_, hmem⟩
  have hall (k : ℤ) : g j ≤ g k := by
    by_cases hk : k ∈ J
    · exact hmin k hk
    · have hdist : (R : ℝ) ≤ |(k : ℝ) - vtxY p| := by
        have hdist' : (R : ℤ) ≤ |k - vtxY p| := by
          by_contra! h
          apply hk
          have hh := abs_lt.mp h
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact_mod_cast hdist'
      have hR : (g (vtxY p) + L) / q ≤ (R : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ hq).mp (hR.trans hdist)
      exact (hmin _ hmem).trans (by linarith only [hmul, hl k])
  have hreal (k : ℤ) : (((stripTime 0 N ω p (vtx N k) : ℝ≥0∞) : EReal) + (f k : EReal)) =
      (g k : EReal) := by
    change _ = (((stripTime 0 N ω p (vtx N k)).toReal + f k : ℝ) : EReal)
    rw [EReal.coe_add, EReal.coe_ennreal_toReal
      (stripTime_lt_top (by simpa using hN) ω hp (crude_inStrip_vtx_right (by omega) k)).ne]
  have hval : termCost N ω f p = (g j : EReal) := by
    refine le_antisymm ((iInf_le _ j).trans (hreal j).le) (le_iInf fun k => ?_)
    rw [hreal]
    exact EReal.coe_le_coe_iff.mpr (hall k)
  obtain ⟨γ, hs, hpγ, heq⟩ := hg j
  refine ⟨j, γ, hs, hpγ, ?_⟩
  simpa only [g, ← heq, ENNReal.coe_toReal] using hval

theorem crude_exists_famMin_eq {N : ℤ} (ω : Config 1) {I : Finset ℤ}
    (hI : I.Nonempty) (G f : ℤ → ℝ)
    (hterm : ∀ i ∈ I, ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N j),
      IsStripWalk 0 N γ ∧ γ.IsPath ∧
        termCost N ω f (vtx 0 i) = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) :
    ∃ i ∈ I, ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N j),
      IsStripWalk 0 N γ ∧ γ.IsPath ∧
        famMin N ω I G f = ((G i + (walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  classical
  let V (i : ℤ) := G i + (termCost N ω f (vtx 0 i)).toReal
  obtain ⟨i, hi, hmin⟩ := I.exists_min_image V hI
  obtain ⟨j, γ, hs, hp, heq⟩ := hterm i hi
  have hcoll (k : ℤ) (hk : k ∈ I) :
      (⨅ l : ℤ, ((G k : EReal) + (stripTime 0 N ω (vtx 0 k) (vtx N l) : EReal) + (f l : EReal))) =
        (V k : EReal) := by
    obtain ⟨l, γ', hs', _, hv⟩ := hterm k hk
    have hV : (V k : EReal) = (G k : EReal) + termCost N ω f (vtx 0 k) := by
      rw [show V k = G k + (termCost N ω f (vtx 0 k)).toReal from rfl,
        hv, EReal.toReal_coe, EReal.coe_add]
    rw [hV]
    refine le_antisymm ?_ (le_iInf fun m => ?_)
    · refine (iInf_le _ l).trans ?_
      rw [hv, EReal.coe_add, ← add_assoc, ← EReal.coe_nnreal_eq_coe_real]
      exact add_le_add_left (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (stripTime_le_walkCost _ _ _ _ hs')) _) _
    · rw [add_assoc]
      exact add_le_add_right (iInf_le _ m) _
  have hval : famMin N ω I G f = (V i : EReal) := by
    refine le_antisymm ((iInf₂_le i hi).trans (hcoll i hi).le) ?_
    refine le_iInf₂ fun k hk => ?_
    rw [hcoll k hk]
    exact EReal.coe_le_coe_iff.mpr (hmin k hk)
  refine ⟨i, hi, j, γ, hs, hp, ?_⟩
  simpa only [V, heq, EReal.toReal_coe, ← add_assoc] using hval

end FPPLattice
