/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Locating the strict change of type along the upper geodesic in power.tex, lines 419–425. -/

public section

open scoped ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem pow_gain_arrival_singleton (n : ℕ) (ω : Config 1) (g : ℤ → ℝ)
    (k : ℤ) (x : Vertex 1) :
    famArrival n ω {k} g x = (stripTime 0 n ω (vtx 0 k) x : EReal) + ↑(g k) := by
  simp only [famArrival, Finset.mem_singleton, iInf_iInf_eq_left, add_comm]

private theorem pow_gain_prefix_geodesic {n : ℕ} (ω : Config 1) {u v : Vertex 1}
    (q : (latticeGraph 1).Walk u v) (hq : IsStripWalk 0 n q)
    (hc : (walkCost ω q : ℝ≥0∞) = stripTime 0 n ω u v)
    {x : Vertex 1} (hx : x ∈ q.support) :
    (walkCost ω (q.takeUntil x hx) : ℝ≥0∞) = stripTime 0 n ω u x := by
  let pre := q.takeUntil x hx
  let post := q.dropUntil x hx
  have hp : IsStripWalk 0 n pre := fun d hd => hq d (q.darts_takeUntil_subset_darts hx hd)
  have hs : IsStripWalk 0 n post := fun d hd => hq d (q.darts_dropUntil_subset_darts hx hd)
  have hpre := stripTime_le_walkCost 0 n ω pre hp
  have hpost := stripTime_le_walkCost 0 n ω post hs
  have hsum : (walkCost ω pre : ℝ≥0∞) + (walkCost ω post : ℝ≥0∞) =
      stripTime 0 n ω u v := by
    rw [← ENNReal.coe_add, ← walkCost_append, q.take_spec hx, hc]
  refine le_antisymm ?_ hpre
  have h := (stripTime_triangle 0 n ω u x v).trans (add_le_add_right hpost _)
  rw [← hsum] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp h

theorem pow_gain_switch_of_geodesic {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    (i j y : ℤ) (g₁ g₂ f : ℤ → ℝ) (sep lag : ℝ) (hsep : sep ≤ (j : ℝ) - i)
    (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (hq : IsStripWalk 0 n q)
    (hp : q.IsPath) (hc : (walkCost ω q : ℝ≥0∞) = stripTime 0 n ω (vtx 0 j) (vtx n y))
    (hband₁ : famMin n ω {i} g₁ f + 1 < famMin n ω {j} g₂ f + (lag : EReal))
    (hband₂ : famMin n ω {j} g₂ f + (lag : EReal) < famMin n ω {i} g₁ f + 2)
    (hnear : ((g₂ j + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤ famMin n ω {j} g₂ f + 1)
    (hstart : PowStrictSecond n {i} {j} g₁ g₂ lag ω (vtx 0 j))
    (hend : PowStrictFirst n {i} {j} g₁ g₂ lag ω (vtx n y))
    (hnoTie : ∀ x ∈ q.support, famArrival n ω {i} g₁ x ≠ famArrival n ω {j} g₂ x + (lag : EReal)) :
    PowSwitch n sep ω {i} {j} g₁ g₂ f lag := by
  let d := contactDist (n : ℤ) ω
  let gap (x : Vertex 1) := d (vtx 0 i) x + g₁ i - (d (vtx 0 j) x + g₂ j)
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hi : InStrip 0 n (vtx 0 i) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hj : InStrip 0 n (vtx 0 j) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hmem {l : ℕ} (hl : l ≤ q.length) : q.getVert l ∈ q.support := q.getVert_mem_support _
  have hx {l : ℕ} (hl : l ≤ q.length) : InStrip 0 n (q.getVert l) :=
    contact_support_inStrip q hq hj (hmem hl)
  have hfirst {l : ℕ} (hl : l ≤ q.length) :
      PowStrictFirst n {i} {j} g₁ g₂ lag ω (q.getVert l) ↔ gap (q.getVert l) < lag := by
    unfold PowStrictFirst
    rw [pow_gain_arrival_singleton, pow_gain_arrival_singleton,
      ← contactDist_coe hn' ω hi (hx hl), ← contactDist_coe hn' ω hj (hx hl),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    exact sub_lt_iff_lt_add'.symm
  have hsecond {l : ℕ} (hl : l ≤ q.length) :
      PowStrictSecond n {i} {j} g₁ g₂ lag ω (q.getVert l) ↔ lag < gap (q.getVert l) := by
    unfold PowStrictSecond
    rw [pow_gain_arrival_singleton, pow_gain_arrival_singleton,
      ← contactDist_coe hn' ω hi (hx hl), ← contactDist_coe hn' ω hj (hx hl),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    exact lt_sub_iff_add_lt'.symm
  have hgap {l m : ℕ} (hlm : l ≤ m) (hm : m ≤ q.length) :
      gap (q.getVert m) ≤ gap (q.getVert l) := by
    let x := q.getVert m
    let pre := q.takeUntil x (hmem hm)
    have hpre : IsStripWalk 0 n pre := fun e he =>
      hq e (q.darts_takeUntil_subset_darts (hmem hm) he)
    have hplen : pre.length = m := hp.getVert_injOn
      (q.length_takeUntil_le_length (hmem hm)) hm (q.getVert_length_takeUntil (hmem hm))
    have hle : l ≤ pre.length := by omega
    have hcoe : pre.getVert l = q.getVert l := q.getVert_takeUntil (hmem hm) hle
    have hpref := contactDist_add_of_mem_support hn' ω hj (hx hm) pre hpre
      (pow_gain_prefix_geodesic ω q hq hc (hmem hm)) (pre.getVert_mem_support l)
    rw [hcoe] at hpref
    have htri := contactDist_triangle hn' ω hi (hx (hlm.trans hm)) (hx hm)
    dsimp only [gap, d]
    change contactDist (n : ℤ) ω (vtx 0 j) (q.getVert l) +
      contactDist (n : ℤ) ω (q.getVert l) (q.getVert m) =
        contactDist (n : ℤ) ω (vtx 0 j) (q.getVert m) at hpref
    linarith only [htri, hpref]
  have hlast : ∃ l : ℕ, l ≤ q.length ∧ gap (q.getVert l) < lag :=
    ⟨q.length, le_rfl, hfirst le_rfl |>.mp (by simpa only [Walk.getVert_length] using hend)⟩
  let s := Nat.find hlast
  obtain ⟨hs, hslt⟩ := Nat.find_spec hlast
  have hspos : 0 < s := by
    by_contra! h
    have hz : s = 0 := Nat.eq_zero_of_le_zero h
    change gap (q.getVert s) < lag at hslt
    rw [hz] at hslt
    have hst := hsecond (Nat.zero_le q.length) |>.mp (by simpa only [Walk.getVert_zero] using
      hstart)
    exact hslt.not_gt hst
  refine ⟨hband₁, hband₂, i, j, y, q, s - 1, by simp, by simp, hsep, by omega, hq, hp, hc,
    hnear, fun v _ => pow_gain_arrival_singleton n ω g₂ j v, ?_, ?_,
    pow_gain_arrival_singleton n ω g₁ i _⟩
  · intro l hl
    have hls : l < s := by omega
    have hlq : l ≤ q.length := (Nat.le_of_lt hls).trans hs
    apply (hsecond hlq).mpr
    have hge : lag ≤ gap (q.getVert l) := by
      by_contra! h
      exact Nat.find_min hlast hls ⟨hlq, h⟩
    refine hge.lt_of_ne ?_
    intro he
    apply hnoTie _ (hmem hlq)
    rw [pow_gain_arrival_singleton, pow_gain_arrival_singleton,
      ← contactDist_coe hn' ω hi (hx hlq), ← contactDist_coe hn' ω hj (hx hlq),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    dsimp only [gap, d] at he
    linarith only [he]
  · intro l hsl hl
    exact (hfirst hl).mpr ((hgap (by omega) hl).trans_lt hslt)

end FPPLattice
