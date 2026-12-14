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
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorCoarse.PairTails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A refill of a corridor box gives bounded internal passage times with probability at least one
half.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- All strip vertices of the box can communicate at the prescribed internal cost. -/
def corEraseFresh (k N : ℤ) (p : Vertex 1) (s : ℕ) (u : ℝ≥0∞)
    (ω : Config 1) : Prop :=
  ∀ x ∈ corBox k p s, ∀ y ∈ corBox k p s,
    corInStrip k 0 N x → corInStrip k 0 N y →
      corTimeIn (corStripEdges k 0 N ∩ corInternalEdges (corBox k p s)) ω x y ≤ u

theorem corEraseFresh_congr {k N : ℤ} {p : Vertex 1} {s : ℕ} {u : ℝ≥0∞}
    {ω ξ : Config 1} (h : ∀ e ∈ corInternalEdges (corBox k p s), ω e = ξ e) :
    corEraseFresh k N p s u ω ↔ corEraseFresh k N p s u ξ := by
  have hA (e : Edge 1) (he : e ∈ corStripEdges k 0 N ∩
      corInternalEdges (corBox k p s)) : ω e = ξ e := h e he.2
  simp only [corEraseFresh, corTimeIn_congr hA]

theorem measurableSet_corEraseFresh (k N : ℤ) (p : Vertex 1) (s : ℕ) (u : ℝ≥0∞) :
    MeasurableSet {ω | corEraseFresh k N p s u ω} := by
  rw [show {ω | corEraseFresh k N p s u ω} =
    ⋂ x : ↥(corBox k p s ∩ {v | corInStrip k 0 N v}),
    ⋂ y : ↥(corBox k p s ∩ {v | corInStrip k 0 N v}),
      {ω | corTimeIn (corStripEdges k 0 N ∩ corInternalEdges (corBox k p s)) ω x y ≤ u} by
        ext ω
        simp only [corEraseFresh, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_inter_iff]
        constructor
        · intro h x hx y hy
          exact h x hx.1 y hy.1 hx.2 hy.2
        · intro h x hx y hy hxs hys
          exact h x ⟨hx, hxs⟩ y ⟨hy, hys⟩]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_corTimeIn _ _ _) measurable_const

private theorem corErase_measure_box_union_le (P : Measure (Config 1)) (k : ℤ)
    (p : Vertex 1) (r : ℕ) (E : Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ corBox k p r, P (E x) ≤ a) :
    P {ω | ∃ x ∈ corBox k p r, ω ∈ E x} ≤ ENNReal.ofReal ((2 * (r : ℝ) + 1)^2) * a := by
  let S := (corBox_finite k p r).toFinset
  have hS (x : Vertex 1) : x ∈ S ↔ x ∈ corBox k p r := Set.Finite.mem_toFinset _
  have hsub : {ω | ∃ x ∈ corBox k p r, ω ∈ E x} ⊆ ⋃ x ∈ S, E x := by
    rintro ω ⟨x, hx, hw⟩
    exact mem_iUnion₂.mpr ⟨x, (hS x).mpr hx, hw⟩
  have hcard : S.card ≤ (2 * r + 1)^2 := by
    rw [← Set.ncard_eq_toFinset_card _ (corBox_finite k p r)]
    exact corBox_ncard_le k p r
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _x ∈ S, a := Finset.sum_le_sum fun x hx => h x ((hS x).mp hx)
    _ = (S.card : ℝ≥0∞) * a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)) a

private theorem corErase_measure_box_pair_union_le (P : Measure (Config 1)) (k : ℤ)
    (p : Vertex 1) (r : ℕ) (E : Vertex 1 → Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ corBox k p r, ∀ y ∈ corBox k p r, P (E x y) ≤ a) :
    P {ω | ∃ x ∈ corBox k p r, ∃ y ∈ corBox k p r, ω ∈ E x y} ≤
      ENNReal.ofReal ((2 * (r : ℝ) + 1)^4) * a := by
  have hu := corErase_measure_box_union_le P k p r
    (fun x => {ω | ∃ y ∈ corBox k p r, ω ∈ E x y})
    (fun x hx => corErase_measure_box_union_le P k p r (E x) (h x hx))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add] at hu
  exact hu

theorem corErase_exists_measure_fresh_ge_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ (M : ℝ) (s₀ : ℕ), 0 < M ∧ 1 ≤ s₀ ∧ ∀ {k N : ℤ}, |k| ≤ 1 → 2 ≤ N →
      ∀ {p : Vertex 1}, corInStrip k 0 N p → ∀ {s : ℕ}, s₀ ≤ s →
      1 / 2 ≤ P {ω | corEraseFresh k N p s (ENNReal.ofReal (M * s)) ω} := by
  obtain ⟨M, D, d, hM, hD, hd, hpair⟩ := corCoarse_measure_upper_pair_le F hexp
  have hlim : Tendsto (fun s : ℝ => s ^ (4 : ℕ) * Real.exp (-(d * s))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 :
      ℕ) d hd
  have hlim' := hlim.const_mul (81 * D)
  rw [mul_zero] at hlim'
  obtain ⟨s₀, hsmall⟩ := eventually_atTop.mp
    (hlim'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨M, max 1 ⌈s₀⌉₊, hM, le_max_left _ _, ?_⟩
  intro k N hk hN p hp s hs
  have hs₁ := (le_max_left 1 ⌈s₀⌉₊).trans hs
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs₁
  have hs₀ : s₀ ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈s₀⌉₊).trans hs)
  let A := corStripEdges k 0 N ∩ corInternalEdges (corBox k p s)
  let Good := {ω | corEraseFresh k N p s (ENNReal.ofReal (M * s)) ω}
  let Bad (x y : Vertex 1) := {ω | corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
    ENNReal.ofReal (M * s) < corTimeIn A ω x y}
  have hbad : P Goodᶜ ≤ 1 / 2 := by
    refine (measure_mono (t := {ω | ∃ x ∈ corBox k p s, ∃ y ∈ corBox k p s, ω ∈ Bad x y})
      ?_).trans ((corErase_measure_box_pair_union_le P k p s Bad
        (hpair P hP hk hN hp hs₁ le_rfl)).trans ?_)
    · intro ω hω
      change ¬ corEraseFresh k N p s (ENNReal.ofReal (M * s)) ω at hω
      unfold corEraseFresh at hω
      push Not at hω
      obtain ⟨x, hx, y, hy, hxs, hys, hc⟩ := hω
      exact ⟨x, hx, y, hy, hxs, hys, hc⟩
    · rw [← ENNReal.ofReal_mul (by positivity)]
      have hslt := (hsmall (s : ℝ) hs₀).le
      change 81 * D * ((s : ℝ)^4 * Real.exp (-(d * s))) ≤ 1 / 2 at hslt
      have hpow : (2 * (s : ℝ) + 1)^4 ≤ (3 * (s : ℝ))^4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc
        _ ≤ ENNReal.ofReal ((3 * (s : ℝ))^4 * (D * Real.exp (-(d * s)))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (by positivity))
        _ = ENNReal.ofReal (81 * D * ((s : ℝ)^4 * Real.exp (-(d * s)))) := by congr 1; ring
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hslt
        _ = _ := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
  have hsum : P Good + P Goodᶜ = 1 := by
    rw [measure_add_measure_compl (measurableSet_corEraseFresh k N p s _), measure_univ]
  calc
    (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by norm_num
    _ ≤ 1 - P Goodᶜ := tsub_le_tsub_left hbad _
    _ = P Good := by rw [← hsum, ENNReal.add_sub_cancel_right (measure_lt_top P _).ne]

end FPPLattice
