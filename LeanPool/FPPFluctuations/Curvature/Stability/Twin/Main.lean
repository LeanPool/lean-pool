/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Net.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Decouple
import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Arrays
import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Slacks
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Independence
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The two-crossing probability bound via short slab crossings in independent fields
(pl:2933–2969). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

private def twinNear (μ : PtNorm 1) (t h : ℝ) (a : ℤ)
    (n : ℕ) (D lam r : ℝ) : Set (Config 1 × Config 1) :=
  {z | ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
    |((y₁ - y₂ : ℤ) : ℝ)| ≤ r * scaleW μ n t}

private theorem twinNear_measurable (μ : PtNorm 1) (t h : ℝ) (a : ℤ)
    (n : ℕ) (D lam r : ℝ) : MeasurableSet (twinNear μ t h a n D lam r) := by
  unfold twinNear
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun y₁ =>
    ((measurableSet_mem_visitSet μ t h a n D lam y₁).preimage measurable_fst).inter
      (MeasurableSet.iUnion fun y₂ =>
        ((measurableSet_mem_visitSet μ t h a n D lam y₂).preimage measurable_snd).inter
          (MeasurableSet.const _))

private theorem twin_strip_cost_congr {a b : ℤ} {ω ω' : Config 1}
    (hw : ∀ e ∈ stripEdgeSet a b, ω e = ω' e)
    {x y : Vertex 1} {p : (latticeGraph 1).Walk x y} (hp : IsStripWalk a b p) :
    walkCost ω p = walkCost ω' p := by
  refine Infra.FPP.walkCost_congr ω p fun e he => hw e ?_
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, he⟩ := he
  exact (Subtype.ext he : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e) ▸ hp d hd

private theorem twin_visit_congr (μ : PtNorm 1) (t h : ℝ) (a : ℤ)
    (n : ℕ) (D lam : ℝ) {ω ω' : Config 1}
    (hw : ∀ e ∈ stripEdgeSet a (a + n), ω e = ω' e) :
    visitSet μ t h a n D lam ω = visitSet μ t h a n D lam ω' := by
  suffices hh : ∀ (u v : Config 1), (∀ e ∈ stripEdgeSet a (a + n), u e = v e) →
      visitSet μ t h a n D lam u ⊆ visitSet μ t h a n D lam v from
    Subset.antisymm (hh _ _ hw) (hh _ _ fun e he => (hw e he).symm)
  rintro u v huv y ⟨x, z, p, hp, hx, hz, hxwin, hzwin, hslack, hymem⟩
  refine ⟨x, z, p, hp, hx, hz, hxwin, hzwin, fun q hq => ?_, hymem⟩
  rw [← twin_strip_cost_congr huv hp, ← twin_strip_cost_congr huv hq]
  exact hslack q hq

private theorem twin_near_product (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {ι : Type*} (a : ι → ℤ) (n : ι → ℕ)
    (hs : Pairwise fun i j => a i + n i ≤ a j ∨ a j + n j ≤ a i)
    (μ : PtNorm 1) (t D lam r : ℝ) (h : ι → ℝ) (J : Finset ι) :
    let E i := twinNear μ t (h i) (a i) (n i) D lam r
    (P.prod P) (⋂ i ∈ J, E i) = ∏ i ∈ J, (P.prod P) (E i) := by
  classical
  let E i := twinNear μ t (h i) (a i) (n i) D lam r
  let S i := stripEdgeSet (a i) (a i + n i)
  let V (i : ι) : Config 1 × Config 1 → ℝ := (E i).indicator (fun _ => 1)
  have hmeas (i : ι) : Measurable (V i) :=
    measurable_const.indicator (twinNear_measurable ..)
  have hdis (i j : ι) (e : Edge 1) (hi : e ∈ S i) (hj : e ∈ S j) : i = j := by
    by_contra hij
    rcases hs hij with hle | hle
    · exact hi.2 ⟨_, Or.inr rfl, fun x hx =>
        le_antisymm (hi.1 x hx).2 (hle.trans (hj.1 x hx).1)⟩
    · exact hj.2 ⟨_, Or.inr rfl, fun x hx =>
        le_antisymm (hj.1 x hx).2 (hle.trans (hi.1 x hx).1)⟩
  have hind : iIndepFun V (P.prod P) := by
    rw [IsIIDWeights.eq_infinitePi hP]
    refine twin_iIndepFun_of_disjoint_coordinates (fun _ => F) S hdis V hmeas ?_
    intro i z z' hzz'
    have h₁ := twin_visit_congr μ t (h i) (a i) (n i) D lam (fun e he => (hzz' e he).1)
    have h₂ := twin_visit_congr μ t (h i) (a i) (n i) D lam (fun e he => (hzz' e he).2)
    have he : z ∈ E i ↔ z' ∈ E i := by
      change (∃ y₁ ∈ visitSet μ t (h i) (a i) (n i) D lam z.1,
        ∃ y₂ ∈ visitSet μ t (h i) (a i) (n i) D lam z.2,
        |((y₁ - y₂ : ℤ) : ℝ)| ≤ r * scaleW μ (n i) t) ↔ _
      rw [h₁, h₂]
      rfl
    simp only [V, indicator, he]
  change (P.prod P) (⋂ i ∈ J, E i) = _
  refine hind.meas_biInter fun i _ => ?_
  refine ⟨{1}, measurableSet_singleton _, ?_⟩
  ext z
  by_cases hz : z ∈ E i <;> simp [V, hz]

private def twinFullBad (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (u C : ℝ) :
    Set (Config 1) :=
  {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y), x.1 = a ∧ y.1 = a + n ∧
    |lineOffset t h x| ≤ u * scaleW μ n t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p < -(C * u * scaleR μ n t)}

private theorem twinFullBad_measurable (μ : PtNorm 1) (t h : ℝ) (a : ℤ)
    (n : ℕ) (u C : ℝ) : MeasurableSet (twinFullBad μ t h a n u C) := by
  unfold twinFullBad
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun p =>
    ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt ((Infra.FPP.measurable_walkCost_real p).sub_const _) measurable_const)))

private theorem twinFullBad_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ n : ℕ, 1 ≤ n →
      0 < scaleW μ n t → 0 < scaleR μ n t → ∀ (a : ℤ) (h u : ℝ), 1 ≤ u →
      P (twinFullBad μ t h a n u C) ≤ ENNReal.ofReal ((2 * u + 3) * C * Real.exp (-(c * u))) := by
  obtain ⟨c, C, hc, hC, hmany⟩ := many_reducedCost_lower_of_useful F hU P hP μ hμ
  refine ⟨c, C, hc, hC, fun t ht n hn hW hQ a h u hu => ?_⟩
  let W := scaleW μ n t
  let H := h + t * a
  let start (j : ℤ) := H + j * W
  let S := Finset.Icc (-⌈u⌉ : ℤ) ⌈u⌉
  let E (j : ℤ) : Set (Config 1) :=
    {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
      x.1 = a ∧ start j ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ start j + W ∧ y.1 = a + n ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p <
        c * |lineOffset t 0 (y - x)| / scaleR μ n t - C * u * scaleR μ n t}
  have hsub : twinFullBad μ t h a n u C ⊆ ⋃ j ∈ S, E j := by
    rintro ω ⟨x, y, p, hx, hy, hxwin, hcost⟩
    let j := ⌊lineOffset t h x / W⌋
    have hdiv : |lineOffset t h x / W| ≤ u := by
      rw [abs_div, abs_of_pos hW]
      exact (div_le_iff₀ hW).2 hxwin
    have hj₁ : -⌈u⌉ ≤ j := Int.le_floor.mpr (by
      push_cast
      linarith only [(abs_le.mp hdiv).1, Int.le_ceil u])
    have hj₂ : j ≤ ⌈u⌉ := by
      simpa only [Int.floor_intCast] using
        Int.floor_le_floor ((abs_le.mp hdiv).2.trans (Int.le_ceil u))
    have hjlo : (j : ℝ) * W ≤ lineOffset t h x :=
      (le_div_iff₀ hW).mp (Int.floor_le (lineOffset t h x / W))
    have hjhi : lineOffset t h x < ((j : ℝ) + 1) * W :=
      (div_lt_iff₀ hW).mp (Int.lt_floor_add_one (lineOffset t h x / W))
    simp only [lineOffset, hx] at hjlo hjhi
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩,
      x, y, p, hx, ?_, ?_, hy, ?_⟩
    · dsimp [start, H]
      linarith only [hjlo]
    · dsimp [start, H]
      linarith only [hjhi]
    · exact hcost.trans_le (by
        have hnon := div_nonneg (mul_nonneg hc.le (abs_nonneg (lineOffset t 0 (y - x)))) hQ.le
        linarith only [hnon])
  have hcard : (S.card : ℝ) ≤ 2 * u + 3 := by
    have hceil : 0 ≤ ⌈u⌉ := Int.ceil_nonneg (by linarith)
    rw [show S.card = (⌈u⌉ - -⌈u⌉ + 1).toNat by simp [S, Int.card_Icc]; omega]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith only [Int.ceil_lt_add_one u]
  calc
    _ ≤ P (⋃ j ∈ S, E j) := measure_mono hsub
    _ ≤ ∑ j ∈ S, P (E j) := measure_biUnion_finset_le S E
    _ ≤ ∑ _j ∈ S, ENNReal.ofReal (C * Real.exp (-(c * u))) :=
      Finset.sum_le_sum fun j _ => (hmany t ht n hn a (start j)).2 u hu
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hC.le (Real.exp_pos (-(c * u))).le)]

private def twinColumn (a : ℤ) (n m j : ℕ) : ℤ :=
  a + twinCutOffset n m (min j m)

private def twinLength (n m j : ℕ) : ℕ :=
  n / m + if j < n % m then 1 else 0

private theorem twinColumn_zero (a : ℤ) (n m : ℕ) : twinColumn a n m 0 = a := by
  simp [twinColumn, twinCutOffset_zero]

private theorem twinColumn_end (a : ℤ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    twinColumn a n m m = a + n := by
  simp [twinColumn, twinCutOffset_end n hm]

private theorem twinColumn_step (a : ℤ) (n m : ℕ) {j : ℕ} (hj : j < m) :
    twinColumn a n m (j + 1) = twinColumn a n m j + twinLength n m j := by
  rw [twinColumn, twinColumn, min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le,
    twinCutOffset_step]
  simp only [twinLength, Nat.cast_add]
  ring

private theorem twinColumn_monotone (a : ℤ) (n m : ℕ) :
    Monotone (twinColumn a n m) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj : j < m
  · rw [twinColumn_step a n m hj]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · have hmj : m ≤ j := Nat.le_of_not_gt hj
    rw [twinColumn, twinColumn, min_eq_right hmj, min_eq_right (hmj.trans (Nat.le_succ j))]

private theorem twinLength_bounds (n m j : ℕ) :
    n / m ≤ twinLength n m j ∧ twinLength n m j ≤ n / m + 1 := by
  unfold twinLength
  split <;> omega

private theorem twin_cut_n_le (n : ℕ) {m : ℕ} (hm : 0 < m) (hl : 1 ≤ n / m) :
    n ≤ (2 * m) * (n / m) := by
  have hd := Nat.div_add_mod n m
  have hr := Nat.mod_lt n hm
  have h := Nat.mul_le_mul_left m hl
  simp only [mul_one] at h
  rw [mul_comm 2 m, mul_assoc, two_mul, mul_add]
  omega

private theorem twin_cut_comparable (a : ℤ) (n : ℕ) {m : ℕ} (hm : 0 < m) (hl : 2 ≤ n / m) :
    ∀ j < m, (n : ℝ) / (2 * m) ≤ ((twinColumn a n m (j + 1) - twinColumn a n m j : ℤ) : ℝ) ∧
      ((twinColumn a n m (j + 1) - twinColumn a n m j : ℤ) : ℝ) ≤ 2 * n / m := by
  intro j hj
  rw [twinColumn_step a n m hj, add_sub_cancel_left, Int.cast_natCast]
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlo : (n : ℝ) ≤ (2 * (m : ℝ)) * (n / m : ℕ) := by
    exact_mod_cast twin_cut_n_le n hm (by omega)
  have hhi : (m : ℝ) * (n / m : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n m
  obtain ⟨hl₁, hl₂⟩ := twinLength_bounds n m j
  have hlr : (1 : ℝ) ≤ (n / m : ℕ) := by exact_mod_cast (show 1 ≤ n / m by omega)
  constructor
  · exact ((div_le_iff₀ (by positivity)).2 (by linarith only [hlo])).trans (by exact_mod_cast hl₁)
  · apply (le_div_iff₀ hmr).2
    have hu : (twinLength n m j : ℝ) ≤ 2 * (n / m : ℕ) := by
      exact_mod_cast (show twinLength n m j ≤ 2 * (n / m) by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hu hmr.le, hhi]

private theorem twin_firstHits {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    {a : ℤ} {n m : ℕ} (hm : 0 < m) (hx : x.1 = a) (hy : y.1 = a + n) :
    let right j := firstHitIndex p (twinColumn a n m j)
    right 0 = 0 ∧ right m ≤ p.length ∧ Monotone right ∧
      ∀ j, (p.getVert (right j)).1 = twinColumn a n m j := by
  dsimp only
  have hbetween (j : ℕ) : x.1 ≤ twinColumn a n m j ∧ twinColumn a n m j ≤ y.1 := by
    have hm₁ := twinColumn_monotone a n m (Nat.zero_le j)
    have hm₂ := twinColumn_monotone a n m (Nat.min_le_right j m)
    have he : twinColumn a n m (min j m) = twinColumn a n m j := by
      simp only [twinColumn, min_assoc, min_self]
    rw [he, twinColumn_end a n hm, ← hy] at hm₂
    exact ⟨(hx.trans (twinColumn_zero a n m).symm).le.trans hm₁, hm₂⟩
  refine ⟨?_, (firstHitIndex_spec p _ (hbetween m).1 (hbetween m).2).1, ?_,
    fun j => (firstHitIndex_spec p _ (hbetween j).1 (hbetween j).2).2.1⟩
  · rw [twinColumn_zero, ← hx]
    exact variation_firstHit_start p
  · intro j k hjk
    rcases (twinColumn_monotone a n m hjk).eq_or_lt with he | hlt
    · simpa only [he] using le_rfl (a := firstHitIndex p (twinColumn a n m k))
    · apply Nat.le_of_lt
      simpa only [firstHitIndex, Bool.beq_eq_decide_eq] using
        reg_firstHit_index_lt p (hbetween j).1 hlt (hbetween k).2

private theorem twin_slab_pieces {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    {a : ℤ} {n m : ℕ} (hm : 0 < m) (hl : 1 ≤ n / m) (hx : x.1 = a) (hy : y.1 = a + n) :
    let right j := firstHitIndex p (twinColumn a n m j)
    ∃ (left : ℕ → ℕ) (hjoin : ∀ j, left j ≤ right (j + 1)), (∀ j, right j ≤ left j) ∧
      ∀ j < m, (p.getVert (left j)).1 = twinColumn a n m j ∧
      IsStripWalk (twinColumn a n m j) (twinColumn a n m j + twinLength n m j)
        (scLargeLowerSegment p (hjoin j)) := by
  let right j := firstHitIndex p (twinColumn a n m j)
  obtain ⟨_, _, hmono, hcol⟩ := twin_firstHits p hm hx hy
  have hex (j : ℕ) : ∃ (k : ℕ) (hk : k ≤ right (j + 1)), right j ≤ k ∧
      (j < m → (p.getVert k).1 = twinColumn a n m j ∧
        IsStripWalk (twinColumn a n m j) (twinColumn a n m j + twinLength n m j)
          (scLargeLowerSegment p hk)) := by
    by_cases hj : j < m
    · have hstep := twinColumn_step a n m hj
      have hlen : 0 < (twinLength n m j : ℤ) := by
        exact_mod_cast (show 0 < twinLength n m j from lt_of_lt_of_le hl (twinLength_bounds n m
          j).1)
      have hlt : twinColumn a n m j < twinColumn a n m (j + 1) := by
        rw [hstep]
        exact lt_add_of_pos_right _ hlen
      have ha : x.1 ≤ twinColumn a n m j :=
        (hx.trans (twinColumn_zero a n m).symm).le.trans (twinColumn_monotone a n m (Nat.zero_le j))
      have hb := twinColumn_monotone a n m (Nat.succ_le_of_lt hj)
      rw [twinColumn_end a n hm, ← hy] at hb
      obtain ⟨k, hk, hik, _, hleft, _, hstrip⟩ := twin_exists_slab_segment p ha hlt hb
      exact ⟨k, hk, hik, fun _ => ⟨hleft, hstep ▸ hstrip⟩⟩
    · exact ⟨right j, hmono (Nat.le_succ j), le_rfl, fun hj' => (hj hj').elim⟩
  choose left hjoin hle hslab using hex
  exact ⟨left, hjoin, hle, hslab⟩

private theorem twin_floor_residual {W : ℝ} (hW : 0 < W) (u : ℝ) :
    |u - (⌊u / W⌋ : ℝ) * W| ≤ W := by
  have h₁ := (le_div_iff₀ hW).mp (Int.floor_le (u / W))
  have h₂ := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one (u / W))
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂]

private theorem twin_offset_close {x y : Vertex 1} (t h : ℝ) (hc : x.1 = y.1) :
    |lineOffset t h x - lineOffset t h y| = |((x.2 0 - y.2 0 : ℤ) : ℝ)| := by
  simp only [lineOffset, hc, Int.cast_sub]
  congr 1
  ring

private theorem twin_vtx_visit {x y : Vertex 1} {a : ℤ} (p : (latticeGraph 1).Walk x y)
    (hx : x.1 ≤ a) (hy : a ≤ y.1) : ∃ z : ℤ, vtx a z ∈ p.support := by
  obtain ⟨z, hz⟩ := regFirstHit_exists p hx hy
  exact ⟨z, List.mem_of_find?_eq_some hz⟩

private theorem twin_piece_visit (μ : PtNorm 1) (t h : ℝ) (a : ℤ)
    (n : ℕ) (D lam : ℝ) (ω : Config 1) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsStripWalk a (a + n) p)
    (hx : x.1 = a) (hy : y.1 = a + n)
    (hxw : |lineOffset t h x| ≤ D * scaleW μ n t)
    (hyw : |lineOffset t h y| ≤ D * scaleW μ n t)
    (hs : ∀ q : (latticeGraph 1).Walk x y, IsStripWalk a (a + n) q →
      (walkCost ω p : ℝ) ≤ walkCost ω q + lam * scaleR μ n t) :
    ∃ z ∈ visitSet μ t h a n D lam ω, vtx (a + (n / 2 : ℕ)) z ∈ p.support := by
  obtain ⟨z, hz⟩ := twin_vtx_visit p (a := a + (n / 2 : ℕ))
    (by rw [hx]; exact le_add_of_nonneg_right (Int.natCast_nonneg _))
    (by
      rw [hy]
      have hn : ((n / 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
      exact add_le_add_right hn a)
  exact ⟨z, ⟨x, y, p, hp, hx, hy, hxw, hyw, hs, hz⟩, hz⟩

private theorem twin_window (t h : ℝ) {v z : Vertex 1} (hcol : v.1 = z.1)
    {W W' close : ℝ} (hW : 0 < W) (hW' : W ≤ W') (hc : close ≤ 2 * W)
    (hz : |((z.2 0 - v.2 0 : ℤ) : ℝ)| ≤ close)
    (k : ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hk : |((⌊lineOffset t h v / W⌋ - k : ℤ) : ℝ)| ≤ B) :
    |lineOffset t (h + k * W) z| ≤ (B + 3) * W' := by
  have he : lineOffset t (h + k * W) z =
      (lineOffset t h z - lineOffset t h v) +
      (lineOffset t h v - (⌊lineOffset t h v / W⌋ : ℝ) * W) +
      ((⌊lineOffset t h v / W⌋ : ℝ) - k) * W := by
    unfold lineOffset
    ring
  have hc' : |lineOffset t h z - lineOffset t h v| ≤ 2 * W :=
    ((twin_offset_close t h hcol.symm).trans_le hz).trans hc
  have hf := twin_floor_residual hW (lineOffset t h v)
  have hk' : |((⌊lineOffset t h v / W⌋ : ℝ) - k) * W| ≤ B * W := by
    rw [abs_mul, abs_of_pos hW]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hW.le
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add hc' hf)) hk').trans
    ?_)
  rw [show 2 * W + W + B * W = (B + 3) * W by ring]
  exact mul_le_mul_of_nonneg_left hW' (by linarith)

private theorem twin_card_badSlack {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (ω : Config 1) (m : ℕ) (left right : ℕ → ℕ) (hzero : right 0 = 0)
    (hl : ∀ i, right i ≤ left i) (hr : ∀ i, left i ≤ right (i + 1))
    (hfinal : right m ≤ p.length) (gap bound : ℝ)
    (hbound : ∀ q : (latticeGraph 1).Walk x y, (walkCost ω p : ℝ) - walkCost ω q ≤ bound)
    (S : Finset (Fin m))
    (hsave : ∀ i ∈ S, ∃ q : (latticeGraph 1).Walk (p.getVert (left i)) (p.getVert (right (i + 1))),
      gap ≤ segmentCost ω p (left i) (right (i + 1)) - (walkCost ω q : ℝ)) :
    (S.card : ℝ) * gap ≤ bound := by
  have hsub : S.map Fin.valEmbedding ⊆ Finset.range m := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr i.isLt
  have hh := twin_card_saving_le p ω m left right hzero hl hr hfinal (S.map Fin.valEmbedding)
    hsub gap bound (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact hsave i hi) hbound
  simpa only [Finset.card_map] using hh

private theorem twin_smallSlack_count {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (ω : Config 1) (a : ℤ) (n m : ℕ) (left right : ℕ → ℕ)
    (hzero : right 0 = 0) (hl : ∀ i, right i ≤ left i)
    (hr : ∀ i, left i ≤ right (i + 1)) (hfinal : right m ≤ p.length)
    (μ : PtNorm 1) (t h u C : ℝ) (hx : x.1 = a) (hy : y.1 = a + n)
    (hxw : |lineOffset t h x| ≤ u * scaleW μ n t)
    (hp : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ u * scaleR μ n t)
    (hbad : ω ∉ twinFullBad μ t h a n u C)
    (qpos : 0 < u * scaleR μ n t) (hC : 0 < C) (hm : 0 < m)
    (S : Finset (Fin m))
    (hsave : ∀ i ∈ S, ∃ q : (latticeGraph 1).Walk (p.getVert (left i)) (p.getVert (right (i + 1))),
      (10 * (C + 1) * (u * scaleR μ n t) / m) ≤
        segmentCost ω p (left i) (right (i + 1)) - (walkCost ω q : ℝ)) :
    10 * S.card ≤ m := by
  have hbound (q : (latticeGraph 1).Walk x y) :
      (walkCost ω p : ℝ) - walkCost ω q ≤ (C + 1) * (u * scaleR μ n t) := by
    have hq : -(C * u * scaleR μ n t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω q :=
      le_of_not_gt fun hq => hbad ⟨x, y, q, hx, hy, hxw, hq⟩
    simp only [reducedCost] at hp hq
    linarith only [hp, hq]
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (C + 1) * (u * scaleR μ n t) := mul_pos (by linarith) qpos
  have hsum := twin_card_badSlack p ω m left right hzero hl hr hfinal _ _ hbound S hsave
  have hmul : (10 * (S.card : ℝ)) * ((C + 1) * (u * scaleR μ n t)) ≤
      (m : ℝ) * ((C + 1) * (u * scaleR μ n t)) := by
    rw [← mul_div_assoc] at hsum
    have hsum' := (div_le_iff₀ hmr).mp hsum
    convert hsum' using 1 <;> ring
  exact_mod_cast le_of_mul_le_mul_right hmul hpos

private theorem twin_good_card {m B : ℕ} (hB : 0 < B) (u : Fin (m + 1) → ℤ)
    (hu : ∑ j : Fin m, (u j.succ - u j.castSucc).natAbs ≤ B * m)
    (L R : Finset (Fin m)) (hL : 10 * L.card ≤ m) (hR : 10 * R.card ≤ m) :
    let V := (Finset.univ : Finset (Fin m)).filter fun j =>
      10 * B < (u j.succ - u j.castSucc).natAbs
    let J := Finset.univ \ (V ∪ L ∪ R)
    m ≤ 2 * J.card := by
  classical
  let V := (Finset.univ : Finset (Fin m)).filter fun j =>
    10 * B < (u j.succ - u j.castSucc).natAbs
  have hs : V.card * (10 * B) ≤ B * m := by
    calc
      _ = ∑ _j ∈ V, 10 * B := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ ∑ j ∈ V, (u j.succ - u j.castSucc).natAbs :=
        Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
      _ ≤ _ := (Finset.sum_le_sum_of_subset (Finset.subset_univ V)).trans hu
  have hV : 10 * V.card ≤ m :=
    Nat.le_of_mul_le_mul_left (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hs) hB
  have h₁ := Finset.card_union_le V L
  have h₂ := Finset.card_union_le (V ∪ L) R
  change m ≤ 2 * (Finset.univ \ (V ∪ L ∪ R)).card
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem twin_near_of_pieces (μ : PtNorm 1) (t h : ℝ) (a : ℤ)
    (n : ℕ) (D lam r W close : ℝ) (u : ℤ) (z : Config 1 × Config 1)
    (S : List (Vertex 1))
    (hclose : ∀ v ∈ S, ∀ w ∈ S, v.1 = w.1 → |((v.2 0 - w.2 0 : ℤ) : ℝ)| ≤ close)
    (hW : 0 < W) (hW' : W ≤ scaleW μ n t) (hcl : close ≤ 2 * W)
    (hr : close ≤ r * scaleW μ n t) {v₀ v₁ : Vertex 1}
    (hv₀ : v₀ ∈ S) (hv₁ : v₁ ∈ S) (hc₀ : v₀.1 = a) (hc₁ : v₁.1 = a + n)
    (hu : u = ⌊lineOffset t h v₀ / W⌋) (hD : 3 ≤ D)
    (hv : |((⌊lineOffset t h v₁ / W⌋ - u : ℤ) : ℝ)| ≤ D - 3)
    {x y x' y' : Vertex 1} (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk x' y')
    (hp : IsStripWalk a (a + n) p) (hq : IsStripWalk a (a + n) q)
    (hx : x.1 = a) (hy : y.1 = a + n) (hx' : x'.1 = a) (hy' : y'.1 = a + n)
    (hps : p.support ⊆ S) (hqs : q.support ⊆ S)
    (hpsl : ∀ p' : (latticeGraph 1).Walk x y, IsStripWalk a (a + n) p' →
      (walkCost z.1 p : ℝ) ≤ walkCost z.1 p' + lam * scaleR μ n t)
    (hqsl : ∀ q' : (latticeGraph 1).Walk x' y', IsStripWalk a (a + n) q' →
      (walkCost z.2 q : ℝ) ≤ walkCost z.2 q' + lam * scaleR μ n t) :
    z ∈ twinNear μ t (h + u * W) a n D lam r := by
  have hd : 0 ≤ D - 3 := sub_nonneg.mpr hD
  have left (x : Vertex 1) (hx : x ∈ S) (hxa : x.1 = a) :
      |lineOffset t (h + u * W) x| ≤ D * scaleW μ n t := by
    have hc := hxa.trans hc₀.symm
    have hbound : |((⌊lineOffset t h v₀ / W⌋ - u : ℤ) : ℝ)| ≤ D - 3 := by
      simpa only [hu, sub_self, Int.cast_zero, abs_zero] using hd
    simpa only [sub_add_cancel] using twin_window t h hc.symm hW hW' hcl
      (hclose x hx v₀ hv₀ hc) u hd hbound
  have right (y : Vertex 1) (hy : y ∈ S) (hyb : y.1 = a + n) :
      |lineOffset t (h + u * W) y| ≤ D * scaleW μ n t := by
    have hc := hyb.trans hc₁.symm
    simpa only [sub_add_cancel] using twin_window t h hc.symm hW hW' hcl
      (hclose y hy v₁ hv₁ hc) u hd hv
  obtain ⟨z₁, hz₁, hm₁⟩ := twin_piece_visit μ t (h + u * W) a n D lam z.1 p hp hx hy
    (left x (hps p.start_mem_support) hx) (right y (hps p.end_mem_support) hy) hpsl
  obtain ⟨z₂, hz₂, hm₂⟩ := twin_piece_visit μ t (h + u * W) a n D lam z.2 q hq hx' hy'
    (left x' (hqs q.start_mem_support) hx') (right y' (hqs q.end_mem_support) hy') hqsl
  exact ⟨z₁, hz₁, z₂, hz₂, (hclose _ (hps hm₁) _ (hqs hm₂) rfl).trans hr⟩

private noncomputable def twinOrd (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n m : ℕ)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (j : Fin (m + 1)) : ℤ :=
  ⌊lineOffset t h (p.getVert (firstHitIndex p (twinColumn a n m j))) / scaleW μ (n / m : ℕ) t⌋

private theorem twin_many_near (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n m B : ℕ)
    (hm : 0 < m) (hl : 1 ≤ n / m) (hB : 0 < B)
    (u C lam r : ℝ) (hC : 0 < C) (hQ : 0 < u * scaleR μ n t)
    (hW : 0 < scaleW μ (n / m : ℕ) t)
    (hwidth : ∀ j : Fin m, scaleW μ (n / m : ℕ) t ≤ scaleW μ (twinLength n m j) t)
    (hclose₀ : scaleW μ n t / (m : ℝ) ^ 2 ≤ 2 * scaleW μ (n / m : ℕ) t)
    (hclose₁ : ∀ j : Fin m, scaleW μ n t / (m : ℝ) ^ 2 ≤ r * scaleW μ (twinLength n m j) t)
    (hgap : ∀ j : Fin m, 10 * (C + 1) * (u * scaleR μ n t) / m ≤
      lam * scaleR μ (twinLength n m j) t)
    (z : Config 1 × Config 1) {x y x' y' : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk x' y')
    (hx : x.1 = a) (hy : y.1 = a + n) (hx' : x'.1 = a) (hy' : y'.1 = a + n)
    (hxw : |lineOffset t h x| ≤ u * scaleW μ n t)
    (hxw' : |lineOffset t h x'| ≤ u * scaleW μ n t)
    (hp : reducedCost μ t (deriv (slopeCost μ) t) z.1 p ≤ u * scaleR μ n t)
    (hq : reducedCost μ t (deriv (slopeCost μ) t) z.2 q ≤ u * scaleR μ n t)
    (hpbad : z.1 ∉ twinFullBad μ t h a n u C) (hqbad : z.2 ∉ twinFullBad μ t h a n u C)
    (hclose : ∀ v ∈ p.support ++ q.support, ∀ w ∈ p.support ++ q.support, v.1 = w.1 →
      |((v.2 0 - w.2 0 : ℤ) : ℝ)| ≤ scaleW μ n t / (m : ℝ) ^ 2)
    (hvar : ∑ j : Fin m, (twinOrd μ t h a n m p j.succ - twinOrd μ t h a n m p j.castSucc).natAbs
      ≤ B * m) :
    ∃ J : Finset (Fin m), m ≤ 2 * J.card ∧ ∀ j ∈ J,
      z ∈ twinNear μ t (h + twinOrd μ t h a n m p j.castSucc * scaleW μ (n / m : ℕ) t)
        (twinColumn a n m j) (twinLength n m j) (10 * B + 3) lam r := by
  classical
  let W := scaleW μ (n / m : ℕ) t
  let gap := 10 * (C + 1) * (u * scaleR μ n t) / m
  let ar := twinOrd μ t h a n m p
  let A (j : ℕ) := twinColumn a n m j
  let N (j : ℕ) := twinLength n m j
  let P (j : ℕ) := firstHitIndex p (A j)
  let Q (j : ℕ) := firstHitIndex q (A j)
  obtain ⟨hp0, hpfin, _, hpcol⟩ := twin_firstHits p hm hx hy
  obtain ⟨hq0, hqfin, _, hqcol⟩ := twin_firstHits q hm hx' hy'
  obtain ⟨L, hL, hL', hpband⟩ := twin_slab_pieces p hm hl hx hy
  obtain ⟨R, hR, hR', hqband⟩ := twin_slab_pieces q hm hl hx' hy'
  let BadP (j : Fin m) := ∃ w : (latticeGraph 1).Walk (p.getVert (L j)) (p.getVert (P (j + 1))),
    IsStripWalk (A j) (A j + N j) w ∧
    gap < segmentCost z.1 p (L j) (P (j + 1)) - (walkCost z.1 w : ℝ)
  let BadQ (j : Fin m) := ∃ w : (latticeGraph 1).Walk (q.getVert (R j)) (q.getVert (Q (j + 1))),
    IsStripWalk (A j) (A j + N j) w ∧
    gap < segmentCost z.2 q (R j) (Q (j + 1)) - (walkCost z.2 w : ℝ)
  let BS := Finset.univ.filter BadP
  let BT := Finset.univ.filter BadQ
  have hbs : 10 * BS.card ≤ m := twin_smallSlack_count p z.1 a n m L P hp0 hL' hL hpfin
    μ t h u C hx hy hxw hp hpbad hQ hC hm BS (fun j hj => by
      obtain ⟨w, _, hw⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨w, hw.le⟩)
  have hbt : 10 * BT.card ≤ m := twin_smallSlack_count q z.2 a n m R Q hq0 hR' hR hqfin
    μ t h u C hx' hy' hxw' hq hqbad hQ hC hm BT (fun j hj => by
      obtain ⟨w, _, hw⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨w, hw.le⟩)
  let V := (Finset.univ : Finset (Fin m)).filter fun j =>
    10 * B < (ar j.succ - ar j.castSucc).natAbs
  let J := Finset.univ \ (V ∪ BS ∪ BT)
  refine ⟨J, twin_good_card hB ar hvar BS BT hbs hbt, ?_⟩
  intro j hj
  have hs := (Finset.mem_sdiff.mp hj).2
  have hnv : j ∉ V := fun hv => hs (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hnp : ¬ BadP j := fun hv => hs
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hv⟩)))
  have hnq : ¬ BadQ j := fun hv => hs
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  have hv : (ar j.succ - ar j.castSucc).natAbs ≤ 10 * B :=
    le_of_not_gt fun hv => hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  let pp := scLargeLowerSegment p (hL j)
  let qq := scLargeLowerSegment q (hR j)
  have hA : A (j + 1) = A j + N j := twinColumn_step a n m j.isLt
  have hpw (w : (latticeGraph 1).Walk (p.getVert (L j)) (p.getVert (P (j + 1))))
      (hw : IsStripWalk (A j) (A j + N j) w) :
      (walkCost z.1 pp : ℝ) ≤ walkCost z.1 w + lam * scaleR μ (N j) t := by
    have hh := le_of_not_gt (fun h => hnp ⟨w, hw, h⟩)
    rw [← twin_walkCost_segment p z.1 (hL j)] at hh
    linarith only [hh, hgap j]
  have hqw (w : (latticeGraph 1).Walk (q.getVert (R j)) (q.getVert (Q (j + 1))))
      (hw : IsStripWalk (A j) (A j + N j) w) :
      (walkCost z.2 qq : ℝ) ≤ walkCost z.2 w + lam * scaleR μ (N j) t := by
    have hh := le_of_not_gt (fun h => hnq ⟨w, hw, h⟩)
    rw [← twin_walkCost_segment q z.2 (hR j)] at hh
    linarith only [hh, hgap j]
  refine twin_near_of_pieces μ t h (A j) (N j) (10 * B + 3) lam r W _
    _ z (p.support ++ q.support) hclose hW (hwidth j) hclose₀ (hclose₁ j)
    (List.mem_append_left _ (p.getVert_mem_support (P j)))
    (List.mem_append_left _ (p.getVert_mem_support (P (j + 1))))
    (hpcol j) ((hpcol (j + 1)).trans hA) rfl (le_add_of_nonneg_left (by positivity)) ?_
    pp qq (hpband j j.isLt).2 (hqband j j.isLt).2
    (hpband j j.isLt).1 ((hpcol (j + 1)).trans hA)
    (hqband j j.isLt).1 ((hqcol (j + 1)).trans hA)
    (fun _ hw => List.mem_append_left _ (twin_segment_support_subset p (hL j) hw))
    (fun _ hw => List.mem_append_right _ (twin_segment_support_subset q (hR j) hw)) hpw hqw
  change |((ar j.succ - ar j.castSucc : ℤ) : ℝ)| ≤ 10 * (B : ℝ) + 3 - 3
  rw [add_sub_cancel_right, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast hv

private def twinStarts (m : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * (m : ℤ) ^ 2)) (2 * (m : ℤ) ^ 2)

private theorem twin_mem_starts {m : ℕ} {u : ℝ} (hu : |u| ≤ 2 * (m : ℝ) ^ 2) :
    ⌊u⌋ ∈ twinStarts m := by
  refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩
  · push_cast
    exact (abs_le.mp hu).1
  · apply Int.floor_le_iff.mpr
    push_cast
    linarith only [(abs_le.mp hu).2]

private theorem twin_count_exp (B m : ℕ) (hm : 0 < m) :
    (Nat.card (TwinHeightArray m (B * m) (twinStarts m)) : ℝ) * (2 : ℝ) ^ m ≤
      Real.exp ((B + 13) * m) := by
  have hmr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h₁ : ((twinStarts m).card : ℝ) ≤ 7 * (m : ℝ) ^ 2 := by
    have hc : ((twinStarts m).card : ℤ) =
        2 * (m : ℤ) ^ 2 + 1 - -(2 * (m : ℤ) ^ 2) :=
      Int.card_Icc_of_le _ _ (by have := sq_nonneg (m : ℤ); omega)
    have hc' := congrArg (fun z : ℤ => (z : ℝ)) hc
    push_cast at hc'
    nlinarith only [hc', hmr, sq_nonneg ((m : ℝ) - 1)]
  have he : (m : ℝ) ≤ Real.exp m := by linarith only [Real.add_one_le_exp (m : ℝ)]
  have h₇ : (7 : ℝ) ≤ Real.exp (7 * m) := by
    have := Real.add_one_le_exp (7 * (m : ℝ))
    linarith only [this, hmr]
  have hstart : ((twinStarts m).card : ℝ) ≤ Real.exp (9 * m) := by
    refine h₁.trans ?_
    calc
      _ ≤ Real.exp (7 * m) * (Real.exp m) ^ 2 :=
        mul_le_mul h₇ (pow_le_pow_left₀ (by positivity) he 2) (by positivity) (by positivity)
      _ = _ := by rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
    rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) k
  have hcard : (Nat.card (TwinHeightArray m (B * m) (twinStarts m)) : ℝ) ≤
      ((twinStarts m).card : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (B * m + m + 1) := by
    exact_mod_cast twinHeightArray_card_le m (B * m) (twinStarts m)
  calc
    _ ≤ (((twinStarts m).card : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (B * m + m + 1)) * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ Real.exp (9 * m) * Real.exp m * Real.exp (B * m + m + 1) * Real.exp m := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hstart (hp _) (by positivity) (by positivity))
        (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hp (B * m + m + 1))
        (by positivity) (by positivity)) (hp _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hmr]

private theorem twin_union_near_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n m B : ℕ) (hm : 0 < m) (D lam r : ℝ)
    (hsmall : ∀ j : Fin m, ∀ b : ℝ, (P.prod P)
      (twinNear μ t b (twinColumn a n m j) (twinLength n m j) D lam r) ≤
        ENNReal.ofReal (Real.exp (-(2 * (B + 14)))))
    : (P.prod P) {z | ∃ (u : TwinHeightArray m (B * m) (twinStarts m)) (J : Finset (Fin m)),
        m ≤ 2 * J.card ∧ ∀ j ∈ J,
          z ∈ twinNear μ t (h + u.val j.castSucc * scaleW μ (n / m : ℕ) t)
            (twinColumn a n m j) (twinLength n m j) D lam r} ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ))) := by
  classical
  let A := TwinHeightArray m (B * m) (twinStarts m)
  let : Fintype A := Fintype.ofFinite A
  let E (u : A) (j : Fin m) :=
    twinNear μ t (h + u.val j.castSucc * scaleW μ (n / m : ℕ) t)
      (twinColumn a n m j) (twinLength n m j) D lam r
  let G (u : A) (J : Finset (Fin m)) := if m ≤ 2 * J.card then ⋂ j ∈ J, E u j else ∅
  have hdis : Pairwise fun i j : Fin m =>
      twinColumn a n m i + twinLength n m i ≤ twinColumn a n m j ∨
      twinColumn a n m j + twinLength n m j ≤ twinColumn a n m i := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl ((twinColumn_step a n m i.isLt).symm.le.trans
        (twinColumn_monotone a n m (Nat.succ_le_of_lt h)))
    · exact Or.inr ((twinColumn_step a n m j.isLt).symm.le.trans
        (twinColumn_monotone a n m (Nat.succ_le_of_lt h)))
  have hb (u : A) (J : Finset (Fin m)) :
      (P.prod P) (G u J) ≤ ENNReal.ofReal (Real.exp (-((B + 14) * (m : ℝ)))) := by
    by_cases hJ : m ≤ 2 * J.card
    · rw [show G u J = ⋂ j ∈ J, E u j by simp only [G, ite_eq_left hJ]]
      rw [twin_near_product F P hP _ _ hdis μ t D lam r _ J]
      calc
        _ ≤ ∏ _j ∈ J, ENNReal.ofReal (Real.exp (-(2 * (B + 14)))) :=
          Finset.prod_le_prod fun j _ => hsmall j _
        _ ≤ _ := by
          rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hJ' : (m : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hJ
          nlinarith only [mul_le_mul_of_nonneg_left hJ' (show 0 ≤ (B : ℝ) + 14 by positivity)]
    · simp [G, hJ]
  have hsub : {z | ∃ (u : A) (J : Finset (Fin m)), m ≤ 2 * J.card ∧ ∀ j ∈ J, z ∈ E u j}
      ⊆ ⋃ k : A × Finset (Fin m), G k.1 k.2 := by
    rintro z ⟨u, J, hJ, hz⟩
    exact mem_iUnion.mpr ⟨(u, J), by simpa only [G, ite_eq_left hJ, mem_iInter] using hz⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hb k.1 k.2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
    Fintype.card_fin, ← Nat.card_eq_fintype_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
  push_cast
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp ((B + 13) * (m : ℝ)) * Real.exp (-((B + 14) * (m : ℝ))) :=
      mul_le_mul_of_nonneg_right (twin_count_exp B m hm) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private def twinVarBad (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n m : ℕ) (B : ℝ) : Set (Config 1) :=
  {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y), p.IsPath ∧
    IsStripWalk a (a + n) p ∧ (∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ (univ : Set (Edge
      1))) ∧
    x.1 = a ∧ y.1 = a + n ∧
    |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ n t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ n t ∧
    B * m < ∑ j ∈ Finset.range m,
      (|((⌊lineOffset t h (p.getVert (firstHitIndex p (twinColumn a n m (j + 1)))) /
              scaleW μ (n / m : ℕ) t⌋ -
          ⌊lineOffset t h (p.getVert (firstHitIndex p (twinColumn a n m j))) /
              scaleW μ (n / m : ℕ) t⌋ : ℤ) : ℝ)| +
       max 0 (-(segmentCost ω p (firstHitIndex p (twinColumn a n m j))
              (firstHitIndex p (twinColumn a n m (j + 1))) -
            tangentLine μ t (deriv (slopeCost μ) t)
              (p.getVert (firstHitIndex p (twinColumn a n m (j + 1))) -
                p.getVert (firstHitIndex p (twinColumn a n m j))))) / scaleR μ (n / m : ℕ) t)}

private theorem twin_array_variation (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n m B : ℕ) (B₀ : ℝ)
    (hB : B₀ ≤ B) (hQ : 0 < scaleR μ (n / m : ℕ) t) {ω : Config 1}
    (hbad : ω ∉ twinVarBad μ t h a n m B₀) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : p.IsPath) (hs : IsStripWalk a (a + n) p)
    (hx : x.1 = a) (hy : y.1 = a + n)
    (hw : |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ n t)
    (hc : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ n t) :
    ∑ j : Fin m, (twinOrd μ t h a n m p j.succ - twinOrd μ t h a n m p j.castSucc).natAbs ≤
      B * m := by
  have hn := fun h => hbad ⟨x, y, p, hp, hs, fun _ _ => mem_univ _, hx, hy, hw, hc, h⟩
  have hv := le_of_not_gt hn
  have hnat (j : Fin m) :
      ((twinOrd μ t h a n m p j.succ - twinOrd μ t h a n m p j.castSucc).natAbs : ℝ) =
        |((twinOrd μ t h a n m p j.succ - twinOrd μ t h a n m p j.castSucc : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hreal :
      (∑ j : Fin m, ((twinOrd μ t h a n m p j.succ -
        twinOrd μ t h a n m p j.castSucc).natAbs : ℝ)) ≤ B₀ * m := by
    simp_rw [hnat]
    rw [← Fin.sum_univ_eq_sum_range] at hv
    refine (Finset.sum_le_sum fun j _ => ?_).trans hv
    exact le_add_of_nonneg_right (div_nonneg (le_max_left _ _) hQ.le)
  exact_mod_cast (hreal.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg m)))

private theorem twin_band_gap (μ : PtNorm 1) (t : ℝ) {n m l : ℕ}
    {γ Cf : ℝ} (hmr : 0 < (m : ℝ)) (hQl : 0 < scaleR μ l t) (hlr : 0 < (l : ℝ))
    (hCf : 0 ≤ Cf) (hu : 0 ≤ (m : ℝ) ^ γ)
    (hQratio : scaleR μ n t ≤ Real.sqrt (2 * m) * scaleR μ l t)
    (hl : l = n / m) (j : Fin m) :
    let u := (m : ℝ) ^ γ
    let lam := 20 * (Cf + 1) * (m : ℝ) ^ (γ - 1 / 2)
    10 * (Cf + 1) * (u * scaleR μ n t) / m ≤ lam * scaleR μ (twinLength n m j) t := by
  subst l
  intro u lam
  have hmono := scaleR_mono μ hlr
    (show ((n / m : ℕ) : ℝ) ≤ twinLength n m j by exact_mod_cast (twinLength_bounds n m j).1) t
  have hsqrt : Real.sqrt (2 * m) ≤ 2 * Real.sqrt m := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (Real.sqrt_nonneg _)
  have hQr : scaleR μ n t ≤ (2 * Real.sqrt m) * scaleR μ (twinLength n m j) t :=
    hQratio.trans (mul_le_mul hsqrt hmono hQl.le (by positivity))
  calc
    _ ≤ 10 * (Cf + 1) * (u * ((2 * Real.sqrt m) * scaleR μ (twinLength n m j) t)) / m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQr hu) (by positivity)) hmr.le
    _ = _ := by
      dsimp only [lam]
      rw [Real.rpow_sub hmr, ← Real.sqrt_eq_rpow]
      change _ = 20 * (Cf + 1) * (u / Real.sqrt m) * scaleR μ (twinLength n m j) t
      have he : Real.sqrt m / (m : ℝ) = 1 / Real.sqrt m :=
        (div_eq_div_iff hmr.ne' (Real.sqrt_pos.mpr hmr).ne').2
          (by rw [← pow_two, Real.sq_sqrt hmr.le, one_mul])
      calc
        _ = (20 * (Cf + 1) * u * scaleR μ (twinLength n m j) t) * (Real.sqrt m / m) := by ring
        _ = _ := by rw [he]; ring

private theorem twin_window_prefactor {c : ℝ} (hc : 0 < c) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun m => u m * Real.exp (-(c / 2) * u m)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_one] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c / 2) (by positivity)).comp hu

/-- The statement assumed as `h_visitSet_independent_far_of_useful` in
`twinEvent_le_of_useful_of_inputs`. -/
private abbrev VisitSetIndependentFarOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (D : ℝ) (_hD : 1 ≤ D) (ε : ℝ) (_hε : 0 < ε),
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
          ∀ (a : ℤ) (h : ℝ),
          (P.prod P) {z | ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
            |((y₁ - y₂ : ℤ) : ℝ)| ≤ r * scaleW μ n t} ≤ ENNReal.ofReal ε

private theorem twinEvent_le_of_useful_of_inputs_core_part1 (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (P : Measure (Config (1 : ℕ))) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ)) (η : ℝ) (_hη : (0 : ℝ) < η)
    (_hη' : η < (1 / 2 : ℝ)) :
    let γ : ℝ := η / (10 : ℝ)
    ∀ (_hγ : (0 : ℝ) < γ) (_hγ' : γ ≤ (1 / 4 : ℝ)) (B₀ : ℝ) (cv : ℝ) (Cv : ℝ) (_hB₀ : (0 : ℝ) < B₀)
      (_hcv : (0 : ℝ) < cv) (_hCv : (0 : ℝ) < Cv) (mv : ℕ)
      (_hvariation : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (s m : ℕ), mv ≤ m → (2 : ℕ) ≤ s / m → ∀ (a :
          ℤ) (cut : ℕ → ℤ), cut (0 : ℕ) = a → cut m = a + (↑s : ℤ) → (∀ j < m, (↑s : ℝ) / ((2 : ℝ)
          * (↑m : ℝ)) ≤ (↑(cut (j + (1 : ℕ)) - cut j) : ℝ) ∧ (↑(cut (j + (1 : ℕ)) - cut j) : ℝ) ≤
          (2 : ℝ) * (↑s : ℝ) / (↑m : ℝ)) → ∀ (h : ℝ) (G : Set (Edge (1 : ℕ))),
          have E := {ω : Config (1 : ℕ) | ∃ (x : Vertex (1 : ℕ)) (y : Vertex (1 : ℕ)) (π :
              (latticeGraph (1 : ℕ)).Walk x y), π.IsPath ∧ IsStripWalk a (a + (↑s : ℤ)) π ∧ (∀ d ∈
              π.darts, (⟨d.edge, Dart.edge_mem d⟩ : { x : Sym2 (Vertex (1 : ℕ)) // x ∈
              (latticeGraph (1 : ℕ)).edgeSet }) ∈ G) ∧ x.1 = a ∧ y.1 = a + (↑s : ℤ) ∧ |lineOffset
              t h x| ≤ (↑m : ℝ) ^ (1 / 4 : ℝ) * scaleW μ (↑s : ℝ) t ∧ reducedCost μ t (deriv
              (slopeCost μ) t) ω π ≤ (↑m : ℝ) ^ (1 / 4 : ℝ) * scaleR μ (↑s : ℝ) t ∧ B₀ * (↑m : ℝ)
              < ∑ j ∈ Finset.range m, (|(↑(⌊lineOffset t h (π.getVert (firstHitIndex π (cut (j +
              (1 : ℕ))))) / scaleW μ (↑(s / m) : ℝ) t⌋ - ⌊lineOffset t h (π.getVert (firstHitIndex
              π (cut j))) / scaleW μ (↑(s / m) : ℝ) t⌋) : ℝ)| + max (0 : ℝ) (-(segmentCost ω π
              (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + (1 : ℕ)))) - tangentLine μ t
              (deriv (slopeCost μ) t) (π.getVert (firstHitIndex π (cut (j + (1 : ℕ)))) - π.getVert
              (firstHitIndex π (cut j))))) / scaleR μ (↑(s / m) : ℝ) t)};
          (∀ (ω ω' : Config (1 : ℕ)), (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧ (P : Set (Config
          (1 : ℕ)) → ℝ≥0∞) E ≤ ENNReal.ofReal (Cv * Real.exp (-(cv * (↑m : ℝ))))) (cf : ℝ)
      (Cf : ℝ) (_hCf : (0 : ℝ) < Cf)
      (_hfull : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (n : ℕ), (1 : ℕ) ≤ n → (0 : ℝ) < scaleW μ (↑n :
          ℝ) t → (0 : ℝ) < scaleR μ (↑n : ℝ) t → ∀ (a : ℤ) (h u : ℝ), (1 : ℝ) ≤ u → (P : Set
          (Config (1 : ℕ)) → ℝ≥0∞) (twinFullBad μ t h a n u Cf) ≤ ENNReal.ofReal (((2 : ℝ) * u +
          (3 : ℝ)) * Cf * Real.exp (-(cf * u)))) (g : ℝ) (_hg : (0 : ℝ) < g)
      (_hgrowth : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → g * (s / r) ^
          (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ g
          * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t),
    let B : ℕ := ⌈B₀⌉₊
    let D : ℝ := (10 : ℝ) * (↑B : ℝ) + (3 : ℝ)
    let L : ℝ := (20 : ℝ) * (Cf + (1 : ℝ))
    ∀ (_hB : B₀ ≤ (↑B : ℝ)) (_hBp : (0 : ℕ) < B) (r₀ : ℝ) (n₀ : ℕ) (lam₀ : ℝ)
      (_hnear : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r : ℝ), (0 : ℝ) < r → r ≤ r₀ → ∀ (n : ℕ), n₀ ≤ n
          → ∀ (lam : ℝ), (0 : ℝ) ≤ lam → lam ≤ lam₀ → ∀ (a : ℤ) (h : ℝ), (P.prod P : Set (Config
          (1 : ℕ) × Config (1 : ℕ)) → ℝ≥0∞) {z : Config (1 : ℕ) × Config (1 : ℕ) | ∃ y₁ ∈ visitSet
          μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2, |(↑(y₁ - y₂) : ℝ)| ≤ r *
          scaleW μ (↑n : ℝ) t} ≤ ENNReal.ofReal (Real.exp (-((2 : ℝ) * ((↑B : ℝ) + (14 : ℝ))))))
      (M : ℕ)
      (_hM : ∀ (b : ℕ), M ≤ b → L * (↑b : ℝ) ^ (γ - (1 / 2 : ℝ)) < lam₀ ∧ (2 : ℝ) / (↑b : ℝ) < r₀
          ∧ (↑b : ℝ) ^ γ * Real.exp (-(cf / (2 : ℝ)) * (↑b : ℝ) ^ γ) < (1 : ℝ)),
    let C : ℝ := max ((↑n₀ : ℝ) + (2 : ℝ)) (Cv + (10 : ℝ) * Cf + (1 : ℝ))
    let c : ℝ := min (1 : ℝ) (min cv (cf / (2 : ℝ)))
    ∀ (_hCc : (↑n₀ : ℝ) + (2 : ℝ) ≤ C) (_hCp : (0 : ℝ) < C) (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ))
      (m : ℕ) (_hm : max mv (max M (1 : ℕ)) ≤ m) (n : ℕ) (_hn : C * (↑m : ℝ) ^ (2 : ℕ) ≤ (↑n : ℝ))
      (a : ℤ) (h : ℝ) (_hm₁ : (1 : ℕ) ≤ m) (_hmp : (0 : ℕ) < m) (_hmr : (0 : ℝ) < (↑m : ℝ))
      (_hmR : (1 : ℝ) ≤ (↑m : ℝ)) (_hmM : M ≤ m),
    let l : ℕ := n / m
    ∀ (_hlN : n₀ + (2 : ℕ) ≤ l) (_hl : (2 : ℕ) ≤ l) (_hln : l ≤ n) (_hnr : (1 : ℕ) ≤ n),
    (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (twinEvent μ t h a n (↑m : ℝ) γ) ≤ ENNReal.ofReal (C *
        Real.exp (-(c * (↑m : ℝ) ^ γ))) := by
  intro γ hγ hγ' B₀ cv Cv hB₀ hcv hCv mv hvariation cf Cf hCf hfull g hg hgrowth B D L hB hBp r₀
    n₀ lam₀ hnear M hM C c hCc hCp t ht m hm n hn a h hm₁ hmp hmr hmR hmM l hlN hl hln hnr
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hlnr : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hQl : 0 < scaleR μ l t :=
    (mul_pos hg (Real.rpow_pos_of_pos (by linarith only [hlr]) _)).trans_le
      (hgrowth t ht l l hlr le_rfl).2.2
  have hQn : 0 < scaleR μ n t := hQl.trans_le (scaleR_mono μ (by linarith only [hlr]) hlnr t)
  let W := scaleW μ l t
  have hW : 0 < W := by change 0 < scaleR μ l t ^ 2; positivity
  have hWn : 0 < scaleW μ n t := by unfold scaleW; positivity
  let u := (m : ℝ) ^ γ
  have hu : 1 ≤ u := Real.one_le_rpow hmR hγ.le
  have hu' : u ≤ (m : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hmR (show γ ≤ 1 by linarith
      only [hγ'])
  have huvar : u ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hmR hγ'
  let lam := L * (m : ℝ) ^ (γ - 1 / 2)
  let r := 2 / (m : ℝ)
  have hratio : (n : ℝ) / l ≤ 2 * m := by
    apply (div_le_iff₀ (show 0 < (l : ℝ) by linarith only [hlr])).2
    exact_mod_cast twin_cut_n_le n hmp (by omega)
  have hQratio : scaleR μ n t ≤ Real.sqrt (2 * m) * scaleR μ l t :=
    ((hgrowth t ht l n hlr hlnr).2.1).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio) hQl.le)
  have hWratio : scaleW μ n t ≤ (2 * (m : ℝ)) * W := by
    change scaleR μ n t ^ 2 ≤ (2 * (m : ℝ)) * scaleR μ l t ^ 2
    simpa only [mul_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) * m by positivity)] using
      pow_le_pow_left₀ hQn.le hQratio 2
  have hwidth (j : Fin m) : W ≤ scaleW μ (twinLength n m j) t := by
    change scaleR μ l t ^ 2 ≤ scaleR μ (twinLength n m j) t ^ 2
    exact pow_le_pow_left₀ hQl.le
      (scaleR_mono μ (by linarith only [hlr]) (by exact_mod_cast (twinLength_bounds n m j).1) t) 2
  have hclose : scaleW μ n t / (m : ℝ) ^ 2 ≤ r * W := by
    apply (div_le_iff₀ (by positivity)).2
    convert hWratio using 1
    dsimp [r]
    field_simp
  have hgap (j : Fin m) : 10 * (Cf + 1) * (u * scaleR μ n t) / m ≤
      lam * scaleR μ (twinLength n m j) t :=
    twin_band_gap μ t hmr hQl (by linarith only [hlr]) hCf.le (by linarith only [hu])
      hQratio rfl j
  let E := twinVarBad μ t h a n m B₀
  let H := twinFullBad μ t h a n u Cf
  let U : Set (Config 1 × Config 1) :=
    {z | ∃ (v : TwinHeightArray m (B * m) (twinStarts m)) (J : Finset (Fin m)), m ≤ 2 * J.card ∧
      ∀ j ∈ J, z ∈ twinNear μ t (h + v.val j.castSucc * W)
        (twinColumn a n m j) (twinLength n m j) D lam r}
  have hE : P E ≤ ENNReal.ofReal (Cv * Real.exp (-(cv * m))) :=
    (hvariation t ht n m ((le_max_left mv _).trans hm) hl a (twinColumn a n m)
      (twinColumn_zero a n m) (twinColumn_end a n hmp) (twin_cut_comparable a n hmp hl) h univ).2
  have hH := hfull t ht n hnr hWn hQn a h u hu
  have hUbound : (P.prod P) U ≤ ENNReal.ofReal (Real.exp (-(m : ℝ))) := by
    refine twin_union_near_bound F P hP μ t h a n m B hmp D lam r ?_
    intro j b
    exact hnear t ht r (by dsimp [r]; positivity) (hM m hmM).2.1.le _ (by
      have hh := (twinLength_bounds n m j).1
      omega) lam (by dsimp [lam]; positivity) (hM m hmM).1.le _ b
  have hsub : twinIndependentEvent μ t h a n m γ ⊆
      (Prod.fst ⁻¹' E) ∪ (Prod.fst ⁻¹' H) ∪ (Prod.snd ⁻¹' H) ∪ U := by
    rintro z ⟨x, y, x', y', p, q, hp, _hq, hx, hy, hx', hy', hxw, _, hxw', _, hpc, hqc, hcl⟩
    by_cases hEz : z.1 ∈ E
    · exact Or.inl (Or.inl (Or.inl hEz))
    by_cases hHz : z.1 ∈ H
    · exact Or.inl (Or.inl (Or.inr hHz))
    by_cases hHz' : z.2 ∈ H
    · exact Or.inl (Or.inr hHz')
    right
    have hpb : reducedCost μ t (deriv (slopeCost μ) t) z.1 p.bypass ≤ u * scaleR μ n t := by
      refine le_trans (sub_le_sub_right ?_ _) hpc
      exact_mod_cast Infra.FPP.walkCost_bypass_le z.1 p
    have hvar := twin_array_variation μ t h a n m B B₀ hB hQl hEz p.bypass p.bypass_isPath
      hp.bypass hx hy (hxw.trans (mul_le_mul_of_nonneg_right huvar hWn.le))
      (hpb.trans (mul_le_mul_of_nonneg_right huvar hQn.le))
    have hcl' (v : Vertex 1) (hv : v ∈ p.bypass.support ++ q.support)
        (w : Vertex 1) (hw : w ∈ p.bypass.support ++ q.support) (hc : v.1 = w.1) :=
      hcl v (List.mem_append.mpr ((List.mem_append.mp hv).imp (fun hv' =>
        p.support_bypass_subset_support hv') id))
        w (List.mem_append.mpr ((List.mem_append.mp hw).imp (fun hw' =>
          p.support_bypass_subset_support hw') id)) hc
    obtain ⟨J, hJ, hnearJ⟩ := twin_many_near μ t h a n m B hmp (by omega) hBp u Cf lam r hCf
      (mul_pos (by linarith only [hu]) hQn) hW hwidth
      (hclose.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hmr).2 (by linarith only [hmR]))
        hW.le))
      (fun j => hclose.trans (mul_le_mul_of_nonneg_left (hwidth j) (by dsimp [r]; positivity)))
      hgap z p.bypass q hx hy hx' hy' hxw hxw' hpb hqc hHz hHz' hcl' hvar
    have hstart : twinOrd μ t h a n m p.bypass 0 ∈ twinStarts m := by
      unfold twinOrd
      rw [show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, twinColumn_zero, ← hx,
        variation_firstHit_start, Walk.getVert_zero]
      apply twin_mem_starts
      rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
      refine hxw.trans ?_
      calc
        _ ≤ u * ((2 * (m : ℝ)) * W) := mul_le_mul_of_nonneg_left hWratio (by linarith only [hu])
        _ ≤ (m : ℝ) * ((2 * (m : ℝ)) * W) := mul_le_mul_of_nonneg_right hu' (by positivity)
        _ = _ := by ring
    exact ⟨⟨twinOrd μ t h a n m p.bypass, hstart, hvar⟩, J, hJ, hnearJ⟩
  have hEf : (P.prod P) (Prod.fst ⁻¹' E) ≤ P E := by
    simpa only [(measurePreserving_fst (μ := P) (ν := P)).map_eq] using
      (Measure.le_map_apply (μ := P.prod P) measurable_fst.aemeasurable E)
  have hHf : (P.prod P) (Prod.fst ⁻¹' H) = P H :=
    (measurePreserving_fst (μ := P) (ν := P)).measure_preimage (twinFullBad_measurable
      ..).nullMeasurableSet
  have hHs : (P.prod P) (Prod.snd ⁻¹' H) = P H :=
    (measurePreserving_snd (μ := P) (ν := P)).measure_preimage (twinFullBad_measurable
      ..).nullMeasurableSet
  have hEx : Cv * Real.exp (-(cv * m)) ≤ Cv * Real.exp (-(c * u)) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hCv.le
    exact mul_le_mul ((min_le_right 1 _).trans (min_le_left _ _)) hu' (by linarith only [hu]) hcv.le
  have hHx : (2 * u + 3) * Cf * Real.exp (-(cf * u)) ≤ 5 * Cf * Real.exp (-(c * u)) := by
    have hcx : c ≤ cf / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have haux : Real.exp (-(cf / 2 * u)) ≤ Real.exp (-(c * u)) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hcx (by linarith only
        [hu])])
    calc
      _ ≤ (5 * u) * Cf * Real.exp (-(cf * u)) := by gcongr; linarith only [hu]
      _ = (5 * Cf) * Real.exp (-(cf / 2 * u)) * (u * Real.exp (-(cf / 2) * u)) := by
        rw [show -(cf * u) = -(cf / 2 * u) + (-(cf / 2) * u) by ring, Real.exp_add]
        ring
      _ ≤ (5 * Cf) * Real.exp (-(cf / 2 * u)) * 1 := by
        exact mul_le_mul_of_nonneg_left (hM m hmM).2.2.le (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left haux (by positivity)
  have hUx : Real.exp (-(m : ℝ)) ≤ Real.exp (-(c * u)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul (min_le_left 1 (min cv (cf / 2))) hu' (by linarith only [hu]) zero_le_one
    linarith only [hh]
  refine (twinEvent_le_independent F P hP μ t h a n m γ).trans ((measure_mono hsub).trans ?_)
  refine (measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (hEf.trans (hE.trans (ENNReal.ofReal_le_ofReal
        hEx)))
        (hHf.le.trans (hH.trans (ENNReal.ofReal_le_ofReal hHx)))))
      (hHs.le.trans (hH.trans (ENNReal.ofReal_le_ofReal hHx)))))
    (hUbound.trans (ENNReal.ofReal_le_ofReal hUx))) |>.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_le_mul_of_nonneg_right (le_max_right (n₀ + 2 : ℝ) (Cv + 10 * Cf + 1))
    (Real.exp_nonneg (-(c * u)))]

/-- The proof of `twinEvent_le_of_useful_of_inputs`, stated with names for its long hypotheses. -/
private theorem twinEvent_le_of_useful_of_inputs_core
    (h_visitSet_independent_far_of_useful : VisitSetIndependentFarOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ c C κ : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ, C * (m : ℝ) ^ 2 ≤ n → ∀ (a : ℤ) (h : ℝ),
      P (twinEvent μ t h a n m γ) ≤ ENNReal.ofReal (C * Real.exp (-(c * (m : ℝ) ^ κ))) := by
  classical
  obtain ⟨η, _, hη, hη', _, _⟩ := scaleW_ratio_of_useful F hU P hP μ hμ
  let γ := η / 10
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ' : γ ≤ 1 / 4 := by dsimp [γ]; linarith only [hη']
  obtain ⟨B₀, cv, Cv, hB₀, hcv, hCv, mv, hvariation⟩ :=
    crossing_variation_of_useful F hU P hP μ hμ
  obtain ⟨cf, Cf, hcf, hCf, hfull⟩ := twinFullBad_bound F hU P hP μ hμ
  obtain ⟨g, hg, hgrowth⟩ := scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let B := ⌈B₀⌉₊
  let D : ℝ := 10 * B + 3
  let L : ℝ := 20 * (Cf + 1)
  have hB : B₀ ≤ B := Nat.le_ceil B₀
  have hBp : 0 < B := by
    refine Nat.pos_of_ne_zero fun he => ?_
    rw [he, Nat.cast_zero] at hB
    exact hB₀.not_ge hB
  have hD : 1 ≤ D := by dsimp [D]; linarith only [Nat.cast_nonneg (α := ℝ) B]
  have hLp : 0 < L := by dsimp [L]; positivity
  obtain ⟨r₀, hr₀, n₀, lam₀, hlam₀, hnear⟩ :=
    h_visitSet_independent_far_of_useful F hU P hP μ hμ D hD
      (Real.exp (-(2 * (B + 14)))) (Real.exp_pos _)
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp hcast
  have hlam : Tendsto (fun m : ℕ => L * (m : ℝ) ^ (γ - 1 / 2)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (show 0 < 1 / 2 - γ by linarith only [hγ'])).comp hcast
    rw [neg_sub] at hh
    simpa only [Function.comp_def, mul_zero] using hh.const_mul L
  have hr : Tendsto (fun m : ℕ => 2 / (m : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (y := 1) zero_lt_one).comp hcast
    simpa only [Function.comp_def, Real.rpow_neg_one, mul_zero, div_eq_mul_inv] using hh.const_mul
      (2 : ℝ)
  have hpoly := twin_window_prefactor hcf hpow
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_order.1 hlam).2 _ hlam₀ |>.and
      (((tendsto_order.1 hr).2 _ hr₀).and ((tendsto_order.1 hpoly).2 1 zero_lt_one)))
  let C : ℝ := max (n₀ + 2 : ℝ) (Cv + 10 * Cf + 1)
  let c : ℝ := min 1 (min cv (cf / 2))
  have hCc : (n₀ : ℝ) + 2 ≤ C := le_max_left _ _
  have hCp : 0 < C := lt_of_lt_of_le (by positivity) hCc
  have hcp : 0 < c := lt_min zero_lt_one (lt_min hcv (by positivity))
  refine ⟨γ, c, C, γ, hγ, hcp, hCp, hγ, max mv (max M 1), ?_⟩
  intro t ht m hm n hn a h
  have hm₁ : 1 ≤ m := (le_max_right M 1).trans ((le_max_right mv _).trans hm)
  have hmp : 0 < m := hm₁
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hmp
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm₁
  have hmM : M ≤ m := (le_max_left M 1).trans ((le_max_right mv _).trans hm)
  let l := n / m
  have hlN : n₀ + 2 ≤ l := by
    apply (Nat.le_div_iff_mul_le hmp).mpr
    have hmul := mul_le_mul hCc (show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith only [hmR, sq_nonneg ((m :
      ℝ) - 1)])
      hmr.le hCp.le
    exact_mod_cast hmul.trans hn
  have hl : 2 ≤ l := by omega
  have hln : l ≤ n := Nat.div_le_self _ _
  have hnr : 1 ≤ n := by omega
  exact twinEvent_le_of_useful_of_inputs_core_part1 F P hP μ η hη hη' hγ hγ' B₀ cv Cv hB₀ hcv hCv
    mv hvariation cf Cf hCf hfull g hg hgrowth hB hBp r₀ n₀ lam₀ hnear M hM hCc hCp t ht m hm n hn
    a h hm₁ hmp hmr hmR hmM hlN hl hln hnr

/-- The twin estimate from the independently proved middle-visit estimate (pl:2933–2969). -/
theorem twinEvent_le_of_useful_of_inputs
    (h_visitSet_independent_far_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (D : ℝ) (_hD : 1 ≤ D) (ε : ℝ) (_hε : 0 < ε),
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
          ∀ (a : ℤ) (h : ℝ),
          (P.prod P) {z | ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
            |((y₁ - y₂ : ℤ) : ℝ)| ≤ r * scaleW μ n t} ≤ ENNReal.ofReal ε)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ c C κ : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ, C * (m : ℝ) ^ 2 ≤ n → ∀ (a : ℤ) (h : ℝ),
      P (twinEvent μ t h a n m γ) ≤ ENNReal.ofReal (C * Real.exp (-(c * (m : ℝ) ^ κ))) :=
  twinEvent_le_of_useful_of_inputs_core h_visitSet_independent_far_of_useful F hU P hP μ hμ

end FPPCurvature
