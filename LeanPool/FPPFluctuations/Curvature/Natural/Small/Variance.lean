/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Balls
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.Linarith

/-!
# Passage-time variance for bounded lengths

Positive-probability events of low weights along a shortest walk and high weights
inside a finite ball separate the passage time at every nonzero endpoint.
This gives the lower bound in (w:eqv) at bounded lengths (pl:1813–1816, 2224).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP CurvatureVariance.Infra.Percolation

/-- (U) excludes a degenerate law. -/
theorem UsefulLaw.ne_dirac {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (x : ℝ≥0) : F ≠ Measure.dirac x := by
  intro h
  have hx : minWeight F = x := by
    unfold minWeight
    rw [h]
    have hset : {a : ℝ≥0 | Measure.dirac x (Iio a) = 0} = Iic x := by
      ext a
      simp [Measure.dirac_apply' _ measurableSet_Iio, not_lt]
    rw [hset, csSup_Iic]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with rfl | hxpos
  · have ha := hF.atom_zero hx
    rw [h] at ha
    simp at ha
  · have ha := hF.atom_min (hx ▸ hxpos)
    rw [hx, h] at ha
    have hc : orientedCriticalProb ≤ 1 := by
      unfold orientedCriticalProb
      exact Real.sSup_le (by rintro _ ⟨p, _, rfl⟩; exact p.property.2) zero_le_one
    have hle : ENNReal.ofReal orientedCriticalProb ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc
    exact (not_lt_of_ge hle) (by simpa using ha)

private theorem small_exists_weight_thresholds {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : UsefulLaw F) : ∃ a b : ℝ≥0, a < b ∧ 0 < F (Iic a) ∧ 0 < F (Ici b) := by
  have hs : ∀ᵐ y ∂F, y ∈ F.support := F.support_mem_ae
  obtain ⟨x, hx⟩ := hs.exists
  have hy : ∃ y ∈ F.support, y ≠ x := by
    by_contra! h
    apply hF.ne_dirac x
    have hae : ∀ᵐ y ∂F, y ∈ ({x} : Set ℝ≥0) :=
      hs.mono fun y hy => Set.mem_singleton_iff.mpr (h y hy)
    ext s hsm
    rw [← F.measure_inter_eq_of_ae hae, Measure.dirac_apply' _ hsm]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, inter_eq_left.mpr (Set.singleton_subset_iff.mpr hxs)]
      simpa using (F.measure_inter_eq_of_ae (s := univ) hae)
    · rw [Set.indicator_of_notMem hxs, (Set.disjoint_singleton_left.mpr hxs).inter_eq,
      measure_empty]
  obtain ⟨y, hy, hne⟩ := hy
  have hsep {u v : ℝ≥0} (hu : u ∈ F.support) (hv : v ∈ F.support) (huv : u < v) :
      ∃ a b : ℝ≥0, a < b ∧ 0 < F (Iic a) ∧ 0 < F (Ici b) := by
    obtain ⟨b, hub, hbv⟩ := exists_between huv
    obtain ⟨a, hua, hab⟩ := exists_between hub
    exact ⟨a, b, hab, (Measure.mem_support_iff_forall u).mp hu _ (Iic_mem_nhds hua),
      (Measure.mem_support_iff_forall v).mp hv _ (Ici_mem_nhds hbv)⟩
  rcases hne.lt_or_gt with hyx | hxy
  · exact hsep hy hx hyx
  · exact hsep hx hy hxy

private theorem small_measure_cylinder_pos {F : Measure ℝ≥0} {P : Measure (Config 1)}
    (hP : IsIIDWeights P F) (S : Finset (Edge 1)) {I : Set ℝ≥0}
    (hI : MeasurableSet I) (hpos : 0 < F I) :
    0 < P {ω | ∀ e ∈ S, ω e ∈ I} := by
  have hset : {ω : Config 1 | ∀ e ∈ S, ω e ∈ I} = ⋂ e ∈ S, (fun ω : Config 1 => ω e) ⁻¹' I := by
    ext ω
    simp
  rw [hset, hP.1.measure_inter_preimage_eq_mul S (sets := fun _ => I) (fun _ _ => hI)]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun e _ => ?_)
  change P {ω | ω e ∈ I} ≠ 0
  exact ((hP.2 e).measure_eq (p := fun x => x ∈ I) hI).trans_ne hpos.ne'

private theorem small_walkCost_le {ω : Config 1} {a : ℝ≥0} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v)
    (h : ∀ e : Edge 1, e.val ∈ p.edges → ω e ≤ a) :
    walkCost ω p ≤ (p.length : ℝ≥0) * a := by
  induction p with
  | nil => simp [walkCost]
  | @cons u w v huw q ih =>
    rw [walkCost_cons, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((q.length : ℝ≥0) * a) a]
    exact add_le_add (h ⟨s(u, w), huw⟩ (by simp))
      (ih fun e he => h e (by simp [he]))

/-- The distance from the origin, capped at the radius, increases by at most
one per edge. Each increase occurs on an edge incident to the open ball. -/
private theorem small_capped_dist_le_walkCost {ω : Config 1} {b : ℝ≥0} {k : ℕ}
    (h : ∀ e : Edge 1, e.val ∈ innerEdges (latticeGraph 1) 0 k → b ≤ ω e)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    (↑(min k ((latticeGraph 1).dist 0 v)) : ℝ≥0) * b ≤
      walkCost ω p + (↑(min k ((latticeGraph 1).dist 0 u)) : ℝ≥0) * b := by
  let G := latticeGraph 1
  let d : Vertex 1 → ℕ := fun x => G.dist 0 x
  let r : Vertex 1 → ℕ := fun x => min k (d x)
  change (r v : ℝ≥0) * b ≤ walkCost ω p + (r u : ℝ≥0) * b
  induction p with
  | nil => simp [walkCost]
  | @cons u w v huw q ih =>
    let e : Edge 1 := ⟨s(u, w), huw⟩
    rw [walkCost_cons]
    change _ ≤ ω e + walkCost ω q + _
    have hstep : (r w : ℝ≥0) * b ≤ ω e + (r u : ℝ≥0) * b := by
      by_cases hr : r w ≤ r u
      · have hr' : (r w : ℝ≥0) ≤ (r u : ℝ≥0) := by exact_mod_cast hr
        exact (mul_le_mul_of_nonneg_right hr' (zero_le : 0 ≤ b)).trans
          (le_add_of_nonneg_left zero_le)
      · have hu : d u < k := by
          have hw := min_le_left k (d w)
          dsimp [r] at hr
          omega
        have hdist : d w ≤ k := dist_le_of_adj_of_dist_lt (latticeGraph_connected 1) huw hu
        have hadj : G.dist u w ≤ 1 := by simpa using SimpleGraph.dist_le huw.toWalk
        have htri : d w ≤ d u + G.dist u w := (latticeGraph_connected 1).dist_triangle
        have hinc : r w ≤ r u + 1 := by
          simp only [r, min_eq_right hu.le, min_eq_right hdist]
          omega
        have he : b ≤ ω e := h e ⟨u, Sym2.mem_mk_left u w, hu⟩
        calc
          (r w : ℝ≥0) * b ≤ ((r u + 1 : ℕ) : ℝ≥0) * b :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hinc) b.val_nonneg
          _ = b + (r u : ℝ≥0) * b := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
          _ ≤ ω e + (r u : ℝ≥0) * b := add_le_add_left he _
    calc
      _ ≤ walkCost ω q + (r w : ℝ≥0) * b := ih
      _ ≤ walkCost ω q + (ω e + (r u : ℝ≥0) * b) := add_le_add_right hstep _
      _ = _ := by ac_rfl

/-- Each nonzero endpoint has nonconstant cost. -/
theorem evariance_passageTime_pos (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (z : Vertex 1) (hz : z ≠ 0) :
    0 < evariance (fun ω => (passageTime ω 0 z : ℝ)) P := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := small_exists_weight_thresholds hF
  let G := latticeGraph 1
  let k := G.dist 0 z
  have hc : G.Connected := latticeGraph_connected 1
  have hk : 0 < k := Nat.pos_of_ne_zero fun he => hz (hc.dist_eq_zero_iff.mp he).symm
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist 0 z
  let S := q.edges.toFinset.subtype (· ∈ G.edgeSet)
  let H := (finite_innerEdges hc 0 k).toFinset
  have hlow := small_measure_cylinder_pos hP S measurableSet_Iic ha
  have hhigh := small_measure_cylinder_pos hP H measurableSet_Ici hb
  by_contra! hzero
  have heq := (evariance_eq_zero_iff (measurable_passageTime_real 0 z).aemeasurable).mp
    (le_antisymm hzero (zero_le))
  obtain ⟨ω, hω, hωeq⟩ := ((frequently_ae_iff.mpr hlow.ne').and_eventually heq).exists
  obtain ⟨ξ, hξ, hξeq⟩ := ((frequently_ae_iff.mpr hhigh.ne').and_eventually heq).exists
  have hlo : passageTime ω 0 z ≤ (k : ℝ≥0) * a := by
    refine (passageTime_le_walkCost ω q).trans ?_
    change q.length = k at hq
    rw [← hq]
    exact small_walkCost_le q fun e he => hω e (by simpa [S] using he)
  have hhi : (k : ℝ≥0) * b ≤ passageTime ξ 0 z := by
    have : Nonempty (G.Walk 0 z) := ⟨q⟩
    change _ ≤ ⨅ p : G.Walk 0 z, walkCost ξ p
    refine le_ciInf fun p => ?_
    have hp := small_capped_dist_le_walkCost (k := k) (b := b) (ω := ξ)
      (fun e he => hξ e ((Set.Finite.mem_toFinset _).mpr he)) p
    simpa [G, k] using hp
  have hsame : passageTime ξ 0 z = passageTime ω 0 z :=
    NNReal.coe_injective (hξeq.trans hωeq.symm)
  exact (not_lt_of_ge ((hhi.trans_eq hsame).trans hlo))
    (mul_lt_mul_of_pos_left hab (by exact_mod_cast hk))

/-- (w:eqv), lower bound at bounded lengths `n < n₀`, uniformly on `|t| ≤ K`. -/
theorem evariance_passageTime_scaleR_lower_of_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K) (n₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → n < n₀ →
      ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
        evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P := by
  classical
  let G := latticeGraph 1
  let R : ℕ := n₀ + ⌈(n₀ : ℝ) * K + 1⌉₊
  let S := ((finite_setOf_dist_le (latticeGraph_connected 1) 0 R).toFinset).erase 0
  let V (z : Vertex 1) := evariance (fun ω => (passageTime ω 0 z : ℝ)) P
  -- Cap the finite infimum so its real value stays positive even for an empty set of nonzero
  -- endpoints.
  let v : ℝ≥0∞ := min 1 (S.inf V)
  have hv : 0 < v := lt_min zero_lt_one ((Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun z hz =>
    evariance_passageTime_pos F hF P hP z (Finset.mem_erase.mp hz).1)
  have hvtop : v ≠ ⊤ := ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top)
  obtain ⟨d, C, hd, hC, hrough⟩ := scaleRA_rough_of_abs_le μ K
  let M := C * (1 + Real.sqrt n₀)
  have hM : 0 < M := mul_pos hC (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
  have hsqrt : 0 < Real.sqrt v.toReal := Real.sqrt_pos.2 (ENNReal.toReal_pos hv.ne' hvtop)
  refine ⟨Real.sqrt v.toReal / M, div_pos hsqrt hM, ?_⟩
  intro t ht n hn hnn
  let z := vtx n (round ((n : ℝ) * t))
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg Prod.fst he
    change (n : ℤ) = 0 at h
    omega
  have hround : |(round ((n : ℝ) * t) : ℝ)| ≤ (n₀ : ℝ) * K + 1 := by
    have herr := abs_sub_round ((n : ℝ) * t)
    have hmul : |(n : ℝ) * t| ≤ (n₀ : ℝ) * K := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul (by exact_mod_cast hnn.le) ht (abs_nonneg _) (Nat.cast_nonneg _)
    have htri := abs_sub_le (round ((n : ℝ) * t) : ℝ) ((n : ℝ) * t) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith only [herr, hmul, htri]
  have hzS : z ∈ S := by
    refine Finset.mem_erase.mpr ⟨hz, (Set.Finite.mem_toFinset _).mpr ?_⟩
    change G.dist 0 z ≤ R
    obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist 0 z
    refine (SimpleGraph.dist_le p).trans ?_
    rw [hp]
    have hceil := (Nat.le_ceil ((n₀ : ℝ) * K + 1))
    have hr : (round ((n : ℝ) * t)).natAbs ≤ ⌈(n₀ : ℝ) * K + 1⌉₊ := by
      have h := hround.trans hceil
      rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
      exact_mod_cast h
    have hl : l1Dist 0 z = n + (round ((n : ℝ) * t)).natAbs := by
      simp [l1Dist, z, vtx]
    rw [hl]
    exact Nat.add_le_add hnn.le hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hbounds := hrough t ht 1 n le_rfl hnpos
  rw [scaleRA] at hbounds
  simp only [one_pow, one_mul, mul_one, div_one] at hbounds
  have hnle : (n : ℝ) ≤ n₀ := by exact_mod_cast hnn.le
  have hscale : scaleR μ n t ≤ M :=
    hbounds.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.sqrt_le_sqrt hnle) _) hC.le)
  have hscale0 : 0 ≤ scaleR μ n t := hd.le.trans hbounds.1
  have hmul : Real.sqrt v.toReal / M * scaleR μ n t ≤ Real.sqrt v.toReal := by
    calc
      _ ≤ Real.sqrt v.toReal / M * M := mul_le_mul_of_nonneg_left hscale (div_nonneg hsqrt.le hM.le)
      _ = _ := div_mul_cancel₀ _ hM.ne'
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt v.toReal ^ 2) := ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_nonneg (div_nonneg hsqrt.le hM.le) hscale0) hmul _)
    _ = v := by rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvtop]
    _ ≤ V z := (min_le_right _ _).trans (Finset.inf_le hzS)

end FPPCurvature
