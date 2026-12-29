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
public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.StrictCmp
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements

/-! A uniform budget of savings with positive probability, using prescribed shortest paths. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corRate_measure_Iio_pos (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {b : ℝ≥0} (hb : minWeight F < b) : 0 < F (Iio b) := by
  have hex : ∃ n : ℕ, F (Iio (n : ℝ≥0)) ≠ 0 := by
    by_contra! h
    have hu : (⋃ n : ℕ, Iio (n : ℝ≥0)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
      exact exists_nat_gt x
    have hz := measure_iUnion_null h
    rw [hu, measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨n, hn⟩ := hex
  have hbdd : BddAbove {b : ℝ≥0 | F (Iio b) = 0} := by
    refine ⟨n, ?_⟩
    intro x hx
    by_contra! h
    exact hn (measure_mono_null (Iio_subset_Iio h.le) hx)
  by_contra! h
  have hzero : F (Iio b) = 0 := le_antisymm h bot_le
  exact hb.not_ge (le_csSup hbdd hzero)

private theorem corRate_walkCost_le_length {ω : Config 1} {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) (b : ℝ≥0)
    (h : ∀ d ∈ γ.darts, ω ⟨d.edge, d.edge_mem⟩ ≤ b) :
    walkCost ω γ ≤ (γ.length : ℝ≥0) * b := by
  induction γ with
  | nil => simp [walkCost]
  | @cons u v w d p ih =>
    rw [walkCost_cons, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm _ b]
    let e : (latticeGraph 1).Dart := ⟨(u, v), d⟩
    exact add_le_add (h e (by simp [e])) (ih fun d hd => h d (by simp [hd]))

private theorem corRate_prescribed_path {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (z : Vertex 1) (b : ℝ≥0) :
    F (Iio b) ^ l1Norm z ≤ P (corFreeEvent 0 z ((l1Norm z : ℝ) * b)) := by
  classical
  obtain ⟨γ, _, hlen⟩ := exists_isPath_length_eq_l1Dist 0 z
  rw [← l1Norm_eq_l1Dist] at hlen
  let edges := γ.darts.map (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1))
  let S := edges.toFinset
  have hc : S.card ≤ l1Norm z := by
    calc S.card ≤ edges.length := List.toFinset_card_le edges
      _ = l1Norm z := by simp only [edges, List.length_map, γ.length_darts, hlen]
  let A : Set (Config 1) := ⋂ e ∈ S, (fun ω : Config 1 => ω e) ⁻¹' Iio b
  have hA : P A = F (Iio b) ^ S.card := by
    change P (⋂ e ∈ S, (fun ω : Config 1 => ω e) ⁻¹' Iio b) = _
    rw [hP.1.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_Iio)]
    apply Finset.prod_eq_pow_card
    intro e _
    rw [← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio, (hP.2 e).map_eq]
  refine (pow_le_pow_right_of_le_one prob_le_one hc).trans (hA.ge.trans (measure_mono ?_))
  intro ω hω
  have hwalk := corRate_walkCost_le_length γ b (ω := ω) (fun d hd => by
    have he : (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ S :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hd)
    exact (mem_iInter₂.mp hω _ he).le)
  have ht := (passageTime_le_walkCost ω γ).trans hwalk
  change (passageTime ω 0 z : ℝ) ≤ (l1Norm z : ℝ) * b
  rw [← hlen]
  exact_mod_cast ht

private theorem corRate_l1Norm_eq (z : Vertex 1) :
    (l1Norm z : ℝ) = |(z.1 : ℝ)| + |(z.2 0 : ℝ)| := by
  simp [l1Norm, Nat.cast_natAbs]

private theorem corRate_l1Norm_nsmul (z : Vertex 1) (n : ℕ) :
    (l1Norm (n • z) : ℝ) = (n : ℝ) * l1Norm z := by
  rw [corRate_l1Norm_eq, corRate_l1Norm_eq]
  change |((n • z.1 : ℤ) : ℝ)| + |((n • z.2 0 : ℤ) : ℝ)| = _
  rw [nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), mul_add]

private theorem corRate_radius_le_l1Norm {k : ℤ} (hk : |k| ≤ 1) (z : Vertex 1) :
    (corRadius k z : ℝ) ≤ l1Norm z := by
  rw [← corPointRadius_point, corRate_l1Norm_eq]
  change max |(z.1 : ℝ) + (k : ℝ) * (z.2 0 : ℝ)| |(z.2 0 : ℝ)| ≤ _
  refine max_le ?_ (le_add_of_nonneg_left (abs_nonneg _))
  have hk' : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk
  calc |(z.1 : ℝ) + (k : ℝ) * (z.2 0 : ℝ)| ≤
        |(z.1 : ℝ)| + |(k : ℝ) * (z.2 0 : ℝ)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hk')

theorem corRate_exists_positive_budget (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ aMax : ℝ, 0 < aMax ∧ ∃ q : ℝ≥0∞, 0 < q ∧
      ∀ (k : ℤ), |k| ≤ 1 → ∀ (z : Vertex 1) (a : ℝ), a < aMax → ∀ n : ℕ,
        q ^ (3 * corRadius k z * n) ≤
          P (corFreeEvent 0 (n • z) ((n : ℝ) * (μ.val (point z) - a * corRadius k z))) := by
  let : IsProbabilityMeasure P := IsIIDWeights.isProbabilityMeasure hP
  obtain ⟨δ, hδ, hgap⟩ := hgap
  let b : ℝ≥0 := minWeight F + ⟨δ / 2, by positivity⟩
  have hb : (b : ℝ) = minWeight F + δ / 2 := rfl
  have hb' : minWeight F < b := by
    apply NNReal.coe_lt_coe.mp
    rw [hb]
    linarith
  refine ⟨δ / 2, by positivity, F (Iio b), corRate_measure_Iio_pos F hb', ?_⟩
  intro k hk z a ha n
  have hz : pt2 (z.1 : ℝ) (z.2 0 : ℝ) = point z := by
    apply pt_ext
    · rfl
    · ext j
      rw [Subsingleton.elim j 0]
      rfl
  have hg := hgap P hP μ hμ (z.1 : ℝ) (z.2 0 : ℝ)
  rw [hz, ← corRate_l1Norm_eq] at hg
  have ha' : a * (corRadius k z : ℝ) ≤ δ / 2 * l1Norm z :=
    (mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (corRate_radius_le_l1Norm hk z) (by positivity))
  have ht : (l1Norm (n • z) : ℝ) * b ≤
      (n : ℝ) * (μ.val (point z) - a * corRadius k z) := by
    rw [corRate_l1Norm_nsmul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [hb]
    linarith only [hg, ha']
  have hc' : (l1Norm (n • z) : ℝ) ≤ 3 * corRadius k z * n := by
    rw [corRate_l1Norm_nsmul]
    have hn : (l1Norm z : ℝ) ≤ 3 * corRadius k z := by exact_mod_cast cor_l1Norm_le hk z
    rw [mul_comm _ (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
  have hc : l1Norm (n • z) ≤ 3 * corRadius k z * n := by exact_mod_cast hc'
  exact (pow_le_pow_right_of_le_one prob_le_one hc).trans
    ((corRate_prescribed_path P hP (n • z) b).trans (measure_mono (corFreeEvent_mono _ _ ht)))

end FPPLattice
