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
import LeanPool.FPPFluctuations.Lattice.CorTube.Geometry
import LeanPool.FPPFluctuations.Lattice.CorTube.Cuts
import LeanPool.FPPFluctuations.Lattice.CorTube.Types
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Geometry.Classical

/-! A prescribed shortest-path correction of the final rounded endpoint. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph
open CurvatureVariance.Paper.Proofs.Geometry

private theorem corTube_exists_positive_threshold (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ∃ B : ℕ, 0 < F (Iio (B : ℝ≥0)) := by
  by_contra! h
  have he : (⋃ B : ℕ, Iio (B : ℝ≥0)) = univ := eq_univ_of_forall fun x => by
    obtain ⟨B, hB⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨B, hB⟩
  have hn := measure_iUnion_null (μ := F) (fun B => nonpos_iff_eq_zero.mp (h B))
  rw [he, measure_univ] at hn
  exact one_ne_zero hn

private theorem corTube_natAbs_sub_comm (x y : ℤ) : (x - y).natAbs = (y - x).natAbs := by
  rw [← Int.natAbs_neg (x - y), neg_sub]

private theorem corTube_l1Dist_eq (x y : Vertex 1) : l1Dist x y = l1Norm (y - x) := by
  change (x.1 - y.1).natAbs + (∑ i : Fin 1, (x.2 i - y.2 i).natAbs) =
    (y.1 - x.1).natAbs + (∑ i : Fin 1, (y.2 i - x.2 i).natAbs)
  congr 1
  · exact corTube_natAbs_sub_comm _ _
  · exact Finset.sum_congr rfl fun _ _ => corTube_natAbs_sub_comm _ _

theorem corTube_measure_correction (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ {P : Measure (Config 1)}, IsIIDWeights P F →
      ∀ {k : ℤ}, |k| ≤ 1 → ∀ {m : ℕ} (x z : Vertex 1), corRadius k (x - z) ≤ 5 * m →
        ∀ h : ℝ, (20 : ℝ) * m ≤ h →
          ENNReal.ofReal (Real.exp (-(J * m))) ≤
            P (corCheapPath (corInternalEdges (corTube k z h)) x z (J * m)) := by
  classical
  obtain ⟨B, hB⟩ := corTube_exists_positive_threshold F
  let q := F (Iio (B : ℝ≥0))
  let r := -Real.log q.toReal
  have hr : 0 ≤ r := neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg (by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (show q ≤ 1 from prob_le_one)))
  let J := 15 * ((B : ℝ) + r) + 1
  refine ⟨J, by dsimp [J]; linarith only [hr, Nat.cast_nonneg B (α := ℝ)], ?_⟩
  intro P hP k hk m x z hx h hh
  have hrad : corRadius k (z - x) ≤ 5 * m := by
    have he : corRadius k (z - x) = corRadius k (x - z) := by
      simp only [corRadius, corColumn_sub, Prod.snd_sub, Pi.sub_apply]
      congr 1
      · exact corTube_natAbs_sub_comm _ _
      · exact corTube_natAbs_sub_comm _ _
    exact he ▸ hx
  obtain ⟨γ, hγ, hlen⟩ := exists_isPath_length_eq_l1Dist x z
  have hlen' : γ.length ≤ 15 * m := by
    rw [hlen, corTube_l1Dist_eq]
    exact (cor_l1Norm_le hk _).trans (by omega)
  have hinside : corWalkIn (corInternalEdges (corTube k z h)) γ := by
    apply corTube_walkIn_of_support_subset
    intro w hw
    have hd := corCoarse_radius_sub_le_length hk (γ.takeUntil w hw)
    have hlenw := γ.length_takeUntil_le_length hw
    have hdist : corRadius k (w - z) ≤ 20 * m :=
      (corCoarse_radius_sub_le_add k z x w).trans (by omega)
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [one_smul, ← point_sub, corPointRadius_point]
    exact (by exact_mod_cast hdist : (corRadius k (w - z) : ℝ) ≤ 20 * m).trans hh
  let S := walkEdges γ
  let E : Set (Config 1) := ⋂ e ∈ S, (fun ω : Config 1 => ω e) ⁻¹' Iio (B : ℝ≥0)
  have hprob : P E = q ^ S.card := by
    change P (⋂ e ∈ S, (fun ω : Config 1 => ω e) ⁻¹' Iio (B : ℝ≥0)) = _
    rw [hP.1.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_Iio)]
    apply Finset.prod_eq_pow_card
    intro e _
    rw [← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio, (hP.2 e).map_eq]
  have hcard : (S.card : ℝ) ≤ 15 * m :=
    by exact_mod_cast (card_walkEdges_le γ).trans hlen'
  have hcost : E ⊆ corCheapPath (corInternalEdges (corTube k z h)) x z (J * m) := by
    intro ω hω
    refine ⟨γ, hγ, hinside, ?_⟩
    rw [← sum_walkEdges hγ.isTrail.edges_nodup]
    calc
      _ ≤ ∑ _e ∈ S, (B : ℝ) := Finset.sum_le_sum fun e he =>
        (NNReal.coe_le_coe.mpr (mem_iInter₂.mp hω e he).le).trans_eq (NNReal.coe_natCast _)
      _ = S.card * (B : ℝ) := by simp
      _ ≤ J * m := by
        dsimp only [J]
        nlinarith only [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg B : (0 : ℝ) ≤ B),
          mul_nonneg hr (Nat.cast_nonneg m : (0 : ℝ) ≤ m), Nat.cast_nonneg m (α := ℝ)]
  refine le_trans ?_ ((le_of_eq hprob.symm).trans (measure_mono hcost))
  rw [← corTube_probability_exp_neg_log (show 0 < q from hB) (measure_ne_top _ _),
    ← ENNReal.ofReal_pow (by positivity), ← Real.exp_natCast_mul]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  dsimp only [J]
  nlinarith only [mul_le_mul_of_nonneg_right hcard hr,
    mul_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    Nat.cast_nonneg m (α := ℝ)]

end FPPLattice
