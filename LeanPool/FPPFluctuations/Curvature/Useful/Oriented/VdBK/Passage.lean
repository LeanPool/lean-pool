/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import LeanPool.FPPFluctuations.Lattice.StrictCmp.Passage
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Symmetries and lower bounds on the time constant

The cheap-walk event is invariant in law under lattice automorphisms. A
translation and coordinate reflections reduce its endpoints to the origin
and the northeast quadrant. Summability on lattice rays turns a bound for
this event into a deterministic lower bound on the time constant.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation CurvatureVariance.Infra.FPP

namespace FPPCurvature.Oriented

private theorem measurableSet_oriented_exists_walkCost_le (u v : Vertex 1) (t : ℝ) :
    MeasurableSet {ω | ∃ γ : (latticeGraph 1).Walk u v, (walkCost ω γ : ℝ) ≤ t} := by
  have heq : {ω | ∃ γ : (latticeGraph 1).Walk u v, (walkCost ω γ : ℝ) ≤ t} =
      ⋃ γ : (latticeGraph 1).Walk u v, {ω | (walkCost ω γ : ℝ) ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun γ => measurableSet_le (measurable_walkCost_real γ) measurable_const

theorem measure_exists_walkCost_le_eq_of_iso {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (Φ : latticeGraph 1 ≃g latticeGraph 1) (u v : Vertex 1) (t : ℝ) :
    P {ω | ∃ γ : (latticeGraph 1).Walk u v, (walkCost ω γ : ℝ) ≤ t} =
      P {ω | ∃ γ : (latticeGraph 1).Walk (Φ u) (Φ v), (walkCost ω γ : ℝ) ≤ t} := by
  have heq : transport Φ ⁻¹' {ω | ∃ γ : (latticeGraph 1).Walk u v, (walkCost ω γ : ℝ) ≤ t} =
      {ω | ∃ γ : (latticeGraph 1).Walk (Φ u) (Φ v), (walkCost ω γ : ℝ) ≤ t} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hγ⟩
      exact ⟨γ.map Φ.toHom, by rwa [walkCost_map_iso]⟩
    · rintro ⟨γ, hγ⟩
      obtain ⟨p, rfl⟩ := (walkIsoEquiv Φ u v).surjective γ
      exact ⟨p, by simpa only [walkIsoEquiv, Equiv.coe_fn_mk, walkCost_map_iso] using hγ⟩
  rw [← heq]
  exact ((CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_transport hP
    Φ).measure_preimage
    (measurableSet_oriented_exists_walkCost_le u v t).nullMeasurableSet).symm

private theorem oriented_sign_mul_eq_abs (a : ℤ) :
    (if 0 ≤ a then (1 : ℤ) else -1) * a = |a| := by
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

theorem exists_iso_quadrant (u v : Vertex 1) :
    ∃ Φ : latticeGraph 1 ≃g latticeGraph 1, Φ u = 0 ∧ 0 ≤ (Φ v).1 ∧ 0 ≤ (Φ v).2 0 ∧
      l1Dist (Φ u) (Φ v) = l1Dist u v := by
  let s (i : Option (Fin 1)) : ℤ := if 0 ≤ vertexCoord (v - u) i then 1 else -1
  have hs (i : Option (Fin 1)) : s i = 1 ∨ s i = -1 := by
    unfold s
    split_ifs <;> simp
  let Φ := (latticeShift (-u)).trans (signedPermIso (σ := Equiv.refl _) hs)
  have heval (w : Vertex 1) :
      Φ w = signedPerm (Equiv.refl _) s (w - u) := by
    change signedPerm (Equiv.refl _) s (w + -u) = _
    rw [sub_eq_add_neg]
  have hu : Φ u = 0 := by
    rw [heval, sub_self]
    exact Prod.ext (mul_zero _) (funext fun _ => mul_zero _)
  have hv₁ : (Φ v).1 = |v.1 - u.1| := by
    rw [heval]
    exact oriented_sign_mul_eq_abs _
  have hv₂ : (Φ v).2 0 = |v.2 0 - u.2 0| := by
    rw [heval]
    exact oriented_sign_mul_eq_abs _
  refine ⟨Φ, hu, hv₁ ▸ abs_nonneg _, hv₂ ▸ abs_nonneg _, ?_⟩
  apply Int.ofNat_inj.mp
  rw [hu, l1Dist_comm (0 : Vertex 1), l1Dist_comm u v, l1Dist_eq, l1Dist_eq,
    Fin.sum_univ_one, Fin.sum_univ_one]
  change |(Φ v).1 - 0| + |(Φ v).2 0 - 0| = _
  rw [sub_zero, sub_zero, hv₁, hv₂, abs_abs, abs_abs]

private theorem oriented_l1Dist_nsmul (n : ℕ) (z : Vertex 1) :
    (l1Dist 0 (n • z) : ℝ) = n * (l1Dist 0 z : ℝ) := by
  rw [FPPLattice.strictCmp_l1Dist_eq, FPPLattice.strictCmp_l1Dist_eq]
  change |((n • z.1 : ℤ) : ℝ)| + |((n • z.2 0 : ℤ) : ℝ)| = _
  simp [abs_mul, mul_add]

private theorem oriented_passage_lower (ω : Config 1) (v : Vertex 1) {r : ℝ}
    (h : ∀ γ : (latticeGraph 1).Walk 0 v, r ≤ (walkCost ω γ : ℝ)) :
    r ≤ (passageTime ω 0 v : ℝ) := by
  by_cases hr : 0 ≤ r
  · obtain ⟨γ, _, _⟩ := exists_isPath_length_eq_l1Dist 0 v
    have : Nonempty ((latticeGraph 1).Walk 0 v) := ⟨γ⟩
    rw [← Real.coe_toNNReal _ hr, NNReal.coe_le_coe]
    unfold passageTime
    refine le_ciInf fun p => NNReal.coe_le_coe.mp ?_
    simpa only [Real.coe_toNNReal _ hr] using h p
  · exact (le_of_not_ge hr).trans (NNReal.coe_nonneg _)

theorem le_timeConstant_of_measure_walkCost_le {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {k D₀ : ℝ} (hD₀ : 0 < D₀)
    (h : ∀ v : Vertex 1, P {ω | ∃ γ : (latticeGraph 1).Walk 0 v,
      (walkCost ω γ : ℝ) ≤ k * (l1Dist 0 v : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(D₀ * (l1Dist 0 v : ℝ)))))
    {μ : PtNorm 1} (hμ : IsTimeConstant P μ) (z : Vertex 1) :
    k * (l1Dist 0 z : ℝ) ≤ μ.val (point z) := by
  by_cases hz : l1Dist 0 z = 0
  · rw [hz, Nat.cast_zero, mul_zero]
    exact apply_nonneg μ.val _
  let d : ℝ := l1Dist 0 z
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  let B (n : ℕ) := {ω | ∃ γ : (latticeGraph 1).Walk 0 (n • z),
    (walkCost ω γ : ℝ) ≤ k * (l1Dist 0 (n • z) : ℝ)}
  let q := Real.exp (-(D₀ * d))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hD₀ hd))
  have hB (n : ℕ) : P (B n) ≤ ENNReal.ofReal (q ^ n) := by
    refine (h (n • z)).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [oriented_l1Dist_nsmul, ← Real.exp_natCast_mul]
    change Real.exp (-(D₀ * (n * d))) = Real.exp (n * -(D₀ * d))
    congr 1
    ring
  have hfin : (∑' n, P (B n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hB)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hq)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨ω, hω, hlim⟩ := ((ae_eventually_notMem hfin).and (hμ z)).exists
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [hω, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hlow : k * (l1Dist 0 (n • z) : ℝ) ≤ (passageTime ω 0 (n • z) : ℝ) :=
    oriented_passage_lower ω _ fun γ => le_of_lt (lt_of_not_ge fun hγ => hn ⟨γ, hγ⟩)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
  rw [oriented_l1Dist_nsmul] at hlow
  convert hlow using 1
  ring

end FPPCurvature.Oriented
