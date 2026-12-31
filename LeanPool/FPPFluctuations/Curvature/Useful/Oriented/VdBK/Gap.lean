/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.VdBK.ChainBound
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.VdBK.Passage
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Runs.Cost
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Runs.Decomposition
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Sharp.Sharpness
import LeanPool.FPPFluctuations.Lattice.BK
import LeanPool.FPPFluctuations.Lattice.StrictCmp.Passage
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Cheap walks below the oriented threshold and the time-constant gap

Jacquet's (1.21) (`refs/jacquet-2310.04091/src/main.tex:710–713`) bounds the
probability of a walk whose cost per unit distance is close to the minimum
weight. In the case of a positive minimum weight, the excess cost controls
both backward steps and steps above a subcritical weight threshold. Thus a
cheap walk yields a cheap chain in the thresholded weights. On lattice rays
this estimate yields a time-constant gap, which extends to real directions
by homogeneity and continuity (pl:277–289, second inequality of
`b:strictest`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set FPPLattice
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Kesten CurvatureVariance.Infra.Percolation

namespace FPPCurvature

open Oriented

private theorem oriented_measure_walk_le_chain {F : Measure ℝ≥0}
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (hmin : 0 < minWeight F)
    {ε : ℝ≥0} (hε : 0 < ε) {δ : ℝ} (hδ : 0 ≤ δ) (v : Vertex 1)
    (hv₁ : 0 ≤ v.1) (hv₂ : 0 ≤ v.2 0) :
    P {ω | ∃ γ : (latticeGraph 1).Walk 0 v,
      (walkCost ω γ : ℝ) ≤ ((minWeight F : ℝ) + δ) * (l1Dist 0 v : ℝ)} ≤
      (P.map (highConfig (minWeight F + ε))) (witnessEvent (chainWitness 0 v
        ⌊δ * (1 / (2 * (minWeight F : ℝ)) + 1 / (ε : ℝ)) * (l1Dist 0 v : ℝ)⌋₊)) := by
  let b := minWeight F + ε
  let J := ⌊δ * (1 / (2 * (minWeight F : ℝ)) + 1 / (ε : ℝ)) * (l1Dist 0 v : ℝ)⌋₊
  let W := witnessEvent (chainWitness 0 v J)
  change _ ≤ (P.map (highConfig b)) W
  refine le_trans ?_ (Measure.le_map_apply (measurable_highConfig b).aemeasurable W)
  apply measure_mono_ae
  filter_upwards [ae_minWeight_le_config hP] with ω hω hcheap
  obtain ⟨γ, hγ⟩ := hcheap
  have hbypass : (walkCost ω γ.bypass : ℝ) ≤ ((minWeight F : ℝ) + δ) * (l1Dist 0 v : ℝ) :=
    (NNReal.coe_le_coe.mpr (walkCost_bypass_le ω γ)).trans hγ
  let good (e : Edge 1) := (ω e : ℝ) ≤ (minWeight F : ℝ) + (ε : ℝ)
  obtain ⟨A, hA, hg⟩ := exists_runChain_of_isPath good γ.bypass γ.bypass_isPath
  have hdefect : defectCount good γ.bypass ≤ J := by
    apply Nat.le_floor
    exact defectCount_le_of_walkCost_le (NNReal.coe_pos.mpr hmin) (NNReal.coe_pos.mpr hε) hδ
      (fun e => NNReal.coe_le_coe.mpr (hω e)) ⟨hv₁, hv₂⟩ γ.bypass hbypass
  change highConfig b ω ∈ W
  refine ⟨(A, 1 / 2), ⟨hA.mono hdefect, rfl⟩, ?_⟩
  have hz (e : Edge 1) (he : e ∈ A) : highConfig b ω e = 0 := by
    have hbe : ω e ≤ b := NNReal.coe_le_coe.mp (hg e he)
    simp only [highConfig, not_lt_of_ge hbe, ite_false]
  change ∑ e ∈ A, (highConfig b ω e : ℝ) < 1 / 2
  rw [Finset.sum_eq_zero (fun e he => by rw [hz e he, NNReal.coe_zero])]
  norm_num

private theorem oriented_chain_exp_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (n : ℕ) :
    let K := chainConst c
    let δ := c / (4 * η * (Real.log K + 1))
    K ^ ⌊δ * η * (n : ℝ)⌋₊ * Real.exp (-(c / 2 * (n : ℝ))) ≤ Real.exp (-(c / 4 * (n : ℝ))) := by
  intro K δ
  have hK : 1 ≤ K := one_le_chainConst c
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  have hden : 0 < 4 * η * (Real.log K + 1) := by positivity
  have hδ : 0 < δ := div_pos hc hden
  let J := ⌊δ * η * (n : ℝ)⌋₊
  have hJ : (J : ℝ) ≤ δ * η * (n : ℝ) := Nat.floor_le (by positivity)
  have heq : δ * η * (Real.log K + 1) = c / 4 := by
    dsimp only [δ]
    field_simp
  have hbudget : δ * η * Real.log K ≤ c / 4 := by
    rw [← heq, mul_add, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hδ.le hη.le)
  have hJlog : (J : ℝ) * Real.log K ≤ c / 4 * (n : ℝ) :=
    calc
      _ ≤ (δ * η * (n : ℝ)) * Real.log K := mul_le_mul_of_nonneg_right hJ hlog
      _ = (δ * η * Real.log K) * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg n)
  change K ^ J * Real.exp (-(c / 2 * (n : ℝ))) ≤ _
  rw [← Real.exp_log hKpos, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hJlog]

/-- Exponential cheap-walk bound in the positive-minimum case of Jacquet's (1.21). -/
theorem exists_measure_walkCost_le_minWeight_add_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hmin : 0 < minWeight F)
    (huse : F {minWeight F} < ENNReal.ofReal orientedCriticalProb) :
    ∃ δ D₀ : ℝ, 0 < δ ∧ 0 < D₀ ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ u v : Vertex 1,
          P {ω | ∃ γ : (latticeGraph 1).Walk u v,
              (walkCost ω γ : ℝ) ≤ ((minWeight F : ℝ) + δ) * (l1Dist u v : ℝ)} ≤
            ENNReal.ofReal (Real.exp (-(D₀ * (l1Dist u v : ℝ)))) := by
  obtain ⟨ε, hε, hp⟩ := exists_smallWeightProb_lt_orientedCriticalProb F huse
  obtain ⟨c, hc, harm⟩ := exists_percolation_orientedArm_le_exp hp
  let η := 1 / (2 * (minWeight F : ℝ)) + 1 / (ε : ℝ)
  let δ := c / (4 * η * (Real.log (chainConst c) + 1))
  have hτ : 0 < (minWeight F : ℝ) := NNReal.coe_pos.mpr hmin
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hη : 0 < η := by positivity
  have hlog : 0 ≤ Real.log (chainConst c) := Real.log_nonneg (one_le_chainConst c)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, c / 4, hδ, by positivity, fun P _ hP u v => ?_⟩
  let b := minWeight F + ε
  let Q := P.map (highConfig b)
  let Fb := F.map (fun t : ℝ≥0 => if b < t then (1 : ℝ≥0) else 0)
  have hmeas : Measurable (fun t : ℝ≥0 => if b < t then (1 : ℝ≥0) else 0) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_highConfig b).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure Fb :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hQ : IsIIDWeights Q Fb := isIIDWeights_map_highConfig hP b
  have hprob : smallWeightProb Fb (1 / 2) = smallWeightProb F b :=
    smallWeightProb_map_highWeight F b
  have hrun (x y : Vertex 1) :
      Q (witnessEvent (runWitness x y)) ≤ ENNReal.ofReal (Real.exp (-(c * (l1Dist x y : ℝ)))) :=
    measure_witnessEvent_runWitness_le hQ (by rw [hprob]; exact harm) x y
  obtain ⟨Φ, hu, hv₁, hv₂, hd⟩ := exists_iso_quadrant u v
  rw [measure_exists_walkCost_le_eq_of_iso hP Φ, ← hd, hu]
  let J := ⌊δ * η * (l1Dist 0 (Φ v) : ℝ)⌋₊
  calc
    _ ≤ Q (witnessEvent (chainWitness 0 (Φ v) J)) :=
      oriented_measure_walk_le_chain hP hmin hε hδ.le (Φ v) hv₁ hv₂
    _ ≤ ENNReal.ofReal (chainConst c ^ J * Real.exp (-(c / 2 * (l1Dist 0 (Φ v) : ℝ)))) :=
      measure_witnessEvent_chainWitness_le hQ hc hrun J 0 (Φ v)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (oriented_chain_exp_le hc hη (l1Dist 0 (Φ v)))

private theorem oriented_pt2_coords (p : Pt 1) : pt2 p.fst (p.snd 0) = p := by
  refine pt_ext ?_ ?_
  · rfl
  · ext j
    change p.snd 0 = p.snd j
    rw [Subsingleton.elim j 0]

private theorem oriented_point_coords (z : Vertex 1) : pt2 z.1 (z.2 0) = point z := by
  simpa only [point_fst, point_snd, transversePoint_apply] using oriented_pt2_coords (point z)

private theorem oriented_pt2_mul (t a b : ℝ) : pt2 (t * a) (t * b) = t • pt2 a b := by
  refine pt_ext ?_ ?_
  · rfl
  · ext j
    rfl

private theorem oriented_continuous_pt2 : Continuous (fun q : ℝ × ℝ => pt2 q.1 q.2) := by
  have h : Continuous (fun q : ℝ × ℝ => fun _ : Fin 1 => q.2) :=
    continuous_pi fun _ => continuous_snd
  have h' : Continuous (fun q : ℝ × ℝ => WithLp.toLp 2 (fun _ : Fin 1 => q.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp h
  exact (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
    (continuous_fst.prodMk h')

private theorem oriented_continuous_norm (μ : PtNorm 1) : Continuous (fun x => μ.val x) :=
  continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)

-- A common denominator scales each rational pair to a lattice point.
private theorem oriented_le_of_lattice (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hfmul : ∀ t a b, 0 < t → f (t * a) (t * b) = t * f a b)
    (hgmul : ∀ t a b, 0 < t → g (t * a) (t * b) = t * g a b)
    (h : ∀ a b : ℤ, f a b ≤ g a b) : ∀ a b : ℝ, f a b ≤ g a b := by
  intro a b
  refine DenseRange.induction_on₂ (p := fun a b => f a b ≤ g a b)
    (Rat.denseRange_cast (𝕜 := ℝ)) (isClosed_le hf hg) ?_ a b
  intro u w
  let t : ℝ := (u.den : ℝ) * (w.den : ℝ)
  have hu : 0 < (u.den : ℝ) := Nat.cast_pos.mpr u.den_pos
  have hw : 0 < (w.den : ℝ) := Nat.cast_pos.mpr w.den_pos
  have ht : 0 < t := mul_pos hu hw
  have htu : t * (u : ℝ) = ((u.num * (w.den : ℤ) : ℤ) : ℝ) := by
    dsimp [t]
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp
  have htw : t * (w : ℝ) = ((w.num * (u.den : ℤ) : ℤ) : ℝ) := by
    dsimp [t]
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp
  apply le_of_mul_le_mul_left _ ht
  rw [← hfmul _ _ _ ht, ← hgmul _ _ _ ht, htu, htw]
  exact h _ _

private theorem oriented_mul_abs_add_le_timeConstant_of_l1Dist {k : ℝ} {μ : PtNorm 1}
    (h : ∀ z : Vertex 1, k * (l1Dist 0 z : ℝ) ≤ μ.val (point z)) :
    ∀ a b : ℝ, k * (|a| + |b|) ≤ μ.val (pt2 a b) := by
  refine oriented_le_of_lattice (fun a b => k * (|a| + |b|)) (fun a b => μ.val (pt2 a b))
    (continuous_const.mul (continuous_fst.abs.add continuous_snd.abs))
    ((oriented_continuous_norm μ).comp oriented_continuous_pt2) ?_ ?_ ?_
  · intro t a b ht
    rw [abs_mul, abs_mul, abs_of_nonneg ht.le]
    ring
  · intro t a b ht
    rw [oriented_pt2_mul, map_smul_eq_mul, Real.norm_of_nonneg ht.le]
  · intro a b
    let z := vtx a b
    change k * (|(z.1 : ℝ)| + |(z.2 0 : ℝ)|) ≤ μ.val (pt2 z.1 (z.2 0))
    rw [oriented_point_coords, ← FPPLattice.strictCmp_l1Dist_eq]
    exact h z

/-- The gap above the minimum-weight cost (pl:279), in planar coordinates. -/
theorem exists_gap_of_orientedAtom (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hmin : 0 < minWeight F)
    (huse : F {minWeight F} < ENNReal.ofReal orientedCriticalProb) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b) := by
  obtain ⟨δ, D₀, hδ, hD₀, h⟩ := exists_measure_walkCost_le_minWeight_add_le F hmin huse
  refine ⟨δ, hδ, fun P _ hP μ hμ => ?_⟩
  apply oriented_mul_abs_add_le_timeConstant_of_l1Dist
  exact le_timeConstant_of_measure_walkCost_le hD₀ (h P hP 0) hμ

end FPPCurvature
