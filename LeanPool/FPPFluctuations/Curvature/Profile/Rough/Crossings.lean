/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Confinement
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Fields
import LeanPool.FPPFluctuations.Lattice.RegFlat.LowerTail
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Attainment of the tilted profile, and comparisons obtained by changing its initial segment. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

theorem rough_tangentLine_sub (μ : PtNorm 1) (t b : ℝ) (x y z : Vertex 1) :
    tangentLine μ t b (z - x) =
      tangentLine μ t b (y - x) + tangentLine μ t b (z - y) := by
  simp only [tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem rough_regStripCost_eq (μ : PtNorm 1) (t b : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (i j : ℤ) (ω : Config 1) :
    regStripCost μ t b 0 N i j ω =
      (((stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal -
        tangentLine μ t b (vtx N j - vtx 0 i) : ℝ) : EReal) := by
  have hn : (0 : ℤ) ≤ N := by omega
  rw [regStripCost_eq_coe μ t b (by simpa only [sub_zero, abs_of_nonneg hn] using
    (show (2 : ℤ) ≤ N by omega)), min_eq_left hn, max_eq_right hn, regForwardCharge, ite_eq_left hn]
  simp only [regLinear, scLinear, tangentLine, mul_comm (slopeCost μ t)]

/-- On the full-measure coercivity event the reduced minimum is attained by a strip walk. -/
theorem rough_regFlat_ae_attained (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b κ : ℝ) (hκ : 0 < κ)
    (hb : |b| ≤ μ.val (pt2 0 1) - κ) (N : ℕ) (hN : 2 ≤ N) (i : ℤ) :
    ∀ᵐ ω ∂P, ⊥ < regFlat μ t b 0 N i ω ∧ regFlat μ t b 0 N i ω < ⊤ ∧
      ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)),
        IsStripWalk 0 N π ∧ reducedCost μ t b ω π = (regFlat μ t b 0 N i ω).toReal := by
  have hN' : (2 : ℤ) ≤ |(N : ℤ) - 0| := by
    rw [sub_zero, abs_of_nonneg (by omega)]
    omega
  have hN'' : (0 : ℤ) + 2 ≤ N := by omega
  obtain ⟨B, A, δ, _, hA, hδ, htail⟩ :=
    reg_measure_exists_stripCost_lt_coercive F hU.assumptionW P hP μ hμ t b κ hκ hb 0 N i hN'
  let E (n : ℕ) : Set (Config 1) := {ω | ∃ y : ℤ, regStripCost μ t b 0 N i y ω <
    ((κ / 2 * |(y : ℝ) - i| - (B + n) : ℝ) : EReal)}
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (A * Real.exp (-δ * n)) :=
    htail n (Nat.cast_nonneg _)
  filter_upwards [reg_ae_exists_notMem_of_exp_bound P hA.le hδ hE,
    ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hU.assumptionW.2 P hP] with ω hω hgeo
  obtain ⟨n, hn⟩ := hω
  let R := max (B + n) ((stripTime 0 N ω (vtx 0 i) (vtx N i)).toReal -
    tangentLine μ t b (vtx N i - vtx 0 i))
  have hl (j : ℤ) : ((κ / 2 * |(j : ℝ) - i| - R : ℝ) : EReal) ≤ regStripCost μ t b 0 N i j ω :=
    (EReal.coe_le_coe_iff.mpr (sub_le_sub_left (le_max_left _ _) _)).trans
      (le_of_not_gt (fun hj => hn ⟨j, hj⟩))
  have hu : regStripCost μ t b 0 N i i ω ≤ (R : EReal) := by
    rw [rough_regStripCost_eq μ t b N hN]
    exact EReal.coe_le_coe_iff.mpr (le_max_right _ _)
  obtain ⟨j, hj⟩ := regFlat_attains_on_coercive μ t b 0 N i ω (half_pos hκ) hl hu
  obtain ⟨π, hπ, _, hπcost⟩ := hgeo 0 N hN'' (vtx 0 i) (vtx N j)
    ⟨le_rfl, (by omega : (0 : ℤ) ≤ N)⟩ ⟨(by omega : (0 : ℤ) ≤ N), le_rfl⟩
  obtain ⟨⟨hbot, htop⟩, _⟩ := regFlat_bounds_on_coercive μ t b 0 N i ω (half_pos hκ) hl hu
  refine ⟨hbot, htop, j, π, hπ, ?_⟩
  rw [hj, rough_regStripCost_eq μ t b N hN, EReal.toReal_coe, ← hπcost, ENNReal.coe_toReal]
  rfl

/-- Comparison to an individual admissible crossing. -/
theorem rough_regFlat_toReal_le_reducedCost (μ : PtNorm 1) (t b : ℝ) (N : ℕ)
    (hN : 2 ≤ N) (i j : ℤ) (ω : Config 1)
    (hbot : ⊥ < regFlat μ t b 0 N i ω) (htop : regFlat μ t b 0 N i ω < ⊤)
    (π : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) (hπ : IsStripWalk 0 N π) :
    (regFlat μ t b 0 N i ω).toReal ≤ reducedCost μ t b ω π := by
  have h : regFlat μ t b 0 N i ω ≤ regStripCost μ t b 0 N i j ω :=
    iInf_le (fun j => regStripCost μ t b 0 N i j ω) j
  rw [← EReal.coe_toReal htop.ne hbot.ne', rough_regStripCost_eq μ t b N hN,
    EReal.coe_le_coe_iff] at h
  have hu := ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 N ω π hπ)
  rw [ENNReal.coe_toReal] at hu
  exact h.trans (sub_le_sub_right hu _)

/-- Bound the profile difference by the cost of a new prefix minus the cost of the old one.
Both prefixes are charged the same tangent functional. -/
theorem rough_regFlat_splice (μ : PtNorm 1) (t b : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (i j k : ℤ) (ω : Config 1)
    (hbot : ⊥ < regFlat μ t b 0 N i ω) (htop : regFlat μ t b 0 N i ω < ⊤)
    (π : (latticeGraph 1).Walk (vtx 0 j) (vtx N k)) (hπ : IsStripWalk 0 N π)
    (hmin : reducedCost μ t b ω π = (regFlat μ t b 0 N j ω).toReal) (l : ℕ)
    (ρ : (latticeGraph 1).Walk (vtx 0 i) (π.getVert l)) (hρ : IsStripWalk 0 N ρ) :
    (regFlat μ t b 0 N i ω).toReal - (regFlat μ t b 0 N j ω).toReal ≤
      reducedCost μ t b ω ρ - reducedCost μ t b ω (π.take l) := by
  have hdrop : IsStripWalk 0 N (π.drop l) := by
    intro d hd
    apply hπ d
    rw [Walk.darts_drop] at hd
    exact List.mem_of_mem_drop hd
  have hnew := rough_regFlat_toReal_le_reducedCost μ t b N hN i k ω hbot htop
    (ρ.append (π.drop l)) (hρ.append hdrop)
  have he := congrArg (fun x : ℝ≥0 => (x : ℝ)) (walkCost_take_add_drop ω π l)
  simp only [NNReal.coe_add] at he
  rw [reducedCost, walkCost_append, NNReal.coe_add,
    rough_tangentLine_sub μ t b (vtx 0 i) (π.getVert l) (vtx N k)] at hnew
  rw [reducedCost, rough_tangentLine_sub μ t b (vtx 0 j) (π.getVert l) (vtx N k)] at hmin
  simp only [reducedCost]
  linarith only [hnew, hmin, he]

/-- Vertically translate the weights to evaluate a profile from a new starting height. -/
theorem rough_regFlat_translate (μ : PtNorm 1) (t b : ℝ) (N : ℕ) (i : ℤ) (ω : Config 1) :
    regFlat μ t b 0 N 0 (translate (vtx 0 i) ω) = regFlat μ t b 0 N i ω := by
  conv_rhs => rw [regFlat, ← Equiv.iInf_comp (Equiv.addLeft i)]
  simp only [regFlat, show ∀ y : ℤ, Equiv.addLeft i y = i + y from fun _ => rfl,
    regGreedy_cost_translate μ t b 0 (Int.natCast_nonneg N), add_zero]

private theorem rough_vtx_shift (a j i : ℤ) : vtx a j + vtx 0 i = vtx a (j + i) := by
  apply Prod.ext (add_zero _)
  funext k
  fin_cases k
  rfl

/-- Translate a minimum from the origin back to the strip started at height `i`. -/
theorem rough_minimizer_translate (μ : PtNorm 1) (t b : ℝ) (N : ℕ) (i j : ℤ) (ω : Config 1)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)) (hπ : IsStripWalk 0 N π)
    (hmin : reducedCost μ t b (translate (vtx 0 i) ω) π =
      (regFlat μ t b 0 N 0 (translate (vtx 0 i) ω)).toReal) :
    ∃ π' : (latticeGraph 1).Walk (vtx 0 i) (vtx N (j + i)),
      IsStripWalk 0 N π' ∧ reducedCost μ t b ω π' = (regFlat μ t b 0 N i ω).toReal ∧
      π'.support = π.support.map (· + vtx 0 i) := by
  let Φ := latticeShift (vtx 0 i)
  have he₁ : Φ (vtx 0 0) = vtx 0 i := by
    change vtx 0 0 + vtx 0 i = _
    rw [rough_vtx_shift, zero_add]
  have he₂ : Φ (vtx N j) = vtx N (j + i) := rough_vtx_shift _ _ _
  let π' := (π.map Φ.toHom).copy he₁ he₂
  refine ⟨π', ?_, ?_, by simp only [π', Walk.support_copy, Walk.support_map]; rfl⟩
  · intro d hd
    change d ∈ ((π.map Φ.toHom).copy he₁ he₂).darts at hd
    rw [Walk.darts_copy, Walk.darts_map, List.mem_map] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    have H := hπ d' hd'
    have h₁ : (Φ.toHom.mapDart d').fst.1 = d'.fst.1 := add_zero _
    have h₂ : (Φ.toHom.mapDart d').snd.1 = d'.snd.1 := add_zero _
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · rw [h₁]
        exact H.1 _ (Sym2.mem_mk_left _ _)
      · rw [h₂]
        exact H.1 _ (Sym2.mem_mk_right _ _)
    · rintro ⟨c, hc, hh⟩
      apply H.2
      refine ⟨c, hc, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact h₁.symm.trans (hh _ (Sym2.mem_mk_left _ _))
      · exact h₂.symm.trans (hh _ (Sym2.mem_mk_right _ _))
  · have hcharge : vtx N (j + i) - vtx 0 i = vtx N j - vtx 0 0 := by
      rw [← rough_vtx_shift, add_sub_cancel_right, show vtx 0 0 = (0 : Vertex 1) from rfl, sub_zero]
    simp only [reducedCost, hcharge] at hmin ⊢
    rw [show walkCost ω π' = walkCost (translate (vtx 0 i) ω) π by
      simpa only [π', walkCost, Walk.darts_copy, transport, Φ, translate_apply] using
        walkCost_map_iso Φ ω π,
      ← rough_regFlat_translate]
    exact hmin

/-- Prepending a strip walk between the two starting sites pays its cost and the
corresponding vertical tangent charge. -/
theorem rough_regFlat_prepend_le (μ : PtNorm 1) (t b : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (i j : ℤ) (ω : Config 1)
    (hbot : ⊥ < regFlat μ t b 0 N i ω) (htop : regFlat μ t b 0 N i ω < ⊤)
    (hmin : ∃ (k : ℤ) (π : (latticeGraph 1).Walk (vtx 0 j) (vtx N k)),
      IsStripWalk 0 N π ∧ reducedCost μ t b ω π = (regFlat μ t b 0 N j ω).toReal)
    (ρ : (latticeGraph 1).Walk (vtx 0 i) (vtx 0 j)) (hρ : IsStripWalk 0 N ρ) :
    (regFlat μ t b 0 N i ω).toReal - (regFlat μ t b 0 N j ω).toReal ≤
      (walkCost ω ρ : ℝ) + |b| * |(i : ℝ) - j| := by
  obtain ⟨k, π, hπ, hmin⟩ := hmin
  have hh := rough_regFlat_toReal_le_reducedCost μ t b N hN i k ω hbot htop
    (ρ.append π) (hρ.append hπ)
  rw [reducedCost, walkCost_append, NNReal.coe_add,
    rough_tangentLine_sub μ t b (vtx 0 i) (vtx 0 j) (vtx N k)] at hh
  rw [reducedCost] at hmin
  have hcharge : -tangentLine μ t b (vtx 0 j - vtx 0 i) ≤ |b| * |(i : ℝ) - j| := by
    change -(slopeCost μ t * (↑((0 : ℤ) - 0) : ℝ) +
      b * ((↑(j - i) : ℝ) - t * ↑((0 : ℤ) - 0))) ≤ _
    rw [sub_self, Int.cast_zero, mul_zero, mul_zero, sub_zero, zero_add,
      ← abs_sub_comm (j : ℝ) i, ← abs_mul, Int.cast_sub]
    exact neg_le_abs _
  linarith only [hh, hmin, hcharge]

end FPPCurvature
