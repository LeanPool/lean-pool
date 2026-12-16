/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Order.SuccPred.Int
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Law
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Percolation.LongPathsHighEdges
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Weights.Levels

/-! # High-edge density and the essential infimum of planar weights -/

@[expose] public section

open MeasureTheory CurvatureVariance Set Filter
open scoped NNReal ENNReal

namespace FPPLattice

/-- A long simple path starting in `V` with fewer than `θ` heavy edges per step exists. -/
def fewHeavy (v : ℝ≥0) (θ : ℝ) (V : Finset (Vertex 1)) (m : ℕ) : Set (Config 1) :=
  {ω | ∃ x ∈ V, ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧
    m ≤ γ.length ∧ (heavyCount v ω γ : ℝ) < θ * γ.length}

open AhlbergHoffman.Bridge in
private theorem grid_high_le_heavy (v : ℝ≥0) (ω : AhlbergHoffman.Config)
    {x y : ℤ × ℤ} (γ : AhlbergHoffman.grid.Walk x y) :
    (γ.darts.filter fun d => v < ω ⟨d.edge, d.edge_mem⟩).length ≤
      heavyCount v (configEquiv ω) (walkEquiv x y γ) := by
  unfold heavyCount
  change _ ≤ (((walkEquivOfIso gridIso x y γ).darts).filter _).length
  rw [walkEquivOfIso_apply, SimpleGraph.Walk.darts_map, List.filter_map, List.length_map]
  let high (d : AhlbergHoffman.grid.Dart) := decide (v < ω ⟨d.edge, d.edge_mem⟩)
  let heavy (d : AhlbergHoffman.grid.Dart) := decide (v ≤ ω ⟨d.edge, d.edge_mem⟩)
  have heq : (fun d => decide (v ≤ configEquiv ω
      ⟨(gridIso.toHom.mapDart d).edge, (gridIso.toHom.mapDart d).edge_mem⟩)) = heavy := by
    funext d
    change decide (v ≤ configEquiv ω (edgeEquiv ⟨d.edge, d.edge_mem⟩)) = heavy d
    rw [configEquiv_edgeEquiv]
  change (γ.darts.filter high).length ≤ (γ.darts.filter _).length
  simp only [Function.comp_def, heq]
  have hfilter : (γ.darts.filter heavy).filter high = γ.darts.filter high := by
    rw [List.filter_filter]
    congr 1
    funext d
    by_cases hd : v < ω ⟨d.edge, d.edge_mem⟩
    · simp [high, heavy, hd, hd.le]
    · simp [high, hd]
  rw [← hfilter]
  exact List.length_filter_le _ _

open AhlbergHoffman.Bridge in
/-- The strict high-edge count in the grid bound is dominated by the lattice heavy-edge count. -/
theorem exists_fewHeavy_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hatom : F {minWeight F} < 1 / 2) :
    ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) ∧
      ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ (V : Finset (Vertex 1)) (m : ℕ), 1 ≤ m →
            P (fewHeavy v θ V m) ≤ ENNReal.ofReal (C * V.card * Real.exp (-(c * m))) := by
  obtain ⟨v, hv, hmass, θ, c, C, hθ, hc, hC, hbound⟩ :=
    AhlbergHoffman.Strict.measure_longPaths_fewHigh_le F hatom
  have hpos : 0 < F (Ioi v) := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
    exact tsub_pos_iff_lt.mpr (hmass.trans (by norm_num))
  refine ⟨v, hv, hpos.trans_le (measure_mono Ioi_subset_Ici_self), θ, c, C, hθ, hc, hC, ?_⟩
  intro P _ hP V m hm
  let Q := P.map configEquiv.symm
  have : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P.map configEquiv.symm))
  have hQP : Q.map configEquiv = P := configEquiv.map_map_symm
  have hQ : AhlbergHoffman.IsIIDWeights Q F :=
    (isIIDWeights_map_iff Q F).2 (hQP.symm ▸ hP)
  rw [← hQP, configEquiv.map_apply]
  refine (measure_mono ?_).trans (hbound Q hQ (V.map toVertex.symm.toEmbedding) m hm |>.trans_eq ?_)
  · rintro ω ⟨x, hx, y, γ, hγ, hl, hfew⟩
    obtain ⟨x', rfl⟩ := toVertex.surjective x
    obtain ⟨y', rfl⟩ := toVertex.surjective y
    obtain ⟨γ', rfl⟩ := (walkEquiv x' y').surjective γ
    refine ⟨x', Finset.mem_map.mpr ⟨_, hx, toVertex.symm_apply_apply _⟩, y', γ',
      (isPath_walkEquiv _).mp hγ, (length_walkEquiv _).symm ▸ hl, ?_⟩
    rw [length_walkEquiv] at hfew
    exact (Nat.cast_le.mpr (grid_high_le_heavy v ω γ')).trans_lt hfew
  · rw [Finset.card_map, neg_mul]

/-- Every edge has weight at least the essential infimum almost surely. -/
theorem ae_minWeight_le_config {F : Measure ℝ≥0}
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) :
    ∀ᵐ ω ∂P, ∀ e, minWeight F ≤ ω e := by
  rw [ae_all_iff]
  intro e
  have h := (hP.2 e).map_eq
  rw [ae_iff]
  simp only [not_le]
  change P ((fun ω : Config 1 => ω e) ⁻¹' Iio (minWeight F)) = 0
  rw [← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio, h]
  exact AhlbergHoffman.Strict.Percolation.measure_Iio_weightEssInf F

/-- The D-regime atom condition implies the subcritical zero-weight condition. -/
theorem zero_atom_lt_bondCriticalProb_of_minWeight {F : Measure ℝ≥0}
    (hatom : F {minWeight F} < 1 / 2) : F {0} < ENNReal.ofReal (bondCriticalProb 1) := by
  by_cases h : minWeight F = 0
  · rw [h] at hatom
    refine hatom.trans_le ?_
    have hhalf := ENNReal.ofReal_le_ofReal AhlbergHoffman.Strict.half_le_bondCriticalProb
    rwa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] at hhalf
  · have hzero : F {0} = 0 :=
      measure_mono_null (show ({0} : Set ℝ≥0) ⊆ Iio (minWeight F) from
        singleton_subset_iff.mpr (show (0 : ℝ≥0) < minWeight F from pos_iff_ne_zero.mpr h))
        (AhlbergHoffman.Strict.Percolation.measure_Iio_weightEssInf F)
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le AhlbergHoffman.Strict.half_le_bondCriticalProb)

end FPPLattice
