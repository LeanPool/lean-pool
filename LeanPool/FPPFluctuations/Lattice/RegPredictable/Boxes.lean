/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice

/-! Finite fresh-edge boxes and their incidence bounds. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.Percolation
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private noncomputable def regBoxCodes (i y : ℤ) (b : ℕ) :
    Finset ((ℤ × ℤ) × (Option (Fin 1) × Bool)) :=
  (Finset.Ioo i (i + b) ×ˢ Finset.Icc (y - 10 * b) (y + 10 * b)) ×ˢ Finset.univ

private def regBoxCodePair (c : (ℤ × ℤ) × (Option (Fin 1) × Bool)) : Sym2 (Vertex 1) :=
  s(vtx c.1.1 c.1.2, vtx c.1.1 c.1.2 + unitStep c.2.1 c.2.2)

private theorem reg_mem_boxCodePairs {i y : ℤ} {b : ℕ} {e : Edge 1}
    (h : e ∈ regVarianceEdges i y b) :
    (e : Sym2 (Vertex 1)) ∈ (regBoxCodes i y b).image regBoxCodePair := by
  classical
  rcases e with ⟨⟨x, z⟩, hadj⟩
  have hx := h x (Sym2.mem_mk_left x z)
  have heq : vtx x.1 (x.2 0) = x := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    rfl
  change (latticeGraph 1).Adj x z at hadj
  obtain ⟨k, a, hz⟩ := latticeGraph_adj_iff.1 hadj
  apply Finset.mem_image.mpr
  refine ⟨((x.1, x.2 0), (k, a)), ?_, ?_⟩
  · have hy := abs_le.mp hx.2.2
    have hLower : y - 10 * (b : ℤ) ≤ x.2 0 := by omega
    have hUpper : x.2 0 ≤ y + 10 * (b : ℤ) := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hx.1, hx.2.1⟩, Finset.mem_Icc.mpr ⟨hLower, hUpper⟩⟩,
      Finset.mem_univ _⟩
  · change s(vtx x.1 (x.2 0), vtx x.1 (x.2 0) + unitStep k a) = s(x, z)
    rw [heq, ← hz]

/-- Every fresh box contains finitely many edges. -/
theorem regVarianceEdges_finite (i y : ℤ) (b : ℕ) : (regVarianceEdges i y b).Finite := by
  classical
  exact (((regBoxCodes i y b).image regBoxCodePair).finite_toSet.preimage
    Subtype.val_injective.injOn).subset (fun _ h => reg_mem_boxCodePairs h)

/-- The finite edge set of a fresh box. -/
@[expose] noncomputable def regVarianceFinset (i y : ℤ) (b : ℕ) : Finset (Edge 1) :=
  (regVarianceEdges_finite i y b).toFinset

@[simp] theorem reg_mem_varianceFinset {i y : ℤ} {b : ℕ} {e : Edge 1} :
    e ∈ regVarianceFinset i y b ↔ e ∈ regVarianceEdges i y b :=
  Set.Finite.mem_toFinset _

/-- At most four directed edge codes start at each vertex of the box. -/
theorem reg_card_varianceFinset_le (i y : ℤ) (b : ℕ) (hb : 1 ≤ b) :
    (regVarianceFinset i y b).card ≤ 84 * b ^ 2 := by
  classical
  have hsub : (regVarianceFinset i y b).image (Subtype.val : Edge 1 → Sym2 (Vertex 1)) ⊆
      (regBoxCodes i y b).image regBoxCodePair := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact reg_mem_boxCodePairs (reg_mem_varianceFinset.mp hd)
  calc
    (regVarianceFinset i y b).card ≤ ((regBoxCodes i y b).image regBoxCodePair).card := by
      simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using
        Finset.card_le_card hsub
    _ ≤ (regBoxCodes i y b).card := Finset.card_image_le
    _ ≤ 84 * b ^ 2 := by
      have hx : (Finset.Ioo i (i + (b : ℤ))).card ≤ b := by rw [Int.card_Ioo]; omega
      have hy : (Finset.Icc (y - 10 * (b : ℤ)) (y + 10 * b)).card ≤ 21 * b := by
        rw [Int.card_Icc]
        omega
      rw [regBoxCodes, Finset.card_product, Finset.card_product, Finset.card_univ]
      have hfour : Fintype.card (Option (Fin 1) × Bool) = 4 := by simp
      rw [hfour]
      calc
        _ ≤ b * (21 * b) * 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)
        _ = _ := by ring

/-- The box centers for a given edge lie within distance 10b of an endpoint. -/
theorem reg_card_variance_centers_le (Y : Finset ℤ) (i : ℤ) (b : ℕ) (hb : 1 ≤ b)
    (e : Edge 1) : ((Y.filter fun y => e ∈ regVarianceFinset i y b).card) ≤ 21 * b := by
  classical
  rcases e with ⟨⟨x, z⟩, hadj⟩
  have hsub : Y.filter (fun y => (⟨s(x, z), hadj⟩ : Edge 1) ∈ regVarianceFinset i y b) ⊆
      Finset.Icc (x.2 0 - 10 * (b : ℤ)) (x.2 0 + 10 * (b : ℤ)) := by
    intro y hy
    have h := reg_mem_varianceFinset.mp (Finset.mem_filter.mp hy).2
    have hx := abs_le.mp (h x (Sym2.mem_mk_left x z)).2.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  omega

theorem regVarianceEdges_disjoint_past (i y : ℤ) (b : ℕ) :
    Disjoint (regVarianceEdges i y b) (regPastEdges i) := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, z⟩, _⟩ hf hp
  exact (not_le_of_gt (hf x (Sym2.mem_mk_left x z)).1) (hp x (Sym2.mem_mk_left x z))

theorem regVarianceEdges_subset_past (i y : ℤ) (b : ℕ) :
    regVarianceEdges i y b ⊆ regPastEdges (i + b) :=
  fun _ h z hz => (h z hz).2.1.le

theorem reg_varianceTest_eq_sum (F : Measure ℝ≥0) (P : Measure (Config 1))
    (μ : PtNorm 1) (η t : ℝ) (v : ℝ≥0) (n b : ℕ)
    (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)) (i : ℤ) (ω : Config 1) :
    regVarianceTest F P μ η t v n b γ i ω =
      ∑ y ∈ regHeights μ η n t i, regPosterior P γ i y ω *
        ∑ e ∈ regVarianceFinset i y b, regCenteredWeight F v e ω := by
  classical
  unfold regVarianceTest
  refine Finset.sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  rw [tsum_eq_sum (s := regVarianceFinset i y b)]
  · exact Finset.sum_congr rfl fun e he => Set.indicator_of_mem (reg_mem_varianceFinset.mp he) _
  · intro e he
    exact Set.indicator_of_notMem (fun h => he (reg_mem_varianceFinset.mpr h)) _

end FPPLattice
