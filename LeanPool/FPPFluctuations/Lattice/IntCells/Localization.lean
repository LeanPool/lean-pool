/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCells.Geometry
public import LeanPool.FPPFluctuations.Lattice.IntCells.Strip
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Tactic.Linarith

/-! Reversal and confinement between the longitudinal faces of a free walk. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

private def intCellNegIso : latticeGraph 1 ≃g latticeGraph 1 :=
  signedPermIso (σ := Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl)

private theorem intCellNegIso_apply (z : Vertex 1) : intCellNegIso z = -z := by
  change signedPerm (Equiv.refl _) (fun _ => -1) z = -z
  ext j <;> simp [signedPerm, vertexOfCoord, vertexCoord]

private theorem intCell_coordY_neg (t w : ℝ) (z : Vertex 1) :
    scCoordY t w (-z) = -scCoordY t w z := by
  simp only [scCoordY, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Int.cast_neg]
  rw [← neg_div]
  congr 1
  ring

theorem intCell_measure_reverse_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w c H v : ℝ) (hq : 0 < q) (δ : ℝ≥0∞)
    (hforward : ∀ a i : ℤ,
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H ∧
        scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - v} ≤ δ)
    (a i : ℤ) :
    P {ω | ∃ x y : Vertex 1, y.1 = a ∧ 0 ≤ (a - x.1 : ℤ) ∧ (a - x.1 : ℝ) ≤ H ∧
      scCoordY t w y ∈ Icc (i : ℝ) (i + 1) ∧
      intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - v} ≤ δ := by
  let E : Set (Config 1) := {ω | ∃ x y : Vertex 1, x.1 = -a ∧ 0 ≤ (y.1 - -a : ℤ) ∧
    (y.1 - (-a : ℤ) : ℝ) ≤ H ∧ scCoordY t w x ∈ Icc ((-i - 1 : ℤ) : ℝ) (((-i - 1 : ℤ) : ℝ) + 1) ∧
    intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - v}
  have hpres := IsIIDWeights.measurePreserving_transport hP intCellNegIso
  refine (measure_mono (t := transport intCellNegIso ⁻¹' E) ?_).trans
    ((hpres.measure_preimage_le E).trans (hforward (-a) (-i - 1)))
  rintro ω ⟨x, y, hy, hx₀, hxH, hi, hbad⟩
  have htime : (-x).1 - -a = a - x.1 := by
    change -x.1 - -a = a - x.1
    omega
  have htimeR : ((-x).1 : ℝ) - (-a : ℤ) = (a : ℝ) - x.1 := by
    exact_mod_cast htime
  have hphase : scCoordY t w (-y) ∈ Icc ((-i - 1 : ℤ) : ℝ) (((-i - 1 : ℤ) : ℝ) + 1) := by
    rw [intCell_coordY_neg, Int.cast_sub, Int.cast_neg, Int.cast_one]
    exact ⟨by linarith only [hi.2], by linarith only [hi.1]⟩
  have hcost : intFreeCost μ t b q hq (transport intCellNegIso ω) (-y) (-x) =
      intFreeCost μ t b q hq ω x y := by
    have hd : -x - -y = y - x := by abel
    rw [intFreeCost, passageTime_transport, intCellNegIso_apply, intCellNegIso_apply,
      neg_neg, neg_neg, passageTime_symm ω y x, hd, intFreeCost]
  refine ⟨-y, -x, by simp only [Prod.fst_neg, hy], htime ▸ hx₀, htimeR ▸ hxH, hphase, ?_⟩
  rw [hcost, intCell_coordY_neg, intCell_coordY_neg,
    show -scCoordY t w x - -scCoordY t w y = scCoordY t w y - scCoordY t w x by ring]
  exact hbad

/-- All visits of all walks with the prescribed cost between two given cells obey
the same window bound, outside the union of the two deficit events. -/
theorem intCell_measure_walk_excursion_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w c H v : ℝ) (hq : 0 < q) (hc : 0 < c) (δ : ℝ≥0∞)
    (hforward : ∀ a i : ℤ,
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H ∧
        scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t b q hq ω x y < c * |scCoordY t w y - scCoordY t w x| - v} ≤ δ)
    (a N i j : ℤ) (hN : (N : ℝ) - a ≤ H) (D : ℝ) :
    P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = N ∧
      scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧ scCoordY t w y ∈ Icc (j : ℝ) (j + 1) ∧
      ∃ γ : (latticeGraph 1).Walk x y, ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) / q ≤ D ∧
        ∃ z ∈ γ.support, a ≤ z.1 ∧ z.1 ≤ N ∧
          (D + 2 * v) / (2 * c) + (|(i : ℝ)| + |(j : ℝ)| + 2) / 2 < |scCoordY t w z|} ≤ δ + δ := by
  let E : Set (Config 1) := {ω | ∃ x z : Vertex 1, x.1 = a ∧ 0 ≤ (z.1 - a : ℤ) ∧
    (z.1 - a : ℝ) ≤ H ∧ scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧
    intFreeCost μ t b q hq ω x z < c * |scCoordY t w z - scCoordY t w x| - v}
  let G : Set (Config 1) := {ω | ∃ z y : Vertex 1, y.1 = N ∧ 0 ≤ (N - z.1 : ℤ) ∧
    (N - z.1 : ℝ) ≤ H ∧ scCoordY t w y ∈ Icc (j : ℝ) (j + 1) ∧
    intFreeCost μ t b q hq ω z y < c * |scCoordY t w y - scCoordY t w z| - v}
  have hG : P G ≤ δ := intCell_measure_reverse_le F P hP μ t b q w c H v hq δ hforward N j
  refine (measure_mono (t := E ∪ G) ?_).trans
    ((measure_union_le E G).trans (add_le_add (hforward a i) hG))
  rintro ω ⟨x, y, hx, hy, hi, hj, γ, hγ, z, hz, ha, hNz, hbad⟩
  by_contra h
  have hleft : c * |scCoordY t w z - scCoordY t w x| - v ≤ intFreeCost μ t b q hq ω x z := by
    by_contra! hleft
    apply h
    refine Or.inl ⟨x, z, hx, sub_nonneg.mpr ha, ?_, hi, hleft⟩
    exact (sub_le_sub_right (by exact_mod_cast hNz) _).trans hN
  have hright : c * |scCoordY t w y - scCoordY t w z| - v ≤ intFreeCost μ t b q hq ω z y := by
    by_contra! hright
    apply h
    refine Or.inr ⟨z, y, hy, sub_nonneg.mpr hNz, ?_, hj, hright⟩
    exact (sub_le_sub_left (by exact_mod_cast ha) _).trans hN
  have hi' : |scCoordY t w x| ≤ |(i : ℝ)| + 1 := by
    have hh := abs_add_le (scCoordY t w x - i) (i : ℝ)
    rw [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr hi.1)] at hh
    linarith only [hh, hi.2]
  have hj' : |scCoordY t w y| ≤ |(j : ℝ)| + 1 := by
    have hh := abs_add_le (scCoordY t w y - j) (j : ℝ)
    rw [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr hj.1)] at hh
    linarith only [hh, hj.2]
  have hbound :=
    intCell_excursion_le_of_freeCost_bounds μ t b q w c hq hc ω γ hz v v D hleft hright hγ
  rw [show D + v + v = D + 2 * v by ring] at hbound
  linarith only [hbad, hi', hj', hbound]

theorem intCell_measure_stripDeficit_le (P : Measure (Config 1)) (μ : PtNorm 1)
    (t b q w c H : ℝ) (hq : 0 < q) (hw : 0 < w) (a N i : ℤ)
    (hN : a + 2 ≤ N) (hH : (N : ℝ) - a ≤ H) (v : ℝ) (hv : 1 ≤ v) (δ : ℝ≥0∞)
    (hforward : P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H ∧
        intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t b q hq ω x y <
          c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤ δ) :
    P {ω | ENNReal.ofReal v < intStripDeficit μ t b q w c hq hw a N i hN ω} ≤ δ := by
  refine (measure_mono (int_stripDeficit_gt_subset_free μ t b q w c hq hw a N i hN hv)).trans
    ((measure_mono ?_).trans hforward)
  rintro ω ⟨u, z, hu, hcost⟩
  exact ⟨vtx a u, vtx N z, rfl, by change 0 ≤ N - a; omega, hH, hu, hcost⟩

end FPPLattice
