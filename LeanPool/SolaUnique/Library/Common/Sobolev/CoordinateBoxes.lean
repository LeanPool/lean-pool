/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Coordinate boxes and integration along lines
-/

public section

namespace PLaplace

section

open MeasureTheory
open Set Filter Topology
open scoped ContDiff Interval
variable {n : ℕ}

/-- The normalized Lebesgue measure on the `i`-th side of the box. -/
@[expose] noncomputable def boxSideMeasure (a b : Fin n → ℝ) (i : Fin n) : Measure ℝ :=
  (volume (Ioo (a i) (b i)))⁻¹ • volume.restrict (Ioo (a i) (b i))

/-- Lebesgue measure restricted to a side interval is finite. -/
instance boxSideMeasure_isFiniteMeasure (a b : Fin n → ℝ) (i : Fin n) : IsFiniteMeasure
    (boxSideMeasure a b i) := by
  refine ⟨?_⟩
  rw [boxSideMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  by_cases h : volume (Ioo (a i) (b i)) = 0
  · rw [h, mul_zero]; exact ENNReal.zero_lt_top
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h)) measure_Ioo_lt_top

/-- The underlying set of a coordinate box is the product of its open intervals. -/
theorem coe_openBox (a b : Fin n → ℝ) :
    (openBox a b : Set (Fin n → ℝ)) = Set.univ.pi fun i => Ioo (a i) (b i) := rfl

/-- Restricted Lebesgue measure on an open box is the product of its restricted side measures. -/
theorem volume_restrict_openBox (a b : Fin n → ℝ) :
    volume.restrict (openBox a b : Set (Fin n → ℝ)) =
      Measure.pi fun j => volume.restrict (Ioo (a j) (b j)) := by
  rw [coe_openBox, volume_pi, Measure.restrict_pi_pi]

/-- Moving the `i`-th coordinate of a point of the box along the side preserves the measure. -/
theorem measurePreserving_update_on_box (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2)
      ((volume.restrict (openBox a b : Set (Fin n → ℝ))).prod (boxSideMeasure a b i))
      (volume.restrict (openBox a b : Set (Fin n → ℝ))) := by
  refine ⟨measurable_update', ?_⟩
  rw [volume_restrict_openBox]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ j, (volume.restrict (Ioo (a j) (b j))) (Function.update s i Set.univ j) =
      volume (Ioo (a i) (b i)) *
        ∏ j ∈ Finset.univ \ {i}, (volume.restrict (Ioo (a j) (b j))) (s j) := by
    rw [← Finset.prod_update_of_mem (Finset.mem_univ i)
      (fun j => volume.restrict (Ioo (a j) (b j)) (s j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [hprod, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  simp only [boxSideMeasure, smul_apply, smul_eq_mul]
  have hc0 : volume (Ioo (a i) (b i)) ≠ 0 := by simp [Real.volume_Ioo, hab i]
  have hct : volume (Ioo (a i) (b i)) ≠ ⊤ := by simp [Real.volume_Ioo]
  calc _ = (volume (Ioo (a i) (b i)) * (volume (Ioo (a i) (b i)))⁻¹) *
        ((volume.restrict (Ioo (a i) (b i))) (s i) *
          ∏ j ∈ Finset.univ \ {i}, (volume.restrict (Ioo (a j) (b j))) (s j)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hc0 hct, one_mul]

/-- An a.e. property of the box holds on a.e. line in direction `i`, at a.e. parameter. -/
theorem ae_on_box_lines {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (i : Fin n)
    {P : (Fin n → ℝ) → Prop}
    (h : ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)), P y) :
    ∀ᵐ x ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
      ∀ᵐ t ∂volume.restrict (Ioo (a i) (b i)), P (Function.update x i t) := by
  have h1 := (measurePreserving_update_on_box a b hab i).quasiMeasurePreserving.ae h
  have h2 := Measure.ae_ae_of_ae_prod h1
  have hc0 : (volume (Ioo (a i) (b i)))⁻¹ ≠ 0 := by simp [Real.volume_Ioo]
  filter_upwards [h2] with x hx
  simpa [boxSideMeasure, Measure.ae_ennreal_smul_measure_iff hc0] using hx

end

section

open MeasureTheory
open Set Filter Topology
open scoped ContDiff
variable {n : ℕ}

/-- Every point of an open set lies in an open box whose closure stays in the set. -/
theorem exists_openBox_closure_subset {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ (Ω : Set (Fin n → ℝ))) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ closure (openBox a b : Set (Fin n → ℝ)) ⊆ Ω ∧
      x ∈ (openBox a b : Set (Fin n → ℝ)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  refine ⟨fun i => x i - ε / 2, fun i => x i + ε / 2, fun i => by linarith, ?_, ?_⟩
  · have hsub : closure (openBox (fun i => x i - ε / 2) (fun i => x i + ε / 2) :
        Set (Fin n → ℝ)) ⊆ Metric.closedBall x (ε / 2) := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      rw [coe_openBox] at hy
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo] at hy
      rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)]
      intro i
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hy i).1, (hy i).2]
    exact hsub.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  · rw [coe_openBox]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
    intro i
    constructor <;> linarith

end

end PLaplace

end
