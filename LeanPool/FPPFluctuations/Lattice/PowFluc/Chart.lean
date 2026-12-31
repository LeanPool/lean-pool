/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Reduction.Transport

/-! # Transport of centered passage-time tails to the bounded-slope chart -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Paper.Proofs.Reduction
open MeasureTheory Set
open scoped NNReal ENNReal

private theorem powFluc_exists_largest_coord (z : Vertex 1) (hz : z ≠ 0) :
    ∃ k : Option (Fin 1), 0 < |vertexCoord z k| ∧
      ∀ i, |vertexCoord z i| ≤ |vertexCoord z k| := by
  have hevery (M : ℤ) (ha : |vertexCoord z none| ≤ M)
      (hb : |vertexCoord z (some 0)| ≤ M) : ∀ i, |vertexCoord z i| ≤ M := by
    rintro (_ | i)
    · exact ha
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hb
  have hpos (k : Option (Fin 1)) (h : ∀ i, |vertexCoord z i| ≤ |vertexCoord z k|) :
      0 < |vertexCoord z k| := by
    by_contra! hzero
    apply hz
    apply vertexCoord_injective
    funext i
    rw [vertexCoord_zero, Pi.zero_apply]
    exact abs_eq_zero.mp (le_antisymm ((h i).trans hzero) (abs_nonneg _))
  rcases le_total |vertexCoord z none| |vertexCoord z (some 0)| with h | h
  · have hm := hevery _ h le_rfl
    exact ⟨some 0, hpos _ hm, hm⟩
  · have hm := hevery _ le_rfl h
    exact ⟨none, hpos _ hm, hm⟩

private theorem powFluc_abs_coord_le_norm (z : Vertex 1) (k : Option (Fin 1)) :
    |(vertexCoord z k : ℝ)| ≤ ‖point z‖ := by
  have hs : ptCoord (point z) k ^ 2 ≤ ∑ j, ptCoord (point z) j ^ 2 :=
    Finset.single_le_sum (f := fun j => ptCoord (point z) j ^ 2)
      (fun j _ => sq_nonneg (ptCoord (point z) j)) (Finset.mem_univ k)
  rw [← norm_sq_eq_sum_ptCoord, ptCoord_point] at hs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hs (norm_nonneg _))

/-- Rotate or reflect a nonzero endpoint into the chart, preserving every centered tail. -/
theorem powFluc_chart_tail {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {μ : PtNorm 1} (hμ : IsTimeConstant P μ) (z : Vertex 1) (hz : z ≠ 0) :
    ∃ (n : ℕ) (y : ℤ), 1 ≤ n ∧ |(y : ℝ)| ≤ n ∧ (n : ℝ) ≤ ‖point z‖ ∧
      ∀ K : ℝ,
        P {ω | K < |(passageTime ω 0 z : ℝ) - μ.val (point z)|} =
          P {ω | K < |(passageTime ω 0 (vtx n y) : ℝ) - μ.val (point (vtx n y))|} := by
  classical
  obtain ⟨k, hk, hmax⟩ := powFluc_exists_largest_coord z hz
  let σ : Equiv.Perm (Option (Fin 1)) := Equiv.swap none k
  let s : Option (Fin 1) → ℤ := fun i =>
    i.elim (if 0 ≤ vertexCoord z k then 1 else -1) (fun _ => 1)
  have hs (i : Option (Fin 1)) : s i = 1 ∨ s i = -1 := by
    cases i with
    | none => by_cases h : 0 ≤ vertexCoord z k <;> simp [s, h]
    | some i => exact Or.inl rfl
  have hsquare (i : Option (Fin 1)) : (s i : ℝ) * (s i : ℝ) = 1 := by
    rcases hs i with h | h <;> norm_num [h]
  let Φ := signedPermIso (σ := σ) hs
  let A := signedPermIsometry σ (fun i => (s i : ℝ)) hsquare
  have hzero : Φ 0 = 0 := signedPermIso_zero hs
  have hA (w : Vertex 1) : point (Φ w) = A (point w) := point_signedPermIso hs w
  have hΦ (i : Option (Fin 1)) : vertexCoord (Φ z) i = s i * vertexCoord z (σ i) :=
    congrFun (vertexCoord_signedPerm σ s z) i
  let n := (vertexCoord z k).natAbs
  let y := vertexCoord z (σ (some 0))
  have hn : (n : ℤ) = |vertexCoord z k| := Int.natCast_natAbs _
  have hnreal : (n : ℝ) = |(vertexCoord z k : ℝ)| := by
    exact_mod_cast hn
  have hchart : Φ z = vtx n y := by
    apply vertexCoord_injective
    funext i
    rw [hΦ]
    cases i with
    | none =>
      change (if 0 ≤ vertexCoord z k then 1 else -1) * vertexCoord z (σ none) = (n : ℤ)
      rw [show σ none = k from Equiv.swap_apply_left _ _, hn]
      by_cases h : 0 ≤ vertexCoord z k
      · rw [ite_eq_left h, one_mul, abs_of_nonneg h]
      · rw [ite_eq_right h, neg_one_mul, abs_of_nonpos (le_of_not_ge h)]
    | some i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact one_mul y
  have hcenter : μ.val (point (Φ z)) = μ.val (point z) := by
    have hnorm := isTimeConstant_unique hμ
      (isTimeConstant_transportNorm hP hμ Φ hzero (signedPermIso_add hs) A hA)
    rw [hA, show μ.val (A (point z)) = (transportNorm μ A).val (A (point z)) from
      congrArg (fun ν : PtNorm 1 => ν.val (A (point z))) hnorm,
      transportNorm_apply, A.symm_apply_apply]
  refine ⟨n, y, by omega, ?_, hnreal ▸ powFluc_abs_coord_le_norm z k, ?_⟩
  · rw [hnreal]
    exact_mod_cast hmax (σ (some 0))
  intro K
  let E := {ω : Config 1 | K < |(passageTime ω 0 z : ℝ) - μ.val (point z)|}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_passageTime_real
      0 z).sub_const _))
  have heq : transport Φ ⁻¹' E =
      {ω | K < |(passageTime ω 0 (vtx n y) : ℝ) - μ.val (point (vtx n y))|} := by
    ext ω
    change (K < |(passageTime (transport Φ ω) 0 z : ℝ) - μ.val (point z)|) ↔ _
    rw [passageTime_transport, hzero, ← hcenter, hchart]
    rfl
  rw [← heq]
  exact ((IsIIDWeights.measurePreserving_transport hP Φ).measure_preimage hE.nullMeasurableSet).symm

end FPPLattice
