/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! A single positive energy floor for every realized complex tag subfamily.
The constant is chosen before the amplitudes or the measure. -/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory
namespace U22V

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A finite independent tag family acts boundedly below on complex Euclidean coefficients. -/
theorem independent_complex_tag_floor (u : ι → H) (hu : LinearIndependent ℂ u) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : ι → ℂ,
      m * (∑ i, ‖c i‖ ^ 2) ≤ ‖∑ i, c i • u i‖ ^ 2 := by
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let L : EuclideanSpace ℂ ι →ₗ[ℂ] H := (Fintype.linearCombination ℂ u).comp e.toLinearMap
  have hinj : Function.Injective L := hu.fintypeLinearCombination_injective.comp e.injective
  obtain ⟨K, hK, hL⟩ := L.injective_iff_antilipschitz.mp hinj
  have hk : (0 : ℝ) < K := hK
  refine ⟨1 / (K : ℝ) ^ 2, by positivity, ?_⟩
  intro c
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 c
  have hnorm : ‖v‖ ≤ (K : ℝ) * ‖L v‖ := by simpa using hL.le_mul_dist v 0
  have hs := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
  have hsum : ‖v‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  have hval : L v = ∑ i, c i • u i := rfl
  rw [hsum, hval, mul_pow] at hs
  calc
    1 / (K : ℝ) ^ 2 * (∑ i, ‖c i‖ ^ 2) ≤
        1 / (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 * ‖∑ i, c i • u i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

/-- All subfamilies that occur have the same positive lower bound. Off-family
coefficients are zero; neither global independence nor fixed signs are required. -/
theorem uniform_visible_complex_tag_floor (u : ι → H) (families : Finset (Finset ι))
    (hi : ∀ s ∈ families, LinearIndependent ℂ (fun i : s ↦ u i)) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ families, ∀ c : ι → ℂ, (∀ i ∉ s, c i = 0) →
      m * (∑ i, ‖c i‖ ^ 2) ≤ ‖∑ i, c i • u i‖ ^ 2 := by
  classical
  induction families using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert s families hs ih =>
    obtain ⟨m, hm, hbound⟩ := ih fun t ht ↦ hi t (Finset.mem_insert_of_mem ht)
    obtain ⟨b, hb, hsub⟩ := independent_complex_tag_floor (fun i : s ↦ u i)
      (hi s (Finset.mem_insert_self _ _))
    refine ⟨min b m, lt_min hb hm, ?_⟩
    intro t ht c hc
    have hnon : 0 ≤ ∑ i, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases Finset.mem_insert.mp ht with heq | ht
    · subst t
      have hsum₁ : (∑ i : s, ‖c i‖ ^ 2) = ∑ i, ‖c i‖ ^ 2 := by
        rw [Finset.sum_coe_sort s (fun i ↦ ‖c i‖ ^ 2)]
        exact Finset.sum_subset s.subset_univ fun i _ hi ↦ by simp [hc i hi]
      have hsum₂ : (∑ i : s, c i • u i) = ∑ i, c i • u i := by
        rw [Finset.sum_coe_sort s (fun i ↦ c i • u i)]
        exact Finset.sum_subset s.subset_univ fun i _ hi ↦ by simp [hc i hi]
      have h := hsub (fun i : s ↦ c i)
      rw [hsum₁, hsum₂] at h
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnon).trans h
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hnon).trans (hbound t ht c hc)

/-- Arbitrary measured fibers, with only almost-everywhere support
and integrability of their two energy densities. -/
theorem measured_visible_complex_tag_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : ι → H) (families : Finset (Finset ι))
    (hi : ∀ s ∈ families, LinearIndependent ℂ (fun i : s ↦ u i)) :
    ∃ m : ℝ, 0 < m ∧ ∀ (visible : X → Finset ι) (c : X → ι → ℂ),
      (∀ᵐ x ∂μ, visible x ∈ families ∧ ∀ i ∉ visible x, c x i = 0) →
      Integrable (fun x ↦ ∑ i, ‖c x i‖ ^ 2) μ →
      Integrable (fun x ↦ ‖∑ i, c x i • u i‖ ^ 2) μ →
      m * (∫ x, ∑ i, ‖c x i‖ ^ 2 ∂μ) ≤ ∫ x, ‖∑ i, c x i • u i‖ ^ 2 ∂μ := by
  obtain ⟨m, hm, hbound⟩ := uniform_visible_complex_tag_floor u families hi
  refine ⟨m, hm, ?_⟩
  intro visible c hactive hdom him
  rw [← integral_const_mul]
  apply integral_mono_ae (hdom.const_mul _) him
  filter_upwards [hactive] with x hx
  exact hbound (visible x) hx.1 _ hx.2

end U22V
