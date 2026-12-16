/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeSmall
public import LeanPool.EffectiveBGT.Counting

/-! A uniform shift estimate from a common boundary for short conjugates.
The right step in each averaging row is transported by a different conjugate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Small
open Matrix Finset Spectral
open BGT.Local BGT.Local.Paths
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A Z : Finset G} {K : Budget} {g : G}

open Classical in
/-- The condition that the conjugates of an element send the alphabet inside the enlarged region.
-/
def close (A Z : Finset G) (g : G) : Prop :=
  ∀ x ∈ (Global.total G).power A 60, ∀ b ∈ A, x⁻¹ * g * x * b ∈ Z

open Classical in
/-- The finite action window for an ordinary group written as a local group. -/
abbrev W (A : Finset G) := Window (Global.total G) A

variable [Fintype (W A)]

open Classical in
omit [DecidableEq G] [Fintype (W A)] in
theorem edge_real (x y : W A) : (Global.total G).Edge A x y ↔ x.val⁻¹ * y.val ∈ A := by
  constructor
  · rintro ⟨b, hb, p⟩
    change x.val * b = y.val at p
    rwa [← p, inv_mul_cancel_left]
  intro hx
  exact ⟨_, hx, mul_inv_cancel_left _ _⟩

open Classical in
theorem miss (x y : W A) (bd : ∀ b ∈ A, y.val⁻¹ * x.val * b ∈ Z) :
    (univ.filter fun z : W A => (Global.total G).Edge A x z ∧ ¬(Global.total G).Edge A y z).card ≤
      (Z \ A).card := by
  let f := fun z : W A => y.val⁻¹ * z.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (mul_left_cancel e)
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro u hu
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
  obtain ⟨hx, hy⟩ := (mem_filter.mp hz).2
  refine mem_sdiff.mpr ⟨?_, fun h => hy ((edge_real y z).mpr h)⟩
  have p := bd _ ((edge_real x z).mp hx)
  rwa [mul_assoc, mul_inv_cancel_left] at p

open Classical in
theorem row_difference (x y : W A)
    (a : ∀ b ∈ A, y.val⁻¹ * x.val * b ∈ Z) (b : ∀ t ∈ A, x.val⁻¹ * y.val * t ∈ Z) :
    (∑ z, ((Global.total G).kernel A x z - (Global.total G).kernel A y z) ^ 2) ≤
      2 * ((Z \ A).card : ℝ) * ((A.card : ℝ)⁻¹) ^ 2 := by
  let c := ((A.card : ℝ)⁻¹) ^ 2
  let f (i j z : W A) := if (Global.total G).Edge A i z ∧ ¬(Global.total G).Edge A j z then c else 0
  have sum (i j : W A) (h : ∀ t ∈ A, j.val⁻¹ * i.val * t ∈ Z) :
      ∑ z, f i j z ≤ ((Z \ A).card : ℝ) * c := by
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (miss i j h)) (sq_nonneg _)
  have e (z : W A) :
      ((Global.total G).kernel A x z - (Global.total G).kernel A y z) ^ 2 = f x y z + f y x z := by
    by_cases p : (Global.total G).Edge A x z <;> by_cases q : (Global.total G).Edge A y z <;>
      simp [kernel, f, p, q, c]
  simp_rw [e, sum_add_distrib]
  exact (add_le_add (sum x y a) (sum y x b)).trans_eq (by unfold c; ring)

variable (h : (Global.total G).Covered K A)
    {σ : Equiv.Perm (W A)}

include h

open Classical in
theorem row_probe (hg : g ∈ (Global.total G).power A 12) (ext : Extends g σ)
    (a : close A Z g) (b : close A Z g⁻¹) (v : W A → ℝ) (sv : Supported 24 v)
    (x : W A) :
    (delta σ ((Global.total G).kernel A *ᵥ v) (σ x)) ^ 2 ≤
      2 * ((Z \ A).card : ℝ) * ((A.card : ℝ)⁻¹) ^ 2 * normSq v := by
  rw [delta, Equiv.symm_apply_apply]
  by_cases hx : x.val ∈ (Global.total G).power A 60
  · have eq : g * x.val = (σ x).val := ext x hx
    have bd := row_difference (Z := Z) (σ x) x
      (fun z hz => by rw [← eq, ← mul_assoc]; exact a x.val hx z hz)
      (fun z hz => by rw [← eq, _root_.mul_inv_rev];
                      exact b x.val hx z hz)
    let w := fun z => (Global.total G).kernel A (σ x) z - (Global.total G).kernel A x z
    have e : ((Global.total G).kernel A *ᵥ v) (σ x) - ((Global.total G).kernel A *ᵥ v) x =
        ∑ z, w z * v z := by simp [mulVec, dotProduct, w, sub_mul, sum_sub_distrib]
    rw [e]
    exact (sum_mul_sq_le_sq_mul_sq univ w v).trans (mul_le_mul_of_nonneg_right bd (normSq_nonneg _))
  have p := kernel_supported h (by decide : 24 + 1 ≤ 200) sv
  have z : ((Global.total G).kernel A *ᵥ v) x = 0 := by
    by_contra t
    exact hx (pad h (p x t) (by decide) (by decide))
  have q : ((Global.total G).kernel A *ᵥ v) (σ x) = 0 := by
    by_contra t
    exact hx (back_active h hg ext (pad h (p _ t) (by decide) (by decide)))
  rw [z, q, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  have := normSq_nonneg v
  positivity

open Classical in
theorem boundary_probe (hg : g ∈ (Global.total G).power A 12) (ext : Extends g σ)
    (a : close A Z g) (b : close A Z g⁻¹)
    (size : (param K) ^ 71 * (2 * (Z \ A).card) * (8 * cutoffD K) ^ 2 ≤ A.card) :
    Probe σ (8 * (cutoffD K : ℝ))⁻¹ := by
  intro v sv
  let c := 2 * ((Z \ A).card : ℝ) * ((A.card : ℝ)⁻¹) ^ 2
  have le : normSq (delta σ ((Global.total G).kernel A *ᵥ v)) ≤
      (param K : ℝ) ^ 71 * A.card * (c * normSq v) := by
    unfold normSq
    rw [← Equiv.sum_comp σ]
    refine (sum_le_sum (fun i _ => row_probe h hg ext a b v sv i)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right (window_size h)
      (mul_nonneg (by positivity) (normSq_nonneg v))
  rw [← mul_assoc] at le
  apply le.trans
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg v)
  have sz : (param K : ℝ) ^ 71 * (2 * ((Z \ A).card : ℝ)) * (8 * (cutoffD K : ℝ)) ^ 2 ≤ A.card :=
    by exact_mod_cast size
  have ap := card_pos h
  have cp := cutoffD_pos K
  unfold c
  field_simp
  linarith only [sz]

end BGT.Gap.Small
