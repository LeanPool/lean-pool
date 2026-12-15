/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ProjectedBoundary

/-! The row test in the smaller window. Products used to prove
injectivity are justified inside the original ambient powers. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Finset Spectral Local Local.Paths

variable {G : Type} [DecidableEq G] {L : Local G} {K K' : Budget} {A D Z : Finset G}
  [Fintype (Window L D)] {g : G} {σ : Equiv.Perm (Window L D)}
  (h : L.Covered K A) (H : L.Covered K' D) (inc : L.power D 200 ⊆ L.power A 4)

include h H inc

open Classical in
theorem miss (x y : Window L D)
    (bd : ∀ b ∈ D, L.total (L.inv y.val) (L.total x.val b) ∈ Z) :
    (univ.filter fun z : Window L D => L.Edge D x z ∧ ¬L.Edge D y z).card ≤
      (Z \ D).card := by
  let f := fun z : Window L D => L.total (L.inv y.val) z.val
  have sm (v : Window L D) : v.val ∈ L.power A 4 := inc (pad H v.property (by decide) le_rfl)
  have eq (z : Window L D) : L.mul y.val (f z) z.val := by
    have m := total_mul h (inverse_power h (sm y) (by decide)) (sm z) (by decide)
    have a := joined h (inverse_power h (sm y) (by decide)) (sm z) (by decide) m
    have p := total_mul h (sm y) a (by decide)
    rwa [L.assoc (L.rightInv y.val) m (L.left z.val) p]
  have inj : Function.Injective f := by
    intro z w e
    have q := eq z
    rw [e] at q
    exact Subtype.ext (L.unique q (eq w))
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro u hu
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
  obtain ⟨⟨b, hb, m⟩, hy⟩ := (mem_filter.mp hz).2
  refine mem_sdiff.mpr ⟨?_, fun a => hy ⟨_, a, eq z⟩⟩
  have p := bd _ hb
  rwa [L.total_eq m] at p

open Classical in
theorem row_difference (x y : Window L D)
    (a : ∀ b ∈ D, L.total (L.inv y.val) (L.total x.val b) ∈ Z)
    (b : ∀ t ∈ D, L.total (L.inv x.val) (L.total y.val t) ∈ Z) :
    (∑ z, (L.kernel D x z - L.kernel D y z) ^ 2) ≤
      2 * ((Z \ D).card : ℝ) * ((D.card : ℝ)⁻¹) ^ 2 := by
  classical
  let c := ((D.card : ℝ)⁻¹) ^ 2
  let f (i j z : Window L D) := if L.Edge D i z ∧ ¬L.Edge D j z then c else 0
  have sum (i j : Window L D) (q : ∀ t ∈ D, L.total (L.inv j.val) (L.total i.val t) ∈ Z) :
      ∑ z, f i j z ≤ ((Z \ D).card : ℝ) * c := by
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (miss h H inc i j q)) (sq_nonneg _)
  have e (z : Window L D) :
      (L.kernel D x z - L.kernel D y z) ^ 2 = f x y z + f y x z := by
    by_cases p : L.Edge D x z <;> by_cases q : L.Edge D y z <;> simp [kernel, f, p, q, c]
  simp_rw [e, sum_add_distrib]
  exact (add_le_add (sum x y a) (sum y x b)).trans_eq (by unfold c; ring)

open Classical in
theorem row_probe (hg : g ∈ L.power D 12) (ext : Extends g σ)
    (a : Around L D Z g) (b : Around L D Z (L.inv g))
    (v : Window L D → ℝ) (sv : Supported 24 v) (x : Window L D) :
    (delta σ (L.kernel D *ᵥ v) (σ x)) ^ 2 ≤
      2 * ((Z \ D).card : ℝ) * ((D.card : ℝ)⁻¹) ^ 2 * normSq v := by
  rw [delta, Equiv.symm_apply_apply]
  by_cases hx : x.val ∈ L.power D 60
  · have f := a _ x.property
    have r := b _ (σ x).property
    rw [L.total_eq (ext x hx)] at f
    rw [L.total_eq (cancel_shift H hg (σ x).property (ext x hx))] at r
    have bd := row_difference h H inc (σ x) x f r
    let w := fun z => L.kernel D (σ x) z - L.kernel D x z
    have e : (L.kernel D *ᵥ v) (σ x) - (L.kernel D *ᵥ v) x =
        ∑ z, w z * v z := by simp [mulVec, dotProduct, w, sub_mul, sum_sub_distrib]
    rw [e]
    exact (sum_mul_sq_le_sq_mul_sq univ w v).trans (mul_le_mul_of_nonneg_right bd (normSq_nonneg _))
  have p := kernel_supported H (by decide : 24 + 1 ≤ 200) sv
  have z : (L.kernel D *ᵥ v) x = 0 := by
    by_contra t
    exact hx (pad H (p x t) (by decide) (by decide))
  have q : (L.kernel D *ᵥ v) (σ x) = 0 := by
    by_contra t
    exact hx (back_active H hg ext (pad H (p _ t) (by decide) (by decide)))
  rw [z, q, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  have := normSq_nonneg v
  positivity

open Classical in
theorem boundary_probe (hg : g ∈ L.power D 12) (ext : Extends g σ)
    (a : Around L D Z g) (b : Around L D Z (L.inv g))
    (size : (param K') ^ 71 * (2 * (Z \ D).card) * (8 * cutoffD K') ^ 2 ≤ D.card) :
    Probe σ (8 * (cutoffD K':ℝ))⁻¹ := by
  intro v sv
  let c := 2 * ((Z \ D).card : ℝ) * ((D.card : ℝ)⁻¹) ^ 2
  have le : normSq (delta σ (L.kernel D *ᵥ v)) ≤
      (param K':ℝ) ^ 71 * D.card * (c * normSq v) := by
    unfold normSq
    rw [← Equiv.sum_comp σ]
    refine (sum_le_sum (fun i _ => row_probe h H inc hg ext a b v sv i)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right (window_size H)
      (mul_nonneg (by positivity) (normSq_nonneg v))
  rw [← mul_assoc] at le
  apply le.trans
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg v)
  have sz : (param K':ℝ) ^ 71 * (2 * ((Z \ D).card : ℝ)) * (8 * (cutoffD K':ℝ)) ^ 2 ≤ D.card :=
    by exact_mod_cast size
  have ap := Local.card_pos H
  have cp := cutoffD_pos K'
  unfold c
  field_simp
  linarith only [sz]

end BGT.Root
