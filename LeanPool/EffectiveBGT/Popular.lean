/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Popular in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Freiman
open scoped Pointwise
open Finset
variable {G : Type} [Group G] [DecidableEq G] {A B : Finset G} {k : ℕ}

theorem small_product {K : ℝ} (hk : K ≤ (k : ℝ))
    (ha : A.Nonempty) (hb : B.Nonempty)
    (bound : ((A * B).card : ℝ) ≤ K * Real.sqrt ((A.card : ℝ) * B.card)) :
    (A * A⁻¹).card ≤ k ^ 2 * A.card ∧ (A * B).card ≤ k ^ 2 * A.card := by
  have p := hb.card_pos
  have c : (A * B).card * (A * B).card ≤ k ^ 2 * A.card * B.card := by
    have d := bound.trans (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
    have b := pow_le_pow_left₀ (Nat.cast_nonneg _) d 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc, sq (↑(A * B).card : ℝ)] at b
    exact_mod_cast b
  constructor
  · exact Nat.le_of_mul_le_mul_right ((ruzsa_triangle_inequality_mulInv_mul_mul A B A).trans c) p
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (card_le_card_mul_left ha)).trans c) p

/-- The bijection between the two descriptions of the energy, in the
direction needed for the popular right differences. -/
theorem energy_flip (A : Finset G) : mulEnergy A A⁻¹ ≤ mulEnergy A⁻¹ A := by
  unfold mulEnergy
  apply card_le_card_of_injOn (fun x => ((x.1.1⁻¹, x.2.1), (x.1.2, x.2.2⁻¹)))
  · rintro ⟨⟨x, y⟩, u, v⟩ h
    obtain ⟨m, e⟩ := mem_filter.mp h
    simp only [mem_product] at m
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨inv_mem_inv m.1.1, m.2.1⟩,
      mem_product.mpr ⟨m.1.2, mem_inv'.mp m.2.2⟩⟩,?_⟩
    change x * u = y * v at e
    change x⁻¹ * y = u * v⁻¹
    rw [← mul_inv_eq_iff_eq_mul] at e
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e]
  rintro ⟨⟨x, y⟩, u, v⟩ _ ⟨⟨a, b⟩, c, d⟩ _ e
  simp only [Prod.mk.injEq, inv_inj] at e ⊢
  exact ⟨⟨e.1.1, e.2.1⟩, e.1.2, e.2.2⟩

/-- The inverse-product representations of a given element by two letters from `A`. -/
def reps (A : Finset G) (s : G) := (A⁻¹ ×ˢ A).filter (fun z => z.1 * z.2 = s)
/-- The number of inverse-product representations of an element. -/
def rho (A : Finset G) (s : G) : ℕ := (reps A s).card
/-- The inverse products with at least the specified number of representations. -/
def popular (A : Finset G) (k : ℕ) :=
  (A⁻¹ * A).filter (fun s => A.card ≤ 2 * k ^ 2 * rho A s)

theorem mem_reps {s : G} {z : G × G} :
    z ∈ reps A s ↔ (z.1 ∈ A⁻¹ ∧ z.2 ∈ A) ∧ z.1 * z.2 = s := by
  rw [reps, mem_filter, mem_product]

theorem rho_le (A : Finset G) (s : G) : rho A s ≤ A.card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ h => (mem_reps.mp h).1.2
  rintro ⟨x, y⟩ h ⟨z, w⟩ t (e : y = w)
  subst w
  exact Prod.ext (mul_right_cancel ((mem_reps.mp h).2.trans (mem_reps.mp t).2.symm)) rfl

theorem rho_one (A : Finset G) : A.card ≤ rho A 1 := by
  apply card_le_card_of_injOn (fun x => (x⁻¹, x))
  · exact fun _ hx => mem_reps.mpr ⟨⟨inv_mem_inv hx, hx⟩, inv_mul_cancel _⟩
  exact fun _ _ _ _ e => congrArg Prod.snd e

theorem rho_inverse (A : Finset G) (s : G) : rho A s ≤ rho A s⁻¹ := by
  apply card_le_card_of_injOn (fun z => (z.2⁻¹, z.1⁻¹))
  · intro z hz
    obtain ⟨⟨a, b⟩, e⟩ := mem_reps.mp hz
    exact mem_reps.mpr ⟨⟨inv_mem_inv b, mem_inv'.mp a⟩, by rw [← e, mul_inv_rev]⟩
  rintro ⟨a, b⟩ _ ⟨x, y⟩ _ e
  simp only [Prod.mk.injEq, inv_inj] at e ⊢
  exact e.symm

theorem popular_one (ha : A.Nonempty) (hk : 0 < k) : (1 : G) ∈ popular A k := by
  obtain ⟨x, hx⟩ := ha
  exact mem_filter.mpr ⟨Finset.mem_mul.mpr ⟨x⁻¹, inv_mem_inv hx, x, hx, inv_mul_cancel _⟩,
    (rho_one A).trans (Nat.le_mul_of_pos_left _ (by positivity))⟩

theorem popular_inv (A : Finset G) (k : ℕ) (s : G) (hs : s ∈ popular A k) :
    s⁻¹ ∈ popular A k := by
  obtain ⟨m, b⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨?_, b.trans (Nat.mul_le_mul_left _ (rho_inverse A s))⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp m
  rw [mul_inv_rev]
  exact mul_mem_mul (inv_mem_inv hv) (mem_inv'.mp hu)

theorem sum_rho (A : Finset G) : ∑ s ∈ A⁻¹ * A, rho A s = A.card ^ 2 := by
  unfold rho reps
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun z : G × G => z.1 * z.2),
    filter_eq_self.mpr, card_product, card_inv, sq]
  intro z hz
  exact mul_mem_mul (mem_product.mp hz).1 (mem_product.mp hz).2

theorem energy_upper (A : Finset G) (k : ℕ) :
    2 * k ^ 2 * mulEnergy A⁻¹ A ≤ A.card ^ 3 + 2 * k ^ 2 * (popular A k).card * A.card ^ 2 := by
  rw [mulEnergy_eq_sum_sq']
  change 2 * k ^ 2 * (∑ s ∈ A⁻¹ * A, rho A s ^ 2) ≤ _
  rw [mul_sum]
  calc
    _ ≤ ∑ s ∈ A⁻¹ * A, (A.card * rho A s +
        if A.card ≤ 2 * k ^ 2 * rho A s then 2 * k ^ 2 * A.card ^ 2 else 0) := by
      apply sum_le_sum
      intro s _
      split
      · exact le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rho_le A s) 2))
      next h =>
        rw [add_zero, sq (rho A s), ← mul_assoc]
        exact Nat.mul_le_mul_right _ (le_of_not_ge h)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_rho, ← sum_filter, sum_const, smul_eq_mul]
      unfold popular
      ring

theorem popular_large (ha : A.Nonempty) (small : (A * A⁻¹).card ≤ k ^ 2 * A.card) :
    A.card ≤ 2 * k ^ 2 * (popular A k).card := by
  have low : A.card ^ 3 ≤ k ^ 2 * mulEnergy A⁻¹ A := by
    apply Nat.le_of_mul_le_mul_left _ ha.card_pos
    have t := le_card_mul_mul_mulEnergy A A⁻¹
    rw [card_inv] at t
    calc
      _ = A.card ^ 2 * A.card ^ 2 := by ring
      _ ≤ _ := t.trans (Nat.mul_le_mul small (energy_flip A))
      _ = _ := by ring
  have b := Nat.mul_le_mul_left 2 low
  rw [← mul_assoc] at b
  have t := b.trans (energy_upper A k)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ha.card_pos 2)
  rw [← pow_succ', show 2 + 1 = 3 from rfl]
  omega

end BGT.Freiman
