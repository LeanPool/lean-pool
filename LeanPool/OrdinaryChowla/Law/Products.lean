/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Residual
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Replacing a product of signs by a product of exterior predictions

At each step the factors still awaiting replacement are distinct from the
tested site. The already replaced factors omit it by the difference-set
condition. This lets us use a single residual test per factor.
-/

@[expose] public section
open Finset
noncomputable section
namespace Chowla.Law

variable {u : Cut} {b : ℕ} {f g : Obs} {t : ℝ}

/-- Omitting all differences suffices for each shifted observation to omit
every tested site. -/
theorem Exterior.shift_of_differences {s : Finset ℕ}
    (hf : Exterior ((s ×ˢ s).image (fun p => (p.1 : ℚ) - p.2)) f) :
    ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n + i)) := by
  intro a ha i hi
  apply (hf.shift i).mono
  refine singleton_subset_iff.mpr (mem_image.mpr ⟨(a : ℚ) - i, ?_, sub_add_cancel _ _⟩)
  exact mem_image.mpr ⟨(a, i), mem_product.mpr ⟨ha, hi⟩, rfl⟩

theorem UnitBound.prod_shifts (hf : UnitBound f) (s : Finset ℕ) :
    UnitBound (fun X n => ∏ i ∈ s, f X (n + i)) := by
  intro X n
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf X _)

private theorem unit_mul (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound (fun X n => f X n * g X n) := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

/-- The weight records earlier replacements and omits all sites still to be tested. -/
theorem Fit.weighted_products (hf : Fit u b f (t ^ 2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n + i)))
    (hg : UnitBound g) (hG : ∀ a ∈ s, Exterior {↑a} g) :
    |I u b (fun X n => ((∏ a ∈ s, L (n + a)) - (∏ a ∈ s, f X (n + a))) * g X n)| ≤
      s.card * (t * (b + 1) / 2) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    let W : Obs := fun X n => (∏ i ∈ s, L (n + i)) * g X n
    let G : Obs := fun X n => f X (n + a) * g X n
    have hW : UnitBound W := unit_mul (unit_L.prod_shifts s) hg
    have hG' : UnitBound G := unit_mul (f := fun X n => f X (n + a)) (fun X _ => hf.bound X _) hg
    have hWE : Exterior {↑a} W := by
      apply Exterior.mul _ (hG a (mem_insert_self ..))
      refine Exterior.prod s (F := fun i _ n => L (n + i)) ?_
      intro i hi
      have hia : i ≠ a := by rintro rfl; exact ha hi
      exact Exterior.signNat i (by simp [hia])
    have hGE : ∀ i ∈ s, Exterior {↑i} G := fun i hi =>
      (hE i (mem_insert_of_mem hi) a (mem_insert_self ..)).mul (hG i (mem_insert_of_mem hi))
    have hsub := ih (fun i hi j hj => hE i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) hG' hGE
    have h₁ := ((bdd_L.comp (· + a)).sub (hf.bound.bdd.comp (· + a))).mul hW.bdd
    have h₂ := ((unit_L.prod_shifts s).bdd.sub (hf.bound.prod_shifts s).bdd).mul hG'.bdd
    have he :
        (fun X n => ((∏ i ∈ insert a s, L (n + i)) - (∏ i ∈ insert a s, f X (n + i))) * g X n) =
        (fun X n => (L (n + a) - f X (n + a)) * W X n +
          ((∏ i ∈ s, L (n + i)) - (∏ i ∈ s, f X (n + i))) * G X n) := by
      funext X n
      simp only [prod_insert ha, W, G]
      ring
    rw [he, I_add u b h₁ h₂, card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, add_comm
      ((s.card : ℝ) * _)]
    exact (abs_add_le _ _).trans (add_le_add (hf.unit_test a hWE hW ht) hsub)

/-- The product replacement error is at most the sum of the single-site errors. -/
theorem Fit.products (hf : Fit u b f (t ^ 2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n + i))) :
    |I u b (fun _ n => ∏ a ∈ s, L (n + a)) - I u b (fun X n => ∏ a ∈ s, f X (n + a))| ≤
      s.card * (t * (b + 1) / 2) := by
  rw [← I_sub u b (unit_L.prod_shifts s).bdd (hf.bound.prod_shifts s).bdd]
  simpa only [mul_one] using hf.weighted_products ht s hE (g := fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => Exterior.const 1)

end Chowla.Law
