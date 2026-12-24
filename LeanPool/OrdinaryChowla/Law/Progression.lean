/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band
public import LeanPool.OrdinaryChowla.Law.Swap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dilation to a common prime progression -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators
variable {u : Cut} {P p : ℕ} {f C : Obs}

/-- Telescoping on the unit cube. -/
theorem prod_dist_le {α : Type*} (s : Finset α) (x y : α → ℝ)
    (hx : ∀ a, |x a| ≤ 1) (hy : ∀ a, |y a| ≤ 1) :
    |(∏ a ∈ s, x a) - (∏ a ∈ s, y a)| ≤ ∑ a ∈ s, |x a - y a| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    apply (abs_sub_le _ (y a * ∏ i ∈ s, x i) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul (y a), abs_prod]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀
      (fun _ _ => abs_nonneg _) (fun i _ => hx i)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hy a)).trans ih)

/-- Each letter costs the same mean error, even though the dilating prime
is shared by all the letters. -/
theorem product_cost (u : Cut) (s : Finset ℕ) (p : ℕ) (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n + h)) -
      I u 1 (fun X n => ∏ h ∈ s, C X (p * (n + h)))| ≤
        s.card * I u 2 (fun X n => |f X n - C X (p * n)|) := by
  let F : Obs := fun X n => |f X n - C X (p * n)|
  have hF : Bdd F := (hf.bdd.sub (hC.bdd.comp (p*·))).abs
  have hd : UnitBound (fun X n => C X (p * n)) := fun X _ => hC X _
  have h₁ := (hf.prod_shifts s).bdd
  have h₂ := (hd.prod_shifts s).bdd
  rw [← I_sub _ _ h₁ h₂]
  apply (abs_I_le _ _ (h₁.sub h₂)).trans
  let G := fun (h : ℕ) (X n : ℕ) => F X (n + h)
  have hG : ∀ h ∈ s, Bdd (G h) := fun h _ => hF.comp (· + h)
  apply (I_mono _ _ (h₁.sub h₂).abs (bdd_sum s G hG)
    (fun X n => prod_dist_le s _ _ (fun i => hf X (n + i)) (fun i => hC X (p * (n + i))))).trans
  rw [I_sum u 1 s G hG, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  rw [show G i = (fun X n => F X (n + i)) from rfl, I_shift _ _ hF i]
  exact I_prefix _ (by decide : 1 ≤ 2) hF fun _ _ => abs_nonneg _

theorem marked_letter (u : Cut) (s : Finset ℕ) (hp : p ∈ primes P)
    (hC : UnitBound C) (v : ℕ) :
    I u (2 * P) (fun X n => Erase.mark p (n + v) * (factor P p X n * step s C p v X n)) =
      (P : ℝ) * I u 1 (fun X n => ∏ h ∈ s, C X (p * (n + h))) := by
  obtain ⟨⟨_, hp'⟩, hp₀⟩ := mem_primes.mp hp
  let F : Obs := fun X n => (if p ∣ n then (P : ℝ) else 0) * ∏ h ∈ s, C X (n + p * h)
  have hF : Bdd F := by
    have h₁ := (Reads.const (J := ∅) (P : ℝ)).restrictDvd hp₀.pos
    simpa only [Law.step, add_zero] using h₁.bdd.mul (hC.step s p 0).bdd
  calc
    _ = I u (2 * P) (fun X n => if n ≤ p * X then F X (n + v) else 0) := by
      apply I_congr
      intro X n _ _
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp₀.ne_zero
      dsimp only [step, factor, Erase.mark, F]
      by_cases ha : n ≤ p * X <;> by_cases hb : p ∣ n + v <;> simp [ha, hb, ← mul_assoc,
        mul_div_cancel₀ _ hp0]
    _ = I u p (fun X n => F X (n + v)) := I_restrict u hp'.le _
    _ = I u p F := I_shift _ _ hF _
    _ = I u (p * 1) (fun X n => if p ∣ n then (P : ℝ) * ∏ h ∈ s, C X (n + p * h) else 0) := by
      simp only [F, mul_one, ite_mul, zero_mul]
    _ = I u 1 (fun X n => (P : ℝ) * ∏ h ∈ s, C X (p * n + p * h)) :=
      I_dilate _ _ (fun X n => (P : ℝ) * ∏ h ∈ s, C X (n + p * h)) hp₀.pos
    _ = _ := by
      have hd : UnitBound (fun X n => C X (p * n)) := fun X _ => hC X _
      rw [← I_const_mul _ _ _ (hd.prod_shifts s).bdd]
      simp only [Nat.mul_add]

theorem marked_identity (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hC : UnitBound C) :
    I u (2 * P) (marked P s C) =
      (P : ℝ) * 𝔼 p ∈ primes P, I u 1 (fun X n => ∏ h ∈ s, C X (p * (n + h))) := by
  let T (p v : ℕ) : Obs := fun X n =>
    Erase.mark p (n + v) * (factor P p X n * step s C p v X n)
  have hb : ∀ p ∈ primes P, ∀ v ∈ range P, Bdd (T p v) := fun p hp v _ =>
    (bdd_mark _ _).mul ((unit_factor hp).mul (hC.step s p v)).bdd
  unfold marked
  rw [I_expect _ _ _ (fun p X n => 𝔼 v ∈ range P, T p v X n)
    (fun p hp => bdd_expect _ _ (hb p hp)), mul_expect]
  apply expect_congr rfl
  intro p hp
  rw [I_expect _ _ _ _ (hb p hp)]
  simp only [T, marked_letter u s hp hC, expect_const (nonempty_range_iff.mpr hP.ne')]

theorem product_recovery (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hne : (primes P).Nonempty)
    (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n + h)) -
      I u (2 * P) (marked P s C) / (P : ℝ)| ≤ s.card * recoveryCost u P f C := by
  rw [marked_identity u s hP hC, mul_div_cancel_left₀ _ (by positivity : (P : ℝ) ≠ 0)]
  let F := I u 1 (fun X n => ∏ h ∈ s, f X (n + h))
  let G (p : ℕ) := I u 1 (fun X n => ∏ h ∈ s, C X (p * (n + h)))
  have eq : F - (𝔼 p ∈ primes P, G p) = 𝔼 p ∈ primes P, (F - G p) := by
    rw [expect_sub_distrib, expect_const hne]
  rw [eq, recoveryCost, mul_expect]
  exact (abs_expect_le _ _).trans (expect_le_expect fun p _ => product_cost u s p hf hC)

end Chowla.Law
