/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Mask
public import Mathlib.Algebra.BigOperators.Field

/-! # U3 Origin -/

@[expose] public section
namespace U3
open Finset
noncomputable section
/-- Uniform average of a rational function over all charge group elements. -/
def fair {d : ℕ} (f : G d → ℚ) := (∑ g, f g) / (2 : ℚ) ^ d

theorem fair_const (d : ℕ) (c : ℚ) : fair (d := d) (fun _ => c) = c := by
  simp [fair, G, ZMod.card]

theorem fair_le {d : ℕ} {f g : G d → ℚ} (h : ∀ z, f z ≤ g z) : fair f ≤ fair g :=
  div_le_div_of_nonneg_right (sum_le_sum fun z _ => h z) (by positivity)

theorem fair_translate {d : ℕ} (u : G d) (f : G d → ℚ) :
    fair (fun h => f (h + u)) = fair f := by
  unfold fair
  rw [show (∑ h, f (h + u)) = ∑ h, f h from Equiv.sum_comp (Equiv.addRight u) f]

/-- Report vector at the translated origin `h`, formed by subtracting the base column charge for
each report. -/
def cleanY {d K : ℕ} (base : Fin d → Fin K → ℤ) (h : G d) : Fin K → G d :=
  fun k => h - Q (fun i => base i k)

/-- Report vector at origin `θ` with the same switch word added to every base column before taking
its charge. -/
def rawY {d K : ℕ} (base : Fin d → Fin K → ℤ) (b : Fin d → Bool)
    (θ : G d) : Fin K → G d := fun k => θ - Q (fun i => base i k + bit (b i))

theorem shared_write {d K : ℕ} (base : Fin d → Fin K → ℤ) (b : Fin d → Bool) (h : G d) :
    rawY base b (h + addr b) = cleanY base h := by
  funext k; unfold rawY cleanY addr
  rw [show (fun i => base i k + bit (b i)) = (fun i => base i k) + (fun i => bit (b i)) from rfl,
    Q_add]; abel

theorem haar_disintegration {d K : ℕ} (base : Fin d → Fin K → ℤ)
    (flag : Fin d → Bool) (D : (Fin K → G d) → G d → ℚ) :
    (∑ b, maskP flag b * fair (fun θ => D (rawY base b θ) θ)) =
        fair (fun h => ∑ b, maskP flag b * D (cleanY base h) (h + addr b)) := by
  classical
  have trans (b : Fin d → Bool) : fair (fun θ => D (rawY base b θ) θ) =
      fair (fun h => D (cleanY base h) (h + addr b)) := by
    rw [← fair_translate (addr b) (fun θ => D (rawY base b θ) θ)]
    simp only [shared_write]
  simp_rw [trans]
  simp only [fair, mul_div_assoc', mul_sum]
  rw [← sum_div, Finset.sum_comm]

theorem fixed_mask_success {d K : ℕ} (base : Fin d → Fin K → ℤ)
    (flag : Fin d → Bool) (D : (Fin K → G d) → G d → ℚ) (L : ℚ)
    (hn : ∀ y z, 0 ≤ D y z) (hL : ∀ y, ∑ z, D y z ≤ L) :
    (∑ b, maskP flag b * fair (fun θ => D (rawY base b θ) θ)) ≤ maskCap flag * L := by
  rw [haar_disintegration, ← fair_const d (maskCap flag * L)]
  apply fair_le
  intro h
  exact mask_decision _ _ _ (hn _) _ (hL _)

/-- Total descriptor mass for which the endpoint-switch flag is true. -/
def rOf {A : Type*} [Fintype A] (p : A → ℚ) (flag : A → Bool) : ℚ :=
  ∑ s, if flag s then p s else 0

theorem mean_cap {A : Type*} [Fintype A] (p : A → ℚ) (flag : A → Bool) (hp : ∑ s, p s = 1) :
    (∑ s, p s * cap (flag s)) = 1 - rOf p flag / 2 := by
  rw [← hp]; unfold rOf
  rw [sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  cases flag s <;> simp [cap]; ring

/-- Whole-origin decoding score averaged over the product descriptor weights, conditional switch
masks and uniform origin. -/
def success {A : Type*} [Fintype A] {d K : ℕ} (p : Fin d → A → ℚ)
    (flag : Fin d → A → Bool) (base : Fin d → A → Fin K → ℤ)
    (D : (Fin K → G d) → G d → ℚ) : ℚ :=
  ∑ s : Fin d → A, (∏ i, p i (s i)) *
    ∑ b, maskP (fun i => flag i (s i)) b *
      fair (fun θ => D (rawY (fun i => base i (s i)) b θ) θ)

theorem product_origin_bound {A : Type*} [Fintype A] {d K : ℕ} (p : Fin d → A → ℚ)
    (flag : Fin d → A → Bool) (base : Fin d → A → Fin K → ℤ)
    (D : (Fin K → G d) → G d → ℚ) (L : ℚ) (hp : ∀ i s, 0 ≤ p i s)
    (ht : ∀ i, ∑ s, p i s = 1) (hn : ∀ y z, 0 ≤ D y z) (hL : ∀ y, ∑ z, D y z ≤ L) :
    success p flag base D ≤ (∏ i : Fin d, (1 - rOf (p i) (flag i) / 2)) * L := by
  classical
  unfold success
  calc
    _ ≤ ∑ s : Fin d → A, (∏ i, p i (s i)) * (maskCap (fun i => flag i (s i)) * L) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (fixed_mask_success _ _ _ L hn hL) (prod_nonneg fun i _ => hp i _)
    _ = (∏ i : Fin d, ∑ s, p i s * cap (flag i s)) * L := by
      rw [Fintype.prod_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro s _
      rw [prod_mul_distrib, mul_assoc]; rfl
    _ = _ := by simp only [fun i => mean_cap (p i) (flag i) (ht i)]

end
end U3
