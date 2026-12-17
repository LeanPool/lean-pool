/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiLaw

/-! # Chi Pearson -/

@[expose] public section
namespace U1.Chi
open Finset
variable {I G H Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
  [Fintype H] [Fintype Y]
noncomputable section
/-- Pearson sum; used only for P absolutely continuous w.r.t. Q. In particular
zero reference rows in the heat joint law also have zero physical mass. -/
def pearson (p q : Y → ℝ) : ℝ :=
  ∑ y, (p y - q y) ^ 2 / q y

theorem pearson_uniform (p : Y → ℝ) (hp : ∑ y, p y = 1) (q : ℝ) (hq : 0 < q)
    (hq1 : ∑ _ : Y, q = 1) : pearson p (fun _ => q) = energy q p - 1 :=
  by
  have pt (y : Y) : (p y - q) ^ 2 / q = p y ^ 2 / q - 2 * p y + q := by field_simp; ring
  simp only [pearson, pt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hq1, energy]; ring

theorem fair_target_sum : (∑ _v : (I → Bool) × Bool, fair I / 2) = 1 :=
  by
  rw [Fintype.sum_prod_type]
  simpa only [Fintype.sum_bool, add_halves] using (fair_sum (I := I))

theorem target_energy (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (h : I → Bool)
    (z : Bool) :
    energy (fair I / 2) (target d L c h z) =
      energy (fair I) (shell d L h) + energy (fair I) (amp d L h c) :=
  by
  have pt (y : I → Bool) :
    (∑ b : Bool, target d L c h z (y, b) ^ 2 / (fair I / 2)) =
      shell d L h y ^ 2 / fair I + amp d L h c y ^ 2 / fair I :=
    by cases z <;> simp [target, sign, div_eq_mul_inv] <;> ring
  simp only [energy, Fintype.sum_prod_type, pt, sum_add_distrib]

theorem conditional_shell (d : ℝ) (L : I → AddChar G ℝ) (h : I → Bool) :
    pearson (shell d L h) (fun _ => fair I) = W L 0 (d ^ 2) :=
  by
  rw [pearson_uniform _ (shell_total d L h) _ fair_pos fair_sum, shell,
    character_energy _ _ _ _ (by simp), full_eq_W]
  simp

theorem conditional_target (d : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (hc : c + c = 0)
    (cn : c ≠ 0) (h : I → Bool) (z : Bool) :
    pearson (target d L c h z) (fun _ => fair I / 2) = W L 0 (d ^ 2) + W L c (d ^ 2) :=
  by
  rw [pearson_uniform _ (target_total d L c h z) _ (half_pos fair_pos) fair_target_sum,
    target_energy, shell, character_energy _ _ _ _ (by simp), character_energy _ _ _ _ hc,
    full_eq_W, full_eq_W]
  simp [cn]; ring

/-- Finite thermal state may represent a complete sign pattern with an arbitrary joint law. -/
def withHeat (μ : H → ℝ) (p : H → Y → ℝ) (v : H × Y) :=
  μ v.1 * p v.1 v.2

theorem heat_disintegrate (μ : H → ℝ) (p q : H → Y → ℝ) :
    pearson (withHeat μ p) (withHeat μ q) = ∑ τ, μ τ * pearson (p τ) (q τ) :=
  by
  have pt (a p q : ℝ) : (a * p - a * q) ^ 2 / (a * q) = a * ((p - q) ^ 2 / q) :=
    by
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hq : q = 0
      · simp [hq]
      · field_simp
  simp only [pearson, Fintype.sum_prod_type, withHeat, pt, mul_sum]

/-- A finite probability mass function has nonnegative coordinates summing to one. -/
def Valid (p : Y → ℝ) :=
  (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

theorem heat_valid (μ : H → ℝ) (hm : Valid μ) (p : H → Y → ℝ) (hp : ∀ τ, Valid (p τ)) :
    Valid (withHeat μ p) := by
  constructor
  · intro v; exact mul_nonneg (hm.1 _) ((hp _).1 _)
  · simp only [withHeat, Fintype.sum_prod_type, ← mul_sum, (hp _).2, mul_one]
    exact hm.2

/-- Equation (3), validated physical and reference masses together with both equalities.
The thermal law may have arbitrary inter-site dependence. Conditional products refer to
detector draws only; the same uniform ground law appears in every heat row. -/
theorem physical_eq3 (μ : H → ℝ) (hm : Valid μ) (d : ℝ) (hd : |d| ≤ 1) (L : I → AddChar G ℝ)
    (hL : ∀ i, L i + L i = 0) (c : AddChar G ℝ) (hc : c + c = 0) (cn : c ≠ 0)
    (h : H → I → Bool) (z : H → Bool) :
    let P := withHeat μ (fun τ => shell d L (h τ))
    let Q := withHeat μ (fun _ _ => fair I : H → (I → Bool) → ℝ)
    let PT := withHeat μ (fun τ => target d L c (h τ) (z τ))
    let QT := withHeat μ (fun _ _ => fair I / 2 : H → ((I → Bool) × Bool) → ℝ)
    Valid P ∧
      Valid Q ∧
        Valid PT ∧
          Valid QT ∧
            pearson P Q = W L 0 (d ^ 2) ∧ pearson PT QT = W L 0 (d ^ 2) + W L c (d ^ 2) :=
  by
  dsimp only
  refine
    ⟨heat_valid _ hm _ (fun _ => ⟨shell_nonneg d hd L hL _, shell_total ..⟩),
      heat_valid _ hm _ (fun _ => ⟨fun _ => fair_pos.le, fair_sum⟩),
      heat_valid _ hm _ (fun _ => ⟨target_nonneg d hd L hL c hc _ _, target_total ..⟩),
      heat_valid _ hm _ (fun _ => ⟨fun _ => (half_pos fair_pos).le, fair_target_sum⟩), ?_, ?_⟩
  · simp only [heat_disintegrate, conditional_shell, ← sum_mul, hm.2, one_mul]
  · simp only [heat_disintegrate, conditional_target _ _ _ hc cn, ← sum_mul, hm.2, one_mul]
end
end U1.Chi
