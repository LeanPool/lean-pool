/-
Copyright (c) 2026 ProofMesh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ProofMesh contributors
-/
module

public import LeanPool.Erdos953.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! # Scaling the lattice construction to arbitrary large radii

Lean Pool extracted the rescaling and finite configuration arguments from the upstream
monolithic proof and adjusted their imports to use the standalone lattice module.
-/

@[expose] public noncomputable section

namespace Erdos953

/-- Rescale integer points to a bounded configuration with distances separated from every
integer. -/
theorem scale_lattice_points : (
  let sq := fun (x y : ℤ × ℤ) ↦ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2
  let D := fun (p v : ℝ × ℝ) ↦ Real.sqrt ((p.1 - v.1) ^ 2 + (p.2 - v.2) ^ 2)
  ∀ (t d : ℕ) (A : Finset (ℤ × ℤ)), 4 ≤ d →
    (∀ p ∈ A, sq p (0, 0) ≤ ((d : ℤ) * t ^ 2) ^ 2) →
    (∀ p ∈ A, ∀ v ∈ A, p ≠ v → ∃ j : ℕ,
      ((d : ℤ) * j + 1) ^ 2 ≤ sq p v ∧ sq p v ≤ ((d : ℤ) * (j + 1) - 1) ^ 2) →
    ∃ P : Finset (ℝ × ℝ), P.card = A.card ∧
      (∀ p ∈ P, D p (0, 0) ≤ (t : ℝ) ^ 2) ∧
      (∀ p ∈ P, ∀ v ∈ P, p ≠ v → ∀ m : ℤ, 1 / (d : ℝ) ≤ |D p v - m|)
) :=
  by
    classical
    intro sq D t d A hd hb hs
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : 0 < (d : ℝ) := by linarith
    let F (p : ℤ × ℤ) : ℝ × ℝ := (p.1 / (d : ℝ), p.2 / (d : ℝ))
    have fi : Function.Injective F := by
      intro p v he
      have e₁ : (p.1 : ℝ) / d = v.1 / (d : ℝ) := congrArg Prod.fst he
      have e₂ : (p.2 : ℝ) / d = v.2 / (d : ℝ) := congrArg Prod.snd he
      apply Prod.ext
      · exact_mod_cast (div_left_inj₀ hd0.ne').mp e₁
      · exact_mod_cast (div_left_inj₀ hd0.ne').mp e₂
    have he (p v : ℤ × ℤ) : (D (F p) (F v) * d) ^ 2 = (sq p v : ℝ) := by
      dsimp [D, F, sq]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      field_simp
    have hn (p v : ℤ × ℤ) : 0 ≤ D (F p) (F v) := Real.sqrt_nonneg _
    refine ⟨A.image F, Finset.card_image_of_injective A fi, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have h0 : F (0, 0) = (0, 0) := by simp [F]
      rw [← h0]
      have hh : (D (F p) (F (0, 0)) * d) ^ 2 ≤ ((d : ℝ) * t ^ 2) ^ 2 := by
        rw [he]
        exact_mod_cast hb p hp
      apply le_of_mul_le_mul_right _ hd0
      rw [mul_comm ((t : ℝ) ^ 2)]
      exact le_of_sq_le_sq hh (by positivity)
    intro x hx y hy hne m
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj, hj'⟩ := hs p hp v hv (fun h ↦ hne (congrArg F h))
    have hl : (d : ℝ) * j + 1 ≤ D (F p) (F v) * d := by
      apply le_of_sq_le_sq _ (mul_nonneg (hn p v) hd0.le)
      rw [he]
      exact_mod_cast hj
    have hu : D (F p) (F v) * d ≤ (d : ℝ) * (j + 1) - 1 := by
      apply le_of_sq_le_sq _ (by nlinarith [(Nat.cast_nonneg (α:=ℝ) j)])
      rw [he]
      exact_mod_cast hj'
    rcases le_or_gt m (j : ℤ) with hm|hm
    · apply le_trans _ (le_abs_self _)
      apply (div_le_iff₀ hd0).mpr
      have h : (m : ℝ) ≤ j := by exact_mod_cast hm
      linarith [mul_le_mul_of_nonneg_left h hd0.le]
    · apply le_trans _ (neg_le_abs _)
      apply (div_le_iff₀ hd0).mpr
      have h : (j : ℝ) + 1 ≤ m := by exact_mod_cast (show (j : ℤ) + 1 ≤ m by omega)
      linarith [mul_le_mul_of_nonneg_left h hd0.le]

/-- For every large radius, construct a robust finite configuration with enough area after
thickening. -/
theorem robust_configuration : (
    let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
    ∃ q : ℚ, 0 < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r → ∃ (δ : ℝ) (P : Finset (ℝ × ℝ)),
      0 < δ ∧ δ ≤ 1 / 4 ∧ (∀ p ∈ P, D p (0, 0) < r - δ) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ m : ℤ,
      δ ≤ |D p q - (m : ℝ)|) ∧ (q : ℝ) * Real.sqrt r ≤ (P.card : ℝ) * δ ^ 2 / 16
) :=
  by
    intro D
    obtain ⟨C, T, hC, hT, hpack⟩ := Lattice.lattice_density
    have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
    have hCT : (0 : ℚ) < C := by exact_mod_cast hC
    refine ⟨1 / (64 * (C : ℚ)), by positivity, (2 * T) ^ 2, by nlinarith, ?_⟩
    intro r hr
    push_cast at hr
    have hr0 : 0 ≤ r := (sq_nonneg _).trans hr
    have hs := Real.sq_sqrt hr0
    let t := ⌊Real.sqrt r / 2⌋₊
    have ht : T ≤ t := by
      apply Nat.le_floor
      have hl := le_of_sq_le_sq (hr.trans_eq hs.symm) (Real.sqrt_nonneg _)
      linarith
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (hT.trans ht)
    have htl : (t : ℝ) ≤ Real.sqrt r / 2 := Nat.floor_le (by positivity)
    have htu : Real.sqrt r / 2 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    obtain ⟨d, A, hd, hsz, hb, hsep⟩ := hpack t ht
    obtain ⟨P, hcard, hbd, hgap⟩ := scale_lattice_points t d A hd hb hsep
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : 0 < (d : ℝ) := by linarith
    have hδ : 1 / (d : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd4
    refine ⟨1 / (d : ℝ), P, by positivity, hδ, ?_, hgap, ?_⟩
    · intro p hp
      apply (hbd p hp).trans_lt
      nlinarith [sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2 * t) (Real.sqrt_nonneg r) |>.mpr
        (show 2 * (t : ℝ) ≤ Real.sqrt r by linarith)]
    · rw [hcard]
      push_cast
      have hsize : (t : ℝ) * d ^ 2 ≤ (C : ℝ) * A.card := by exact_mod_cast hsz
      have hroot : Real.sqrt r ≤ 4 * (t : ℝ) := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hroot (sq_nonneg (d : ℝ))]

end Erdos953
