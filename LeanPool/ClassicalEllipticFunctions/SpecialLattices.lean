/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lattices with complex multiplication by a root of unity

If multiplication by `u ≠ 0` maps a lattice `L` onto itself, then
`G_n(L) = Σ' 1/lⁿ = Σ' 1/(ul)ⁿ = u⁻ⁿ G_n(L)`, so `G_n(L) = 0` unless `uⁿ = 1`. For the square
lattice `ℤ + ℤi` (`u = i`) this gives `G₆ = 0`, hence `g₃ = 0`; for the hexagonal lattice
`ℤ + ℤρ`, `ρ = ½ + i√3/2` (`u = ρ`, a primitive sixth root of unity) it gives `G₄ = 0`, hence
`g₂ = 0`.

## Main results

* `G_eq_zero_of_mul_lattice`: `G_n(L) = 0` when `uL = L` and `uⁿ ≠ 1`;
* `G_eq_of_lattice_eq`: `G_n` depends only on the lattice;
* `squareLattice_g₃`: `g₃(ℤ + ℤi) = 0`;
* `hexLattice_g₂`: `g₂(ℤ + ℤρ) = 0`.
-/

@[expose] public section

namespace LeanPool.ClassicalEllipticFunctions

open Complex PeriodPair

/-- `G_n` depends only on the lattice. -/
theorem G_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n :=
  (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq (fun l : L'.lattice => ((l : ℂ) ^ n)⁻¹)

/-- Multiplication by `u` on a lattice stable under `u` and `u⁻¹`. -/
noncomputable def mulLatticeEquiv (L : PeriodPair) {u : ℂ} (hu0 : u ≠ 0)
    (hu : ∀ x ∈ L.lattice, u * x ∈ L.lattice) (hu' : ∀ x ∈ L.lattice, u⁻¹ * x ∈ L.lattice) :
    L.lattice ≃ L.lattice where
  toFun l := ⟨u * l, hu _ l.property⟩
  invFun l := ⟨u⁻¹ * l, hu' _ l.property⟩
  left_inv l := by ext; simp [hu0]
  right_inv l := by ext; simp [hu0]

/-- If multiplication by `u ≠ 0` maps `L` onto itself, then `G_n(L) = 0` unless `uⁿ = 1`. -/
theorem G_eq_zero_of_mul_lattice (L : PeriodPair) {u : ℂ} (hu0 : u ≠ 0)
    (hu : ∀ x ∈ L.lattice, u * x ∈ L.lattice) (hu' : ∀ x ∈ L.lattice, u⁻¹ * x ∈ L.lattice)
    {n : ℕ} (hn : u ^ n ≠ 1) : L.G n = 0 := by
  have e : L.G n = (u ^ n)⁻¹ * L.G n := by
    calc L.G n = ∑' l : L.lattice, (((mulLatticeEquiv L hu0 hu hu' l : L.lattice) : ℂ) ^ n)⁻¹ := by
          rw [PeriodPair.G]
          exact ((mulLatticeEquiv L hu0 hu hu').tsum_eq
            (fun l : L.lattice => ((l : ℂ) ^ n)⁻¹)).symm
      _ = ∑' l : L.lattice, (u ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
          congr 1 with l
          simp [mulLatticeEquiv, mul_pow, mul_comm]
      _ = (u ^ n)⁻¹ * L.G n := by rw [tsum_mul_left, PeriodPair.G]
  have hn' : (u ^ n)⁻¹ ≠ 1 := fun h => hn (by rw [← inv_inv (u ^ n), h, inv_one])
  have h0 : (1 - (u ^ n)⁻¹) * L.G n = 0 := by linear_combination e
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Ne.symm hn'))

/-! ### The square lattice -/

/-- The square lattice `ℤ + ℤi`. -/
noncomputable def squareLattice : PeriodPair :=
  ⟨1, I, by rw [← Complex.coe_basisOneI]; exact Complex.basisOneI.linearIndependent⟩

theorem mul_I_mem_squareLattice {x : ℂ} (hx : x ∈ squareLattice.lattice) :
    I * x ∈ squareLattice.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [squareLattice, Int.cast_neg]
  linear_combination (-(n : ℂ)) * I_sq

theorem inv_I_mul_mem_squareLattice {x : ℂ} (hx : x ∈ squareLattice.lattice) :
    I⁻¹ * x ∈ squareLattice.lattice := by
  have h := mul_I_mem_squareLattice (mul_I_mem_squareLattice (mul_I_mem_squareLattice hx))
  convert h using 1
  rw [inv_I]
  linear_combination (-x) * I * I_sq

/-- For the square lattice `ℤ + ℤi`, `G₆ = 0`. -/
theorem squareLattice_G_six : squareLattice.G 6 = 0 :=
  G_eq_zero_of_mul_lattice _ I_ne_zero (fun _ => mul_I_mem_squareLattice)
    (fun _ => inv_I_mul_mem_squareLattice) (by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num)

/-- For the square lattice `ℤ + ℤi`, `g₃ = 0`. -/
theorem squareLattice_g₃ : squareLattice.g₃ = 0 := by
  rw [PeriodPair.g₃, squareLattice_G_six, mul_zero]

/-! ### The hexagonal lattice -/

/-- `ρ = ½ + i√3/2`, a primitive sixth root of unity. -/
noncomputable def ρ : ℂ := 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I

theorem ρ_sq : ρ ^ 2 = ρ - 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  simp only [ρ]
  push_cast
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4) * I_sq

theorem ρ_im : ρ.im = Real.sqrt 3 / 2 := by simp [ρ]

theorem ρ_ne_zero : ρ ≠ 0 := fun h => by
  have := congrArg Complex.im h
  rw [ρ_im, zero_im] at this
  exact absurd this (by positivity)

theorem ρ_pow_three : ρ ^ 3 = -1 := by
  linear_combination (ρ + 1) * ρ_sq

theorem ρ_inv : ρ⁻¹ = 1 - ρ :=
  inv_eq_of_mul_eq_one_right (by linear_combination -ρ_sq)

/-- The hexagonal lattice `ℤ + ℤρ`. -/
noncomputable def hexLattice : PeriodPair :=
  ⟨1, ρ, by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have him : t * (Real.sqrt 3 / 2) = 0 := by
      have := congrArg Complex.im h
      simpa [ρ_im] using this
    have ht : t = 0 := (mul_eq_zero.1 him).resolve_right (by positivity)
    subst ht
    have hre : s = 0 := by simpa using congrArg Complex.re h
    exact ⟨hre, rfl⟩⟩

theorem mul_ρ_mem_hexLattice {x : ℂ} (hx : x ∈ hexLattice.lattice) :
    ρ * x ∈ hexLattice.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m + n, ?_⟩
  simp only [hexLattice, Int.cast_neg, Int.cast_add]
  linear_combination (-(n : ℂ)) * ρ_sq

theorem inv_ρ_mul_mem_hexLattice {x : ℂ} (hx : x ∈ hexLattice.lattice) :
    ρ⁻¹ * x ∈ hexLattice.lattice := by
  rw [ρ_inv]
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨m + n, -m, ?_⟩
  simp only [hexLattice, Int.cast_neg, Int.cast_add]
  linear_combination (n : ℂ) * ρ_sq

/-- For the hexagonal lattice `ℤ + ℤρ`, `G₄ = 0`. -/
theorem hexLattice_G_four : hexLattice.G 4 = 0 :=
  G_eq_zero_of_mul_lattice _ ρ_ne_zero (fun _ => mul_ρ_mem_hexLattice)
    (fun _ => inv_ρ_mul_mem_hexLattice) (by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ρ_pow_three]
      intro h
      have := congrArg Complex.im h
      rw [neg_one_mul, neg_im, ρ_im, one_im, neg_eq_zero] at this
      exact absurd this (by positivity))

/-- For the hexagonal lattice `ℤ + ℤρ`, `g₂ = 0`. -/
theorem hexLattice_g₂ : hexLattice.g₂ = 0 := by
  rw [PeriodPair.g₂, hexLattice_G_four, mul_zero]

end LeanPool.ClassicalEllipticFunctions
