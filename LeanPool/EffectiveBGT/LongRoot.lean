/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LongRootStatement
public import LeanPool.EffectiveBGT.GlobalLongRootStatement
public import LeanPool.EffectiveBGT.RootProducts
public import LeanPool.EffectiveBGT.TotalGroup

/-! Local and global long roots with quasipolynomial density loss. -/

@[expose] public noncomputable section
namespace BGT
open Finset Root
open scoped Pointwise

namespace Root
open Local

variable {G : Type} {L : Local G} {K : Budget} {A : Finset G} {u k N : ℕ}

theorem log_size (k N : ℕ) :
    let u := max (2 ^ 32) (max (Nat.clog 2 k) (Nat.clog 2 N))
    Size u ∧ k ≤ 2 ^ u ∧ N ≤ 2 ^ u := by
  intro u
  have p : 2 ^ 32 ≤ u := le_max_left _ _
  have a : max (Nat.clog 2 k) (Nat.clog 2 N) ≤ u := le_max_right _ _
  exact ⟨⟨(by decide : 10000 ≤ 2 ^ 32).trans p⟩,
    (Nat.le_pow_clog (by decide : 1 < 2) k).trans
      (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans a)),
    (Nat.le_pow_clog (by decide : 1 < 2) N).trans
      (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans a))⟩

theorem covered_root (h : L.Covered K A) (hu : Size u) (lim : param K ≤ 2 ^ u)
    (len : N ≤ 2 ^ u) :
    ∃ (X B : Finset G), X ⊆ A ∧ X.Nonempty ∧ A.card ≤ 2 ^ (u ^ longRootLossExponent) * X.card ∧
      X.card ≤ B.card ∧ L.Symmetric B ∧
      (∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ B, L.mul (L.inv x) y z) ∧
      (∀ z, z ∈ B ↔ ∃ x ∈ X, ∃ y ∈ X, L.mul (L.inv x) y z) ∧
      ∀ n ≤ N, L.Domain B n ∧ L.power B n ⊆ L.power A 4 := by
  classical
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨σ, l⟩ := lift_exists h
  obtain ⟨X, sub, sz, act⟩ := l.long hu lim
  have ne := dense_ne (show A.Nonempty from ⟨_, h.1.1⟩) sz
  have V : Valid h (ratios σ X) (2 ^ u) :=
    ⟨ratios_alpha _ ne, Nat.one_le_pow _ _ (by decide), fun p hp =>
      (act p hp).weaken le_rfl (by decide) (by decide) (by decide)⟩
  refine ⟨X, points h (ratios σ X), sub, ne, sz,?_, V.symm,?_, l.difference sub,
    fun _ le => ⟨V.domain (le.trans len), V.power_le (le.trans len)⟩⟩
  · rw [card_points]
    exact l.ratio_size ne sub
  intro x hx y hy
  exact ⟨_, mem_points.mpr ⟨_, mem_ratios.mpr ⟨x, hx, y, hy, rfl⟩, rfl⟩,
    l.ratio_value (sub hx) (sub hy)⟩

theorem global_covered {G : Type} [Group G] [DecidableEq G] {K : ℝ} {A : Finset G}
    (unit : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A)
    (cover : ∃ Z : Finset G, Z ⊆ A ^ 3 ∧ (Z.card : ℝ) ≤ K ∧ A ^ 2 ⊆ Z * A) :
    (Global.total G).Covered K A := by
  obtain ⟨Z, sub, sz, cov⟩ := cover
  refine ⟨⟨unit, sym⟩, fun w _ => ⟨_, Global.product w⟩,.inl ⟨branch_real K, Z,?_, sz,?_⟩⟩
  · rw [Global.power]; exact sub
  rw [sq] at cov
  intro x hx
  exact mem_mul.mp (cov (mem_mul.mpr hx))

end Root

/-- Long roots for arbitrary 200-local approximate groups. -/
theorem longRoot : LongRoot := by
  intro K _ N _ k u G L A h
  obtain ⟨hu, lim, len⟩ := log_size k N
  exact covered_root h.covered hu lim len

/-- The version for ordinary groups uses only the Mathlib statement. -/
theorem globalLongRoot : GlobalLongRoot := by
  intro K _ N _ k u G inst dec A unit sym cover
  obtain ⟨hu, lim, len⟩ := log_size k N
  obtain ⟨X, B, sub, ne, sz, bs, _, _, diff, act⟩ :=
    covered_root (global_covered unit sym cover) hu lim len
  have e : B = X⁻¹ * X := by
    ext z
    rw [diff, mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, m⟩
      exact ⟨x⁻¹, Finset.mem_inv.mpr ⟨_, hx, rfl⟩, y, hy, m⟩
    rintro ⟨x, hx, y, hy, m⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_inv.mp hx
    exact ⟨t, ht, y, hy, m⟩
  subst B
  refine ⟨X, sub, ne, sz, bs,?_⟩
  intro n hn
  have p := (act n hn).2
  rw [Global.power, Global.power] at p
  exact p

end BGT
