/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P13.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P27.Def

/-! # Database of Ring Theory logic entry 000047 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000047`: a ring is unit regular (`P13`) iff it has stable range 1 (`P27`) and is
von Neumann regular (`P14`).

This is the classical Fuchs/Kaplansky–Henriksen–Goodearl characterization
(Goodearl, *Von Neumann Regular Rings*, Prop. 4.12): a von Neumann regular ring is unit regular
exactly when it has stable range 1.

Both directions are proved element-wise.

* `←`: given `x = x * y * x`, apply stable range 1 to `x * y + (1 - x * y) = 1` to get `z` with
  `u := y + z * (1 - x * y)` a unit; then `x * u * x = x * y * x = x` because `(1 - x * y) * x = 0`.
* `→`: given `x * a + b = 1`, pick a unit `v` with `a = a * v * a`. Then `y := v⁻¹ - a` works:
  `a + y * b = v⁻¹ * (1 - n)` where `n := (1 - v * a) * x * a` satisfies `n * n = 0`
  (because `a * (1 - v * a) = a - a * v * a = 0`), so `1 - n` is a unit. -/
@[dart_ring_theorem]
theorem T47 : P13 R ↔ P27 R ∧ P14 R := by
  dsimp [P13, P14, P27]
  constructor
  · intro h
    refine ⟨?_, fun x ↦ ?_⟩
    · -- unit regular → stable range 1
      intro a b x hx
      obtain ⟨v, hv⟩ := h a
      have hb : b = 1 - x * a := by
        rw [← hx]; noncomm_ring
      -- `a * (1 - v * a) = 0`
      have ha0 : a * (1 - (v : R) * a) = 0 := by
        have : a * (1 - (v : R) * a) = a - a * v * a := by noncomm_ring
        rw [this, ← hv, sub_self]
      set n : R := (1 - (v : R) * a) * x * a with hn_def
      have hn : n * n = 0 := by
        have : n * n = (1 - (v : R) * a) * x * (a * (1 - (v : R) * a)) * x * a := by
          rw [hn_def]; noncomm_ring
        rw [this, ha0]
        noncomm_ring
      have hunit : IsUnit (1 - n) := by
        refine ⟨⟨1 - n, 1 + n, ?_, ?_⟩, rfl⟩
        · have : (1 - n) * (1 + n) = 1 - n * n := by noncomm_ring
          rw [this, hn, sub_zero]
        · have : (1 + n) * (1 - n) = 1 - n * n := by noncomm_ring
          rw [this, hn, sub_zero]
      refine ⟨((v⁻¹ : Rˣ) : R) - a, ?_⟩
      have key : a + (((v⁻¹ : Rˣ) : R) - a) * b = ((v⁻¹ : Rˣ) : R) * (1 - n) := by
        have hvv : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := by
          simp
        rw [hb, hn_def]
        have expand :
            ((v⁻¹ : Rˣ) : R) * (1 - (1 - (v : R) * a) * x * a)
              = ((v⁻¹ : Rˣ) : R) - ((v⁻¹ : Rˣ) : R) * x * a
                + (((v⁻¹ : Rˣ) : R) * (v : R)) * a * x * a := by
          noncomm_ring
        rw [expand, hvv]
        noncomm_ring
      rw [key]
      exact (v⁻¹ : Rˣ).isUnit.mul hunit
    · -- unit regular → von Neumann regular
      obtain ⟨u, hu⟩ := h x
      exact ⟨(u : R), hu⟩
  · -- stable range 1 + von Neumann regular → unit regular
    rintro ⟨hsr, hvn⟩ x
    obtain ⟨y, hy⟩ := hvn x
    have hone : x * y + (1 - x * y) = 1 := by noncomm_ring
    obtain ⟨z, hz⟩ := hsr y (1 - x * y) x hone
    have h0 : (1 - x * y) * x = 0 := by
      have : (1 - x * y) * x = x - x * y * x := by noncomm_ring
      rw [this, ← hy, sub_self]
    refine ⟨hz.unit, ?_⟩
    rw [hz.unit_spec]
    have : x * (y + z * (1 - x * y)) * x = x * y * x + x * z * ((1 - x * y) * x) := by
      noncomm_ring
    rw [this, h0, mul_zero, add_zero]
    exact hy

end DartLean
