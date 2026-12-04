/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.RingProperties.P13.Def

/-! # Database of Ring Theory logic entry 000038 -/

@[expose] public section

namespace DartLean

/-- DART's `LOG_000038`: a strongly regular ring (`PROP_000012`: von Neumann regular and
reduced) is unit regular (`PROP_000013`).

Given `a`, pick `y` with `a = a * y * a` and put `x := y * a * y`, so that `a * x * a = a`
and `x * a * x = x`. Both `a * x` and `x * a` are then idempotents, hence central because `R`
is reduced. Centrality yields `a * (a * x) = a`, `(a * x) * x = x` and `a * x = x * a`, and
then `u := x + 1 - a * x` is a unit with inverse `a + 1 - a * x` satisfying `a = a * u * a`. -/
@[dart_ring_theorem]
theorem T38 {R : Type*} [Ring R] : P12 R → P13 R := by
  dsimp [P12, P13]
  rintro ⟨hreg, hred⟩ a
  obtain ⟨y, hy⟩ := hreg a
  have h1 : a * y * a = a := hy.symm
  -- replace `y` by `x := y * a * y`, which is a *reflexive* generalized inverse of `a`
  obtain ⟨x, hax, hxx⟩ : ∃ x : R, a * x * a = a ∧ x * a * x = x := by
    refine ⟨y * a * y, ?_, ?_⟩
    · calc a * (y * a * y) * a = (a * y * a) * (y * a) := by noncomm_ring
        _ = a * (y * a) := by rw [h1]
        _ = a * y * a := by noncomm_ring
        _ = a := h1
    · calc y * a * y * a * (y * a * y) = y * (a * y * a) * (y * a * y) := by noncomm_ring
        _ = y * a * (y * a * y) := by rw [h1]
        _ = y * (a * y * a) * y := by noncomm_ring
        _ = y * a * y := by rw [h1]
  -- the two idempotents
  have he : (a * x) * (a * x) = a * x := by
    calc (a * x) * (a * x) = (a * x * a) * x := by noncomm_ring
      _ = a * x := by rw [hax]
  have he' : (x * a) * (x * a) = x * a := by
    calc (x * a) * (x * a) = (x * a * x) * a := by noncomm_ring
      _ = x * a := by rw [hxx]
  -- centrality (reducedness)
  have hcent : ∀ r : R, (a * x) * r = r * (a * x) :=
    IsIdempotentElem.mul_comm_of_isReduced (R := R) he
  have hcent' : ∀ r : R, (x * a) * r = r * (x * a) :=
    IsIdempotentElem.mul_comm_of_isReduced (R := R) he'
  have hea : (a * x) * a = a := hax
  have hae : a * (a * x) = a := by rw [← hcent a]; exact hea
  have hxe : x * (a * x) = x := by
    calc x * (a * x) = x * a * x := by noncomm_ring
      _ = x := hxx
  have hex : (a * x) * x = x := by rw [hcent x]; exact hxe
  have haxa : (x * a) * a = a := by
    have : a * (x * a) = a := by
      calc a * (x * a) = a * x * a := by noncomm_ring
        _ = a := hax
    rw [hcent' a]; exact this
  have hcomm : a * x = x * a := by
    calc a * x = ((x * a) * a) * x := by rw [haxa]
      _ = x * (a * (a * x)) := by noncomm_ring
      _ = x * a := by rw [hae]
  -- the unit
  refine ⟨⟨x + 1 - a * x, a + 1 - a * x, ?_, ?_⟩, ?_⟩
  · have expand : (x + 1 - a * x) * (a + 1 - a * x)
        = x * a + x - x * (a * x) + a + 1 - a * x
          - (a * x) * a - a * x + (a * x) * (a * x) := by noncomm_ring
    rw [expand, hxe, hea, he, ← hcomm]
    abel
  · have expand : (a + 1 - a * x) * (x + 1 - a * x)
        = a * x + a - a * (a * x) + x + 1 - a * x
          - (a * x) * x - a * x + (a * x) * (a * x) := by noncomm_ring
    rw [expand, hae, hex, he]
    abel
  · change a = a * (x + 1 - a * x) * a
    have expand : a * (x + 1 - a * x) * a = a * x * a + a * a - (a * (a * x)) * a := by
      noncomm_ring
    rw [expand, hax, hae]
    abel

end DartLean
