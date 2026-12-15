/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.GroupTheory.Submonoid.Center

/-! ### The center of a corner ring

For an idempotent `e` of a ring `R`, the *corner ring* `eRe` is the set
`Set.range (fun r => e * r * e)`; it is a ring with identity `e`, but not a subring of `R`
(it does not contain `1` unless `e = 1`), so we work with plain `Set R`s throughout rather
than with a bundled subobject. Mathlib knows this set as `Subsemigroup.corner e`
(`Mathlib/RingTheory/Idempotents.lean`), with the same carrier `Set.range (e * · * e)`.

`cornerCenter e` is `Z(eRe)`: the elements of `eRe` commuting with all of `eRe`.
`centerCorner e` is `e Z(R) e`, the image of the center of `R` under `z ↦ e * z * e`.
-/

@[expose] public section

universe u

namespace DartLean



/-- `Z(eRe)`, the center of the corner ring `eRe`, as a subset of `R`. -/
def cornerCenter {R : Type u} [Ring R] (e : R) : Set R :=
  {x | x ∈ Set.range (fun r : R => e * r * e) ∧
    ∀ y ∈ Set.range (fun r : R => e * r * e), x * y = y * x}

/-- `e Z(R) e`, the image of the center of `R` under `z ↦ e * z * e`. -/
def centerCorner {R : Type u} [Ring R] (e : R) : Set R :=
  (fun z : R => e * z * e) '' Set.center R

section Transfer

variable {R S : Type*} [Ring R] [Ring S]

theorem image_cornerRange' (φ : R ≃+* S) (e : R) :
    φ '' (Set.range fun r : R => e * r * e) = Set.range fun s : S => φ e * s * φ e := by
  ext x
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨φ r, by simp⟩
  · rintro ⟨s, rfl⟩
    exact ⟨e * φ.symm s * e, ⟨φ.symm s, rfl⟩, by simp⟩

theorem image_cornerCenter' (φ : R ≃+* S) (e : R) :
    φ '' cornerCenter e = cornerCenter (φ e) := by
  ext x
  simp only [cornerCenter, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨ha, hcomm⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← image_cornerRange' φ e]; exact ⟨a, ha, rfl⟩
    · rintro y ⟨s, rfl⟩
      have := congrArg φ (hcomm (e * φ.symm s * e) ⟨φ.symm s, rfl⟩)
      simpa using this
  · rintro ⟨hx, hcomm⟩
    refine ⟨φ.symm x, ⟨?_, ?_⟩, by simp⟩
    · have hx' : x ∈ φ '' Set.range (fun r : R => e * r * e) := by
        rw [image_cornerRange' φ e]; exact hx
      obtain ⟨a, ha, hax⟩ := hx'
      rw [← hax]; simpa using ha
    · rintro y ⟨r, rfl⟩
      have := hcomm (φ e * φ r * φ e) ⟨φ r, rfl⟩
      apply φ.injective
      simpa using this

theorem image_centerCorner' (φ : R ≃+* S) (e : R) :
    φ '' centerCorner e = centerCorner (φ e) := by
  rw [centerCorner, centerCorner, ← Set.image_center_eq φ, Set.image_image, Set.image_image]
  simp

end Transfer

section Opposite

variable {R : Type u} [Ring R]

open MulOpposite in
theorem op_cornerRange (e : R) :
    (Set.range fun s : Rᵐᵒᵖ => op e * s * op e) = op '' Set.range (fun r : R => e * r * e) := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨e * s.unop * e, ⟨s.unop, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨op r, by simp [mul_assoc]⟩

open MulOpposite in
theorem center_op : Set.center Rᵐᵒᵖ = op '' Set.center R := by
  ext x
  constructor
  · intro hx
    exact ⟨x.unop, MulOpposite.unop_mem_center_iff.mpr hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact MulOpposite.op_mem_center_iff.mpr hz

open MulOpposite in
theorem op_cornerCenter (e : R) : cornerCenter (op e) = op '' cornerCenter e := by
  ext x
  simp only [cornerCenter, Set.mem_image, Set.mem_ofPred_eq, op_cornerRange]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hcomm⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    intro y hy
    have := congrArg unop (hcomm (op y) ⟨y, hy, rfl⟩)
    simpa using this.symm
  · rintro ⟨a, ⟨ha, hcomm⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro y ⟨b, hb, rfl⟩
    have := congrArg op (hcomm b hb)
    simpa using this.symm

open MulOpposite in
theorem op_centerCorner (e : R) : centerCorner (op e) = op '' centerCorner e := by
  rw [centerCorner, centerCorner, center_op, Set.image_image, Set.image_image]
  simp [mul_assoc]

end Opposite

/-- `PROP_000144`, "compressible": DART states it as "given any idempotent `e ∈ R`, we have
`Z(eRe) = e Z(R) e`", where `Z(-)` denotes the center of a ring (see Berberian, *Baer and Baer\*
Rings*, definition 3.29).

`eRe` is not a subring of `R` (its identity is `e`, not `1`), so both sides are compared as
subsets of `R`: `cornerCenter e` is `Z(eRe)` and `centerCorner e` is `e Z(R) e`.

DART records `symmetric = true`, and indeed the statement is manifestly left-right symmetric:
`e` is idempotent in `Rᵐᵒᵖ` iff it is in `R`, the corner set of `Rᵐᵒᵖ` is the opposite of the
corner set of `R`, the center of `Rᵐᵒᵖ` is the opposite of the center of `R`, and the
commutation condition defining the center is itself side-neutral. -/
@[dart_property]
def P144 : SymmetricRingProperty where
  toPred R := ∀ e : R, IsIdempotentElem e → cornerCenter e = centerCorner e
  well_defined φ h E hE := by
    have he : IsIdempotentElem (φ.symm E) := by
      unfold IsIdempotentElem
      rw [← map_mul, hE]
    rw [← φ.apply_symm_apply E, ← image_cornerCenter' φ, ← image_centerCorner' φ, h _ he]
  symmetric h E hE := by
    have he : IsIdempotentElem E.unop := by
      unfold IsIdempotentElem
      have := congrArg MulOpposite.unop hE
      simpa using this
    rw [show E = MulOpposite.op E.unop from rfl, op_cornerCenter, op_centerCorner, h _ he]

section

universe v w

/-- Heterogeneous transfer of `P144`'s predicate along a ring isomorphism. -/
theorem P144.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ e : R, IsIdempotentElem e → cornerCenter e = centerCorner e) :
    ∀ E : S, IsIdempotentElem E → cornerCenter E = centerCorner E := by
  intro E hE
  have he : IsIdempotentElem (φ.symm E) := by
    unfold IsIdempotentElem
    rw [← map_mul, hE]
  rw [← φ.apply_symm_apply E, ← image_cornerCenter' φ, ← image_centerCorner' φ, h _ he]

/-- `P144` is invariant under `ULift`. -/
theorem P144.ulift_iff : RingPropertyULifts.{v, w} P144 P144 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P144.of_ringEquiv ULift.ringEquiv h, fun h => P144.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
