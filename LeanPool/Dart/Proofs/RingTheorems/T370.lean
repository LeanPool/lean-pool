/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.Proofs.RingProperties.P144.Def

/-! # Database of Ring Theory logic entry 000370 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- In a ring with a *central* idempotent `e`, an element `x` of the corner ring `eRe` which
commutes with all of `eRe` is already central in `R`.

This is the whole content of `T370`: given `y : R`, the element `e * y * e = e * y` lies in
`eRe`, so `x * (e * y) = (e * y) * x`, and `x * e = x`, `e * x = x` turn that into
`x * y = y * x`. -/
theorem T370_center_of_corner_center {e x : R} (he : IsIdempotentElem e)
    (hc : ∀ y : R, e * y = y * e) (hex : e * x = x) (hxe : x * e = x)
    (hcomm : ∀ y : R, x * (e * y * e) = (e * y * e) * x) (y : R) : x * y = y * x := by
  have hey : e * y * e = e * y := by rw [mul_assoc, ← hc y, ← mul_assoc, he.eq]
  have hy := hcomm y
  rw [hey] at hy
  calc x * y = x * e * y := by rw [hxe]
    _ = x * (e * y) := mul_assoc ..
    _ = (e * y) * x := hy
    _ = y * e * x := by rw [hc y]
    _ = y * (e * x) := mul_assoc ..
    _ = y * x := by rw [hex]

/-- DART `LOG_000370`: *"ring is Abelian `===>` ring is compressible."*

`P40` ("Abelian": every idempotent is central) and `P144` ("compressible": `Z(eRe) = e Z(R) e`
for every idempotent `e`) are both `SymmetricRingProperty`s, side code `0` on both, so no
sidedness is involved.

**Proof.** Fix an idempotent `e`; by hypothesis `e` is central, so the corner set
`eRe = {e * r * e}` is just `eR`, and `e * x = x * e = x` for every `x ∈ eRe`.

* `Z(eRe) ⊆ e Z(R) e` is `T370_center_of_corner_center`: an element central in the corner ring
  is already central in `R`, and `x = e * x * e` then exhibits it in `e Z(R) e`.
* `e Z(R) e ⊆ Z(eRe)`: for central `z`, `e * z * e = z * e`, which commutes with every element
  of `R` (both `z` and `e` are central), in particular with every element of `eRe`.

Note the second inclusion holds in any ring; only the first uses the Abelian hypothesis. -/
@[dart_ring_theorem]
theorem T370 : P40 R → P144 R := by
  dsimp [P40, P144]
  intro h e he
  have hc : ∀ x : R, e * x = x * e := h e he
  ext x
  simp only [cornerCenter, centerCorner, Set.mem_ofPred_eq, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨⟨r, rfl⟩, hcomm⟩
    have hex : e * (e * r * e) = e * r * e := by rw [← mul_assoc, ← mul_assoc, he.eq]
    have hxe : e * r * e * e = e * r * e := by rw [mul_assoc, he.eq]
    have hcen := T370_center_of_corner_center he hc hex hxe
      (fun y => hcomm (e * y * e) ⟨y, rfl⟩)
    exact ⟨e * r * e, Semigroup.mem_center_iff.mpr fun g => (hcen g).symm, by rw [hex, hxe]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [Semigroup.mem_center_iff] at hz
    have hze : e * z * e = z * e := by rw [hz e, mul_assoc, he.eq]
    have hcz : ∀ w : R, e * z * e * w = w * (e * z * e) := by
      intro w
      rw [hze]
      calc z * e * w = z * (e * w) := mul_assoc ..
        _ = z * (w * e) := by rw [hc w]
        _ = z * w * e := (mul_assoc ..).symm
        _ = w * z * e := by rw [hz w]
        _ = w * (z * e) := mul_assoc ..
    exact ⟨⟨z, rfl⟩, fun y _ => hcz y⟩

end DartLean
