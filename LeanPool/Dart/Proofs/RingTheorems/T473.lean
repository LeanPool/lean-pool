/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.Proofs.RingTheorems.T471

/-! # Database of Ring Theory logic entry 000473 -/

@[expose] public section

universe u

namespace DartLean

open P158

variable {R : Type u} [Ring R]

/-- DART `LOG_000473`: *"ring is Abelian `===>` ring is IC ring."*

`PROP_000040` ⟹ `PROP_000158`, both side code `0` and both `SymmetricRingProperty`s, so no
sidedness is involved.

By Khurana–Lam (`P158.regUReg_ic`, proved in `T471`) it is enough to show that in an abelian
ring every regular element is unit-regular. Let `a * y * a = a` and put

* `e = a * y`, `f = y * a` (both idempotent, hence central since `R` is abelian),
* `x = y * a * y` (the "normalized" pseudo-inverse: `a * x = e`, `x * a = f`, `f * x = x`).

Centrality forces `e = f`: `e = (a * f) * y = a * (y * f) = e * f` and
`f = y * (e * a) = (e * y) * a = e * f`. Consequently `x * e = f * x = x` and `a * e = e * a = a`,
and one checks directly that `u = x + 1 - e` is a unit with inverse `a + 1 - e` and
`a * u * a = a * x * a + a * a - a * a = a`.
-/
@[dart_ring_theorem]
theorem T473 : P40 R → P158 R := by
  dsimp [P40, P158]
  intro habel
  apply P158.regUReg_ic
  rintro a ⟨y, hy⟩
  obtain ⟨e, he_def⟩ : ∃ e : R, e = a * y := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : R, f = y * a := ⟨_, rfl⟩
  obtain ⟨x, hx_def⟩ : ∃ x : R, x = y * a * y := ⟨_, rfl⟩
  have hee : (a * y) * (a * y) = a * y := by rw [← mul_assoc, hy]
  have hff : (y * a) * (y * a) = y * a := by rw [mul_assoc, ← mul_assoc a y a, hy]
  have he : IsIdempotentElem e := by change e * e = e; rw [he_def]; exact hee
  have hf : IsIdempotentElem f := by change f * f = f; rw [hf_def]; exact hff
  have hecent := habel e he
  have hfcent := habel f hf
  have hea : e * a = a := by rw [he_def]; exact hy
  have haf : a * f = a := by rw [hf_def, ← mul_assoc]; exact hy
  -- the two idempotents coincide
  have hef : e = f := by
    have h1 : e = e * f := by
      calc e = a * y := he_def
        _ = (a * f) * y := by rw [haf]
        _ = a * (f * y) := mul_assoc ..
        _ = a * (y * f) := by rw [hfcent y]
        _ = (a * y) * f := (mul_assoc ..).symm
        _ = e * f := by rw [← he_def]
    have h2 : f = e * f := by
      calc f = y * a := hf_def
        _ = y * (e * a) := by rw [hea]
        _ = (y * e) * a := (mul_assoc ..).symm
        _ = (e * y) * a := by rw [hecent y]
        _ = e * (y * a) := mul_assoc ..
        _ = e * f := by rw [← hf_def]
    rw [h1, ← h2]
  have hax : a * x = e := by rw [hx_def, ← mul_assoc, ← mul_assoc, hy, ← he_def]
  have hxa : x * a = e := by rw [hx_def, mul_assoc, hff, ← hf_def, ← hef]
  have hfx : f * x = x := by
    rw [hf_def, hx_def, ← mul_assoc, hff]
  have hxe : x * e = x := by rw [hef, ← hfcent x]; exact hfx
  have hex : e * x = x := by rw [hecent x]; exact hxe
  have hae : a * e = a := by rw [← hecent a]; exact hea
  have hee' : e * e = e := he
  refine ⟨⟨x + 1 - e, a + 1 - e, ?_, ?_⟩, ?_⟩
  · simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hxa, hxe, hea, hee']
    abel
  · simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hax, hex, hae, hee']
    abel
  · change a * (x + 1 - e) * a = a
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_one, hax, hae, hea]
    abel

end DartLean
