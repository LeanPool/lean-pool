/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P103.Def
public import LeanPool.Dart.Proofs.Socle.Brauer
public import LeanPool.Dart.Proofs.RingTheorems.T212

/-! # Database of Ring Theory logic entry 000213 -/

@[expose] public section

universe u

namespace DartLean

namespace T213Aux

variable {R : Type u} [Ring R]


/-- A semisimple ring is semiprime (`P11`), in the elementwise form `a * R * a = 0 → a = 0`.

The left ideal `R * a` is a direct summand, say `R = R * a ⊕ J`; write `1 = e + f` accordingly.
Then `e = c * a`, so `a * e = a * c * a = 0`, whence `a = a * e + a * f = a * f ∈ J`. But also
`a ∈ R * a`, so `a ∈ (R * a) ⊓ J = ⊥`. -/
theorem semiprime_of_isSemisimpleRing [IsSemisimpleRing R] (a : R)
    (ha : ∀ r : R, a * r * a = 0) : a = 0 := by
  obtain ⟨J, hJ⟩ := exists_isCompl (Submodule.span R {a})
  have h1 : (1 : R) ∈ Submodule.span R {a} ⊔ J := hJ.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
  have hae : a * e = 0 := by
    rw [← hc]; simpa [← mul_assoc] using ha c
  have haf : a = a * f := by
    calc a = a * (e + f) := by rw [hef, mul_one]
      _ = a * e + a * f := by rw [mul_add]
      _ = a * f := by rw [hae, zero_add]
  have hmem : a ∈ Submodule.span R {a} ⊓ J :=
    ⟨Submodule.mem_span_singleton_self a, haf ▸ J.smul_mem a hf⟩
  rw [hJ.inf_eq_bot] at hmem
  simpa using hmem

end T213Aux

variable {R : Type u} [Ring R]

/-- DART `LOG_000213`: *semisimple* (`P5`) `<==>` *finitely cogenerated* (`P103`) **and**
*semiprime* (`P11`).

Per this repo's left-handed convention `P103.left` is finite cogeneration of `R` as a *left*
module over itself (DART says "on the right"); `P5` and `P11` are symmetric.

**Proof of `←`.** `T212` turns finite cogeneration into "the socle is essential and finitely
generated". In a *semiprime* ring every minimal left ideal is `R ∙ e` for an idempotent `e`
(Brauer's lemma), and the sum of two idempotent-generated left ideals is again one (the explicit
witness `d + g - d * g` in `exists_isIdempotentElem_sup`), so a finitely generated socle is
`R ∙ e` for a single idempotent `e` (`exists_isIdempotentElem_socle`). Then `R ∙ (1 - e)` meets
`soc(R) = R ∙ e` in `0`, so essentiality of the socle forces `e = 1`, i.e. `soc(R) = ⊤`, which is
semisimplicity. That whole chain is packaged as
`isSemisimpleRing_of_semiprime_of_socle` in `DartLean/Slop/Socle/Brauer.lean`.

Semiprimeness is genuinely needed: `ZMod 4` is Artinian local, hence finitely cogenerated, and
not semisimple. -/
@[dart_ring_theorem]
theorem T213 : P5 R ↔ P103.left R ∧ P11 R := by
  dsimp [P5, P103, P11]
  constructor
  · intro h
    have : IsSemisimpleRing R := h
    exact ⟨P103_left_of_isArtinianRing R, T213Aux.semiprime_of_isSemisimpleRing⟩
  · rintro ⟨hfc, hsp⟩
    obtain ⟨hess, hfg⟩ := T212.mp hfc
    exact isSemisimpleRing_of_semiprime_of_socle hsp hess hfg

end DartLean
