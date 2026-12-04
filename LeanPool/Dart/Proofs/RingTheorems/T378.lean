/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.Proofs.RingProperties.P146.Def

import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000378 -/

@[expose] public section

universe u

namespace DartLean

namespace T378

variable {R : Type u} [Ring R]

/-- The *left* form of the exchange condition, obtained from DART's (right-handed) `P47` by
Nicholson's left-right symmetry theorem, already proved element-wise in
`DartLean.Slop.RingProperties.P47.Def`: for `a + b = 1` there are `r, s` with `r * a` and `s * b`
idempotent and `r * a + s * b = 1`. -/
theorem leftExchange (h : P47 R) (a b : R) (hab : a + b = 1) :
    ∃ r s : R, IsIdempotentElem (r * a) ∧ IsIdempotentElem (s * b) ∧ r * a + s * b = 1 :=
  P47.left_exchange_of_right hab (h a b hab)

/-- If `a ∉ J(R)` then some left multiple `r * a` has `1 - r * a` **not** left invertible.

`J(R)` is the intersection of the maximal left ideals (`Ring.jacobson_eq_sInf_isMaximal`), so
`a ∉ J(R)` puts `a` outside some maximal left ideal `M`; then `M ⊔ span {a} = ⊤`, so
`1 = m + r * a` with `m ∈ M`, and `1 - r * a = m` cannot be left invertible without forcing
`M = ⊤`. -/
theorem exists_not_leftInvertible {a : R} (ha : a ∉ Ring.jacobson R) :
    ∃ r : R, ¬ ∃ y : R, y * (1 - r * a) = 1 := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at ha
  push Not at ha
  obtain ⟨M, hM, haM⟩ := ha
  have hM' : Ideal.IsMaximal M := hM
  have hsup : M ⊔ Ideal.span {a} = ⊤ := by
    by_contra hne
    exact haM (hM'.eq_of_le hne le_sup_left ▸
      (le_sup_right : Ideal.span {a} ≤ _) (Ideal.mem_span_singleton_self a))
  obtain ⟨m, hm, v, hv, hmv⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := (1 : R)))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨r, fun ⟨y, hy⟩ => hM'.ne_top ?_⟩
  have hm' : 1 - r * a = m := by
    rw [← hmv, show r * a = v by simpa [smul_eq_mul] using hr]
    abel
  rw [hm'] at hy
  exact Ideal.eq_top_iff_one _ |>.mpr (hy ▸ Ideal.mul_mem_left M y hm)

/-- **Exchange ⟹ `I₀` (semipotent).** Given a left ideal `I ⊄ J(R)`, pick `a ∈ I \ J(R)` and
(by `exists_not_leftInvertible`) an `r` with `1 - r * a` not left invertible. Set `b := r * a ∈ I`
and apply the left exchange condition to `b + (1 - b) = 1`: it produces an idempotent
`e = x * b ∈ I` with `1 - e = y * (1 - b)`. If `e` were `0` then `y * (1 - r * a) = 1`,
contradicting the choice of `r`. -/
theorem i0_of_exchange (h : P47 R) :
    ∀ I : Ideal R, ¬ I ≤ Ring.jacobson R → ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0 := by
  intro I hI
  obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ Ring.jacobson R := by
    by_contra hc
    push Not at hc
    exact hI hc
  obtain ⟨r, hr⟩ := exists_not_leftInvertible haJ
  obtain ⟨x, y, hx, -, hsum⟩ := leftExchange h (r * a) (1 - r * a) (by abel)
  refine ⟨x * (r * a), ?_, hx, ?_⟩
  · rw [← mul_assoc]
    exact I.mul_mem_left _ haI
  · intro h0
    rw [h0, zero_add] at hsum
    exact hr ⟨y, hsum⟩

/-- **Exchange ⟹ lift/rad.** Let `x * x - x ∈ J(R)` and apply the left exchange condition to
`x + (1 - x) = 1`, giving idempotents `e = r * x` and `f = s * (1 - x)` with `e + f = 1`.
Then

* `e - e * x = r * (x - x * x) ∈ J(R)` (a left ideal), and
* `x - e * x = (1 - e) * x = f - f * (1 - x) = s * (x - x * x) ∈ J(R)`,

so `e - x = (e - e * x) - (x - e * x) ∈ J(R)`. (This is Nicholson's argument that exchange rings
lift idempotents modulo *every left ideal*, specialized to `J(R)`.) -/
theorem liftRad_of_exchange (h : P47 R) : P146.LiftRad R := by
  rw [P146.liftRad_iff]
  intro x hx
  have hxJ : x - x * x ∈ Ring.jacobson R := by
    have := neg_mem hx
    simpa [neg_sub] using this
  obtain ⟨r, s, he, -, hsum⟩ := leftExchange h x (1 - x) (by abel)
  refine ⟨r * x, he, ?_⟩
  have hrx : r * x = 1 - s * (1 - x) := eq_sub_of_add_eq hsum
  -- `e - e * x = r * (x - x * x) ∈ J(R)`
  have h1 : r * x - r * x * x ∈ Ring.jacobson R := by
    have hcalc : r * x - r * x * x = r * (x - x * x) := by noncomm_ring
    rw [hcalc]
    exact (Ring.jacobson R).mul_mem_left r hxJ
  -- `x - e * x = (1 - e) * x = s * (1 - x) * x = s * (x - x * x) ∈ J(R)`
  have h2 : x - r * x * x ∈ Ring.jacobson R := by
    have hcalc : x - r * x * x = s * (x - x * x) := by rw [hrx]; noncomm_ring
    rw [hcalc]
    exact (Ring.jacobson R).mul_mem_left s hxJ
  have hsplit : r * x - x = (r * x - r * x * x) - (x - r * x * x) := by abel
  rw [hsplit]
  exact sub_mem h1 h2

end T378

variable {R : Type u} [Ring R]

/-- DART `LOG_000378`: *"ring is exchange `===>` ring is potent"*.

Both properties are `SymmetricRingProperty`s (`P47` = exchange, `P146` = potent), so no sidedness
question arises. This is W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer.
Math. Soc. **229** (1977), 269–278, Proposition 1.9: every exchange ("suitable") ring is potent,
i.e. is `I₀` (`P48`) and lifts idempotents modulo `J(R)`.

Both halves are proved in the `T378` namespace above; each uses only the *left* form of the
exchange condition, which DART's right-handed `P47` supplies via Nicholson's left-right symmetry
theorem (already formalized as `P47.left_exchange_of_right`). -/
@[dart_ring_theorem]
theorem T378 : P47 R → P146 R := fun h =>
  ⟨T378.i0_of_exchange h, T378.liftRad_of_exchange h⟩

end DartLean
