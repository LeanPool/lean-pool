/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingTheorems.T37

public import LeanPool.Dart.Proofs.Injectivity.PInjective

/-! # Database of Ring Theory logic entry 000276 -/

@[expose] public section

universe u

namespace DartLean

namespace T276Aux

variable {R : Type u} [Ring R]

/-- In a reduced ring, `x * a ^ 2 = 0` forces `x * a = 0` (annihilators don't grow with powers).

`x * a ^ 2 = 0` gives `a ^ 2 * x = 0` (in a reduced ring a zero product may be reversed), hence
`(a * x * a) ^ 2 = a * x * (a ^ 2 * x) * a = 0`, so `a * x * a = 0`, and finally
`(x * a) ^ 2 = x * (a * x * a) = 0`. -/
theorem T276_mul_eq_zero_of_mul_sq_eq_zero [IsReduced R] {x a : R} (h : x * a ^ 2 = 0) :
    x * a = 0 := by
  have hsq := (isReduced_iff_pow_one_lt 2 one_lt_two).mp ‹IsReduced R›
  have h2 : a ^ 2 * x = 0 := DartLean.IsReduced.mul_eq_zero_comm ‹_› h
  have h3 : a * x * a = 0 := by
    refine hsq _ ?_
    calc (a * x * a) ^ 2 = a * x * (a ^ 2 * x) * a := by noncomm_ring
      _ = 0 := by rw [h2]; noncomm_ring
  refine hsq _ ?_
  calc (x * a) ^ 2 = x * (a * x * a) := by noncomm_ring
    _ = 0 := by rw [h3, mul_zero]

/-- **The mathematical core of `LOG_000276`**: a reduced left self-injective ring is strongly
regular in the textbook sense, `∀ a, ∃ x, a = a ^ 2 * x`.

Unlike the general Utumi/Johnson route needed for `T233` (self-injective + `J(R) = 0` ⟹ von
Neumann regular), reducedness makes the argument completely elementary: it is exactly the
elementwise double-annihilator identity `r(l(a ^ 2)) ⊆ a ^ 2 * R` for a left self-injective ring
(`exists_eq_mul_of_leftAnn_le`, itself Nicholson–Yousif Lemma 5.1 via Baer's criterion), applied
to the pair `a ^ 2, a`. The hypothesis it needs — every left annihilator of `a ^ 2` also
annihilates `a` — is `T276_mul_eq_zero_of_mul_sq_eq_zero`, and that is the only place
reducedness is used. -/
theorem T276_exists_sq_mul [IsReduced R] (hinj : Module.Injective R R) (a : R) :
    ∃ x : R, a = a ^ 2 * x :=
  exists_eq_mul_of_leftAnn_le hinj fun _ hx => T276_mul_eq_zero_of_mul_sq_eq_zero hx

end T276Aux

open T276Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000276` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is reduced AND ring is self-injective on the right ⟹ ring is strongly regular."*

Raw DART: `hyps = ring_deduced("has", 0, 10) AND ring_deduced("has", 3, 80)`,
`concs = ring_deduced("has", 0, 12)`. Side code `0` = unhanded (`PROP_000010` reduced and
`PROP_000012` strongly regular are both symmetric), side code `3` = "on the right" on
`PROP_000080` (self-injective), which is not symmetric and is therefore a plain `RingProperty`
here, spelled `P80.left R` per this repo's left-handed convention. Since the statement is
universally quantified over all rings and both the other two properties are symmetric, DART's
right-handed reading follows by instantiating at `R := Rᵐᵒᵖ` (`P80.right R` is by definition
`P80.left Rᵐᵒᵖ`) and transporting with `P12.symmetric_iff`.

The content is "reduced + self-injective ⟹ von Neumann regular", classical (it is the reduced
special case of Utumi/Johnson's theorem that a self-injective ring with zero singular ideal is von
Neumann regular — a reduced ring is nonsingular). Reducedness makes it elementary: see
`T276_exists_sq_mul` for the Baer's-criterion argument, and `T37_strongly_regular_iff` for the
bridge from the textbook form `∀ a, ∃ x, a = a ^ 2 * x` to this repo's definition of `P12` as
"von Neumann regular ∧ reduced".

**Extra hypotheses: none.** The proof needs nothing beyond DART's two hypotheses — no
commutativity, no `Nontrivial`, no chain conditions. Note also that neither hypothesis is
redundant: `ℤ/4ℤ` is self-injective but not reduced (hence not strongly regular), and `ℤ` is
reduced but not self-injective (and not regular). -/
@[dart_ring_theorem]
theorem T276 : P10 R ∧ P80.left R → P12 R := by
  rintro ⟨hred, hinj⟩
  dsimp [P10] at hred
  dsimp only [RingProperty.left, P80] at hinj
  have : IsReduced R := hred
  exact T37_strongly_regular_iff.mp fun a ↦ T276_exists_sq_mul hinj a

end DartLean
