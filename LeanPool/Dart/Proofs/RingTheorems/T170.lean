/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.RingProperties.P84.Def

/-! ### Helper lemmas

All helpers are `T170`-prefixed so they cannot collide with the (independently proved) helpers
of the sibling `LOG_00016x`/`LOG_00017x` theorem files. -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]



/-- Left-handed half of DART `LOG_000040`, re-proved here so that this file does not depend on
the (unreviewed, movable) `T40` file: a strongly regular ring is left duo.

Given `a ∈ I` and `b : R`, pick `x` with `a = a * x * a`. Then `f := x * a` is idempotent, hence
central since `R` is reduced; centrality gives `f * a = a`, so
`a * b = f * (a * b) = (a * b) * f = (a * b * x) * a ∈ I`. -/
theorem T170_duo_left_of_stronglyRegular : P12 R → P84.left R := by
  dsimp [P12, P84]
  rintro ⟨hreg, hred⟩ I
  constructor
  intro a b ha
  obtain ⟨x, hx⟩ := hreg a
  have hf : (x * a) * (x * a) = x * a := by
    calc (x * a) * (x * a) = x * (a * x * a) := by simp only [mul_assoc]
      _ = x * a := by rw [← hx]
  have hfc := IsIdempotentElem.mul_comm_of_isReduced (R := R) hf
  have hfa : (x * a) * a = a := by
    rw [hfc a, ← mul_assoc, ← hx]
  have step : a * b = (a * b * x) * a := by
    calc a * b = ((x * a) * a) * b := by rw [hfa]
      _ = (x * a) * (a * b) := by rw [mul_assoc]
      _ = (a * b) * (x * a) := hfc (a * b)
      _ = (a * b * x) * a := by rw [← mul_assoc]
  rw [step]
  exact I.mul_mem_left _ ha

/-- In a left duo ring, `f * s * f = f * s` for every idempotent `f`.

The left ideal `R * f = Ideal.span {f}` is two-sided by hypothesis, so `f * s ∈ Ideal.span {f}`,
i.e. `f * s = c * f` for some `c`; multiplying on the right by `f` and using `f * f = f` gives
`f * s * f = c * f * f = c * f = f * s`. -/
theorem T170_mul_self_of_duo_left (hduo : ∀ I : Ideal R, I.IsTwoSided) {f : R}
    (hf : f * f = f) (s : R) : f * s * f = f * s := by
  have : (Ideal.span ({f} : Set R)).IsTwoSided := hduo _
  have hmem : f * s ∈ Ideal.span ({f} : Set R) :=
    Ideal.mul_mem_right s _ (Ideal.subset_span (Set.mem_singleton f))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  rw [smul_eq_mul] at hc
  calc f * s * f = c * f * f := by rw [hc]
    _ = c * f := by rw [mul_assoc, hf]
    _ = f * s := hc

/-- **A left duo ring is Abelian**: every idempotent is central.

Apply `T170_mul_self_of_duo_left` to the idempotents `e` and `1 - e`: the first gives
`e * r * e = e * r`, the second expands to `e * r * e = r * e`. -/
theorem T170_idempotent_central_of_duo_left (hduo : ∀ I : Ideal R, I.IsTwoSided) {e : R}
    (he : e * e = e) (r : R) : e * r = r * e := by
  have h1 : e * r * e = e * r := T170_mul_self_of_duo_left hduo he r
  have he' : (1 - e) * (1 - e) = 1 - e := by
    have : (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
    rw [this, he]; abel
  have h2 : (1 - e) * r * (1 - e) = (1 - e) * r := T170_mul_self_of_duo_left hduo he' r
  -- expand `h2`: `r - r*e - e*r + e*r*e = r - e*r`, i.e. `e*r*e = r*e`.
  have h3 : e * r * e = r * e := by
    have hexp : (1 - e) * r * (1 - e) = ((1 - e) * r) + (e * r * e - r * e) := by noncomm_ring
    rw [hexp] at h2
    have h4 : e * r * e - r * e = 0 := by
      have := congrArg (fun z : R => -((1 - e) * r) + z) h2
      simpa using this
    exact sub_eq_zero.mp h4
  rw [← h1, h3]

/-- DART `LOG_000170` (variety 1, equivalence):
"ring is strongly regular ↔ ring is duo on the right AND ring is von Neumann regular".

`P12` (strongly regular) is formalized in this repo as von Neumann regularity
(`∀ a, ∃ x, a = a * x * a`) together with `IsReduced R`; `P14` is von Neumann regularity on its
own; `P84` (duo) is formalized left-handed as "every (left) ideal is two-sided", so DART's
right-handed reading is `P84.right R`, which unfolds definitionally to `P84.left Rᵐᵒᵖ`.

Forward (`⟹`): the von Neumann conjunct is immediate. For duo, `P12` is symmetric, so
`P12 Rᵐᵒᵖ` holds and `T170_duo_left_of_stronglyRegular` applied to `Rᵐᵒᵖ` gives
`P84.left Rᵐᵒᵖ = P84.right R`.

Backward (`←`): the whole content is that right duo + von Neumann regular forces reducedness.
Transporting to `Rᵐᵒᵖ` (where "right duo" becomes "left duo" and von Neumann regularity is
self-dual), a left duo ring is Abelian (`T170_idempotent_central_of_duo_left`), and an Abelian
von Neumann regular ring is reduced (`isReduced_of_abelian_of_vonNeumannRegular`), giving
`P12 Rᵐᵒᵖ`; `P12.symmetric_iff` brings this back to `P12 R`. -/
@[dart_ring_theorem]
theorem T170 : P12 R ↔ P84.right R ∧ P14 R := by
  constructor
  · intro h
    refine ⟨T170_duo_left_of_stronglyRegular (P12.symmetric h), ?_⟩
    exact h.1
  · rintro ⟨hduo, hreg⟩
    refine (P12.symmetric_iff R).mpr ?_
    have hduo' : ∀ I : Ideal Rᵐᵒᵖ, I.IsTwoSided := hduo
    have hreg' : ∀ a : Rᵐᵒᵖ, ∃ x : Rᵐᵒᵖ, a = a * x * a := P14.symmetric hreg
    exact ⟨hreg', isReduced_of_abelian_of_vonNeumannRegular
      (fun {e} he r ↦ T170_idempotent_central_of_duo_left hduo' he r) hreg'⟩

end DartLean
