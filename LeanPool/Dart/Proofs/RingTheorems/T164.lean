/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P105.Def
public import LeanPool.Dart.RingProperties.P37.Def

/-! # Database of Ring Theory logic entry 000164 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000164`: a **left uniform** ring is strongly connected.

Let `e` be an idempotent with `e ≠ 0` and `e ≠ 1`. The two principal left ideals `R·e` and
`R·(1 - e)` are then both nonzero (`e ∈ R·e`, `1 - e ∈ R·(1 - e)`), yet they intersect trivially:
if `x = a * e = b * (1 - e)` then on the one hand `x * e = a * e * e = a * e = x`, and on the other
`x * e = b * (1 - e) * e = b * (e - e * e) = 0`, so `x = 0`. That contradicts uniformity, which
says any two nonzero left ideals meet nontrivially.

Note the `Nontrivial R` half of `P105` is not used: in the zero ring `0 = 1`, so the conclusion is
vacuous there anyway. -/
theorem T164_of_left (h : P105.left R) : P37 R := by
  dsimp [P105, P37] at h ⊢
  obtain ⟨-, h⟩ := h
  intro e he
  by_contra hcon
  push Not at hcon
  obtain ⟨he0, he1⟩ := hcon
  -- The two complementary principal left ideals.
  set I : Ideal R := Ideal.span {e} with hI
  set J : Ideal R := Ideal.span {1 - e} with hJ
  have hmemI : e ∈ I := Ideal.subset_span rfl
  have hmemJ : (1 - e) ∈ J := Ideal.subset_span rfl
  have hIne : I ≠ ⊥ := fun hc => he0 (by simpa [hc] using hmemI)
  have hJne : J ≠ ⊥ := fun hc => he1 (sub_eq_zero.mp (by simpa [hc] using hmemJ)).symm
  refine h I J hIne hJne ?_
  refine le_bot_iff.mp ?_
  rintro x ⟨hxI, hxJ⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hxI
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxJ
  have h1 : x * e = x := by rw [← ha, mul_assoc, he.eq]
  have h2 : x * e = 0 := by
    rw [← hb, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  simpa [Submodule.mem_bot] using h1 ▸ h2

/-- DART `LOG_000164`: *"ring is uniform on the left or right ===> ring is strongly connected."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000105` (uniform) — not the `L&R` conjunction
and not a bare two-sided property. `PROP_000105` is `symmetric: false` in DART (a ring can be
uniform on one side only), so `P105` is a plain `RingProperty` and the hypothesis is spelled
`P105.left R ∨ P105.right R`.

The conclusion `PROP_000037` (strongly connected: the only idempotents are `0` and `1`) *is*
symmetric — `P37 : SymmetricRingProperty` — which is what lets the disjunction collapse: the left
branch is `T164_of_left`, and the right branch is `T164_of_left` instantiated at `Rᵐᵒᵖ`
(`P105.right R` is by definition `P105.left Rᵐᵒᵖ`), transported back along
`SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T164 : P105.left R ∨ P105.right R → P37 R := by
  rintro (h | h)
  · exact T164_of_left h
  · exact (SymmetricRingProperty.symmetric_iff R P37).mpr (T164_of_left (R := Rᵐᵒᵖ) h)

end DartLean
