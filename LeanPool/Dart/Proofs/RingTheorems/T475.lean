/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P91.Def
public import LeanPool.Dart.Proofs.RingProperties.P95.Def

/-! # Database of Ring Theory logic entry 000475 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000475`: *"ring is dual on the left `===>` ring is principally injective on the
right."*

**Handedness (mixed sides).** This is a mixed-side rule: `PROP_000091` (dual) carries side code
`2` ("on the left") in the hypothesis while `PROP_000095` (principally injective) carries side
code `3` ("on the right") in the conclusion. Both are plain `RingProperty`s, and `.right :=
toPred Rᵐᵒᵖ` mechanically, so DART's side `2` is this repo's `.left` and side `3` is `.right`
directly (see the corrected note in `T417`'s docstring). The faithful transcription is

```
P91.left R → P95.right R
```

Unfolded, `P91.left R` is `l.ann (r.ann B) = B` for every **left** ideal `B` of `R` (i.e. `R`
is a left dual ring), and `P95.right R` is "every `Rᵐᵒᵖ`-linear map from a principal left ideal of
`Rᵐᵒᵖ` extends", i.e. every `R`-linear map from a principal **right** ideal `aR` into `R` extends
to `R` (`R` is right P-injective). This is `T475_mirror` below (the exact mirror image of DART's
sentence, `P91.right R → P95.left R`) applied at `Rᵐᵒᵖ`; no content is lost since mirroring a
mixed-side rule mirrors both sides at once.

**Proof.** The classical characterisation (Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
Lemma 5.1) is: `R` is left P-injective iff `r.ann (l.ann a) = aR` for every `a ∈ R`. The right
dual hypothesis applied to the right ideal `B = aR` gives `r.ann (l.ann (aR)) = aR`, and
`l.ann (aR) = l.ann a`, so that characterisation holds. Concretely, given `f : Ra →ₗ[R] R`, the
element `f a` right-annihilates everything that annihilates `a` on the left (`y * a = 0` implies
`y * f a = f (y • a) = f 0 = 0`), so `f a ∈ r.ann (l.ann a) = aR`, say `f a = a * c`. Then right
multiplication by `c` is an endomorphism of `R` as a left module over itself extending `f`,
since every element of `Ra` is `d * a` and `f (d * a) = d * f a = d * a * c`.

The zero ring satisfies both sides vacuously. Only the annihilator identity for a *principal*
ideal is needed, not Kasch/socle theory. -/
theorem T475_mirror : P91.right R → P95.left R := by
  dsimp [P91, P95, RingProperty.left, RingProperty.right]
  intro h a f
  have ha : a ∈ (Ideal.span {a} : Ideal R) := Ideal.subset_span rfl
  have hopa : MulOpposite.op a ∈ (Ideal.span {MulOpposite.op a} : Ideal Rᵐᵒᵖ) :=
    Ideal.subset_span rfl
  have key := h (Ideal.span {MulOpposite.op a})
  -- `f a` lies in `r.ann (l.ann a)`.
  have hmem : MulOpposite.op (f ⟨a, ha⟩) ∈
      ((Ideal.span {MulOpposite.op a} : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) := by
    rw [← key]
    intro y hy
    have h1 : y.unop * a = 0 := congrArg MulOpposite.unop (hy _ hopa)
    have h2 : (y.unop • (⟨a, ha⟩ : (Ideal.span {a} : Ideal R))) = 0 :=
      Subtype.ext (by simpa [smul_eq_mul] using h1)
    have h3 : y.unop * f ⟨a, ha⟩ = 0 := by
      rw [← smul_eq_mul, ← f.map_smul, h2, map_zero]
    exact MulOpposite.unop_injective (by simpa using h3)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc' : a * c.unop = f ⟨a, ha⟩ := by
    have := congrArg MulOpposite.unop hc
    simpa [smul_eq_mul] using this
  refine ⟨{ toFun := fun x => x * c.unop
            map_add' := fun x y => add_mul x y c.unop
            map_smul' := fun r x => by simp [smul_eq_mul, mul_assoc] }, ?_⟩
  intro x hx
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hxe : (⟨d • a, hx⟩ : (Ideal.span {a} : Ideal R)) = d • ⟨a, ha⟩ := Subtype.ext rfl
  change (d • a) * c.unop = f ⟨d • a, hx⟩
  rw [hxe, f.map_smul, ← hc']
  simp [smul_eq_mul, mul_assoc]

@[dart_ring_theorem]
theorem T475 : P91.left R → P95.right R := fun h =>
  T475_mirror (R := Rᵐᵒᵖ) ((RingProperty.left_iff_right_op R).mp h)

end DartLean
