/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P177.Def
public import LeanPool.Dart.Proofs.RingTheorems.T552
public import LeanPool.Dart.Proofs.RingTheorems.T555
public import LeanPool.Dart.Proofs.Injectivity.UtumiAnnihilatorSplitting

/-! # Database of Ring Theory logic entry 000553 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **The `P80.left` disjunct of `T553`.**

If `R` is *left* self-injective and (left, in this repo's convention) semi-Artinian, then
`R ⧸ J(R)` is Artinian — indeed semisimple.

With `S := R ⧸ J(R)`: `S` is semi-Artinian (`p177_quotient`), semiprime
(`DartLean.Goldie.semiprime_of_jacobson_eq_bot`), has essential socle (`T552`), is von Neumann
    regular
(`isVonNeumannRegular_quotient_jacobson_of_injective`, Utumi) and **left CS**
(`isCSRing_quotient_jacobson_of_injective`, Utumi).  `socle_eq_top_of_isCSRing_of_semiArtinian`
(`DartLean/Slop/Injectivity/UtumiAnnihilatorSplitting.lean`) then forces `soc S = ⊤`.

Note what this branch does *not* need.  Baer's criterion for a **left** self-injective ring
extends maps out of *left* ideals and therefore produces only **right** multipliers
`g k * q = [k ∈ T] * g k`, while the crux `socle_eq_top_of_natInterpolation` used by the
`P80.right` branch genuinely needs the left-handed form; four earlier passes tried to bridge that
gap through Utumi's join theorem (Trans. AMS **118** (1965) Thm 6.4), which for a merely *left*
continuous regular ring is not known to be available at all.  No interpolator is needed here:
`socle_eq_top_of_isCSRing_of_semiArtinian` gets `soc S = ⊤` straight out of the CS condition, by
exhibiting a strictly intermediate left ideal in `soc S + S e` for every idempotent `e ∉ soc S`.
It is strictly stronger than the literature statement DART cites for this rule (Clark–Smith,
Proc. Edinburgh Math. Soc. **39** (1996) 263–270, Lemma 1(2), which assumes self-injectivity
rather than CS and routes through the Chase–Faith structure theorem). -/
theorem isArtinianRing_quotient_jacobson_of_semiArtinian_of_injective
    (hsemiart : P177.left R) (hinj : Module.Injective R R) :
    IsArtinianRing (R ⧸ Ring.jacobson R) := by
  have hsaS : P177.left (R ⧸ Ring.jacobson R) := p177_quotient _ hsemiart
  have hsemiprime : ∀ a : R ⧸ Ring.jacobson R, (∀ r, a * r * a = 0) → a = 0 :=
    DartLean.Goldie.semiprime_of_jacobson_eq_bot (Ring.jacobson_quotient_jacobson R)
  have hess : ∀ K : Ideal (R ⧸ Ring.jacobson R), K ≠ ⊥ →
      Ring.socle (R ⧸ Ring.jacobson R) ⊓ K ≠ ⊥ := T552_mirror hsaS
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_jacobson_of_injective hinj
  have htop : Ring.socle (R ⧸ Ring.jacobson R) = ⊤ :=
    socle_eq_top_of_isCSRing_of_semiArtinian hreg hsemiprime
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
      (isCSRing_quotient_jacobson_of_injective hinj) hsaS hess
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    (socle_eq_top_iff_isSemisimpleRing _).mp htop
  infer_instance

/-- **The `P80.right` disjunct of `T553`.**

If `R` is (left, in this repo's convention) semi-Artinian and *right* self-injective
(`Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`), then `R ⧸ J(R)` is Artinian — indeed semisimple.

With `S := R ⧸ J(R)`: `S` is semi-Artinian (`p177_quotient`), semiprime
(`DartLean.Goldie.semiprime_of_jacobson_eq_bot`), has essential socle (`T552`) and is von Neumann
    regular by
Utumi (`isVonNeumannRegular_quotient_jacobson_of_injective_op`).  `J(R)` is nil
(`isNilpotent_of_mem_jacobson_of_semiArtinian`), so countable orthogonal families of idempotents
of `S` lift to `R`, where Baer's criterion for `Rᵐᵒᵖ` interpolates them
(`hasNatInterpolation_quotient_of_injective_op`).  `socle_eq_top_of_natInterpolation`
(`DartLean/Slop/Injectivity/SelfInjectiveSocle.lean`) then forces `soc S = ⊤`. -/
theorem isArtinianRing_quotient_jacobson_of_semiArtinian_of_injective_op
    (hsemiart : P177.left R) (hinj : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ) :
    IsArtinianRing (R ⧸ Ring.jacobson R) := by
  have hsaS : P177.left (R ⧸ Ring.jacobson R) := p177_quotient _ hsemiart
  have hsemiprime : ∀ a : R ⧸ Ring.jacobson R, (∀ r, a * r * a = 0) → a = 0 :=
    DartLean.Goldie.semiprime_of_jacobson_eq_bot (Ring.jacobson_quotient_jacobson R)
  have hess : ∀ K : Ideal (R ⧸ Ring.jacobson R), K ≠ ⊥ →
      Ring.socle (R ⧸ Ring.jacobson R) ⊓ K ≠ ⊥ := T552_mirror hsaS
  have hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := fun _ hx =>
    isNilpotent_of_mem_jacobson_of_semiArtinian hsemiart hx
  have htop : Ring.socle (R ⧸ Ring.jacobson R) = ⊤ :=
    socle_eq_top_of_natInterpolation
      (isVonNeumannRegular_quotient_jacobson_of_injective_op hinj) hsemiprime hsaS hess
      (hasNatInterpolation_quotient_of_injective_op hinj hnil)
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    (socle_eq_top_iff_isSemisimpleRing _).mp htop
  infer_instance

/-- DART `LOG_000553`: *"ring is semi-Artinian on the right AND ring is self-injective on the left
or right `===>` ring is perfect on the left."*

**Handedness (mixed-side rule).** The three DART side codes are all different: `PROP_000177`
(semi-Artinian) has side `3` ("on the right"), `PROP_000080` (self-injective) side `4` ("on the
left or right"), `PROP_000082` (perfect) side `2` ("on the left"). `.right := toPred Rᵐᵒᵖ`
mechanically, so side `3` is `.right` directly, side `2` is `.left` directly, and side `4` is
`.left ∨ .right` (unaffected by mirroring, since swapping `.left`/`.right` throughout just swaps
the disjuncts) — see the corrected note in `T417`'s docstring. The faithful transcription is

```
P177.right R ∧ (P80.left R ∨ P80.right R) → P82.left R
```

proved below as `T553`, from the mirror `T553_mirror : P177.left R ∧ (P80.left R ∨ P80.right
    R) →
P82.right R` — which is *exactly the converse shape of* `T551_mirror : P82.right R → P177.left
    R`.
The `P82.right` spelling in `T553_mirror` also matters mathematically and not just cosmetically —
see `T551`'s docstring: `P82`'s T-nilpotence conjunct `P97` is stated for index-order products,
and it is `P82.right` that supplies the reverse-order T-nilpotence the socle arguments need.

**Status: both disjuncts are proved.**  `P82.right` is
the conjunction "semilocal" ∧ "`J(R)` T-nilpotent", and

* the **T-nilpotence** conjunct needs no self-injectivity at all: it is exactly `T555_mirror`
  (`P177.left R → P97.right R`), i.e. `exists_reverse_prod_eq_zero_of_semiArtinian`;
* the **semilocal** conjunct `IsArtinianRing (Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ))` is `P24.right R`, and `P24` is a
  `SymmetricRingProperty`, so it is equivalent to `IsArtinianRing (R ⧸ J(R))`.  That is where the
  self-injectivity has to be used.

Under `P80.right R` (`Rᵐᵒᵖ` self-injective, i.e. `R` right self-injective) the semilocal conjunct
is proved outright: with `S := R ⧸ J(R)`,

* `S` is semi-Artinian (`p177_quotient`), semiprime
    (`DartLean.Goldie.semiprime_of_jacobson_eq_bot`), has
  essential socle (`T552_mirror`) and is von Neumann regular
  (`isVonNeumannRegular_quotient_jacobson_of_injective_op`, Utumi);
* `J(R)` is nil (`isNilpotent_of_mem_jacobson_of_semiArtinian`), so countable orthogonal families
  of idempotents of `S` lift to `R`, where Baer's criterion for `Rᵐᵒᵖ` interpolates them
  (`hasNatInterpolation_quotient_of_injective_op`);
* `socle_eq_top_of_natInterpolation` then forces `soc S = ⊤`, i.e. `S` semisimple, hence Artinian.

Self-injectivity is genuinely needed there: a semi-Artinian von Neumann regular ring need *not*
be semisimple (the eventually-constant sequences in `∏_ℕ k`), so what is missing without it is
exactly the finiteness that self-injectivity buys.

Under `P80.left R` the same conclusion is
`isArtinianRing_quotient_jacobson_of_semiArtinian_of_injective`.  There Baer's criterion is *not*
usable (left self-injectivity yields right multipliers, the crux needs left ones), and Utumi's
join theorem is not available one-sidedly; instead `S = R ⧸ J(R)` is left CS by Utumi, and
`socle_eq_top_of_isCSRing_of_semiArtinian` gets `soc S = ⊤` directly out of that. -/
theorem T553_mirror : P177.left R ∧ (P80.left R ∨ P80.right R) → P82.right R := by
  rintro ⟨hsemiart, hinj⟩
  refine ⟨?_, T555_mirror hsemiart⟩
  -- The semilocal conjunct.  `P24` is symmetric, so this is `IsArtinianRing (R ⧸ J(R))`.
  refine (SymmetricRingProperty.symmetric_iff R P24).mp ?_
  change IsArtinianRing (R ⧸ Ring.jacobson R)
  rcases hinj with hleft | hright
  · exact isArtinianRing_quotient_jacobson_of_semiArtinian_of_injective hsemiart hleft
  · exact isArtinianRing_quotient_jacobson_of_semiArtinian_of_injective_op hsemiart hright

/-- DART `LOG_000553` transcribed literally: semi-Artinian **on the right** and self-injective on
the left or right implies perfect **on the left**. -/
@[dart_ring_theorem]
theorem T553 : P177.right R ∧ (P80.left R ∨ P80.right R) → P82.left R := fun ⟨hsemiart, hinj⟩
    =>
  (RingProperty.left_iff_right_op R).mpr
    (T553_mirror (R := Rᵐᵒᵖ) ⟨hsemiart, hinj.symm.imp id (RingProperty.left_iff_right_op R).mp⟩)

end DartLean
