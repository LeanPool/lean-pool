/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.Injectivity.PInjective
public import LeanPool.Dart.Proofs.RingProperties.P107.Def
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # Simple-injective rings

DART's `PROP_000107` — Harada's *simple-injective* rings, in the form used by Nicholson and
Yousif, *On perfect simple-injective rings*, Proc. Amer. Math. Soc. **125** (1997),
  979–985 (p. 980): *"every
`R`-homomorphism with simple image from a right ideal of `R` to `R` is given by left
multiplication by an element of `R`"*.  Mirrored to this repo's left-handed convention,
  `P107` is
about maps out of *left* ideals, given by *right* multiplication.

This file supplies the elementary layer that was missing:

* `P80_left_iff` — self-injectivity is Baer's criterion, i.e. `P107` with the
    simplicity side
  condition deleted (Mathlib's `Module.Baer` is literally `IdealHomExtension.Extends`
    quantified
  over all ideals, so the two DART properties differ by exactly that side condition);
* `extends_iff_eq_mulRight` — `Extends f` in Harada's own "given by multiplication"
  phrasing;
* `P107_left_of_P80_left` — self-injective ⟹ simple-injective.  This is the *converse*
    half of
  Nicholson–Yousif Proposition 2, p. 981, whose forward half is DART's `LOG_000463`
    (`T463`);
  note that it needs no chain condition at all.  DART derives it from `LOG_000091` +
  `LOG_000159` (self-injective ⟹ FI-injective ⟹ simple-injective), so it is not a missing
    rule;
* `extends_of_isSimpleModule` — a simple-injective ring is **mininjective**: maps out of a
  *simple* left ideal always extend, because their image is `0` or simple;
* `P107_left_of_socle_eq_bot` — Example 1 of the same paper: a ring with zero socle is
  simple-injective vacuously.  Together with `ℤ` (zero socle, not P-injective) this shows
    that
  simple-injectivity does **not** imply principal injectivity, so `P107` and `P95` are
    genuinely
  incomparable and no `P95` lemma can be reused for `P107` for free.
-/

@[expose] public section

namespace DartLean

universe u



variable {R : Type u} [Ring R]

/-! ### Baer's criterion, in `IdealHomExtension` form -/

/-- **`P80` is `P107` without the simplicity side condition.**  Mathlib's `Module.Baer
    R R` and
`∀ I f, IdealHomExtension.Extends f` are the same statement, and Baer's criterion
    identifies it
with left self-injectivity. -/
theorem P80_left_iff (R : Type u) [Ring R] :
    P80.left R ↔ ∀ (I : Ideal R) (f : I →ₗ[R] R), IdealHomExtension.Extends f :=
  ⟨fun h I f => Module.Baer.of_injective h I f, fun h => Module.Baer.injective fun I f =>
    h I f⟩

/-- Harada's phrasing of `Extends`: `f` extends to `R` iff it is given by multiplication
  by a
single ring element (on the right, this repo being left-handed).  This is `eq_mulRight_one`
packaged for the `P107`/`P80` statements. -/
theorem extends_iff_eq_mulRight {I : Ideal R} (f : I →ₗ[R] R) :
    IdealHomExtension.Extends f ↔ ∃ c : R, ∀ (x : R) (hx : x ∈ I), f ⟨x, hx⟩ = x * c := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g 1, fun x hx => ?_⟩
    rw [← hg x hx, eq_mulRight_one g]
    simp
  · rintro ⟨c, hc⟩
    exact ⟨LinearMap.mulRight R c, fun x hx => by simpa using (hc x hx).symm⟩

/-- `P107` spelled out elementwise, as Harada states it. -/
theorem P107_left_iff (R : Type u) [Ring R] :
    P107.left R ↔ ∀ (I : Ideal R) (f : I →ₗ[R] R), IsSimpleModule R (LinearMap.range f) →
      ∃ c : R, ∀ (x : R) (hx : x ∈ I), f ⟨x, hx⟩ = x * c :=
  forall_congr' fun _ => forall_congr' fun f =>
    imp_congr_right fun _ => extends_iff_eq_mulRight f

/-! ### Self-injective ⟹ simple-injective -/

/-- **The converse half of Nicholson–Yousif, Proposition 2, p. 981**: a self-injective
  ring is
simple-injective.  Unlike DART's `LOG_000463` (the forward half), this needs no
    hypothesis on the
ring whatsoever — it is just Baer's criterion forgetting the simplicity side condition. -/
theorem P107_left_of_P80_left (h : P80.left R) : P107.left R :=
  fun I f _ => (P80_left_iff R).mp h I f

/-! ### Simple-injective ⟹ mininjective -/

/-- **A simple-injective ring is mininjective**: every `R`-linear map out of a *simple*
    left ideal
extends to `R`.

The image of a simple module is `0` or simple: if `f = 0` the zero map extends it, and
    otherwise
`ker f ≠ ⊤` forces `ker f = ⊥`, so `range f ≃ K` is simple and `P107` applies. -/
theorem extends_of_isSimpleModule (h : P107.left R) {K : Ideal R} (hK : IsSimpleModule R K)
    (f : K →ₗ[R] R) : IdealHomExtension.Extends f := by
  rcases hK.eq_bot_or_eq_top (LinearMap.ker f) with hker | hker
  · refine h K f ?_
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
    have : IsSimpleModule R K := hK
    exact IsSimpleModule.congr (LinearEquiv.ofInjective f hinj).symm
  · refine ⟨0, fun x hx => ?_⟩
    have : (⟨x, hx⟩ : K) ∈ LinearMap.ker f := by rw [hker]; trivial
    simpa using (LinearMap.mem_ker.mp this).symm

/-! ### Rings with zero socle -/

/-- **Nicholson–Yousif, Example 1, p. 984**: a ring with zero socle is simple-injective,
    vacuously
— it has no simple left ideal at all, so no map out of a left ideal can have simple image.

(`ℤ` is such a ring, and is not principally injective, so `P107` does not imply `P95`.
    This is
also DART's `LOG_000575`, "not nonzero socle on the right ⟹ simple-injective on the
  right".) -/
theorem P107_left_of_socle_eq_bot (h : Ring.socle R = ⊥) : P107.left R := by
  intro I f hsimple
  have hle : LinearMap.range f ≤ Ring.socle R := TauCeti.le_socle hsimple
  rw [h, le_bot_iff] at hle
  have : Nontrivial (LinearMap.range f) := IsSimpleModule.nontrivial R _
  exact absurd hle ((LinearMap.range f).nontrivial_iff_ne_bot.mp this)

end DartLean
