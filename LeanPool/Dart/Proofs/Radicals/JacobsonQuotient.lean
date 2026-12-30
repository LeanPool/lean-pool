/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.Regular.Semiregular
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The Jacobson radical of a surjective image, and the properties it carries

Infrastructure for the `MP4` ("passes to quotient rings") half of the radical-flavoured
properties `P20` (semiprimary), `P24` (semilocal), `P25` (semiperfect), `P28` (primary).

The single fact that drives all of them is:

> if `f : R →+* S` is surjective **and `R ⧸ J(R)` is semisimple**, then
> `J(S) = f(J(R))` (`jacobson_eq_map`) and `S ⧸ J(S)` is again semisimple.

The inclusion `f(J(R)) ≤ J(S)` is free (`map_jacobson_le`, from `Ring.le_comap_jacobson`); the
reverse inclusion is *not* free in general — it is exactly where semisimplicity of `R ⧸ J(R)`
enters: `S ⧸ f(J(R))` is a quotient of the semisimple ring `R ⧸ J(R)`, hence semisimple, hence has
trivial radical, and `Ring.jacobson_le_of_eq_bot` then squeezes `J(S)` inside `f(J(R))`.

Without that hypothesis the conclusion genuinely fails: `R = ℚ[X₀, X₁, …]` has `J(R) = ⊥` but
surjects onto the local ring `ℚ[x]_(x)`, whose radical is not even nil.  That is the counterexample
recorded (as a refutation of `MP4`) in the `Meta.lean` files of `P21`, `P22`, `P97` and `P128`.
-/

@[expose] public section

namespace DartLean



namespace JacobsonQuotient

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S) [RingHomSurjective f]

/-- The image of the Jacobson radical always lands inside the Jacobson radical (no hypothesis on
`R` beyond surjectivity of `f`, which is what makes `Ideal.map f` well behaved). -/
theorem map_jacobson_le : Ideal.map f (Ring.jacobson R) ≤ Ring.jacobson S :=
  Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson f)

theorem comp_mk_mem_ker (a : R) (ha : a ∈ Ring.jacobson R) :
    ((Ideal.Quotient.mk (Ideal.map f (Ring.jacobson R))).comp f) a = 0 := by
  simpa [Ideal.Quotient.eq_zero_iff_mem] using Ideal.mem_map_of_mem f ha

/-- The induced surjection `R ⧸ J(R) ↠ S ⧸ f(J(R))`: the composite `R → S → S ⧸ f(J(R))` kills
`J(R)` by construction. -/
def quotJacobsonMap : R ⧸ Ring.jacobson R →+* S ⧸ Ideal.map f (Ring.jacobson R) :=
  Ideal.Quotient.lift _ _ (comp_mk_mem_ker f)

theorem quotJacobsonMap_surjective : Function.Surjective (quotJacobsonMap f) :=
  Ideal.Quotient.lift_surjective_of_surjective _ (comp_mk_mem_ker f)
    (Ideal.Quotient.mk_surjective.comp RingHomSurjective.is_surjective)

/-- `S ⧸ f(J(R))` is a ring quotient of `R ⧸ J(R)`, so it inherits semisimplicity. -/
theorem isSemisimpleRing_quotient_map [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsSemisimpleRing (S ⧸ Ideal.map f (Ring.jacobson R)) :=
  RingHom.isSemisimpleRing_of_surjective _ (quotJacobsonMap_surjective f)

/-- **The key computation.** If `R ⧸ J(R)` is semisimple then the radical of any surjective image
is exactly the image of the radical. -/
theorem jacobson_eq_map [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    Ring.jacobson S = Ideal.map f (Ring.jacobson R) := by
  refine le_antisymm ?_ (map_jacobson_le f)
  have := isSemisimpleRing_quotient_map f
  exact Ring.jacobson_le_of_eq_bot
    (IsSemisimpleRing.jacobson_eq_bot (S ⧸ Ideal.map f (Ring.jacobson R)))

/-- **Semilocality passes to surjective images** (in its `R ⧸ J(R)` semisimple phrasing). -/
theorem isSemisimpleRing_quotient_jacobson (f : R →+* S) [RingHomSurjective f]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsSemisimpleRing (S ⧸ Ring.jacobson S) := by
  have := isSemisimpleRing_quotient_map f
  exact (Ideal.quotEquivOfEq (jacobson_eq_map f)).symm.isSemisimpleRing

/-- **Semiprimary rings pass to surjective images.** The semisimple half is
`isSemisimpleRing_quotient_jacobson`; for the nilpotent half, `J(S) = f(J(R))` and `Ideal.map f`
commutes with powers along a surjection (`DartLean.Ideal.map_pow_of_surjective`), so
`J(S) ^ n = f(J(R) ^ n) = ⊥`. -/
theorem isSemiprimaryRing (f : R →+* S) [RingHomSurjective f] [IsSemiprimaryRing R] :
    IsSemiprimaryRing S := by
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  refine ⟨isSemisimpleRing_quotient_jacobson f, ⟨n, ?_⟩⟩
  rw [jacobson_eq_map f,
    ← DartLean.Ideal.map_pow_of_surjective f (RingHomSurjective.is_surjective (σ := f)) _ n]
  rw [show (Ring.jacobson R) ^ n = ⊥ by simpa using hn]
  simp

/-- **A nonzero surjective image of a simple ring is simple.** The kernel is a two-sided ideal, so
it is `⊥` or `⊤`; `⊤` would force `1 = 0` downstairs, and `⊥` makes the map bijective. -/
theorem isSimpleRing_of_surjective {A B : Type*} [Ring A] [Ring B] (g : A →+* B)
    (hg : Function.Surjective g) [IsSimpleRing A] [Nontrivial B] : IsSimpleRing B := by
  rcases IsSimpleRing.simple.eq_bot_or_eq_top (TwoSidedIdeal.ker g) with hk | hk
  · have hinj : Function.Injective g := (TwoSidedIdeal.ker_eq_bot g).mp hk
    exact IsSimpleRing.of_ringEquiv (RingEquiv.ofBijective g ⟨hinj, hg⟩) ‹_›
  · exfalso
    have h1 : (1 : A) ∈ TwoSidedIdeal.ker g := hk ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker, map_one] at h1
    exact one_ne_zero h1

/-- **`R ⧸ J(R)` simple passes to surjective images** (given that `S` is nonzero, and that
`R ⧸ J(R)` is semisimple — simplicity of a ring does not imply semisimplicity, but in every
application here the ambient property, e.g. `P28`'s semiprimary half, supplies it).

`S ⧸ J(S)` is a *nonzero* surjective image of the simple ring `R ⧸ J(R)`, hence simple; nonzero
because `J(S) ≠ ⊤` (`Ring.jacobson_lt_top`) once `S` is nontrivial. -/
theorem isSimpleRing_quotient_jacobson (f : R →+* S) [RingHomSurjective f] [Nontrivial S]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] [IsSimpleRing (R ⧸ Ring.jacobson R)] :
    IsSimpleRing (S ⧸ Ring.jacobson S) := by
  have hne : Ideal.map f (Ring.jacobson R) ≠ ⊤ := by
    rw [← jacobson_eq_map f]; exact (Ring.jacobson_lt_top S).ne
  have hmap : Nontrivial (S ⧸ Ideal.map f (Ring.jacobson R)) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsSimpleRing (S ⧸ Ideal.map f (Ring.jacobson R)) :=
    isSimpleRing_of_surjective _ (quotJacobsonMap_surjective f)
  exact IsSimpleRing.of_ringEquiv (Ideal.quotEquivOfEq (jacobson_eq_map f)).symm this

/-- **Nicholson's elementwise semiregularity criterion passes to surjective images**, essentially
by inspection: the witnessing idempotent `e ∈ R x` maps to an idempotent `f e ∈ S (f x)`, and
`f (x * (1 - e)) ∈ f (J(R)) ⊆ J(S)`.  (Contrast the two halves of `P50` taken separately —
neither "`R ⧸ J(R)` von Neumann regular" nor "idempotents lift mod `J(R)`" transfers by such a
direct argument.) -/
theorem isSemiregularRing (f : R →+* S) [RingHomSurjective f] (h : IsSemiregularRing R) :
    IsSemiregularRing S := by
  intro y
  obtain ⟨x, rfl⟩ := RingHomSurjective.is_surjective (σ := f) y
  obtain ⟨e, he, hemem, hsmall⟩ := h x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hemem
  rw [smul_eq_mul] at hc
  refine ⟨f e, he.map f, Submodule.mem_span_singleton.mpr ⟨f c, ?_⟩, ?_⟩
  · rw [smul_eq_mul, ← map_mul, hc]
  · have hmem : f (x * (1 - e)) ∈ Ring.jacobson S := Ring.le_comap_jacobson f hsmall
    have hcalc : f x * (1 - f e) = f (x * (1 - e)) := by rw [map_mul, map_sub, map_one]
    rw [hcalc]
    exact hmem

end JacobsonQuotient

end DartLean
