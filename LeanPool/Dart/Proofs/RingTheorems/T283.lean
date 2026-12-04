/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P88.Def
public import LeanPool.Dart.Proofs.RingProperties.P122.Def

/-! # Database of Ring Theory logic entry 000283 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Every nonzero principal ideal of a commutative ring is divisorial in the sense of
`DartLean.IsDivisorialIdeal`: for `I = (c)` with `c ≠ 0`, instantiate the defining condition at
`a = 1`, `b = c`. The hypothesis `∀ i ∈ I, c ∣ 1 * i` is just `Ideal.mem_span_singleton`, and the
conclusion `c ∣ x * 1` says `x ∈ (c)`. (Being a domain is not needed, only `c ≠ 0`.) -/
theorem isDivisorialIdeal_of_isPrincipal {R : Type*} [CommRing R] (I : Ideal R)
    (hI : I.IsPrincipal) (hne : I ≠ ⊥) : IsDivisorialIdeal I := by
  obtain ⟨c, rfl⟩ := hI
  have hc : c ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  intro x hx
  have hdvd : c ∣ x * 1 := by
    refine hx 1 c hc fun i hi ↦ ?_
    rw [one_mul]
    exact Ideal.mem_span_singleton.mp hi
  rw [mul_one] at hdvd
  exact Ideal.mem_span_singleton.mpr hdvd

/-- DART `LOG_000283`: "ring is Mori domain ===> ring is ACC principal on the left AND ring is
commutative AND ring is domain".

`P122` (Mori domain) is `SymmetricRingProperty.ofCommRingProperty` applied to
`IsDomain R ∧ WellFoundedGT {I // I ≠ ⊥ ∧ IsDivisorialIdeal I}`, so commutativity (`P1`) and
domainhood (`P8`) are literally two of its components. The only content is
`ACC on nonzero divisorial ideals ⟹ ACC on principal ideals`, which holds because every nonzero
principal ideal is divisorial (`isDivisorialIdeal_of_isPrincipal`); the extra element `⊥` of
`{I // I.IsPrincipal}` is harmless since it is the least ideal, so it can occur at most once at
the bottom of an ascending chain. Formally this is an `Acc`-induction along the well-founded `>`
of the divisorial subtype rather than a `RelEmbedding`, precisely because `⊥` has no image.

DART gives `PROP_000088` side code 2 ("on the left"), transcribed as `P88.left R`. Since `P122`
forces `R` commutative the right-handed form `P88.right R` follows at once from
`RingProperty.right_of_isMulCommutative`, so the choice of side is immaterial here. -/
@[dart_ring_theorem]
theorem T283 : P122 R → P88.left R ∧ P1 R ∧ P8 R := by
  dsimp [P122, P88, P1, P8, RingProperty.left]
  rintro ⟨hcomm, hdom, hwf⟩
  refine ⟨?_, hcomm, hdom⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hprin : ∀ I : Ideal R, I.IsPrincipal → I ≠ ⊥ → IsDivisorialIdeal I :=
    fun I hI hne ↦ isDivisorialIdeal_of_isPrincipal I hI hne
  -- Every *nonzero* principal ideal is accessible, by induction on the divisorial subtype.
  have key : ∀ x : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}, ∀ hp : x.val.IsPrincipal,
      Acc (· > ·) (⟨x.val, hp⟩ : {I : Ideal R // I.IsPrincipal}) := by
    intro x
    induction (wellFounded_gt (α := {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}).apply x) with
    | intro y _ ih =>
      intro hp
      refine Acc.intro _ ?_
      rintro ⟨z, hz⟩ hlt
      have hlt' : y.val < z := hlt
      have hzne : z ≠ ⊥ := fun h ↦ y.property.1 (le_bot_iff.mp (h ▸ hlt'.le))
      exact ih ⟨z, hzne, hprin z hz hzne⟩ hlt' hz
  refine WellFounded.intro fun x ↦ ?_
  obtain ⟨I, hI⟩ := x
  by_cases hbot : I = ⊥
  · subst hbot
    refine Acc.intro _ ?_
    rintro ⟨z, hz⟩ hlt
    have hlt' : (⊥ : Ideal R) < z := hlt
    exact key ⟨z, hlt'.ne', hprin z hz hlt'.ne'⟩ hz
  · exact key ⟨I, hbot, hprin I hI hbot⟩ hI

end DartLean
