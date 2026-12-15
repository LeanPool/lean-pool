/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P178.Def

/-! # Database of Ring Theory logic entry 000585 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The mathematical core of `T585`: a **commutative subdirectly irreducible** ring has simple
socle.  The socle is exactly the monolith.

For a commutative ring the two-sided ideals are precisely the left ideals, so the monolith `I`
(the nonzero two-sided ideal contained in every nonzero two-sided ideal) is contained in every
nonzero *left* ideal.  That makes `I` an atom of the left-ideal lattice, and it makes it the
*only* atom: any atom `q` satisfies `I ≤ q`, and `I ≠ ⊥` then forces `q = I`.  Since
`Soc(R) = sSup {atoms}` (`socle_eq_sSup_atoms`), we get `Soc(R) = I`, an atom, i.e. a simple
module. -/
theorem isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible
    (hcomm : IsMulCommutative R)
    (hsdi : ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ J : TwoSidedIdeal R, J ≠ ⊥ → I ≤ J) :
    IsSimpleModule R (Ring.socle R) := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨I, hI, hmin⟩ := hsdi
  have hinj : Function.Injective (TwoSidedIdeal.asIdeal (R := R)) := fun a b h =>
    TwoSidedIdeal.orderIsoIsTwoSided.injective (Subtype.ext h)
  have hIne : I.asIdeal ≠ ⊥ := fun hc => hI (hinj (by rw [hc, TwoSidedIdeal.bot_asIdeal]))
  -- The monolith is contained in every nonzero *left* ideal (commutativity).
  have key : ∀ K : Ideal R, K ≠ ⊥ → I.asIdeal ≤ K := by
    intro K hK
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hKne : K.toTwoSided ≠ ⊥ := by
      intro hc
      have hx : x ∈ K.toTwoSided := Ideal.mem_toTwoSided.mpr hxK
      rw [hc, TwoSidedIdeal.mem_bot] at hx
      exact hx0 hx
    intro y hy
    exact Ideal.mem_toTwoSided.mp (hmin _ hKne (TwoSidedIdeal.mem_asIdeal.mp hy))
  have hatom : IsAtom I.asIdeal := by
    refine ⟨hIne, fun K hK => ?_⟩
    by_contra hKne
    exact absurd (key K hKne) (not_le_of_gt hK)
  have hsocle : Ring.socle R = I.asIdeal := by
    rw [socle_eq_sSup_atoms]
    refine le_antisymm (sSup_le ?_) (le_sSup hatom)
    intro q hq
    rcases eq_or_lt_of_le (key q hq.1) with h | h
    · exact h.ge
    · exact absurd (hq.2 _ h) hIne
  rw [isSimpleModule_iff_isAtom, hsocle]
  exact hatom

/-- DART `LOG_000585`: "ring is commutative AND ring is subdirectly irreducible AND ring is
Artinian on the left or right ===> ring is simple socle on the left and right".

Sidedness: `P63` (Artinian) carries DART side code `4` ("on the left or right"), formalized as
`P63.left R ∨ P63.right R`; `P98` (simple socle) carries side code `1` ("on the left and right"),
formalized as `P98.left R ∧ P98.right R`.  `P1` and `P178` are symmetric.

**The Artinian hypothesis is not needed.**  As the core lemma above shows, commutativity plus
subdirect irreducibility already force `Soc(R)` to be the monolith, hence simple; DART's rule is
true but its third hypothesis is redundant.  (This is not an error in DART, just a weaker rule
than what holds.)

The right-hand conclusion `P98.right R = IsSimpleModule Rᵐᵒᵖ (socle Rᵐᵒᵖ)` is obtained by applying
the same core lemma to `Rᵐᵒᵖ`, which is again commutative and subdirectly irreducible (`P178` is a
`SymmetricRingProperty`). -/
@[dart_ring_theorem]
theorem T585 : P1 R ∧ P178 R ∧ (P63.left R ∨ P63.right R) → P98.left R ∧ P98.right R := by
  dsimp [P1, P178, P63, P98, RingProperty.left, RingProperty.right]
  rintro ⟨hcomm, hsdi, -⟩
  refine ⟨isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible hcomm hsdi,
    isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible ?_ (P178.symmetric hsdi)⟩
  have := hcomm
  infer_instance

end DartLean
