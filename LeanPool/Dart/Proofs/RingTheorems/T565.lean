/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P18.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.Frobenius
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Database of Ring Theory logic entry 000565 -/

@[expose] public section

universe u

namespace DartLean

namespace T565Aux

variable {R : Type u} [Ring R] [IsLocalRing R]

/-- **A local quasi-Frobenius ring is Frobenius**: its left socle is isomorphic to `R ⧸ J(R)`.

`1` is a primitive idempotent of a local ring, so `_R R` is an indecomposable injective and its
socle is simple (`isSimpleModule_socle_of_isLocalRing`).  Pick `0 ≠ c ∈ soc(_R R)`.  Then

* `R c = soc(_R R)`, because `R c` is a nonzero submodule of the atom `soc(_R R)`;
* `l(c) = J(R)`: the inclusion `J(R) ⊆ l(c)` is `jacobson_mul_socle_eq_zero`, and conversely
  `R ⧸ l(c) ≅ R c = soc` is simple, so `l(c)` is a *maximal left ideal*, and in a local ring the
  only maximal left ideal is the ideal of nonunits (`eq_nonunitsIdeal_of_isMaximal`), which is
  contained in `J(R)` (`mem_jacobson_of_not_isUnit`).

So `x ↦ x c` induces `R ⧸ J(R) ≅ soc(_R R)`.  This is the local case of Lam, *Lectures on Modules
and Rings*, (16.18) (a commutative — or, as here, local — quasi-Frobenius ring is Frobenius); the
commutative case is `nonempty_socle_linearEquiv_quotient_jacobson_of_comm`, which needs the full
principal-indecomposable decomposition, while over a local ring `1 = 1` is the whole
decomposition. -/
theorem nonempty_socle_linearEquiv_quotient_jacobson_of_isLocalRing
    (hnoeth : IsNoetherianRing R) (inj : Module.Injective R R) :
    Nonempty (↥(Ring.socle R) ≃ₗ[R] R ⧸ Ring.jacobson R) := by
  have hsemi : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hnoeth inj
  have hart : IsArtinianRing R := P19.isArtinianRing_of_isSemiprimaryRing hnoeth
  have hsimple : IsSimpleModule R ↥(Ring.socle R) := isSimpleModule_socle_of_isLocalRing R inj
  have hatom : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp hsimple
  obtain ⟨c, hcmem, hc0⟩ := Submodule.ne_bot_iff _ |>.mp hatom.1
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R c with hf
  -- `range f = R c = soc(_R R)`.
  have hrange : LinearMap.range f = Ring.socle R := by
    have hle : LinearMap.range f ≤ Ring.socle R := by
      rintro _ ⟨x, rfl⟩
      simpa [hf, smul_eq_mul] using (Ring.socle R).smul_mem x hcmem
    rcases hle.lt_or_eq with hlt | heq
    · refine absurd (hatom.2 _ hlt) ?_
      intro hbot
      exact hc0 (by simpa [hf] using (Submodule.eq_bot_iff _ |>.mp hbot c ⟨1, by simp [hf]⟩))
    · exact heq
  -- `ker f` is a maximal left ideal, hence the nonunits, hence `J(R)`.
  have hquot : IsSimpleModule R (R ⧸ LinearMap.ker f) :=
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)).isSimpleModule_iff.mpr hsimple
  have hmax : Ideal.IsMaximal (LinearMap.ker f) :=
    Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp hquot)
  have hker : LinearMap.ker f = Ring.jacobson R := by
    refine le_antisymm ?_ ?_
    · rw [IsLocalRing.eq_nonunitsIdeal_of_isMaximal hmax]
      exact fun x hx => IsLocalRing.mem_jacobson_of_not_isUnit
        (IsLocalRing.mem_nonunitsIdeal.mp hx)
    · exact fun x hx => by simpa [hf, smul_eq_mul] using jacobson_mul_socle_eq_zero hx hcmem
  exact ⟨((LinearEquiv.ofEq _ _ hrange).symm.trans f.quotKerEquivRange.symm).trans
    (Submodule.quotEquivOfEq _ _ hker)⟩

end T565Aux

variable {R : Type u} [Ring R]

open T565Aux in
/-- DART `LOG_000565`: *"ring is local **and** ring is Frobenius `<==>` ring is local **and** ring
is quasi-Frobenius."*  All three properties — `PROP_000023` (local), `PROP_000018` (Frobenius),
`PROP_000019` (quasi-Frobenius) — are symmetric and carry side code `0`, so the statement is
transcribed verbatim.

The "local" conjunct is shared by the two sides, so the content is: **under locality, Frobenius
`↔` quasi-Frobenius**.

* `⟹` is the definition: `P18 R` is `P19 R ∧ Nonempty (↥(socle R) ≃ₗ[R] R ⧸ J(R))`.
* `←` is `nonempty_socle_linearEquiv_quotient_jacobson_of_isLocalRing`: a local quasi-Frobenius
  ring has *simple* left socle (its `1` is a primitive idempotent, so `_R R` is an indecomposable
  injective), and over a local ring the only simple left module is `R ⧸ J(R)` — concretely,
  `x ↦ x c` for `0 ≠ c ∈ soc(_R R)` has image `soc(_R R)` and kernel `J(R)`.

This needs none of the pseudo-Frobenius/Kasch machinery of `T84`/`T85`; it is Lam, *Lectures on
Modules and Rings*, (16.18) specialized to a local ring. -/
@[dart_ring_theorem]
theorem T565 : P23 R ∧ P18 R ↔ P23 R ∧ P19 R := by
  dsimp only [P23, P18, P19, SymmetricRingProperty.coe_apply]
  constructor
  · rintro ⟨hloc, hqf, -⟩
    exact ⟨hloc, hqf⟩
  · rintro ⟨hloc, hnoeth, hinj⟩
    have : IsLocalRing R := hloc
    exact ⟨hloc, ⟨hnoeth, hinj⟩,
      nonempty_socle_linearEquiv_quotient_jacobson_of_isLocalRing hnoeth hinj⟩

end DartLean
