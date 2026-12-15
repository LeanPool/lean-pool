/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def

/-! # Database of Ring Theory logic entry 000572 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000572`: "ring is simple AND ring is not semisimple ===> ring is not nonzero socle
on the left".

Note the shape: DART's second hypothesis is `lacks PROP_000005` and the conclusion is
`lacks PROP_000100`, so this is `P3 R ∧ ¬ P5 R → ¬ P100.left R`. `P100` is a plain
`RingProperty` and DART states this instance on the **left**, which coincides with this repo's
left-handed convention, so no flip occurs; the right-handed instance follows generically at any
call site by instantiating at `Rᵐᵒᵖ` (`P3`/`P5` are symmetric).

Real content, contrapositive form: for a simple ring, a nonzero socle forces semisimplicity.

* `soc(R)` is a **two-sided** ideal. It is a left ideal by construction; for closure under right
  multiplication, `y ↦ y * r` is a map of *left* modules, so `soc(R) * r` is a homomorphic image
  of the semisimple module `soc(R)` (`IsSemisimpleModule.of_surjective` applied to
  `LinearMap.submoduleMap`), hence semisimple, hence contained in the socle by
  `le_socle_of_isSemisimpleModule` (the socle is the largest semisimple left ideal).
* Since `R` is simple and `soc(R) ≠ 0`, the two-sided ideal `soc(R)` contains `1`
  (`IsSimpleRing.one_mem_of_ne_zero_mem`), i.e. `soc(R) = ⊤`.
* `soc(R)` is semisimple as a module (`isSemisimpleModule_socle`), so `R` itself is a semisimple
  module over itself, i.e. `IsSemisimpleRing R` — contradicting the second hypothesis.

The zero-ring edge that breaks `T156` is harmless here: `IsSimpleRing` already forces
`Nontrivial R`, and the statement is a negation anyway. -/
@[dart_ring_theorem]
theorem T572 : P3 R ∧ ¬ P5 R → ¬ P100.left R := by
  dsimp [P3, P5, P100]
  rintro ⟨hsimple, hns⟩ hsoc
  -- The socle is closed under right multiplication.
  have hright : ∀ x ∈ Ring.socle R, ∀ r : R, x * r ∈ Ring.socle R := by
    intro x hx r
    let f : R →ₗ[R] R :=
      { toFun := fun y => y * r
        map_add' := fun a b => add_mul a b r
        map_smul' := fun a b => mul_assoc a b r }
    have hs : IsSemisimpleModule R (Submodule.map f (Ring.socle R)) :=
      IsSemisimpleModule.of_surjective (f.submoduleMap (Ring.socle R))
        (f.submoduleMap_surjective (Ring.socle R))
    exact le_socle_of_isSemisimpleModule (Submodule.map f (Ring.socle R)) ⟨x, hx, rfl⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hsoc
  -- ... so it is a two-sided ideal, and a nonzero one, hence all of `R` by simplicity.
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' (Ring.socle R)
    (Submodule.zero_mem _) (fun ha hb => Submodule.add_mem _ ha hb)
    (fun ha => Submodule.neg_mem _ ha)
    (fun {a _} hb => Ideal.mul_mem_left _ a hb)
    (fun {_ b} ha => hright _ ha b)
  have h1 : (1 : R) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hx0 (by simpa [J] using hx)
  have htop : Ring.socle R = ⊤ := Ideal.eq_top_iff_one _ |>.mpr (by simpa [J] using h1)
  -- A ring whose socle is everything is semisimple.
  have hsoc' := isSemisimpleModule_socle R
  rw [htop] at hsoc'
  exact hns (IsSemisimpleModule.congr (Submodule.topEquiv (R := R) (M := R)).symm)

end DartLean
