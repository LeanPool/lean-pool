/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P70.Def
public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! ## Sandomierski's theorem: hereditary + finite uniform dimension ⟹ noetherian

DART's `LOG_000274`, cited to **T. Y. Lam, *Lectures on Modules and Rings* (GTM 189),
Theorem (7.58), p. 266** (`CITE_000066`, location "p 266"), where the result is credited to
**F. L. Sandomierski**:

> *Let `R` be a right hereditary ring.  Then `R` is right noetherian if (and only if)
> `u.dim R_R < ∞`.*

Lam's proof (pp. 266–267) is four steps, reproduced below on the left:

* **(7.7)** a (semi)hereditary ring is nonsingular — `isLeftNonsingular_of_forall_projective`
  (`DartLean/Slop/Annihilators/Singular.lean`);
* **(7.59)** `u.dim M < ∞` ⟹ every submodule of `M` is essentially f.g. —
  `exists_fg_isEssentialIn` (`DartLean/Slop/Injectivity/Essential.lean`), which rests on the new
  `iSupIndep_nat_of_disjoint_sup_range`;
* **(7.61)** over a nonsingular ring a functional killing an essential submodule is zero —
  `eq_zero_of_isEssential_le_ker` (`DartLean/Slop/Annihilators/Singular.lean`);
* **(7.60)** over a nonsingular ring a projective, essentially f.g. module is f.g. —
  `module_finite_of_projective_of_isEssential_fg` (`DartLean/Slop/Annihilators/Singular.lean`).

Only the assembly is left here; all four steps are stated for general modules and are reusable.
-/

@[expose] public section

namespace DartLean



variable {R : Type*} [Ring R]

/-- DART's `LOG_000274`: "ring is finite uniform dimension on the right AND ring is hereditary
on the right ===> ring is Noetherian on the right".

All three properties (`P85` finite uniform dimension, `P70` hereditary, `P64` Noetherian) are
plain (non-symmetric) `RingProperty`s; DART's side code `3` ("on the right") on all three is this
repo's `.right` directly (`.right := toPred Rᵐᵒᵖ`; see the corrected note in `T417`'s docstring),
so the statement is `P85.right R ∧ P70.right R → P64.right R`, proved below as `T274` from the
left-handed core `T274_mirror`.

This is **Sandomierski's theorem**, Lam, *Lectures on Modules and Rings* (GTM 189), Thm (7.58),
p. 266 — exactly DART's `CITE_000066`.  DART states the rule correctly: no extra hypothesis is
needed.  Assembling Lam's four steps: hereditary makes `R` left nonsingular (7.7); finite uniform
dimension makes every left ideal essentially f.g. (7.59); hereditary makes every left ideal
projective, so (7.60) — via (7.61) — upgrades "essentially f.g." to "f.g."; hence every left
ideal is finitely generated. -/
theorem T274_mirror : P85.left R ∧ P70.left R → P64.left R := by
  rintro ⟨hdim, hher⟩
  change IsNoetherianRing R
  replace hdim : ¬ ∃ f : ℕ → Submodule R R, (∀ n, f n ≠ ⊥) ∧ iSupIndep f := hdim
  replace hher : ∀ I : Ideal R, Module.Projective R I := hher
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_forall_projective hher
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨N, hNfg, hNess⟩ := exists_fg_isEssentialIn hdim I
  have : Module.Projective R I := hher I
  have hNfg' : (N.comap I.subtype).FG := by
    refine Submodule.fg_of_fg_map_injective I.subtype Subtype.val_injective ?_
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hNess.le]
  have : Module.Finite R I :=
    module_finite_of_projective_of_isEssential_fg hns hNfg' hNess.isEssential_comap_subtype
  exact Module.Finite.iff_fg.mp this

@[dart_ring_theorem]
theorem T274 : P85.right R ∧ P70.right R → P64.right R := T274_mirror (R := Rᵐᵒᵖ)

end DartLean
