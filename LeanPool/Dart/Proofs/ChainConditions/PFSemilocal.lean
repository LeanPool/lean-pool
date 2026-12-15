/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.OrthogonalFinite
public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents
public import LeanPool.Dart.Proofs.Modules.FinitelyCogenerated
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # Semilocal rings, orthogonal finiteness and the socle

Shared groundwork for the pseudo-Frobenius characterisations `T86` (`LOG_000086`) and `T87`
(`LOG_000087`).  Nothing here mentions injectivity; the two facts proved are

* **semilocal ⟹ orthogonally finite**: if `R ⧸ J(R)` is Artinian then `R` carries no infinite
  family of nonzero orthogonal idempotents (`orthogonallyFinite_of_isArtinianRing_quotient`);
* **finite uniform dimension ⟹ finitely generated socle** (`fg_socle_of_hasFiniteUniformDimension`),
  the half of Anderson–Fuller 10.7 that does not need finite cogeneration.

Together with `DartLean.hasFiniteUniformDimension_of_orthogonallyFinite`
(`DartLean/Slop/Injectivity/OrthogonalFinite.lean`) they give the chain

> left self-injective `+` semilocal `⟹` finite left uniform dimension `⟹` `Soc(_R R)` f.g.,

which is the missing input of the `←` direction of `LOG_000086`.
-/

@[expose] public section

universe u v

namespace DartLean



variable {R : Type u} [Ring R]

/-! ## Semilocal rings are orthogonally finite -/

/-- A ring with Artinian radical quotient has **no infinite family of nonzero orthogonal
idempotents**.

Idempotents of `R` stay idempotent and stay *nonzero* in `R ⧸ J(R)`
(`eq_zero_of_isIdempotentElem_of_mem_jacobson`), and `R ⧸ J(R)` is semisimple, hence Noetherian,
hence of finite uniform dimension — which forbids infinite orthogonal families
(`orthogonallyFinite_of_no_infinite_iSupIndep`). -/
theorem orthogonallyFinite_of_isArtinianRing_quotient
    (hart : IsArtinianRing (R ⧸ Ring.jacobson R)) :
    ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
  rintro ⟨f, hf, hf0⟩
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr hart
  have _ := hss
  have hwf : WellFoundedGT (Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R)) :=
    inferInstance
  refine orthogonallyFinite_of_no_infinite_iSupIndep
    (hasFiniteUniformDimension_of_wellFoundedGT hwf)
    ⟨fun n => Ideal.Quotient.mk (Ring.jacobson R) (f n),
      hf.map (Ideal.Quotient.mk (Ring.jacobson R)), fun n hn => hf0 n ?_⟩
  exact eq_zero_of_isIdempotentElem_of_mem_jacobson (hf.idem n)
    (Ideal.Quotient.eq_zero_iff_mem.mp hn)

/-! ## Finite uniform dimension bounds the socle -/

/-- **A module of finite uniform dimension has a finitely generated socle**, here in the shape
needed for rings: if `_R R` has finite uniform dimension then `Soc(_R R)` is finitely generated.

`socle R` is semisimple, so it is an internal direct sum of a family `s` of simple submodules
(`IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top`).  Pushing that family forward along
the injective map `(socle R).subtype` (`LinearMap.iSupIndep_map`) turns an infinite subfamily into
an infinite independent family of nonzero left ideals of `R`, which finite uniform dimension
forbids.  So `s` is finite and `socle R` is a finite supremum of cyclic submodules.

This is the converse of `fg_socle_of_P103`'s hypothesis: Anderson–Fuller, *Rings and Categories
of Modules*, 10.7, needs only *some* finiteness of the independent families. -/
theorem fg_socle_of_hasFiniteUniformDimension (h : HasFiniteUniformDimension R R) :
    (Ring.socle R).FG := by
  classical
  obtain ⟨s, hind, hsup, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R ↥(Ring.socle R)
  have hfin : s.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    set ε : ℕ ↪ s := hinf.natEmbedding with hε
    set g : ℕ → Submodule R ↥(Ring.socle R) := fun n => ((ε n : s) : Submodule R ↥(Ring.socle R))
      with hg
    rw [sSupIndep_iff] at hind
    have hgind : iSupIndep g := hind.comp (fun a b hab => ε.injective hab)
    have hne : ∀ n, Submodule.map (Ring.socle R).subtype (g n) ≠ ⊥ := by
      intro n hbot
      have hsimp : IsSimpleModule R (g n) := hsimple _ (ε n).property
      have hnt : Nontrivial (g n) := IsSimpleModule.nontrivial R _
      obtain ⟨y, hy⟩ := exists_ne (0 : (g n))
      have hmem : ((y : ↥(Ring.socle R)) : R) ∈ Submodule.map (Ring.socle R).subtype (g n) :=
        ⟨(y : ↥(Ring.socle R)), y.property, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hy (Subtype.ext (Subtype.ext hmem))
    exact h ⟨fun n => Submodule.map (Ring.socle R).subtype (g n), hne,
      LinearMap.iSupIndep_map _ (Submodule.injective_subtype _) hgind⟩
  have : Module.Finite R ↥(Ring.socle R) := by
    refine Module.finite_def.mpr ?_
    rw [← hsup, sSup_eq_iSup']
    have : Finite s := hfin
    exact Submodule.fg_iSup _ fun p => fg_of_isSimpleModule _ (hsimple p p.property)
  exact Module.Finite.iff_fg.mp this

/-- **A left self-injective semilocal ring has finite left uniform dimension.**

Semilocality forbids infinite orthogonal families of idempotents
(`orthogonallyFinite_of_isArtinianRing_quotient`), and a left self-injective orthogonally finite
ring splits `1` into finitely many primitive idempotents whose principal left ideals are uniform
(`hasFiniteUniformDimension_of_orthogonallyFinite`). -/
theorem hasFiniteUniformDimension_of_injective_of_semilocal
    (hsi : Module.Injective R R) (hsl : IsArtinianRing (R ⧸ Ring.jacobson R)) :
    HasFiniteUniformDimension R R :=
  OrthogonalFinite.hasFiniteUniformDimension_of_orthogonallyFinite
    (orthogonallyFinite_of_isArtinianRing_quotient hsl) hsi

end DartLean
