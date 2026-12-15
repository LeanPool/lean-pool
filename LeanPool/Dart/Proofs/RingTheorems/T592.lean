/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.Socle.Brauer

/-! # Database of Ring Theory logic entry 000592 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000592`: *"ring is semiprime AND ring is Kasch on the left `===>` ring is
semisimple."*

**Sides.** `P11` (semiprime) and `P5` (semisimple) are symmetric; `P81` (Kasch) is a plain
`RingProperty` whose `toPred` is *left* Kasch ("every simple left module is isomorphic to a
minimal left ideal"), and the DART occurrence here carries side code `2` ("on the left"), so it is
spelled `P81.left`, following the precedent of `T588` (which likewise renders a side-`2`
occurrence of the right-handed DART property `PROP_000100` as `.left`). Nothing is lost either
way: the mirrored statement `P11 R ∧ P81.right R → P5 R` follows from this one applied to `Rᵐᵒᵖ`,
since `P11` and `P5` are symmetric.

**Proof** (Lam, *Lectures on Modules and Rings*, §8). Suppose `soc(R) ≠ ⊤` and pick a maximal
left ideal `m ⊇ soc(R)`. The simple module `R ⧸ m` is, by the Kasch hypothesis, isomorphic to a
minimal left ideal `I`, which by Brauer's lemma (`exists_isIdempotentElem_of_isAtom`, available
because `R` is semiprime) is `R ∙ e` for an idempotent `e ≠ 0`. Let `f : R ↠ I` be the composite
`R ↠ R ⧸ m ≃ I` and pick `u` with `f u = e`. Then `f (e * u) = e * f u = e * e = e ≠ 0`, so
`e * u ∉ m`. But `e * u` lies in `I * u`, the image of `I` under right multiplication by `u`,
which is a *nonzero* image of an atom, hence itself a minimal left ideal
(`IsAtom.map_of_ne_bot`), hence contained in `soc(R) ≤ m` — a contradiction. So `soc(R) = ⊤`,
which is semisimplicity (`socle_eq_top_iff_isSemisimpleRing`). -/
@[dart_ring_theorem]
theorem T592 : P11 R ∧ P81.left R → P5 R := by
  dsimp [P11, P81, P5]
  rintro ⟨hsemi, hkasch⟩
  rw [← socle_eq_top_iff_isSemisimpleRing]
  by_contra hne
  -- A maximal left ideal above the socle.
  obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal (Ring.socle R) hne
  have hsimple : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
  -- Kasch: `R ⧸ m` is a minimal left ideal `I`, which is `R ∙ e` by Brauer's lemma.
  obtain ⟨I, hIsimple, ⟨g⟩⟩ := hkasch (R ⧸ m) hsimple
  have hI : IsAtom I := isSimpleModule_iff_isAtom.mp hIsimple
  obtain ⟨e, he, he0, hIe⟩ := exists_isIdempotentElem_of_isAtom hsemi hI
  have heI : e ∈ I := hIe.ge (Ideal.mem_span_singleton_self e)
  -- The surjection `f : R ↠ I` with kernel `m`.
  set f : R →ₗ[R] I := (g : (R ⧸ m) →ₗ[R] I).comp m.mkQ with hf
  have hfsurj : Function.Surjective f := g.surjective.comp (Submodule.mkQ_surjective m)
  obtain ⟨u, hu⟩ := hfsurj ⟨e, heI⟩
  -- `f (e * u) = e ≠ 0`, so `e * u ∉ m`.
  have hfu : (f u : R) = e := by rw [hu]
  have hfeu : (f (e * u) : R) = e := by
    have hsmul : f (e * u) = e • f u := map_smul f e u
    rw [hsmul, Submodule.coe_smul, smul_eq_mul, hfu, he.eq]
  have hcm : e * u ∉ m := by
    intro hmem
    have hzero : f (e * u) = 0 := by
      simp [hf, (Submodule.Quotient.mk_eq_zero m).mpr hmem]
    rw [hzero] at hfeu
    exact he0 (by simpa using hfeu.symm)
  -- But `e * u` lies in `I * u`, a minimal left ideal, hence in the socle, hence in `m`.
  have hmemK : e * u ∈ Submodule.map (LinearMap.toSpanSingleton R R u) I :=
    Submodule.mem_map_of_mem heI
  have hKne : Submodule.map (LinearMap.toSpanSingleton R R u) I ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmemK
    exact hcm (by simpa using hmemK ▸ m.zero_mem)
  have hKatom : IsAtom (Submodule.map (LinearMap.toSpanSingleton R R u) I) :=
    IsAtom.map_of_ne_bot hI _ hKne
  have hKsoc : Submodule.map (LinearMap.toSpanSingleton R R u) I ≤ Ring.socle R :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hKatom)
  exact hcm (hsm (hKsoc hmemK))

end DartLean
