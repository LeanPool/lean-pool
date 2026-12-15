/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P70.Def

/-! # Left hereditary rings: submodules of free modules are projective

This file supplies the one module-theoretic fact
that `MP2` for `P70` (and, through `MP1_of_MP2_and_MP8`, `MP1`) needs:

* `subProjective_pi`: over a left hereditary ring **every** submodule of a finitely generated free
  module `Rⁿ` is projective.

This is the (finite-rank case of the) standard characterization of hereditary rings — Lam,
*Lectures on Modules and Rings*, GTM 189, (2.24)/(2.26); Cartan–Eilenberg I.5 — proved here by the
usual induction on the rank: split off the first coordinate, whose image is a left ideal, hence
projective, so the projection `N → I` splits and `N ≅ ker ⊕ I` with `ker` a submodule of `Rⁿ⁻¹`.

It is the exact analogue of `DartLean/Slop/Modules/Semihereditary.lean`'s `fgProjective_pi`, with
    the
finite-generation bookkeeping deleted (over a hereditary ring no finiteness hypothesis is needed).
-/

@[expose] public section

namespace DartLean

universe u v



section Defs

variable (R : Type u) [Ring R]

/-- `R` is **left hereditary** if every left ideal is projective.  Definitionally `P70.left R`. -/
def IsLeftHereditaryRing : Prop :=
  ∀ I : Ideal R, Module.Projective R I

theorem isLeftHereditaryRing_iff_p70 : IsLeftHereditaryRing R ↔ P70.left R := Iff.rfl

/-- Auxiliary predicate: every submodule of `M` is projective. -/
def SubProjective (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, Module.Projective R N

end Defs

section SubProjective

variable {R : Type u} [Ring R] {M M' : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

theorem SubProjective.congr (e : M ≃ₗ[R] M') (h : SubProjective R M) : SubProjective R M' := by
  intro N
  have h2 := h (Submodule.map (e.symm : M' →ₗ[R] M) N)
  exact Module.Projective.of_equiv (e.symm.submoduleMap N).symm

/-- The inductive step: if every submodule of `M` is projective and `R` is left hereditary, then
every submodule of `R × M` is projective.  Split off the first coordinate: its image is a left
ideal, hence projective, so the projection splits. -/
theorem SubProjective.prod (hR : IsLeftHereditaryRing R) (hM : SubProjective R M) :
    SubProjective R (R × M) := by
  intro N
  classical
  set I : Ideal R := Submodule.map (LinearMap.fst R R M) N with hI_def
  have hIproj : Module.Projective R I := hR I
  set π : N →ₗ[R] I :=
    LinearMap.codRestrict I ((LinearMap.fst R R M).comp N.subtype)
      (fun x => Submodule.mem_map_of_mem x.property) with hπ_def
  have hπsurj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π (LinearMap.id : I →ₗ[R] I) hπsurj
  have hs' : ∀ y : I, π (s y) = y := fun y => congrArg (fun f => f y) hs
  set q : N →ₗ[R] N := LinearMap.id - s.comp π with hq_def
  have hq_apply : ∀ x : N, q x = x - s (π x) := fun _ => rfl
  have hqK : ∀ x : N, π (q x) = 0 := by
    intro x
    rw [hq_apply, map_sub, hs', sub_self]
  set K : Submodule R N := LinearMap.ker π with hK_def
  have hqmem : ∀ x : N, q x ∈ K := fun x => hqK x
  -- `K = ker π` embeds in `M`, so it is projective
  have hKproj : Module.Projective R K := by
    set j : K →ₗ[R] M := (LinearMap.snd R R M).comp (N.subtype.comp K.subtype) with hj_def
    have hjinj : Function.Injective j := by
      intro x y hxy
      have h1 : ((x : N) : R × M).2 = ((y : N) : R × M).2 := hxy
      have h2 : ((x : N) : R × M).1 = ((y : N) : R × M).1 := by
        have hx : π (x : N) = 0 := x.property
        have hy : π (y : N) = 0 := y.property
        have hx' : ((x : N) : R × M).1 = 0 := congrArg Subtype.val hx
        have hy' : ((y : N) : R × M).1 = 0 := congrArg Subtype.val hy
        rw [hx', hy']
      exact Subtype.ext (Subtype.ext (Prod.ext h2 h1))
    have := hM (LinearMap.range j)
    exact Module.Projective.of_equiv (LinearEquiv.ofInjective j hjinj).symm
  -- `N` is a direct summand of `K × I`
  have : Module.Projective R K := hKproj
  refine Module.Projective.of_split (M := K × I)
    (LinearMap.prod (q.codRestrict K hqmem) π) (LinearMap.coprod K.subtype s) ?_
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply, Function.prod,
    LinearMap.codRestrict_apply, Submodule.coe_subtype, LinearMap.id_apply]
  rw [hq_apply, sub_add_cancel]

/-- **Over a left hereditary ring every submodule of `Rⁿ` is projective.** -/
theorem subProjective_pi (hR : IsLeftHereditaryRing R) (n : ℕ) :
    SubProjective R (Fin n → R) := by
  induction n with
  | zero =>
    intro N
    have : Subsingleton N := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    infer_instance
  | succ n ih =>
    exact SubProjective.congr (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => R))
      (SubProjective.prod hR ih)

end SubProjective

end DartLean
