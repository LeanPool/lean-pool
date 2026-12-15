/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P75.Def
public import Mathlib.Algebra.DirectSum.Module
public import LeanPool.Dart.Proofs.Framework.ULiftReindex
public import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Database of Ring Theory property 000168 -/

@[expose] public section

universe u

namespace DartLean

/-- Restriction of scalars along a ring isomorphism `φ : R ≃+* S` carries `Submodule.span R T` to
`Submodule.span S T`: the two spans of the same subset `T` have the same underlying set, since the
`R`-action is the `S`-action composed with the bijection `φ`. -/
theorem compHomSubmoduleOrderIso_span {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S)
    (M : Type u) [AddCommGroup M] [Module S M] (T : Set M) :
    letI : Module R M := Module.compHom M φ.toRingHom
    compHomSubmoduleOrderIso φ M (Submodule.span R T) = Submodule.span S T := by
  let _ : Module R M := Module.compHom M φ.toRingHom
  refine le_antisymm ?_ (Submodule.span_le.mpr Submodule.subset_span)
  intro x hx
  have hx' : x ∈ Submodule.span R T := hx
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span S T) ?_ ?_ ?_ ?_ hx'
  · intro y hy
    exact Submodule.subset_span hy
  · exact (Submodule.span S T).zero_mem
  · intro y z _ _ hy hz
    exact (Submodule.span S T).add_mem hy hz
  · intro r y _ hy
    have hsmul : r • y = φ r • y := rfl
    rw [hsmul]
    exact (Submodule.span S T).smul_mem _ hy

/-- DART `PROP_000168` ("FGC", *finitely generated are cyclic*): a commutative ring over which
every finitely generated module is a direct sum of cyclic modules.

* "Cyclic module" is spelled `Submodule.IsPrincipal`; `Submodule.IsPrincipal N` unfolds to
  `∃ x, N = Submodule.span R {x}`, which is exactly
  cyclicity of `N` as a module.
* "Is a direct sum of cyclic modules" is spelled as an *internal* direct sum decomposition
  (`DirectSum.IsInternal`) into principal submodules of `M`. This is equivalent to the external
  formulation ("`M ≃ ⨁ i, C i` with each `C i` cyclic"): given an external decomposition the images
  of the summands are principal submodules whose internal direct sum is `M`, and conversely.
  `DirectSum.IsInternal` needs a `DecidableEq` on the index type, supplied classically.
* `commutative_only`/`symmetric` are both `true` in DART, so this is a
  `SymmetricRingProperty.ofCommRingProperty`. The `CommRing R` instance the helper supplies is
  unused in the statement itself: the *statement* of FGC makes sense verbatim over a
  noncommutative ring.

**Universe restriction (not a deviation).** As with `P75`/`P148`, "every finitely generated
module" is quantified only over `M : Type u` in the same universe as `R`, since `toPred` must land
in a fixed universe, and the index type `ι` of the decomposition is likewise restricted to
`Type u`. Neither loses anything: `P168.Q_ulift_iff` (below)
shrinks a finitely generated module to a quotient of `Rⁿ` (`Module.Finite.reprEquiv`) and reindexes
any decomposition by the range of its family (`P168.hasPD_of`), so the condition is the same in
every universe and `P168` agrees with DART's wording. -/
@[dart_property]
def P168 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M →
      ∃ (ι : Type u) (N : ι → Submodule R M),
        (letI := Classical.decEq ι; DirectSum.IsInternal N) ∧ ∀ i, (N i).IsPrincipal)
  (fun {R S} _ _ φ hfgc ↦ by
    intro M _ _ hfin
    let _ : Module R M := Module.compHom M φ.toRingHom
    let e := compHomSubmoduleOrderIso φ M
    -- Finite generation transfers, since the two submodule lattices agree and spans correspond.
    have hfinR : Module.Finite R M := by
      rw [Module.finite_def] at hfin ⊢
      obtain ⟨T, hT⟩ := hfin
      refine ⟨T, e.injective ?_⟩
      rw [compHomSubmoduleOrderIso_span φ M (↑T : Set M), hT, map_top]
    obtain ⟨ι, N, hint, hprin⟩ := hfgc M hfinR
    refine ⟨ι, fun i => e (N i), ?_, ?_⟩
    · let _ := Classical.decEq ι
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
      refine ⟨(iSupIndep_map_orderIso_iff e).mpr hint.1, ?_⟩
      rw [← e.map_iSup, hint.2, map_top]
    · intro i
      obtain ⟨x, hx⟩ := (hprin i).principal
      refine ⟨x, ?_⟩
      change e (N i) = Submodule.span S {x}
      rw [hx, compHomSubmoduleOrderIso_span φ M ({x} : Set M)])

section

universe v w m m'

namespace P168

/-- Two compatible module structures (`φ a • x = a • x`) over isomorphic rings have literally the
same submodules; this packages the identity on carriers as an order isomorphism. -/
def smulCompatIso {A B : Type*} [Ring A] [Ring B] (φ : A ≃+* B) (M : Type*) [AddCommGroup M]
    [Module A M] [Module B M] (hφ : ∀ (a : A) (x : M), φ a • x = a • x) :
    Submodule A M ≃o Submodule B M where
  toFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun b x hx => by
        rw [← φ.apply_symm_apply b, hφ]
        exact N.smul_mem _ hx }
  invFun N :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a x hx => by
        rw [← hφ]
        exact N.smul_mem _ hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem smulCompatIso_span {A B : Type*} [Ring A] [Ring B] (φ : A ≃+* B) (M : Type*)
    [AddCommGroup M] [Module A M] [Module B M] (hφ : ∀ (a : A) (x : M), φ a • x = a • x)
    (T : Set M) : smulCompatIso φ M hφ (Submodule.span A T) = Submodule.span B T := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Submodule.subset_span (R := A) (s := T)))
  rw [← OrderIso.le_symm_apply]
  exact Submodule.span_le.mpr (Submodule.subset_span (R := B) (s := T))

theorem finite_iff_of_smulCompat {A B : Type*} [Ring A] [Ring B] (φ : A ≃+* B) (M : Type*)
    [AddCommGroup M] [Module A M] [Module B M] (hφ : ∀ (a : A) (x : M), φ a • x = a • x) :
    Module.Finite A M ↔ Module.Finite B M := by
  simp only [Module.finite_def, Submodule.FG]
  refine exists_congr fun T => ?_
  rw [← smulCompatIso_span φ M hφ, ← (smulCompatIso φ M hφ).injective.eq_iff, map_top]

/-- `M` is an internal direct sum of cyclic submodules, the index type living in `M`'s universe. -/
def HasPD (A : Type*) [Ring A] (M : Type m) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (ι : Type m) (N : ι → Submodule A M), iSupIndep N ∧ iSup N = ⊤ ∧ ∀ i, (N i).IsPrincipal

/-- A decomposition indexed by a type in *any* universe gives one indexed in `M`'s universe
(reindex by `Set.range N`). -/
theorem hasPD_of {A : Type*} [Ring A] {M : Type m} [AddCommGroup M] [Module A M] {ι : Type*}
    (N : ι → Submodule A M) (hi : iSupIndep N) (hs : iSup N = ⊤)
    (hp : ∀ i, (N i).IsPrincipal) : HasPD A M :=
  ⟨Set.range N, fun p => p.val, iSupIndep.range_val hi, by rw [iSup_range_val]; exact hs,
    by rintro ⟨_, i, rfl⟩; exact hp i⟩

theorem HasPD.map {A B : Type*} [Ring A] [Ring B] {M : Type m} {M' : Type m'} [AddCommGroup M]
    [Module A M] [AddCommGroup M'] [Module B M'] (e : Submodule A M ≃o Submodule B M')
    (he : ∀ p, p.IsPrincipal → (e p).IsPrincipal) (h : HasPD A M) : HasPD B M' := by
  obtain ⟨ι, N, hi, hs, hp⟩ := h
  exact hasPD_of (fun i => e (N i)) (hi.map_orderIso e) (by rw [← e.map_iSup, hs, map_top])
    (fun i => he _ (hp i))

theorem smulCompatIso_principal {A B : Type*} [Ring A] [Ring B] (φ : A ≃+* B) (M : Type*)
    [AddCommGroup M] [Module A M] [Module B M] (hφ : ∀ (a : A) (x : M), φ a • x = a • x)
    (p : Submodule A M) (hp : p.IsPrincipal) : (smulCompatIso φ M hφ p).IsPrincipal := by
  obtain ⟨x, hx⟩ := hp.principal
  exact ⟨⟨x, by rw [hx, smulCompatIso_span]⟩⟩

theorem linearEquiv_principal {A : Type*} [Ring A] {M M' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (f : M ≃ₗ[A] M') (p : Submodule A M) (hp : p.IsPrincipal) :
    (Submodule.orderIsoMapComap f p).IsPrincipal := by
  obtain ⟨x, hx⟩ := hp.principal
  refine ⟨⟨f x, ?_⟩⟩
  rw [Submodule.orderIsoMapComap_apply, hx, Submodule.map_span, Set.image_singleton]
  rfl

theorem hasPD_iff {A : Type*} [Ring A] {M : Type m} [AddCommGroup M] [Module A M] :
    HasPD A M ↔ ∃ (ι : Type m) (N : ι → Submodule A M),
      (letI := Classical.decEq ι; DirectSum.IsInternal N) ∧ ∀ i, (N i).IsPrincipal := by
  constructor
  · rintro ⟨ι, N, hi, hs, hp⟩
    let _ := Classical.decEq ι
    exact ⟨ι, N, (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).mpr ⟨hi, hs⟩,
      hp⟩
  · rintro ⟨ι, N, hint, hp⟩
    let _ := Classical.decEq ι
    obtain ⟨hi, hs⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).mp hint
    exact ⟨ι, N, hi, hs, hp⟩

/-- The universe-generic core of `P168`: every finite `A`-module (in `A`'s universe) is an
internal direct sum of cyclic submodules. -/
def Q (A : Type m) [Ring A] : Prop :=
  ∀ (M : Type m) [AddCommGroup M] [Module A M], Module.Finite A M → HasPD A M

theorem Q_ulift_iff {R : Type v} [Ring R] : Q.{max v w} (ULift.{w} R) ↔ Q.{v} R := by
  set e : ULift.{w} R ≃+* R := ULift.ringEquiv with he
  constructor
  · intro hQ M _ _ hfin
    have hc : ∀ (a : ULift.{w} R) (x : ULift.{w} M), e a • x = a • x := fun _ _ => rfl
    have : Module.Finite R (ULift.{w} M) := Module.Finite.equiv ULift.moduleEquiv.symm
    have hfin' : Module.Finite (ULift.{w} R) (ULift.{w} M) :=
      (finite_iff_of_smulCompat e _ hc).mpr this
    refine (hQ (ULift.{w} M) hfin').map
      ((smulCompatIso e _ hc).trans (Submodule.orderIsoMapComap ULift.moduleEquiv)) ?_
    intro p hp
    exact linearEquiv_principal _ _ (smulCompatIso_principal e _ hc p hp)
  · intro hQ M _ _ hfin
    let _ : Module R M := Module.compHom M e.symm.toRingHom
    have hc : ∀ (a : R) (x : M), e.symm a • x = a • x := fun _ _ => rfl
    have : Module.Finite R M := (finite_iff_of_smulCompat e.symm M hc).mpr hfin
    have hrepr : Module.Finite R (Module.Finite.repr R M) :=
      Module.Finite.equiv (Module.Finite.reprEquiv R M).symm
    refine ((hQ _ hrepr).map (Submodule.orderIsoMapComap (Module.Finite.reprEquiv R M))
      (linearEquiv_principal _)).map (smulCompatIso e.symm M hc) ?_
    exact smulCompatIso_principal e.symm M hc

end P168

/-- `P168` is invariant under `ULift`: finite modules shrink to `Module.Finite.repr` (a quotient
of `Rⁿ`), and decomposition index types shrink to the range of the family of summands. -/
theorem P168.ulift_iff : RingPropertyULifts.{v, w} P168 P168 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, h⟩
    have hc' : IsMulCommutative R :=
      (ULift.ringEquiv : ULift.{w} R ≃+* R).toMulEquiv.surjective.isMulCommutative
    refine ⟨hc', ?_⟩
    have hQ : P168.Q.{max v w} (ULift.{w} R) := fun M _ _ hfin =>
      P168.hasPD_iff.mpr (h M hfin)
    intro M _ _ hfin
    exact P168.hasPD_iff.mp (P168.Q_ulift_iff.mp hQ M hfin)
  · rintro ⟨hc, h⟩
    have hc' : IsMulCommutative (ULift.{w} R) :=
      (ULift.ringEquiv : ULift.{w} R ≃+* R).symm.toMulEquiv.surjective.isMulCommutative
    refine ⟨hc', ?_⟩
    have hQ : P168.Q.{v} R := fun M _ _ hfin => P168.hasPD_iff.mpr (h M hfin)
    intro M _ _ hfin
    exact P168.hasPD_iff.mp (P168.Q_ulift_iff.mpr hQ M hfin)

end

end DartLean
