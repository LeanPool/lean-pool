/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.CyclicCohomology

/-! # Restriction, finite coefficient rings, and the even subalgebra -/

@[expose] public section

/- Restriction of Yoneda classes -/

noncomputable section

namespace OMA.EV

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation
open scoped BigOperators

universe u

section Restriction

variable {k G : Type u} [Field k] [Group G] (H : Subgroup G)
variable {X Y Z : Rep.{u} k G}

/-- Conjugate an intertwiner for the subgroup by a representative of the coset. -/
def cosetConjugate (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y)
    (q : G ⧸ H) : X.V →ₗ[k] Y.V :=
  Quotient.liftOn' q (fun g => linHom X.ρ Y.ρ g b.hom.toLinearMap) (by
    intro g t h
    let a : H := ⟨g⁻¹ * t, QuotientGroup.leftRel_apply.mp h⟩
    have hfix : linHom X.ρ Y.ρ a.val b.hom.toLinearMap = b.hom.toLinearMap :=
      (linHom.mem_invariants_iff_comm _ _).mpr (b.hom.isIntertwining' a)
    change _ = linHom X.ρ Y.ρ t _
    rw [show t = g * a.val by simp [a], map_mul, mul_apply_eq_comp, hfix])

lemma cosetConjugate_smul (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y)
    (s : G) (q : G ⧸ H) :
    linHom X.ρ Y.ρ s (cosetConjugate H b q) = cosetConjugate H b (s • q) := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change linHom X.ρ Y.ρ s (linHom X.ρ Y.ρ t _) = linHom X.ρ Y.ρ (s*t) _
    rw [map_mul, mul_apply_eq_comp]

/-- Sum the conjugates of an intertwiner over the left cosets. -/
def homTrace [Fintype (G ⧸ H)] (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y) :
    X ⟶ Y :=
  linHom.invariantsEquivRepHom X Y ⟨∑ q, cosetConjugate H b q, fun s => by
    rw [map_sum]
    simp_rw [cosetConjugate_smul]
    exact Equiv.sum_comp (MulAction.toPerm s) (cosetConjugate H b)⟩

/-- A lift of an equivariant map on restriction can be averaged to an equivariant lift
when the subgroup index is invertible. -/
theorem averageExtension [Finite G] (hi : (H.index : k) ≠ 0) (i : Z ⟶ X) (a : Z ⟶ Y)
    (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y)
    (hb : CategoryStruct.comp ((Rep.resFunctor H.subtype).map i) b =
      (Rep.resFunctor H.subtype).map a) :
    ∃ c : X ⟶ Y, CategoryStruct.comp i c = a := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  refine ⟨(H.index : k)⁻¹ • homTrace H b, ?_⟩
  have hpoint (q : G ⧸ H) (z : Z.V) : cosetConjugate H b q (i.hom z) = a.hom z := by
    induction q using QuotientGroup.induction_on with
    | H t =>
      change Y.ρ t (b.hom (X.ρ t⁻¹ (i.hom z))) = a.hom z
      rw [← Rep.hom_comm_apply i, show b.hom (i.hom (Z.ρ t⁻¹ z)) = a.hom (Z.ρ t⁻¹ z) from
        congrArg (fun f : Rep.res H.subtype Z ⟶ Rep.res H.subtype Y => Rep.Hom.hom f
          (Z.ρ t⁻¹ z)) hb, Rep.hom_comm_apply a,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  apply Rep.hom_ext
  ext z
  change (H.index : k)⁻¹ • (∑ q, cosetConjugate H b q) (i.hom z) = a.hom z
  simp only [LinearMap.sum_apply, hpoint, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul k,
    inv_smul_smul₀ hi]

local instance repExtInstance (L : Type u) [Group L] : HasExt.{u} (Rep.{u} k L) :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k L)

/-- Restriction is injective on Yoneda extensions whenever the subgroup index is invertible.
The degree-one argument averages a lift, and the higher degrees use dimension shifting. -/
theorem restrictionExt_injective [Finite G] (hi : (H.index : k) ≠ 0)
    (X Y : Rep.{u} k G) (n : ℕ) :
    Function.Injective ((Rep.resFunctor H.subtype).mapExtAddHom X Y n) := by
  let F := Rep.resFunctor (k := k) H.subtype
  induction n generalizing X with
  | zero =>
    exact (show Function.Injective (Ext.mapExactFunctor F (X := X) (Y := Y) (n := 0)) by
      rw [Ext.mapExactFunctor₀]
      exact Ext.homEquiv₀.symm.injective.comp (F.map_injective.comp Ext.homEquiv₀.injective))
  | succ n ih =>
    apply (injective_iff_map_eq_zero _).2
    intro e he
    let P : ProjectivePresentation X := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (kernel.condition P.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    have hP : Projective S.X₂ := P.projective
    have hPF : Projective (S.map F).X₂ :=
      Functor.PreservesProjectiveObjects.projective_obj (F := F) hP
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ hS Y e
      (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
    have hz : (hS.map_of_exact F).extClass.comp (v.mapExactFunctor F) (Nat.add_comm 1 n) = 0 := by
      rw [← Ext.mapExactFunctor_extClass F hS]
      exact (Ext.mapExactFunctor_comp F hS.extClass v (Nat.add_comm 1 n)).symm.trans
        ((congrArg (F.mapExtAddHom X Y (n+1)) hv).trans he)
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) _ _
      (Nat.add_comm 1 n) hz
    rw [← hv]
    cases n with
    | zero =>
      obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).surjective v
      obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).surjective w
      rw [Ext.mk₀_comp_mk₀, Ext.mapExactFunctor_mk₀] at hw
      obtain ⟨c, hc⟩ := averageExtension H hi S.f a b ((Ext.mk₀_bijective _ _).injective hw)
      rw [← hc, ← Ext.mk₀_comp_mk₀]
      exact hS.extClass_comp_assoc _
    | succ m =>
      rw [Ext.eq_zero_of_projective w, Ext.comp_zero] at hw
      have hv0 : v = 0 := (ih S.X₁) (show F.mapExtAddHom S.X₁ Y _ v =
          F.mapExtAddHom S.X₁ Y _ 0 from hw.symm.trans (map_zero _).symm)
      rw [hv0, Ext.comp_zero]

open scoped DirectSum

/-- Restriction along a group homomorphism is a unital algebra map for the Yoneda product. -/
def repCohomologyResHom {L : Type u} [Group L] (f : L →* G) :
    (⨁ n, Ext.{u} (Rep.trivial k G k) (Rep.trivial k G k) n) →ₐ[k]
      ⨁ n, Ext.{u} (Rep.trivial k L k) (Rep.trivial k L k) n := by
  let F := Rep.resFunctor (k := k) f
  let T := Rep.trivial k G k
  let r (n : ℕ) : Ext.{u} T T n →ₗ[k] Ext.{u} (Rep.trivial k L k) (Rep.trivial k L k) n :=
    F.mapExtLinearMap k T T n
  refine DirectSum.toAlgebra k _ (fun n => (DirectSum.lof k ℕ _ n).comp (r n)) ?_ ?_
  · change DirectSum.of _ 0 ((Ext.mk₀ (𝟙 T)).mapExactFunctor F) = _
    rw [Ext.mapExactFunctor_mk₀, F.map_id]
    rfl
  · intro i j a b
    change DirectSum.of _ (i+j) ((a.comp b rfl).mapExactFunctor F) =
      DirectSum.of _ i (r i a) * DirectSum.of _ j (r j b)
    rw [DirectSum.of_mul_of]
    exact congrArg (DirectSum.of _ (i+j)) (Ext.mapExactFunctor_comp F a b rfl)

theorem repCohomologyResHom_of {L : Type u} [Group L] (f : L →* G) (n : ℕ)
    (z : Ext.{u} (Rep.trivial k G k) (Rep.trivial k G k) n) :
    repCohomologyResHom (k := k) f (DirectSum.of _ n z) =
      DirectSum.of _ n ((Rep.resFunctor (k := k) f).mapExtLinearMap k
        (Rep.trivial k G k) (Rep.trivial k G k) n z) :=
  DirectSum.toAddMonoid_of
    (fun i => ((DirectSum.lof k ℕ _ i).comp
      ((Rep.resFunctor (k := k) f).mapExtLinearMap k
        (Rep.trivial k G k) (Rep.trivial k G k) i)).toAddMonoidHom) n z

/-- Restriction is a unital algebra map for the Yoneda product. -/
abbrev repCohomologyRes := repCohomologyResHom (k := k) H.subtype

theorem repCohomologyResHom_injective {L : Type u} [Group L] (f : L →* G)
    (hinj : ∀ n, Function.Injective
      ((Rep.resFunctor (k := k) f).mapExtAddHom (Rep.trivial k G k) (Rep.trivial k G k) n)) :
    Function.Injective (repCohomologyResHom (k := k) f) := by
  let T := Rep.trivial k G k
  let r (n : ℕ) : Ext.{u} T T n →ₗ[k] Ext.{u} (Rep.trivial k L k) (Rep.trivial k L k) n :=
    (Rep.resFunctor f).mapExtLinearMap k T T n
  have hmap : (repCohomologyResHom (k := k) f).toLinearMap = DirectSum.lmap r := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro a
    change repCohomologyResHom f (DirectSum.of _ n a) = DirectSum.lmap r (DirectSum.of _ n a)
    rw [DirectSum.lmap_of]
    exact DirectSum.toAddMonoid_of
      (fun i => ((DirectSum.lof k ℕ _ i).comp (r i)).toAddMonoidHom) n a
  exact (show Function.Injective (repCohomologyResHom (k := k) f).toLinearMap by
    rw [hmap, DirectSum.lmap_injective]
    exact hinj)

/-- Restriction to a subgroup of index prime to the characteristic embeds the entire algebra. -/
theorem repCohomologyRes_injective [Finite G] (hi : (H.index : k) ≠ 0) :
    Function.Injective (repCohomologyRes (k := k) H) :=
  repCohomologyResHom_injective (k := k) H.subtype
    fun n => restrictionExt_injective H hi (Rep.trivial k G k) (Rep.trivial k G k) n

end Restriction

end OMA.EV

end

/- Finiteness over the central restriction image -/

noncomputable section

namespace OMA.EV

section Descent

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- The commutative ring of central elements of the target that lift to the source. -/
abbrev centralImage (f : A →ₐ[k] B) : Subalgebra k (Subalgebra.center k B) :=
  f.range.comap (Subalgebra.center k B).val

/-- The map into the central image of an algebra homomorphism. -/
abbrev centralImageMap (f : A →ₐ[k] B) : centralImage f →ₐ[k] B :=
  (Subalgebra.center k B).val.comp (centralImage f).val

/-- The algebra action induced by including the central image into the target. -/
abbrev centralImageAction (f : A →ₐ[k] B) : Algebra (centralImage f) B :=
  (centralImageMap f).toRingHom.toAlgebra' fun c b =>
    ((Subalgebra.mem_center_iff.mp c.val.property) b).symm

/-- Module-finiteness of the subgroup algebra over the central classes in the restriction image. -/
def FiniteOverCentralImage (f : A →ₐ[k] B) : Prop :=
  letI := centralImageAction f
  Module.Finite (centralImage f) B

/-- Descent through an injective algebra map. Coefficient extraction first gives a finite-type
ring of scalars in the central image. Noetherianity then gives finiteness of the source. -/
theorem finiteType_of_finiteOverCentralImage (f : A →ₐ[k] B) (hf : Function.Injective f)
    (hB : Algebra.FiniteType k B) (hc : FiniteOverCentralImage f) : Algebra.FiniteType k A := by
  let C := centralImage f
  let : Algebra C B := centralImageAction f
  have htB : IsScalarTower k C B := IsScalarTower.of_algebraMap_eq fun r =>
    ((centralImageMap f).commutes r).symm
  let j : C →ₐ[k] f.range := (centralImageMap f).codRestrict f.range fun c => c.property
  let : Algebra C f.range := j.toRingHom.toAlgebra' fun c b =>
    Subtype.ext ((Subalgebra.mem_center_iff.mp c.val.property) b.val).symm
  have htA : IsScalarTower k C f.range := IsScalarTower.of_algebraMap_eq fun r =>
    (j.commutes r).symm
  have hfin : Module.Finite C B := hc
  obtain ⟨D, hD, hDB⟩ := @exists_subalgebra_of_fg k C B _ _ _ _
    (centralImageAction f) _ htB hB.out hfin.fg_top
  have hnoeth : IsNoetherianRing D := isNoetherianRing_of_fg hD
  have hfiniteDB : Module.Finite D B := ⟨hDB⟩
  have hN : IsNoetherian D B := @isNoetherian_of_isNoetherianRing_of_finite D B _ _ _ hnoeth
    hfiniteDB
  let l : f.range →ₗ[D] B :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite D f.range := Module.Finite.of_injective l Subtype.val_injective
  have hmid : Algebra.FiniteType k f.range :=
    Algebra.FiniteType.trans (S := D) ⟨D.fg_top.mpr hD⟩ inferInstance
  exact hmid.equiv (AlgEquiv.ofInjective f hf).symm

end Descent

end OMA.EV

end

/- Integral equations and finite coefficient rings -/

namespace OMA.EV

open Polynomial

section Coefficients

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- The factor contributed by a fixed coset in the norm polynomial gives integrality. -/
theorem isIntegral_of_fixedCoset_factor (x : B) (F : A[X]) (hF : F.Monic)
    (hfactor : X + C x ∣ F.map (algebraMap A B)) : IsIntegral A x := by
  have hr : (F.map (algebraMap A B)).IsRoot (-x) := by
    apply dvd_iff_isRoot.mp
    simpa using hfactor
  have hneg : IsIntegral A (-x) := ⟨F, hF, by simpa only [IsRoot, eval_map] using hr⟩
  simpa using hneg.neg

/-- Collect the coefficients of integral equations for finitely many algebra generators.
The resulting finite-type subalgebra of the source makes the target module-finite. -/
theorem exists_finiteType_coefficients_of_integral_generators
    (s : Finset B) (hgen : Algebra.adjoin k (s : Set B) = ⊤)
    (hint : ∀ b ∈ s, IsIntegral A b) :
    ∃ T : Subalgebra k A, Algebra.FiniteType k T ∧ Module.Finite T B := by
  classical
  choose p hm hp using fun i : s => hint i i.property
  let t : Finset A := Finset.univ.biUnion fun i : s => (p i).coeffs
  let T := Algebra.adjoin k (t : Set A)
  refine ⟨T, Algebra.FiniteType.adjoin_of_finite t.finite_toSet, ?_⟩
  have integralGenerator (i : s) : IsIntegral T (i : B) := by
    have hcoeff : ((p i).coeffs : Set A) ⊆ T.toSubring := by
      intro c hc
      apply Algebra.subset_adjoin
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hc⟩
    let q := (p i).toSubring T.toSubring hcoeff
    refine ⟨q, ((p i).monic_toSubring _ _).mpr (hm i), ?_⟩
    change q.eval₂ ((algebraMap A B).comp T.toSubring.subtype) (i : B) = 0
    rw [← eval₂_map, (p i).map_toSubring T.toSubring hcoeff]
    exact hp i
  have htop : Algebra.adjoin T (s : Set B) = ⊤ := by
    apply Subalgebra.restrictScalars_injective (R := k)
    rw [Subalgebra.restrictScalars_top, Algebra.Subalgebra.restrictScalars_adjoin, hgen, sup_top_eq]
  have hfg := fg_adjoin_of_finite (R := T) s.finite_toSet
    (fun x hx => integralGenerator ⟨x, hx⟩)
  exact ⟨by simpa only [htop, Algebra.top_toSubmodule] using hfg⟩

end Coefficients

/-- Restrict a map of commutative algebras to a finite-type coefficient algebra.
For the Evens norm, the displayed factor comes from the coset of the identity. -/
theorem exists_finite_restriction_of_fixedCoset_factors
    {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (s : Finset B) (hgen : Algebra.adjoin k (s : Set B) = ⊤)
    (hfactor : ∀ b ∈ s, ∃ F : A[X], F.Monic ∧ X + C b ∣ F.map f.toRingHom) :
    ∃ T : Subalgebra k A, Algebra.FiniteType k T ∧ (f.comp T.val).Finite := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hint (b : B) (hb : b ∈ s) : IsIntegral A b := by
    obtain ⟨F, hm, hF⟩ := hfactor b hb
    exact isIntegral_of_fixedCoset_factor b F hm hF
  obtain ⟨T, hT, hB⟩ := exists_finiteType_coefficients_of_integral_generators s hgen hint
  exact ⟨T, hT, RingHom.finite_algebraMap.mpr hB⟩

end OMA.EV

/- Even generators in a graded algebra -/

namespace OMA.EV

open scoped Pointwise DirectSum

/-- Products of two odd generators land in the coefficient ring. Consequently one and
the odd generators already span the algebra as a module. -/
theorem moduleFinite_of_pair_products {E H : Type*} [CommRing E] [Ring H] [Algebra E H]
    (s : Finset H) (hgen : Algebra.adjoin E (s : Set H) = ⊤)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ Set.range (algebraMap E H)) : Module.Finite E H := by
  classical
  let W := Submodule.span E (insert (1 : H) (s : Set H))
  have h1 : (1 : H) ∈ W := Submodule.subset_span (Set.mem_insert 1 _)
  have hmul : W * W ≤ W := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | hx
    · simpa using (Submodule.subset_span hy : y ∈ W)
    rcases hy with rfl | hy
    · simpa using (Submodule.subset_span (Set.mem_insert_of_mem _ hx) : x ∈ W)
    obtain ⟨c, hc⟩ := hp x hx y hy
    change x * y ∈ W
    simpa only [Algebra.smul_def, mul_one, hc] using W.smul_mem c h1
  let S := W.toSubalgebra h1 fun _ _ hx hy => hmul (Submodule.mul_mem_mul hx hy)
  have hS : Algebra.adjoin E (s : Set H) ≤ S :=
    Algebra.adjoin_le fun x hx => Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have htop : W = ⊤ := by
    apply top_unique
    intro x _
    exact hS (hgen ▸ Algebra.mem_top)
  exact ⟨insert 1 s, by simpa only [Finset.coe_insert] using htop⟩

/-- Artin–Tate descent when the top algebra is associative and the middle ring is central. -/
theorem finiteType_of_central_finite_extension (k E H : Type*) [CommRing k] [IsNoetherianRing k]
    [CommRing E] [Ring H] [Algebra k E] [Algebra k H] [Algebra E H] [IsScalarTower k E H]
    [Algebra.FiniteType k H] [Module.Finite E H] (hi : Function.Injective (algebraMap E H)) :
    Algebra.FiniteType k E := by
  obtain ⟨T, hT, hH⟩ := exists_subalgebra_of_fg k E H Algebra.FiniteType.out Module.Finite.fg_top
  have : Algebra.FiniteType k T := T.fg_iff_finiteType.mp hT
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  have : Module.Finite T H := ⟨hH⟩
  have : Module.Finite T E := Module.Finite.of_injective
    ((Algebra.linearMap E H).restrictScalars T) hi
  exact Algebra.FiniteType.trans (S := T) inferInstance inferInstance

section Parity

variable {k : Type*} [CommRing k] (D : ℕ → Type*) [∀ n, AddCommGroup (D n)]
  [DirectSum.GRing D] [∀ n, Module k (D n)] [DirectSum.GAlgebra k D]

/-- A central coefficient ring containing all even components makes a finite-type graded
algebra module-finite. Splitting a list of algebra generators into components leaves just
the odd components to adjoin, and every product of two such components is even. -/
theorem moduleFinite_of_contains_even (E : Type*) [CommRing E]
    [Algebra k E] [Algebra E (⨁ n, D n)] [IsScalarTower k E (⨁ n, D n)]
    [Algebra.FiniteType k (⨁ n, D n)]
    (he : ∀ n, Even n → ∀ x : D n, DirectSum.of D n x ∈ Set.range (algebraMap E (⨁ n, D n))) :
    Module.Finite E (⨁ n, D n) := by
  classical
  have hft := Algebra.FiniteType.of_restrictScalars_finiteType k E (⨁ n, D n)
  obtain ⟨s, hs⟩ := hft.out
  let pieces (z : ⨁ n, D n) :=
    (z.support.filter Odd).image fun n => DirectSum.of D n (z n)
  let t := s.biUnion pieces
  have ht : Algebra.adjoin E (t : Set (⨁ n, D n)) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Algebra.adjoin_le
    intro z hz
    rw [← DirectSum.sum_support_of z]
    apply Subalgebra.sum_mem
    intro n hn
    rcases Nat.even_or_odd n with h | h
    · obtain ⟨a, ha⟩ := he n h (z n)
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ _
    · apply Algebra.subset_adjoin
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨hn, h⟩, rfl⟩⟩
  have hodd (x : ⨁ n, D n) (hx : x ∈ t) :
      ∃ n, Odd n ∧ ∃ b : D n, x = DirectSum.of D n b := by
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨n, (Finset.mem_filter.mp hn).2, z n, rfl⟩
  apply moduleFinite_of_pair_products t ht
  intro x hx y hy
  obtain ⟨m, hm, a, rfl⟩ := hodd x hx
  obtain ⟨n, hn, b, rfl⟩ := hodd y hy
  rw [DirectSum.of_mul_of]
  exact he (m + n) (hm.add_odd hn) _

/-- The subalgebra generated by all homogeneous classes of even degree. -/
def evenSubalgebra : Subalgebra k (⨁ n, D n) :=
  Algebra.adjoin k {a | ∃ n, Even n ∧ ∃ x : D n, a = DirectSum.of D n x}

/-- The part of the sign rule needed for parity arguments. -/
def EvenClassesCommute : Prop :=
  ∀ m, Even m → ∀ (x : D m) n (y : D n),
    Commute (DirectSum.of D m x) (DirectSum.of D n y)

omit [DirectSum.GAlgebra k D] in
/-- The usual graded-commutativity formula implies centrality in even degrees. -/
theorem evenClassesCommute_of_sign
    (hsign : ∀ m n (x : D m) (y : D n), DirectSum.of D m x * DirectSum.of D n y =
      (-1 : k) ^ (m * n) • (DirectSum.of D n y * DirectSum.of D m x)) :
    EvenClassesCommute D := by
  intro m hm x n y
  change DirectSum.of D m x * DirectSum.of D n y = DirectSum.of D n y * DirectSum.of D m x
  simpa only [(hm.mul_right n).neg_one_pow, one_smul] using hsign m n x y

/-- Centrality on homogeneous inputs extends to the full even subalgebra. -/
theorem evenSubalgebra_le_center (hc : EvenClassesCommute D) :
    evenSubalgebra (k := k) D ≤ Subalgebra.center k (⨁ n, D n) := by
  apply Algebra.adjoin_le
  rintro a ⟨m, hm, x, rfl⟩
  apply Subalgebra.mem_center_iff.mpr
  intro z
  suffices h : Commute (DirectSum.of D m x) z from h.eq.symm
  induction z using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of n y => exact hc m hm x n y
  | add _ _ h₁ h₂ => exact h₁.add_right h₂

/-- Under the homogeneous sign rule, the even subalgebra is an ordinary commutative ring. -/
abbrev evenSubalgebraCommRing (hc : EvenClassesCommute D) :
    CommRing (evenSubalgebra (k := k) D) where
  __ := (evenSubalgebra (k := k) D).toRing
  mul_comm x y := Subtype.ext ((Subalgebra.mem_center_iff.mp
    (evenSubalgebra_le_center D hc y.property)) (x : ⨁ n, D n))

/-- Over a Noetherian base the even part of a finite-type graded algebra is of finite
type, and the entire algebra is finite over the even part. -/
theorem evenSubalgebra_finiteType_and_moduleFinite [IsNoetherianRing k]
    [Algebra.FiniteType k (⨁ n, D n)] (hc : EvenClassesCommute D) :
    Algebra.FiniteType k (evenSubalgebra (k := k) D) ∧
      Module.Finite (evenSubalgebra (k := k) D) (⨁ n, D n) := by
  let E := evenSubalgebra (k := k) D
  let : CommRing E := evenSubalgebraCommRing D hc
  let : Algebra E (⨁ n, D n) := E.val.toRingHom.toAlgebra' fun e x =>
    ((Subalgebra.mem_center_iff.mp (evenSubalgebra_le_center D hc e.property)) x).symm
  have tower := @IsScalarTower.of_algebraMap_eq k E (⨁ n, D n) _ _ _ _ _ _ (fun _ => rfl)
  have hM := moduleFinite_of_contains_even (k := k) D E fun n hn x =>
    ⟨⟨DirectSum.of D n x, Algebra.subset_adjoin ⟨n, hn, x, rfl⟩⟩, rfl⟩
  exact ⟨finiteType_of_central_finite_extension k E (⨁ n, D n) Subtype.val_injective, hM⟩

end Parity

/-- Replace a generating set of a finite-type algebra by a finite subset of that same set. -/
theorem finite_subset_of_generating_set {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
    [Algebra.FiniteType k H] (S : Set H) (hS : Algebra.adjoin k S = ⊤) :
    ∃ t : Finset H, (t : Set H) ⊆ S ∧ Algebra.adjoin k (t : Set H) = ⊤ := by
  classical
  have hfin (x : H) (hx : x ∈ Algebra.adjoin k S) :
      ∃ t : Finset H, (t : Set H) ⊆ S ∧ x ∈ Algebra.adjoin k (t : Set H) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin
      (Finset.mem_singleton_self x)⟩
    | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ _⟩
    | add x y _ _ hx hy | mul x y _ _ hx hy =>
      obtain ⟨a, ha, hx⟩ := hx
      obtain ⟨b, hb, hy⟩ := hy
      refine ⟨a ∪ b, by simpa using Set.union_subset ha hb, ?_⟩
      rw [Finset.coe_union]
      have hx' := Algebra.adjoin_mono (R := k) (Set.subset_union_left (s := (a : Set H))
        (t := (b : Set H))) hx
      have hy' := Algebra.adjoin_mono (R := k) (Set.subset_union_right (s := (a : Set H))
        (t := (b : Set H))) hy
      first | exact Subalgebra.add_mem _ hx' hy' | exact Subalgebra.mul_mem _ hx' hy'
  obtain ⟨u, hu⟩ := (inferInstance : Algebra.FiniteType k H).out
  choose t ht hgen using fun i : u => hfin (i : H) (hS ▸ Algebra.mem_top)
  let v := Finset.univ.biUnion t
  refine ⟨v, ?_, top_unique ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ht i hi
  · rw [← hu]
    apply Algebra.adjoin_le
    intro x hx
    exact Algebra.adjoin_mono (fun b hb => Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, hb⟩)
      (hgen ⟨x, hx⟩)

/-- The generators of the even subalgebra can be chosen homogeneous. -/
theorem exists_even_homogeneous_generators {k : Type*} [CommRing k] [IsNoetherianRing k]
    (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [DirectSum.GRing D] [∀ n, Module k (D n)]
    [DirectSum.GAlgebra k D] [Algebra.FiniteType k (⨁ n, D n)] (hc : EvenClassesCommute D) :
    ∃ s : Finset (evenSubalgebra (k := k) D),
      (∀ a ∈ s, ∃ n, Even n ∧ ∃ x : D n, a.val = DirectSum.of D n x) ∧
      Algebra.adjoin k (s : Set (evenSubalgebra (k := k) D)) = ⊤ := by
  let E := evenSubalgebra (k := k) D
  let S : Set E := {a | ∃ n, Even n ∧ ∃ x : D n, a.val = DirectSum.of D n x}
  have : Algebra.FiniteType k E := (evenSubalgebra_finiteType_and_moduleFinite D hc).1
  have hS : Algebra.adjoin k S = ⊤ := by
    apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, Algebra.map_top, E.range_val]
    apply congrArg (Algebra.adjoin k)
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro h
      exact ⟨⟨a, Algebra.subset_adjoin h⟩, h, rfl⟩
  exact finite_subset_of_generating_set S hS

end OMA.EV

/- The fixed-coset factor and central restriction -/

namespace OMA.EV

open Polynomial
open scoped DirectSum

section NormDescent

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [DirectSum.GRing D]
  [∀ n, Module k (D n)] [DirectSum.GAlgebra k D] (f : A →ₐ[k] (⨁ n, D n))

/-- Even elements in the restriction image, regarded as a subalgebra of the even ring. -/
abbrev liftableEven : Subalgebra k (evenSubalgebra (k := k) D) :=
  f.range.comap (evenSubalgebra (k := k) D).val

/-- Fixed-coset norm factors on homogeneous even classes imply finite generation of
the entire target as a module over the central restriction image. -/
theorem finiteOverCentralImage_of_even_norm_factors
    [Algebra.FiniteType k (⨁ n, D n)] (hc : EvenClassesCommute D)
    (hfactor : ∀ b : evenSubalgebra (k := k) D,
      (∃ n, Even n ∧ ∃ x : D n, b.val = DirectSum.of D n x) →
      ∃ F : Polynomial (liftableEven D f), F.Monic ∧
        X + Polynomial.C b ∣ F.map (liftableEven D f).val.toRingHom) :
    FiniteOverCentralImage f := by
  let H := ⨁ n, D n
  let E := evenSubalgebra (k := k) D
  let L := liftableEven D f
  let Z := centralImage f
  let : CommRing E := evenSubalgebraCommRing D hc
  let : Algebra E H := E.val.toRingHom.toAlgebra' fun e x =>
    ((Subalgebra.mem_center_iff.mp (evenSubalgebra_le_center D hc e.property)) x).symm
  let : Algebra Z H := centralImageAction f
  have hEZ := evenSubalgebra_finiteType_and_moduleFinite (k := k) D hc
  have : Module.Finite E H := hEZ.2
  obtain ⟨s, hs, hgen⟩ := exists_even_homogeneous_generators (k := k) D hc
  have hint (b : E) (hb : b ∈ s) : IsIntegral L b := by
    obtain ⟨F, hm, hf⟩ := hfactor b (hs b hb)
    exact isIntegral_of_fixedCoset_factor b F hm hf
  obtain ⟨T, _, hT⟩ := exists_finiteType_coefficients_of_integral_generators s hgen hint
  have : Module.Finite L E := Module.Finite.of_restrictScalars_finite T L E
  have : Module.Finite L H := Module.Finite.trans E H
  let j : L →+* Z :=
    { toFun := fun x => ⟨⟨x.val.val, evenSubalgebra_le_center D hc x.val.property⟩, x.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  let := j.toAlgebra
  have tower := @IsScalarTower.of_algebraMap_eq L Z H _ _ _ _ _ _ (fun _ => rfl)
  exact @Module.Finite.of_restrictScalars_finite L Z H _ _ _ _ _ _ tower ‹Module.Finite L H›

end NormDescent

end OMA.EV
