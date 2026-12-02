/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.Transfer

/-! # Inflation, exact adjunction, and Shapiro for Ext -/

@[expose] public section

/- Inflating the cyclic two-extension -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian Bialgebra

universe u

/-- The data of a length-two extension with endpoints `X` and both middle terms `T`,
split into its two short exact sequences at the intermediate image. -/
structure TwoStepExtension {R : Type u} [Ring R] (X T : ModuleCat.{u} R) where
  /-- The common image object that splices the two short exact sequences. -/
  I : ModuleCat.{u} R
  /-- The inclusion of the common image into the second middle term. -/
  i : I ⟶ T
  /-- The quotient from the second middle term onto the right endpoint. -/
  ε : T ⟶ X
  /-- The inclusion of the left endpoint into the first middle term. -/
  j : X ⟶ T
  /-- The quotient from the first middle term onto the common image. -/
  d : T ⟶ I
  iε : CategoryStruct.comp i ε = 0
  jd : CategoryStruct.comp j d = 0
  first : (ShortComplex.mk i ε iε).ShortExact
  second : (ShortComplex.mk j d jd).ShortExact

namespace TwoStepExtension

variable {R : Type u} [Ring R] {X T : ModuleCat.{u} R} (P : TwoStepExtension X T)

/-- The two-step Yoneda extension class. -/
def period : Ext X X 2 := P.first.extClass.comp P.second.extClass rfl

/-- Pullback to the first middle term detects precisely which classes lift along the first
connecting map. -/
theorem first_obstruction (Y : ModuleCat.{u} R) (n : ℕ) (x : Ext X Y (n + 1)) :
    (Ext.mk₀ P.ε).comp x (zero_add _) = 0 ↔
      ∃ z : Ext P.I Y n, P.first.extClass.comp z (by omega) = x := by
  constructor
  · exact fun hx => Ext.contravariant_sequence_exact₃ P.first Y x hx (by omega)
  · rintro ⟨z, rfl⟩
    exact P.first.comp_extClass_assoc z (by omega)

/-- The residual obstruction lives in the same coefficient group for the second middle term.
Its vanishing for some lift is equivalent to divisibility by the period. -/
theorem period_divides_iff (Y : ModuleCat.{u} R) (n : ℕ) (x : Ext X Y (n + 2)) :
    (∃ y : Ext X Y n, P.period.comp y (by omega) = x) ↔
      ∃ z : Ext P.I Y (n + 1), P.first.extClass.comp z (by omega) = x ∧
        (Ext.mk₀ P.d).comp z (zero_add _) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨P.second.extClass.comp y (by omega), ?_, ?_⟩
    · exact (Ext.comp_assoc P.first.extClass P.second.extClass y rfl (by omega) (by omega)).symm
    · exact P.second.comp_extClass_assoc y (by omega)
  · rintro ⟨z, hz, hd⟩
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ P.second Y z hd (by omega : 1 + n = n + 1)
    refine ⟨y, ?_⟩
    exact (Ext.comp_assoc P.first.extClass P.second.extClass y rfl (by omega : 1 + n = n + 1)
      (by omega : 1 + 1 + n = n + 2)).trans ((congrArg (fun t : Ext P.I Y (n + 1) =>
        P.first.extClass.comp t (by omega : 1 + (n + 1) = n + 2)) hy).trans hz)

/-- The two obstructions are linear pullbacks to the same middle term, in adjacent degrees. -/
theorem obstruction_ranges (k : Type u) [Field k] [Algebra k R] (Y : ModuleCat.{u} R) (n : ℕ) :
    (P.second.extClass.precompOfLinear k Y (a := n) (b := n + 1) (by omega)).range =
        ((Ext.mk₀ P.d).precompOfLinear k Y (zero_add (n + 1))).ker ∧
      (P.first.extClass.precompOfLinear k Y (a := n + 1) (b := n + 2) (by omega)).range =
        ((Ext.mk₀ P.ε).precompOfLinear k Y (zero_add (n + 2))).ker := by
  constructor
  · ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact P.second.comp_extClass_assoc y (by omega)
    · intro hz
      exact Ext.contravariant_sequence_exact₃ P.second Y z hz (by omega)
  · ext x
    exact (P.first_obstruction Y (n + 1) x).symm

end TwoStepExtension

section Cokernels

variable {C V W Z B D : Type*} [Ring C]
  [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] [AddCommGroup Z] [Module C Z]
  [AddCommGroup B] [Module C B] [AddCommGroup D] [Module C D]

/-- The canonical three-term sequence of cokernels of two composable maps. -/
theorem cokernel_comp_exact (f : V →ₗ[C] W) (g : W →ₗ[C] Z) :
    ∃ a : (W ⧸ f.range) →ₗ[C] Z ⧸ (g.comp f).range,
      ∃ b : (Z ⧸ (g.comp f).range) →ₗ[C] Z ⧸ g.range, Function.Exact a b ∧ Function.Surjective b
        := by
  let J := (g.comp f).range
  have hJ : J ≤ g.range := LinearMap.range_comp_le_range _ _
  let a : (W ⧸ f.range) →ₗ[C] (Z ⧸ J) := f.range.mapQ J g (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)
  let b : (Z ⧸ J) →ₗ[C] (Z ⧸ g.range) := J.mapQ g.range LinearMap.id hJ
  refine ⟨a, b, ?_, ?_⟩
  · intro t
    obtain ⟨x, rfl⟩ := J.mkQ_surjective t
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero g.range).mp hx
      refine ⟨f.range.mkQ w, ?_⟩
      exact congrArg J.mkQ hw
    · rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := f.range.mkQ_surjective w
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero g.range).mpr ⟨y, rfl⟩
  · intro t
    obtain ⟨x, rfl⟩ := g.range.mkQ_surjective t
    exact ⟨J.mkQ x, rfl⟩

/-- The cokernel of the composite is an extension of one obstruction image by a quotient
of the other obstruction image. -/
theorem cokernel_layers_of_two_obstructions (f : V →ₗ[C] W) (g : W →ₗ[C] Z)
    (d : W →ₗ[C] B) (e : Z →ₗ[C] D) (hf : f.range = d.ker) (hg : g.range = e.ker) :
    ∃ a : d.range →ₗ[C] Z ⧸ (g.comp f).range,
      ∃ b : (Z ⧸ (g.comp f).range) →ₗ[C] e.range, Function.Exact a b ∧ Function.Surjective b := by
  obtain ⟨a, b, hab, hb⟩ := cokernel_comp_exact f g
  let u := (Submodule.quotEquivOfEq _ _ hf).trans d.quotKerEquivRange
  let v := (Submodule.quotEquivOfEq _ _ hg).trans e.quotKerEquivRange
  refine ⟨a.comp u.symm.toLinearMap, v.toLinearMap.comp b, ?_, v.surjective.comp hb⟩
  intro x
  change v (b x) = 0 ↔ ∃ y, a (u.symm y) = x
  rw [map_eq_zero_iff v v.injective, hab x]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨u z, by rw [u.symm_apply_apply]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨u.symm z, rfl⟩

/-- If the cokernels of two successive maps inject into Noetherian obstruction modules, their
composite has finitely generated cokernel. -/
theorem finite_cokernel_of_two_obstructions (f : V →ₗ[C] W) (g : W →ₗ[C] Z)
    (d : W →ₗ[C] B) (e : Z →ₗ[C] D) [IsNoetherian C B] [IsNoetherian C D]
    (hf : f.range = d.ker) (hg : g.range = e.ker) :
    Module.Finite C (Z ⧸ (g.comp f).range) := by
  obtain ⟨a, b, hab, hb⟩ := cokernel_layers_of_two_obstructions f g d e hf hg
  exact Module.Finite.of_exact hab hb

end Cokernels

/-- In each degree the cokernel of multiplication by the splice is an extension of a subspace
of `Ext T Y (n + 2)` by a quotient of a subspace of `Ext T Y (n + 1)`. -/
theorem TwoStepExtension.period_cokernel_layers {R k : Type u} [Field k] [Ring R] [Algebra k R]
    {X T : ModuleCat.{u} R} (P : TwoStepExtension X T) (Y : ModuleCat.{u} R) (n : ℕ) :
    ∃ U : Submodule k (Ext T Y (n + 1)), ∃ W : Submodule k (Ext T Y (n + 2)),
      ∃ a : U →ₗ[k] Ext X Y (n + 2) ⧸
        (P.period.precompOfLinear k Y (a := n) (b := n + 2) (by omega)).range,
      ∃ b : (Ext X Y (n + 2) ⧸
        (P.period.precompOfLinear k Y (a := n) (b := n + 2) (by omega)).range) →ₗ[k] W,
          Function.Exact a b ∧ Function.Surjective b := by
  let f := P.second.extClass.precompOfLinear k Y (a := n) (b := n + 1) (by omega)
  let g := P.first.extClass.precompOfLinear k Y (a := n + 1) (b := n + 2) (by omega)
  have hm : P.period.precompOfLinear k Y (a := n) (b := n + 2) (by omega) = g.comp f := by
    ext x
    exact Ext.comp_assoc P.first.extClass P.second.extClass x rfl (by omega) (by omega)
  rw [hm]
  obtain ⟨hf, hg⟩ := P.obstruction_ranges k Y n
  exact ⟨_, _, cokernel_layers_of_two_obstructions f g _ _ hf hg⟩

section Inflation

variable (k : Type u) [Field k] {G Q : Type u} [Group G] [Group Q] (φ : G →* Q)

/-- Inflating the regular representation of the quotient gives the permutation module
`k[Q]` over `k[G]`. -/
abbrev inflatedRegular : ModuleCat.{u} (MonoidAlgebra k G) :=
  (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k φ)).obj
    (ModuleCat.of (MonoidAlgebra k Q) (MonoidAlgebra k Q))

theorem counit_map_group (x : MonoidAlgebra k G) :
    counitAlgHom k (MonoidAlgebra k Q) (MonoidAlgebra.mapDomainRingHom k φ x) =
      counitAlgHom k (MonoidAlgebra k G) x := by
  have h : (counitAlgHom k (MonoidAlgebra k Q)).comp (MonoidAlgebra.mapDomainAlgHom k k φ) =
      counitAlgHom k (MonoidAlgebra k G) := by ext; simp
  exact DFunLike.congr_fun h x

theorem inflate_trivial_eq :
    (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k φ)).obj
      (trivialModuleCat k (MonoidAlgebra k Q)) = trivialModuleCat k (MonoidAlgebra k G) := by
  apply congrArg (fun m : Module (MonoidAlgebra k G) k => @ModuleCat.of _ _ k _ m)
  apply Module.ext'
  intro r a
  exact congrArg (fun c : k => HMul.hMul (α := k) (β := k) c a) (counit_map_group k φ r)

theorem shortExact_restrict {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (C : ShortComplex (ModuleCat.{u} S)) (h : C.ShortExact) :
    (C.map (ModuleCat.restrictScalars f)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.moduleCat_exact_iff _).mpr ((ShortComplex.moduleCat_exact_iff C).mp h.exact)
  · exact (ModuleCat.mono_iff_injective _).2 h.moduleCat_injective_f
  · exact (ModuleCat.epi_iff_surjective _).2 h.moduleCat_surjective_g

/-- Pulling the cyclic augmentation and norm sequences back along `φ` constructs the extension
with both middle terms equal to the inflated regular module. In particular one can take `φ` to be
the quotient map by a normal subgroup of prime index. -/
def inflatedCyclicExtension [Finite Q] [IsCyclic Q] :
    TwoStepExtension (trivialModuleCat k (MonoidAlgebra k G)) (inflatedRegular k φ) := by
  classical
  letI := IsCyclic.commGroup (α := Q)
  letI := Fintype.ofFinite Q
  let g := Classical.choose (IsCyclic.exists_generator (α := Q))
  let hg := Classical.choose_spec (IsCyclic.exists_generator (α := Q))
  let f := MonoidAlgebra.mapDomainRingHom k φ
  let F := ModuleCat.restrictScalars f
  rw [← inflate_trivial_eq k φ]
  let S := cyclicAugSeq k Q g hg
  let T := cyclicNormSeq k Q g hg
  exact {
    I := F.obj (cyclicImg k Q g)
    i := F.map S.f
    ε := F.map S.g
    j := F.map T.f
    d := F.map T.g
    iε := by rw [← F.map_comp, S.zero, F.map_zero]
    jd := by rw [← F.map_comp, T.zero, F.map_zero]
    first := shortExact_restrict f S (cyclicAugSeq_exact k Q g hg)
    second := shortExact_restrict f T (cyclicNormSeq_exact k Q g hg) }

/-- At prime index the cyclic quotient hypothesis is automatic. -/
def primeIndexExtension [Finite G] (H : Subgroup G) [H.Normal] (h : H.index.Prime) :
    TwoStepExtension (trivialModuleCat k (MonoidAlgebra k G))
      (inflatedRegular k (QuotientGroup.mk' H)) := by
  letI : Fact H.index.Prime := ⟨h⟩
  letI : IsCyclic (G ⧸ H) := isCyclic_of_prime_card H.index_eq_card.symm
  exact inflatedCyclicExtension k (QuotientGroup.mk' H)

end Inflation

end OMA.EV

end

/- Adjunction on extensions and the permutation representation -/

namespace OMA.EV

open CategoryTheory Limits Abelian

section ExtAdjunction

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Restriction followed by pullback along the unit of the adjunction. -/
noncomputable def extAdjunctionMap (X : C) (Y : D) (n : ℕ) :
    Ext (L.obj X) Y n →+ Ext X (R.obj Y) n :=
  ((Ext.mk₀ (adj.unit.app X)).precomp (R.obj Y) (zero_add n)).comp (R.mapExtAddHom _ _ n)

/-- Adjunction on extensions respects the right action by Yoneda composition. -/
theorem extAdjunctionMap_comp {X : C} {Y Z : D} {n m l : ℕ}
    (a : Ext (L.obj X) Y n) (b : Ext Y Z m) (h : n + m = l) :
    extAdjunctionMap adj X Z l (a.comp b h) =
      (extAdjunctionMap adj X Y n a).comp (b.mapExactFunctor R) h := by
  change (Ext.mk₀ _).comp ((a.comp b h).mapExactFunctor R) (zero_add l) = _
  rw [Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add n) h (by lia)).symm

theorem extAdjunctionMap_mk₀ {X : C} {Y : D} (g : L.obj X ⟶ Y) :
    extAdjunctionMap adj X Y 0 (Ext.mk₀ g) = Ext.mk₀ (adj.homEquiv X Y g) := by
  change (Ext.mk₀ _).comp ((Ext.mk₀ g).mapExactFunctor R) rfl = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_unit]

/-- An exact right adjoint preserving injective objects gives adjunction in every Ext degree. -/
theorem extAdjunctionMap_bijective [EnoughInjectives D] [R.PreservesInjectiveObjects]
    (X : C) (Y : D) (n : ℕ) : Function.Bijective (extAdjunctionMap adj X Y n) := by
  induction n generalizing Y with
  | zero =>
    have h : extAdjunctionMap adj X Y 0 ∘ Ext.mk₀ = Ext.mk₀ ∘ (adj.homEquiv X Y) :=
      funext (extAdjunctionMap_mk₀ adj)
    apply (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective (L.obj X) Y)).mp
    rw [h]
    exact (Ext.mk₀_bijective _ _).comp (adj.homEquiv X Y).bijective
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι Y))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have hR := hS.map_of_exact R
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under Y))
    have : Injective ((S.map R).X₂) := R.injective_obj S.X₂
    apply AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ S.g).postcomp (L.obj X) (add_zero n)) (hS.extClass.postcomp (L.obj X) rfl)
      ((Ext.mk₀ (R.map S.g)).postcomp X (add_zero n)) (hR.extClass.postcomp X rfl)
      (extAdjunctionMap adj X S.X₂ n) (extAdjunctionMap adj X S.X₃ n)
    · ext a
      change ((extAdjunctionMap adj X S.X₂ n) a).comp (Ext.mk₀ (R.map S.g)) (add_zero n) =
        (extAdjunctionMap adj X S.X₃ n) (a.comp (Ext.mk₀ S.g) (add_zero n))
      simpa only [Ext.mapExactFunctor_mk₀] using
        (extAdjunctionMap_comp adj a (Ext.mk₀ S.g) (add_zero n)).symm
    · ext a
      change ((extAdjunctionMap adj X S.X₃ n) a).comp hR.extClass rfl =
        (extAdjunctionMap adj X S.X₁ (n+1)) (a.comp hS.extClass rfl)
      rw [← Ext.mapExactFunctor_extClass R hS]
      exact (extAdjunctionMap_comp adj a hS.extClass rfl).symm
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS n (n+1) rfl)
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hR n (n+1) rfl)
    · exact (ih _).surjective
    · exact ih _
    · intro e
      exact Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _) rfl
    · intro e
      exact Ext.covariant_sequence_exact₁ _ hR e (Ext.eq_zero_of_injective _) rfl

/-- The degreewise Shapiro equivalence for a linear adjunction. -/
noncomputable def extAdjunctionLinearEquiv (k : Type*) [CommRing k]
    [Linear k C] [Linear k D] [R.Linear k] [EnoughInjectives D] [R.PreservesInjectiveObjects]
    (X : C) (Y : D) (n : ℕ) : Ext (L.obj X) Y n ≃ₗ[k] Ext X (R.obj Y) n :=
  LinearEquiv.ofBijective (((Ext.mk₀ (adj.unit.app X)).precompOfLinear k (R.obj Y)
    (zero_add n)).comp
    (R.mapExtLinearMap k (L.obj X) Y n)) (extAdjunctionMap_bijective adj X Y n)

end ExtAdjunction

section Induced

universe a

variable {k G : Type a} [Field k] [Group G] (S : Subgroup G) [S.FiniteIndex]

local instance shapiroHasExt (M : Type a) [Group M] : HasExt.{a} (Rep.{a} k M) :=
  hasExt_of_enoughProjectives.{a} (Rep.{a} k M)

local instance shapiroEnoughInjectives : EnoughInjectives (Rep.{a} k G) :=
  (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).enoughInjectives_iff.mpr inferInstance

local instance shapiroResInjectives : (Rep.resFunctor.{a} (k :=
  k) S.subtype).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Rep.indResAdjunction.{a} k S.subtype)

/-- Shapiro's equivalence with the induced module in the contravariant argument. -/
noncomputable def indShapiroEquiv (X : Rep.{a} k S) (Y : Rep.{a} k G) (n : ℕ) :
    Ext (Rep.ind S.subtype X) Y n ≃ₗ[k] Ext X (Rep.res S.subtype Y) n :=
  extAdjunctionLinearEquiv (L := Rep.indFunctor.{a} k S.subtype)
    (R := Rep.resFunctor.{a} (k := k) S.subtype) (Rep.indResAdjunction.{a} k S.subtype) k X Y n

/-- Postcomposing against a class over the large group acts on the subgroup side by restriction. -/
theorem indShapiroEquiv_comp {X : Rep.{a} k S} {Y Z : Rep.{a} k G} {i j : ℕ}
    (x : Ext (Rep.ind S.subtype X) Y i) (z : Ext Y Z j) :
    indShapiroEquiv S X Z (i + j) (x.comp z rfl) =
      (indShapiroEquiv S X Y i x).comp (z.mapExactFunctor (Rep.resFunctor S.subtype)) rfl :=
  extAdjunctionMap_comp (Rep.indResAdjunction.{a} k S.subtype) x z rfl

variable [S.Normal]

/-- The regular representation of the quotient, inflated to the original group. -/
noncomputable abbrev quotientRegularRep : Rep.{a} k G :=
  Rep.ofModuleMonoidAlgebra.obj
    ((ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' S))).obj
      (ModuleCat.of (MonoidAlgebra k (G ⧸ S)) (MonoidAlgebra k (G ⧸ S))))

/-- Read an element of the inflated quotient representation in its group algebra. -/
abbrev quotientCoe (a : quotientRegularRep (k := k) S) : MonoidAlgebra k (G ⧸ S) := a

/-- Identify the inflated regular module of the quotient with the representation coinduced
from the trivial module. A group-algebra element is sent to its coefficient at the inverse coset. -/
noncomputable def quotientCoindHom : quotientRegularRep (k := k) S ⟶
    Rep.coind S.subtype (Rep.trivial k S k) := ConcreteCategory.ofHom (C := Rep k G) {
  toFun a := ⟨fun g => (quotientCoe S a).coeff ((QuotientGroup.mk' S g)⁻¹), by
    intro h g
    change (quotientCoe S a).coeff ((QuotientGroup.mk' S (h.val * g))⁻¹) = _
    rw [map_mul, show QuotientGroup.mk' S h.val = 1 from
      (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' c a := by
    apply Subtype.ext
    ext g
    change ((MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' S)
      (algebraMap k (MonoidAlgebra k G) c)) * (quotientCoe S a)).coeff _ = _
    simp
  isIntertwining' g := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    ext h
    change ((MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' S)
      (MonoidAlgebra.single g 1)) * (quotientCoe S a)).coeff
      ((QuotientGroup.mk' S h)⁻¹) = (quotientCoe S a).coeff
      ((QuotientGroup.mk' S (h*g))⁻¹)
    simp }

/-- The inflated quotient regular representation is induced from the subgroup's trivial module. -/
noncomputable def quotientIndTrivialIso :
    quotientRegularRep (k := k) S ≅ Rep.ind S.subtype (Rep.trivial k S k) := by
  classical
  let f := quotientCoindHom (k := k) S
  have hinj : Function.Injective f.hom := by
    intro a b h
    apply MonoidAlgebra.ext
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective S q
    have e := congrArg (fun y : Rep.coind S.subtype (Rep.trivial k S k) => y.val g⁻¹) h
    change (quotientCoe S a).coeff ((QuotientGroup.mk' S g⁻¹)⁻¹) =
      (quotientCoe S b).coeff ((QuotientGroup.mk' S g⁻¹)⁻¹) at e
    simpa using e
  have hsurj : Function.Surjective f.hom := by
    intro y
    let u : G ⧸ S → k := Quotient.lift (fun g : G => y.val g⁻¹) (by
      intro a b hab
      let t : S := ⟨(a⁻¹ * b)⁻¹, S.inv_mem (QuotientGroup.leftRel_apply.mp hab)⟩
      have e := y.property t a⁻¹
      change y.val ((a⁻¹ * b)⁻¹ * a⁻¹) = y.val a⁻¹ at e
      simpa [mul_assoc] using e.symm)
    let a : MonoidAlgebra k (G ⧸ S) := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm u)
    refine ⟨a, Subtype.ext <| funext fun g => ?_⟩
    change (Finsupp.equivFunOnFinite.symm u) ((QuotientGroup.mk' S g)⁻¹) = y.val g
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, ← map_inv]
    change y.val g⁻¹⁻¹ = y.val g
    simp
  have : Mono f := (Rep.mono_iff_injective f).mpr hinj
  have : Epi f := (Rep.epi_iff_surjective f).mpr hsurj
  have : IsIso f := isIso_of_mono_of_epi f
  exact asIso f ≪≫ (Rep.indCoindIso (Rep.trivial k S k)).symm

end Induced

end OMA.EV
