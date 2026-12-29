/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.RelativeChains
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Descent.TestCover

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

This file: v-covers of perfect rings descend: follow a class by Zorn to a valuation ring. -/

@[expose] public section

namespace GRH

seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section


open RingHom hiding mk
open LinearMap hiding lTensor rTensor mk ker rTensor_tensor
open TensorProduct Ideal Quotient Function ValuationRing Module NeZero Algebra ULift IsLocalRing
  CategoryTheory Limits Functor AlgebraTensorModule ConcreteCategory ObjectProperty H Comparison Ten
  Filter Localization MonoidalCategory Flat WittVector AlgHom
open ModuleCat hiding ofHom
variable {p} [ThePrime p] {S M M' M'' V A} [CommRing S] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup M''] [CommRing V] [CommRing A] (N : Type) [AddCommGroup N] [Module OFlat N]
  [Algebra OFlat S] [Module S M] [Module S M'] [Module S M''] {a b d : PerfectAlg (p := p) S} (φ :
  b ⟶ d) {C} [Category C] {K n} {Φ : C ⥤ ModuleCat S} {z :
  H K (moduleCoeff (Φ ⋙ tensorWith S M)) n} {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}

/-- 𝔪 ⊗ S is torsion-free, so flat, for reduced S -/
instance MaxIdealTensor.isTorsionFree_of_isReduced [IsReduced S] : IsTorsionFree OFlat (MaxIdealFlat
  ⊗[OFlat] S) := ⟨fun t k ↦ congr(⇑$(lTensor_smul_action ..)).subst ((injective_iff_eq_zero_of_exact
  (lTensor_exact _ (lsmul _ _ t).exact_subtype_ker_map)).2 (ext' fun m ⟨x, h⟩ ↦ by
    obtain ⟨s, k, rfl, n, d, e⟩ := m.exists_smul_eq k.ne_zero
    simp at h
    simp [smul_tmul, IsReduced.eq_zero (s • x) ⟨n + 1, by grind [smul_pow, Algebra.smul_def]⟩]))⟩

/-- Let V be a perfect valuation ring over O^♭ in which π is a non-zero non-unit. There are a
p-adic test c and an O^♭-algebra map φ: V → c^♭ with kernel inside πV such that V/ker φ →
c^♭ is faithfully flat. -/
lemma exists_faithfullyFlat_padicTest (V : CommAlg OFlat) [IsDomain V] [ValuationRing V]
  [PerfectRing V p] (h : IsSMulRegular V pFlat) (u : ¬IsUnit (algebraMap _ V pFlat)) : ∃ (c :
  PadicTest) (φ : V →ₐ[OFlat] c.TiltRing), φ.kerLift.FaithfullyFlat ∧ ∀ y, φ y = 0 → algebraMap _ V
  pFlat ∣ y := (exists_cell_over (ker_isPrime (TensorProduct.productMap (.liftOfSurjective (ofId ..)
  theta_surjective (ofId ..) fun _ a ↦ eq_zero_iff_mem.2 (u <| isUnit_of_dvd_unit (map_dvd _
  (map_dvd _ (theta_eq_zero_iff_xi_dvd.1 a))) ·))
  { toRingHom := .comp (IsLocalRing.residue _) constantCoeff
    commutes' := fun _ ↦ rfl } : OC ⊗[Ainf] wittFunctor.obj V →ₐ[_] ResidueField V).toRingHom)
        (isSMulRegular_tensor_witt (.of_ne_zero out) ⟨‹_›,
  h⟩) (by simp [p_eq_zero_of_algebra_oFlat])).elim fun W ⟨_, _, y, H⟩ ↦ by
  let c := cellPoint ((wittFunctor ⋙ algBaseChange _) V) fun _ : Unit ↦ y
  obtain ⟨⟨φ : _ →+* c.1.TiltRing, r⟩, hφ⟩ := surjective_of_epi (homTiltIso.hom _) c.2
  have e : c.1.ProdRing ≃+* W := .piUnique fun () ↦ W
  have := e.injective.isDomain
  have := e.symm.surjective.valuationRing e.symm.toRingHom
  algebraize [φ.kerLift]
  have := ker_isPrime φ
  obtain ⟨_, _⟩ := isTorsionFree_iff_algebraMap_injective.2 φ.kerLift_injective,
    (mkₐ_surjective V (ker φ)).valuationRing
  have : IsLocalHom φ.kerLift := ⟨Quot.ind fun v k ↦ .map (mkₐ V _) (by_contra fun hv ↦ H _
    (eq_zero_iff_mem.2 (mul_mem_left _ _ hv)) (.apply (congr($(hφ).down.hom' (_ ⊗ₜ _)).subst
    ((c.1.thetaIso_hom_one_tmul _).substr (.map _ ((map_teichmuller ..).substr (k.map _))))) ()))⟩
  exact ⟨_, { toRingHom := _, commutes' := r }, .of_flat_of_isLocalHom,
      fun y e ↦ (dvd_total ..).resolve_right
    (IsLeftRegular.ne_zero (R := c.1.TiltRing) c.1.isPerfectTorsionFree_tilt.2 <| zero_dvd_iff.1 <|
    e ▸ r _ ▸ map_dvd _ ·)⟩

local instance : IsScalarTower S S M := inferInstance

/-- For an S-linear map f: M → M' and a functor Φ to S-modules, the induced homomorphism H^n(K,
M ⊗ Φ) → H^n(K, M' ⊗ Φ). -/
def tensorPush := (pushHom K _ _ n).comp (.mk' (fun f ↦ coeffMap (Φ.whiskerLeft
  ((curriedTensor _).map (↟f)) : Φ ⋙ tensorWith S M ⟶ Φ ⋙ tensorWith S M')) (by aesop))

@[simp] lemma tensorPush_comp : tensorPush (g ∘ₗ f) z =
  tensorPush g (tensorPush f z) := by erw [← push_comp]; simp [tensorPush]; rfl

private lemma tensorPush_identity {Φ : C ⥤ ModuleCat S}
    (z : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n) :
    tensorPush (LinearMap.id : M →ₗ[S] M) z = z := by
  have identityCoefficients : coeffMap (Φ.whiskerLeft
      (𝟙 ((curriedTensor (ModuleCat S)).obj (.of S M)))) = 𝟙 _ := by
    ext D x
    rfl
  have equality : z.comp (.mk₀ (coeffMap (Φ.whiskerLeft
      (𝟙 ((curriedTensor (ModuleCat S)).obj (.of S M)))))) rfl = z :=
    (congrArg (fun β ↦ z.comp (.mk₀ β) rfl) identityCoefficients).trans z.comp_mk₀_id
  simpa [tensorPush, pushHom, push] using! equality

/-- Let M → M' → M'' → 0 be exact via f, g, with f ⊗ Φ(A) injective for all A. If H^m(K, M'' ⊗
Φ) = 0 for all m < n, then a class in H^n(K, M ⊗ Φ) killed by f is zero. -/
lemma eq_of_tensorPush_eq {y} (e : Exact f g) (s : Surjective g) (i : ∀ A, Injective
  (f.rTensor (Φ A))) (h : ∀ m < n, Subsingleton (H K (moduleCoeff (Φ ⋙ tensorWith S M'')) m)) :
  tensorPush f z = tensorPush f y → z = y := ((LongExactSeq.covariant
  ((shortExact_of_app (g := whiskerRight (Φ.whiskerLeft ((curriedTensor _).map (↟g)))
  (forget₂ ..)) i (fun _ ↦ rTensor_exact _ e s) fun _ ↦ rTensor_surjective _ s).2.map_of_exact
  (.obj (whiskeringRight ..) _)) _).f_injective_of_g_surjective (⟨0, h · · |>.allEq _ ·⟩) ·)

open WidePushout in
/-- Let S be an O^♭-algebra and φ: b → d a map of perfect S-algebras. On perfect S-algebras, the
(m+1)-fold fibre power of h_d over h_b is representable. -/
lemma exists_repr_cech m : ∃ D z, AllBijective (@pointMap _ _ (cech (reprMap φ) m) D z ·) :=
  have := @PerfectAlg.closed_under_widePushoutShape p S _ _ p_eq_zero_of_algebra_oFlat; ⟨_,
    ⟨(⟨ι (fun _ ↦ φ) ·⟩), by simp [reprMap, reprFunctor, DFunLike.coe,
    arrow_ι fun _ ↦ φ]⟩, fun _ ↦ bijective_iff_has_inverse.2 ⟨fun e ↦ ⟨desc _ _
        (congr($(e.property ·
  0).down))⟩, by constructor <;> intro <;> solve_by_elim [Subtype.ext, funext,
    ULift.ext, ι_desc fun _ ↦ φ, (eq_desc_of_comp_eq ..).symm, (arrow_ι_assoc ..).symm]⟩⟩

/-- For a map φ: b → d of perfect S-algebras, the functor D ↦ ℤ[Hom(b,D)]/ℤ[maps that factor
through φ] from perfect S-algebras to abelian groups. -/
abbrev relFreeAbOfHom := _root_.GRH.relFreeAb (.range (reprMap φ))

/-- Flat base change. Let S be an O^♭-algebra, φ: b → d perfect S-algebras, Q = ℤ[h_b]/ℤ[im h_d],
V → A a flat map of S-algebras. If x in H^n(Q, V⊗Φ) dies in H^n(Q, A⊗Φ), then 1⊗x = 0 in A ⊗_V
H^n(Q, V⊗Φ). -/
lemma one_tmul_eq_zero_of_tensorPush {Φ : _ ⥤ ModuleCat S} [Algebra S V] [Algebra V A] [Algebra S A]
  [IsScalarTower S V A] [Flat V A] (x : H (relFreeAbOfHom φ) (moduleCoeff (Φ ⋙ tensorWith V V)) n)
  (e : tensorPush (algHom S V A).toLinearMap x = 0) :
  (1 : A) ⊗ₜ[V] x = 0 := let r D := (cancelBaseChange S V V A (Φ D)).symm.toLinearMap
  (map_eq_zero_iff _ ((Ten.devissage.isClosedClass.2 _ (relFreeAb.shortExact _).2
    (Ten.devissage.bijective_range_of_cech _ fun _ ↦ Ten.devissage.isClosedClass.of_bijective _
    (exists_repr_cech ..).choose_spec.choose_spec (Ten.freeAb_reprBy _))).1 (Ten.freeAb_reprBy _)
    n).1).1 ((congrArg (x.push _ · n) (by
    ext D; congrm ⟨$(show TensorProduct.mk _ _ _ 1 =
        r D ∘ₗ rTensor _ _ (Algebra.linearMap ..) by aesop)
    _⟩)).trans ((push_comp _ (coeffMap (⟨fun D ↦ ↟(r D), by delta tensorWith; aesop⟩ :
    Φ ⋙ tensorWith V A ⟶ _)) _).trans ((congrArg _ e).trans (map_zero _))))

instance (priority := low) [Algebra V S] : Algebra V a.obj := .compHom _ (algebraMap V S)

instance [Algebra V S] : IsScalarTower V S a.obj := .of_compHom ..

/-- The functor sending a perfect S-algebra D to D ⊗ N ⊗ 𝔪, tensor products over O^♭ with 𝔪 its
maximal ideal, regarded as an S-module. -/
def perfectAlmostCoeff : PerfectAlg (p := p) S ⥤ ModuleCat S :=
  .mk _ fun f ↦ ↟(rTensor OFlat (N ⊗[OFlat] MaxIdealFlat) f.hom.hom'.toLinearMap)

variable {N} {z : H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S a.obj)) n}

open scoped Classical in
private lemma dvd_indicator_mul {R : Type*} [MonoidWithZero R] (a b : R) :
    a ∣ (if a ∣ b then 1 else 0) * b := by
  by_cases divides : a ∣ b
  · simpa only [ite_eq_left divides, one_mul] using divides
  · simp only [ite_eq_right divides, zero_mul, dvd_zero]

private def eventuallyOne {I : Type*} (l : Filter I) {R : I → Type*} [∀ i, Monoid (R i)] :
    Submonoid (∀ i, R i) :=
  ⟨⟨{y | ∀ᶠ t in l, y t = 1}, (·.mp <| ·.mono (by aesop))⟩, by simp⟩

private lemma dvd_monoidOf_eventuallyOne {I : Type*} (l : Filter I) {R : I → Type*}
    [∀ i, CommRing (R i)] {f g : ∀ i, R i} (h : ∀ᶠ i in l, f i ∣ g i) :
    monoidOf (eventuallyOne l) f ∣ monoidOf (eventuallyOne l) g := by
  classical
  let indicator : ∀ i, R i := fun i ↦ if f i ∣ g i then 1 else 0
  have member : indicator ∈ eventuallyOne l := h.mono fun _ hi ↦ ite_eq_left hi
  have divides : f ∣ indicator * g :=
    pi_dvd_iff.2 fun i ↦ dvd_indicator_mul (f i) (g i)
  exact (monoidOf _).map_dvd_map.2 ⟨indicator, member, divides⟩

private lemma exists_tensorPush_ne_zero_of_chain {c : Set (a.obj → a.obj → Prop)}
    (chain : IsChain (· ≤ ·) c) (nonempty : c.Nonempty) {B : c → PerfectAlg (p := p) S}
    {ψ : ∀ t : c, a.obj →ₐ[S] (B t).obj} (nonzero : ∀ t : c, tensorPush (ψ t).toLinearMap z ≠ 0)
    (relation : ∀ t : c, t.val = (ψ t · ∣ ψ t ·)) :
    ∃ (L : PerfectAlg (p := p) S) (liftToLimit : a.obj →ₐ[S] L.obj),
      tensorPush liftToLimit.toLinearMap z ≠ 0 ∧ ∀ t ∈ c, t ≤ (liftToLimit · ∣ liftToLimit ·) := by
  let M : Submonoid (∀ t, (B t).obj) := eventuallyOne atTop
  have perfectPower : Bijective (fun u : ∀ t, (B t).obj ↦ u ^ p) :=
    Bijective.piMap (B · |>.property.bijective_frobenius)
  have nonemptyAtTop : NeBot (atTop : Filter c) :=
    atTop_neBot_iff.2 ⟨nonempty.to_subtype, chain.directedOn.isDirectedOrder⟩
  have perfect : PerfectRing (Localization M) p := by
    have : IsReduced (∀ t, (B t).obj) := isReduced_of_perfectRing ⟨perfectPower⟩
    refine perfectRing_of_pow_surjective p_eq_zero_of_algebra_oFlat fun x ↦ x.ind ?_
    rintro ⟨u, v, hv⟩
    obtain ⟨u, rfl⟩ := perfectPower.surjective u
    obtain ⟨v, rfl⟩ := perfectPower.surjective v
    have mem : v ∈ M := hv.mono fun t ↦ (powMulEquiv (B t).obj p).map_eq_one_iff.mp
    exact ⟨.mk u ⟨v, mem⟩, mk_pow ..⟩
  let L : PerfectAlg (p := p) S := ⟨.of _ (Localization M), perfect⟩
  let liftToLimit : a.obj →ₐ[S] L.obj := (algHom ..).comp (.pi ψ)
  refine ⟨L, liftToLimit, ?_, ?_⟩
  · intro q
    let Ψ : a.obj →ₐ[S] ∀ t, (B t).obj := .pi ψ
    obtain ⟨denominator, vanishes :
        tensorPush (mulLeft S denominator.val) (tensorPush Ψ.toLinearMap z) = 0⟩ :=
      (IsLocalizedModule.eq_zero_iff M (TensorProduct.mk _ _ _ 1)).1
        (one_tmul_eq_zero_of_tensorPush φ (tensorPush Ψ.toLinearMap z)
          (tensorPush_comp.symm.trans q))
    obtain ⟨t, ht⟩ := nonemptyAtTop.nonempty_of_mem denominator.property
    have ht' : denominator.val t = 1 := ht
    have factor : (ψ t).toLinearMap = proj t ∘ₗ mulLeft S denominator.val ∘ₗ Ψ.toLinearMap := by
      ext u
      simp [Ψ, ht']
    apply nonzero t
    have composition : tensorPush (mulLeft S denominator.val ∘ₗ Ψ.toLinearMap) z = 0 :=
      (tensorPush_comp (f := Ψ.toLinearMap) (g := mulLeft S denominator.val)).trans vanishes
    rw [factor, tensorPush_comp, composition, map_zero]
  · intro t ht f g h
    have eventuallyDivides : ∀ᶠ u : c in atTop, ψ u f ∣ ψ u g :=
      (eventually_ge_atTop ⟨t, ht⟩).mono fun u hu ↦ (relation u).le f g (hu f g h)
    exact dvd_monoidOf_eventuallyOne atTop eventuallyDivides

/-- Let φ: b → d and a be perfect S-algebras, 0 ≠ z ∈ H^n(ℤ[h_b]/ℤ[im h_d], D ↦ a ⊗_S D ⊗ N ⊗
𝔪). Among maps ψ from a to perfect S-algebras keeping z non-zero, one has maximal relation
{(f, g) : ψ(f) ∣ ψ(g)}. -/
lemma exists_maximal_tensorPush_ne_zero (hz : z ≠ 0) : ∃ m : a.obj → a.obj → Prop, Maximal (fun s ↦
    ∃ (B : PerfectAlg (p := p) S) (ψ : a.obj →ₐ[S] B.obj),
      tensorPush ψ.toLinearMap z ≠ 0 ∧ s = (ψ · ∣ ψ ·)) m := by
  let good : Set (a.obj → a.obj → Prop) :=
      {s | ∃ (B : PerfectAlg (p := p) S) (ψ : a.obj →ₐ[S] B.obj),
    tensorPush ψ.toLinearMap z ≠ 0 ∧ s = (ψ · ∣ ψ ·)}
  have upperBound (c : Set (a.obj → a.obj → Prop)) (hc : c ⊆ good) (chain : IsChain (· ≤ ·) c)
      (s : a.obj → a.obj → Prop) (hs : s ∈ c) : ∃ ub ∈ good, ∀ t ∈ c, t ≤ ub := by
    have choice (t : c) : ∃ (B : PerfectAlg (p := p) S) (ψ : a.obj →ₐ[S] B.obj),
        tensorPush ψ.toLinearMap z ≠ 0 ∧ t.val = (ψ · ∣ ψ ·) := hc t.property
    choose B ψ nonzero relation using choice
    obtain ⟨L, liftToLimit, survives, upper⟩ :=
      exists_tensorPush_ne_zero_of_chain φ chain ⟨s, hs⟩ nonzero relation
    exact ⟨(liftToLimit · ∣ liftToLimit ·), ⟨L, liftToLimit, survives, rfl⟩, upper⟩
  have identity : (fun x y : a.obj ↦ x ∣ y) ∈ good := by
    refine ⟨a, AlgHom.id S a.obj, ?_, rfl⟩
    simpa only [AlgHom.toLinearMap_id, tensorPush_identity] using hz
  obtain ⟨m, _, maximal⟩ := zorn_le_nonempty₀ good upperBound _ identity
  exact ⟨m, maximal⟩

private lemma saturation_dvd_total {S A Q : Type*} [CommRing S] [CommRing A] [CommRing Q]
    [IsDomain Q] [Algebra S A] [Algebra S Q] (f : A →ₐ[S] Q) (total : ∀ x y, f x ∣ f y ∨ f y ∣ f x)
    (y z : f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors Q) inf_le_left) :
    y ∣ z ∨ z ∣ y := by
  have step (v u v' u' : A)
      (y z : f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors Q) inf_le_left)
      (hv : f v ≠ 0) (hv' : f v' ≠ 0) (hu : f u = f v * y.val) (hu' : f u' = f v' * z.val)
      (h : f (v' * u) ∣ f (v * u')) : y ∣ z := by
    obtain ⟨w, hw⟩ := h
    have product : z.val = y.val * w := by
      apply mul_left_cancel₀ (mul_ne_zero hv hv')
      rw [map_mul, map_mul, hu, hu'] at hw
      linear_combination hw
    by_cases zero : f (v' * u) = 0
    · have yZero : y.val = 0 := by
        rw [map_mul, hu] at zero
        exact ((mul_eq_zero.1 ((mul_eq_zero.1 zero).resolve_left hv')).resolve_left hv)
      exact ⟨0, Subtype.ext (by rw [product, yZero, zero_mul, mul_zero, ZeroMemClass.coe_zero])⟩
    · exact ⟨⟨w, f (v' * u), ⟨⟨_, rfl⟩, mem_nonZeroDivisors_of_ne_zero zero⟩, v * u', hw⟩,
        Subtype.ext product⟩
  obtain ⟨_, ⟨⟨v, rfl⟩, hv⟩, u, hu⟩ := y.property
  obtain ⟨_, ⟨⟨v', rfl⟩, hv'⟩, u', hu'⟩ := z.property
  have nonzero := nonZeroDivisors.ne_zero hv
  have nonzero' := nonZeroDivisors.ne_zero hv'
  exact (total (v' * u) (v * u')).imp (step v u v' u' y z nonzero nonzero' hu hu')
    (step v' u' v u z y nonzero' nonzero hu' hu)

private lemma saturation_pow_surjective {S A Q : Type*} [CommRing S] [CommRing A] [CommRing Q]
    [Algebra S A] [Algebra S Q] {p : ℕ} (hp : p ≠ 0) (f : A →ₐ[S] Q)
    (root : ∀ x : A, ∃ y, y ^ p = x) (root' : ∀ x : Q, ∃ y, y ^ p = x)
    (injective : ∀ x y : Q, x ^ p = y ^ p → x = y)
    (y : f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors Q) inf_le_left) :
    ∃ x, x ^ p = y := by
  obtain ⟨_, ⟨⟨v, rfl⟩, hv⟩, u, hu⟩ := y.property
  obtain ⟨r, hr⟩ := root' y.val
  obtain ⟨b, hb⟩ := root (v ^ (p - 1) * u)
  have image : f b = f v * r := by
    apply injective
    have hu' : f u = f v * y.val := hu
    rw [← map_pow, hb, map_mul, map_pow, hu', ← mul_assoc, pow_sub_one_mul hp, ← hr, mul_pow]
  exact ⟨⟨r, f v, ⟨⟨v, rfl⟩, hv⟩, b, image⟩, Subtype.ext hr⟩

/-- Let S be an O^♭-algebra, ψ: a → d and k: d → b maps of perfect S-algebras, k ≠ 0, each image
totally preordered by divisibility in the target. Then kψ factors, by S-linear maps, through
a perfect S-algebra that is a valuation domain. -/
lemma exists_perfect_valuationRing_factor {ψ : a.obj →ₐ[S] d.obj} {k : _ →ₐ[S] b.obj} (q :
  k.toLinearMap ≠ 0) (T : ∀ x y, ψ x ∣ ψ y ∨ ψ y ∣ ψ x) (T' : ∀ x y, k x ∣ k y ∨ k y ∣ k x) : ∃ (V :
  PerfectAlg (p := p) S) (α : _ →ₗ[S] V.obj),
  ∃ β, (k.comp ψ).toLinearMap = β ∘ₗ α ∧ ∃ _ : IsDomain V.obj, ValuationRing V.obj := by
  have : IsPrime (ker k.toRingHom) := ⟨(q <| ext fun _ ↦ ·.ge ⟨⟩), @fun x y (_ : k (x * y) = 0) ↦ by
    apply (T' y x).imp <;> exact fun ⟨_, _⟩ ↦ (isReduced_of_perfectRing b.property).eq_zero _
      ⟨2, show k _ ^ 2 = 0 by grind⟩⟩
  have R := perfectRing_of_pow_surjective (S := _ ⧸ ker k.toRingHom)
    p_eq_zero_of_algebra_oFlat (Quot.ind (d.property.bijective_frobenius.2.forall.2 (⟨·, rfl⟩)))
  let f := (mkₐ S (ker k.toRingHom)).comp ψ
  let V := f.range.saturation (_ ⊓ nonZeroDivisors _) inf_le_left
  have perfect : PerfectRing V p := perfectRing_of_pow_surjective p_eq_zero_of_algebra_oFlat
    (saturation_pow_surjective out f a.property.bijective_frobenius.2 R.bijective_frobenius.2
      fun _ _ e ↦ R.bijective_frobenius.1 e)
  have divisibility : ∀ y z : V, y ∣ z ∨ z ∣ y := saturation_dvd_total f fun x y ↦
    (T x y).imp (map_dvd (mkₐ S (ker k.toRingHom))) (map_dvd (mkₐ S (ker k.toRingHom)))
  exact ⟨⟨.of _ V, perfect⟩, f.codRestrict V (f.range.le_saturation ⟨·, rfl⟩),
    (kerLiftAlg k).comp V.val |>.toLinearMap, rfl, inferInstance,
    (@iff_dvd_total V _ _).2 ⟨divisibility⟩⟩

/-- Let π kill N, φ: b → d and a be perfect S-algebras, I an ideal of a, with I ⊂ πa or πa
radical. A non-zero class in H^n(ℤ[h_b]/ℤ[im h_d], D ↦ a ⊗_S D ⊗ N ⊗ 𝔪) stays non-zero over
a/I. -/
lemma tensorPush_quotient_ne_zero (hN : ∀ x : N, pFlat • x = 0) (q : z ≠ 0) (I : Ideal a.obj) (hI :
  (∀ y ∈ I, algebraMap _
  _ pFlat ∣ y) ∨ IsRadical (algebraMap _ a.obj pFlat)) : tensorPush (mkₐ S I).toLinearMap z ≠ 0 :=
  (map_ne_zero_iff _ (push_bijective_of_isIso (isoOfAppBijective _ fun D ↦ map_bijective.2
  ⟨ker_eq_bot.1 ((rTensor_mkQ (D.obj ⊗[OFlat] _) (I.restrictScalars S)).trans (range_eq_bot.2 (by
    ext y w n m; obtain ⟨s, c, rfl, k, e⟩ := m.exists_smul_eq pFlat_ne_zero
    obtain ⟨z, hz⟩ := hI.elim (· _ y.property |>.mul_left _) (· k _ (by
    grw [e, map_pow]) |>.mul_right _)
    simpa [smul_tmul, ← tmul_smul, ↓smul_tmul', hN, ← Algebra.smul_def] using! congr($hz ⊗ₜ[S]
      (w ⊗ₜ[OFlat] (n ⊗ₜ[OFlat] c)))))), rTensor_surjective _ exists_rep⟩).isIso_hom n).1).2 q

/-- Let S be a perfect O^♭-algebra with p = 0, S → d → a maps of perfect S-algebras, a
faithfully flat over the S-algebra V, N an O^♭-module. Then H^n(ℤ[h_S]/ℤ[im h_d], D ↦ V ⊗_S
D ⊗ N ⊗ 𝔪) = 0. -/
lemma faithfullyFlat_descent [PerfectRing S p] [Algebra S V] (ρ : V →ₐ[S] a.obj) (F :
  ρ.FaithfullyFlat) (i : ⟨.of _ S, ‹_›⟩ ⟶ d) (k : d ⟶ a) (x :
  H (relFreeAbOfHom i) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith V V)) n) : x = 0 := by
  algebraize [ρ.toRingHom]
  exact let E : PerfectAlg (p := p) _ ⥤ PerfectAlg (p := p) _ :=
      lift _ (ι _ ⋙ tensorLeft a.obj) (perfectRing_tensor p_eq_zero_of_algebra_oFlat a)
    let η : 𝟭 _ ⟶ E := .mk fun _ ↦ ⟨ofHom TensorProduct.includeRight⟩
    let r (D : PerfectAlg (p := p) S) :=
        liftBaseChange V (assoc OFlat S S a.obj D.obj _).toLinearMap
    have y {K F G x γ} β (z : whiskerRight η K = 0) (e : γ = whiskerRight η F ≫ β) : @push _ _ K F G
      γ n x = 0 := by erw [e, ← pull_id_eq_push, pull_whiskerRight, z]; simp [pull, H.map]
    (F.one_tmul_eq_zero_iff ..).1 (one_tmul_eq_zero_of_tensorPush i x (y (coeffMap (⟨fun D ↦ ↟(r D),
      fun _ _ _ ↦ hom_ext (by ext; rfl : r _ ∘ₗ _ = _ ∘ₗ r _)⟩ : E ⋙ perfectAlmostCoeff N ⋙
      tensorWith V V ⟶ perfectAlmostCoeff N ⋙ tensorWith V a.obj)) (relFreeAb.hom_ext fun _ _ ↦
      relFreeAb.mk_eq_zero ⟨⟨k ≫ ⟨ofHom TensorProduct.includeLeft⟩⟩, congr(⟨⟨$(by ext)⟩⟩)⟩)
      (by ext D ⟨x⟩; exact congrArg _ (LinearMap.congr_fun (show rTensor _ _
      (Algebra.linearMap ..) = r D ∘ₗ lTensor _ _ (rTensor _ _ (TensorProduct.mk _ _ _ 1)) by
          ext; simp [r]) x))))

/-- For a map φ: b → d of perfect S-algebras, the ring d regarded as a perfect b-algebra through
φ. -/
def perfectAlgAlong : PerfectAlg (p := p) b.obj := ⟨@.of _ _ _ _ φ.hom.hom'.toAlgebra, d.property⟩

/-- Almost v-descent: let π kill N. If y: b → b' of perfect O^♭-algebras makes Hom(b', S^♭) →
Hom(b, S^♭) onto for all p-adic tests S, then on perfect D, h_b and the image of h_{b'} have
the same cohomology for D ⊗ N ⊗ 𝔪.

Known result: Almost acyclicity of the structure sheaf for the v-topology. -/
lemma isCover_of_points (hN : ∀ x : N, pFlat • x = 0) {b b' : PerfectAlg (p := p) _} (y : b ⟶ b')
    (hy : IsPointwiseSurjective (PadicTest.perfectTilt.whiskerLeft (reprMap y))) :
  IsCover (ι _ ⋙ moduleCoeff (almostCoeff N)) (reprMap y) :=
  let R : PerfectAlg (p := p) b.obj ⥤ PerfectAlg (p := p) OFlat :=
      lift _ (ι _ ⋙ restrictAlg ..) (·.property)
  let un {d} (φ : b ⟶ d) : d ⟶ R (perfectAlgAlong φ) := ⟨ofHom
    { toRingHom := .id _, commutes' := (φ.hom.hom'.commutes' · |>.symm) }⟩
  let i : perfectAlgAlong (𝟙 b) ⟶ perfectAlgAlong y := ⟨structureMap⟩
  suffices ∀ n (E : PerfectAlg (p := p) b.obj), Subsingleton (H (relFreeAbOfHom i) (moduleCoeff
    (perfectAlmostCoeff N ⋙ tensorWith _ E.obj)) n) from ((show HasUnivPoints (F :=
    ι _ ⋙ moduleCoeff
    (almostCoeff N)) ⟨R, tensorWith.mk b.obj (1 : b.obj) (perfectAlmostCoeff N)⟩ (pointMap (Y
    := _ ⋙ reprBy b) ⟨un (𝟙 b)⟩) from fun A w ↦ ⟨_, ⟨⟨structureMap⟩⟩, un _, rfl, fun B x f k ↦
    ⟨⟨ofHom { toRingHom := _
              commutes' := (congr($(k).down.hom.hom' ·).symm.trans (x.down.hom.hom'.commutes' _))
                  }⟩,
        ⟨congr(⟨⟨$(by ext)⟩⟩), rfl⟩, fun _ ↦
    (·.2 ▸ rfl)⟩, map_bijective.2 ((TensorProduct.lid _ (perfectAlmostCoeff N
    _)).symm.bijective.comp (map_bijective bijective_id bijective_id))⟩).isCohomEquiv_incl_iff _
    (by ext B g; use (·.elim (⟨⟨un _ ≫ R.map ·.down⟩, · ▸ rfl⟩)), (·.elim fun _ k ↦
    ⟨⟨⟨ofHom { toRingHom := _
               commutes' := (congr($(k).down.hom.hom' ·).trans (g.down.hom.hom'.commutes' _)) }⟩⟩,
        congr(⟨⟨$(by ext)⟩⟩)⟩))).2
    ((relFreeAb.isCohomEquiv_iff_subsingleton _).2 (this · (perfectAlgAlong (𝟙 b))))
  Nat.strongRec fun n IH E ↦ subsingleton_of_forall_eq 0 fun z ↦ by_contra fun hz ↦ by
  have C {E z} hz := (exists_maximal_tensorPush_ne_zero (a := E) i (z := z) hz).imp fun m a ↦
    And.intro a.1 fun f g ↦ show m f g ∨ m g f by
    obtain ⟨⟨B, ψ, w, rfl⟩, a⟩ := a
    obtain ⟨_, _, B₀, i₁, i₂, j, h₁, h₂, sj, ej, ij⟩ :=
      exists_perfect_blowup_charts p_eq_zero_of_algebra_oFlat B (ψ f) (ψ g)
    let k := i₁.toLinearMap.prod i₂.toLinearMap
    have l {B i f g} h := (a ⟨B, .comp i ψ, ·, rfl⟩ (fun _ _ ↦ map_dvd i) f g h)
    exact .imp (l h₂) (l h₁) (not_and_or.1 fun q ↦ w (eq_of_tensorPush_eq ej sj (fun D ↦
      have := isReduced_of_perfectRing (perfectRing_tensor p_eq_zero_of_algebra_oFlat B₀ D)
      congr(⇑$(rTensor_tensor ..)).substr ((assoc ..).injective.comp
      (((lTensor_inj_iff_rTensor_inj _ (.restrictScalars _ (k.rTensor _))).1 (by
      simpa [lTensor_tensor] using (lTensor_injective_of_exact_of_flat _ (lTensor_surjective
        MaxIdealFlat (g := (j.rTensor D.obj).restrictScalars OFlat) (rTensor_surjective _ sj)) _
        (lTensor_preserves_injective_linearMap _ (ij D)) (lTensor_exact _ (rTensor_exact (f := k)
        D.obj ej sj :)) N))).comp (assoc ..).symm.injective))) (IH · · _) (q.elim <| by
        simp +contextual [show k = _ from congr($coprod_inl_inr ∘ₗ k) ▸ coprod_comp_prod ..])))
  obtain ⟨_, ⟨B, ψ, q, rfl⟩, a⟩ := C hz
  obtain ⟨_, ⟨_, k, q, rfl⟩, a'⟩ := C q
  obtain ⟨V, α, β, e, _, _⟩ := exists_perfect_valuationRing_factor (q <| by simp [·]) a a'
  have w := tensorPush_quotient_ne_zero i hN (z :=
    tensorPush α z) (q <| by simpa [·] using congr(tensorPush $e z))
  have u G := w ⊤ (.inr G) (by simp [Subsingleton.eq_zero (toLinearMap _)])
  obtain ⟨c, φ, hφ, o⟩ :=
      exists_faithfullyFlat_padicTest (.of _ V.obj) ((isSMulRegular_algebraMap_iff
    _).1 (.of_ne_zero (u <| · ▸ zero_isRadical_iff.2 inferInstance))) (u ·.squarefree.isRadical)
  exact (hy c ⟨⟨ofHom (φ.comp (algHom ..))⟩⟩).elim fun ⟨g⟩ e ↦ w _ (.inl o) <|
    faithfullyFlat_descent (a := perfectAlgAlong (y ≫ g)) {
      toRingHom := φ.kerLift
      commutes' := fun x ↦ (congrArg (fun r ↦ r.down.hom x) e.symm :) } hφ i
    ⟨ofHom { toRingHom := _, commutes' := by tauto }⟩ _

end

end GRH
