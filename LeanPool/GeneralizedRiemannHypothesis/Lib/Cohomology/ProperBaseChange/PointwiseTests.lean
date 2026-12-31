/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.ProjectiveLine.LineChernClass
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.ProperBaseChange.FieldExtension

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Proper base change with supports: classes detected on geometric points, field-extension
invariance. -/

@[expose] public section

namespace GRH

open AddEquiv CategoryTheory CommRingCat Function Ideal projLine MonoidalCategory

lemma isProperOver_projLinePow ι :
  IsProperOver ((zIsInitial.op.isTerminalObj uliftCoyoneda _).from (projLinePow ι)) := ⟨fun _ x y ↦
  ⟨⨆ i, span {HSub.hSub.uncurry (unimodularRow (x i) * (unimodularRow (y i)).swap)}, fun _ f ↦
  funext_iff.trans ((forall_congr' fun i ↦ ULift.up_inj.trans ((x i).down.out_eq ▸
      (y i).down.out_eq ▸ by
    change ⟦(x i).down.out.map f.hom f.hom⟧ = ⟦(y i).down.out.map f.hom f.hom⟧ ↔ _
    simp [Quotient.eq, projLineSetoid, unimodularRow])).trans iSup_le_iff.symm)⟩,
  of (FreeCommRing _), fun i ↦ ⟨⟦⟨.of (Sum.inl i), .of (.inr i)⟩⟧⟩, fun O x _ ↦ by
  choose u v e using fun i ↦ (x i).down.ind (motive := (∃ u v : O, ⟦⟨u, v⟩⟧ = ·)) fun a ↦ by
    obtain ⟨c, _⟩ | ⟨c, _⟩ := le_total (O.valuation a.2) ⟦_⟧ <;>
      [use 0, c; use c - 1, 1] <;> simp [Quotient.eq, projLineSetoid] <;> tauto
  use ofHom (FreeCommRing.lift (Sum.elim u v)), congr((⟨$(e · ▸ by simp)⟩))⟩

variable {A} [CommRing A] {D} [Category D] (g : D ⥤ TestOver A) {X} (I :
  IdealFamily (elementsProj (X ⊗ reprBy (of A)))) {ℓ : ℕ}

/-- For a test c over A and a prime P of c, the map of tests over A from c to its residue field
at P, as an object under c. -/
def residueTest (c : TestOver A) (P : PrimeSpectrum c.obj) : Under c :=
  .mk (Y := ⟨.of A P.asIdeal.ResidueField, have := (c.property.exists_valuationSubring_atPrime
    P).1; isTest_of_preValuationRing⟩) ⟨CommAlg.homOfRingHom (algebraMap ..) (by tauto)⟩

/-- Each class in Extⁿ(ℤ[Hom(c, g(−))], F), c a test, vanishes at the residue fields of an open
set of primes, all primes only if zero; and maps of field tests induce bijections on these
groups. -/
def IsDetectedAtPoints F := (∀ c n x, let z := {P | H.map F (freeAb.map
    (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}; IsOpen z ∧ (z = .univ → x = 0)) ∧ ∀ V
  k (φ : V ⟶ k), IsField V.obj → IsField k.obj →
      IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ)))

/-- From ideals I indexed by the points of X × Spec A in rings, the family assigning to a test B
over A and x ∈ X(B) the ideal of I at x and the structure map A → B. -/
def IdealFamily.pullToTests : IdealFamily (ringOf (testOfPoint A X)) :=
  I.whisker (sectionLift (ringOf (testOfPoint A X))
  ⟨(·.val, ⟨ofHom _⟩), fun f ↦ congr(⟨$(f.map_val), ⟨ofHom $(f.hom.hom.hom'.comp_algebraMap)⟩⟩)⟩)

private def IdealFamily.botLocusBaseChange (p : X ⟶ reprBy (CommRingCat.of ℤ)) :
    Subfunctor (baseChangeOf p (zIsInitial.to (of A))) :=
  { obj B := {x | I.I (Functor.elementsMk _ B x.val) = ⊥}
    map {B C} f := by
      intro x hx
      let a : (X ⊗ reprBy (of A)).Elements := Functor.elementsMk _ B x.val
      let image := (baseChangeOf p (zIsInitial.to (of A))).map f x
      let b : (X ⊗ reprBy (of A)).Elements := Functor.elementsMk _ C image.val
      let arrow : a ⟶ b := ⟨f, rfl⟩
      change I.I a = ⊥ at hx
      change I.I b = ⊥
      rw [← I.map_eq arrow, hx, Ideal.map_bot] }

private lemma IdealFamily.isProperOver_botLocusBaseChange {p : X ⟶ reprBy (of ℤ)}
    (hX : IsProperOver p) :
    IsProperOver ((I.botLocusBaseChange p).ι ≫
      fibreProd.snd p (reprMap (zIsInitial.to (of A)))) := by
  obtain ⟨h, T, a, ha⟩ := hX.baseChange (zIsInitial.to (of A))
  have k {C} f := @I.map_eq ⟨a.val⟩ (.mk (obj := C) ((baseChangeOf ..).map f a).val) ⟨f, rfl⟩
  exact ⟨(by convert h · ·.val ·.val; exact Subtype.ext_iff), _,
    ⟨_, (k (ofHom _)).symm.trans (map_quotient_self _)⟩, fun O z i ↦
      (ha O z.val i).elim fun u e ↦ ⟨ofHom (Ideal.Quotient.lift _ _ fun _ b ↦
        Subtype.ext (((k _).trans (e ▸ z.property)).le (le_comap_map b))),
        Subtype.ext ((Functor.map_comp_apply ..).symm.trans e)⟩⟩

/-- Proper base change: ℓ invertible in A, X proper over ℤ. On pairs (test over A, point of X),
if β from locally constant ℤ/ℓ-valued functions to F is bijective where I vanishes, and this
locus is dense for F, then F satisfies `IsDetectedAtPoints`. -/
lemma IdealFamily.isDetectedAtPoints_of_proper (I : IdealFamily _) [InvertsPrime A ℓ] {p} (hX :
  @IsProperOver X ⟨ℤ⟩ p) {F} (β : locConstAlong (testOfPoint A X) ⟶ F) (hβ : ∀ a,
  I.pullToTests.I a = ⊥ → Bijective (β a)) (hΓ : IsCohomDense F I.pullToTests.botLocus) :
  IsDetectedAtPoints (testOfPoint A X) F := by
  let W := I.botLocusBaseChange p
  let s : W.toFunctor ⟶ reprBy (of A) := W.ι ≫ fibreProd.snd p (reprMap (zIsInitial.to (of A)))
  have hs : IsProperOver s := I.isProperOver_botLocusBaseChange hX
  let κ : Comparison (locConstCoeff _) F := ⟨_ ⋙ TestOver.toTest A, β⟩
  let Wc (c : TestOver A) : CommRingCat ⥤ Type 1 := baseChangeOf s (ofHom (algebraMap A c.obj))
  let U (c : TestOver A) : Subfunctor (testOfPoint A X ⋙ reprBy c) :=
    I.pullToTests.botLocus.preimage (toUnit (testOfPoint A X ⋙ reprBy c))
  let u (c : TestOver A) : (U c).toFunctor ⟶ κ.φ ⋙ testIncl ⋙ Wc c :=
    { app d := ↾fun x ↦
        ⟨(⟨⟨(d.val, ⟨ofHom (algebraMap A d.obj.obj)⟩), congr(⟨$(zIsInitial.hom_ext ..)⟩)⟩,
            x.property⟩,
          ⟨ofHom x.val.down.hom.hom'.toRingHom⟩),
          congr(⟨ofHom $(x.val.down.hom.hom'.comp_algebraMap.symm)⟩)⟩
      naturality _ _ f := .symm congr(↾fun _ ↦
      ⟨(⟨$(baseChangeOf.ext f.map_val f.hom.hom.hom'.commutes'), _⟩, _), _⟩) }
  have t c := Comparison.HasUnivPoints.isBijective (u :=
    u c) fun T y ↦ let : Algebra A T.obj := y.val.1.val.val.2.down.hom'.toAlgebra
    ⟨.mk (obj := ⟨_, T.property⟩) _, ⟨⟨⟨CommAlgCat.ofHom
        { toRingHom := _, commutes' := (congr($(y.property).down.hom' ·).symm) }⟩⟩,
        y.val.1.property⟩,
      𝟙 T, .symm
      (Functor.map_id_apply ..), fun _ _ f k ↦
      ⟨⟨⟨CommAlg.homOfRingHom _ (congr($(k).val.1.val.val.2.down.hom'
      ·).symm)⟩, congr($(k).val.1.val.val.1).symm⟩,
      ⟨congr(⟨⟨⟨CommAlg.homOfRingHom $(k.symm).val.2.down.hom' _⟩⟩, _⟩),
      rfl⟩, fun _ e ↦ e.2 ▸ rfl⟩, .comp (hβ _ y.val.1.property) bijective_id⟩
  let e {c : TestOver A} {n : ℕ} : H (freeAb (testOfPoint A X ⋙ reprBy c)) F n ≃+
      H (freeAb (testIncl ⋙ Wc c)) (locConstCoeff ⟨ZMod ℓ⟩) n :=
    (ofBijective _ ((hΓ.preimage _).isCohomEquiv n)).trans (ofBijective _ (t c n)).symm
  have w {c k : TestOver A} (φ : c ⟶ k) (n : ℕ)
      (x : H (freeAb (testOfPoint A X ⋙ reprBy c)) F n) :
      HV.map _ (baseChangeTransition s ((ringOf (𝟭 _)).map φ) (hom_ext φ.hom.hom'.comp_algebraMap))
        n (e x) = e (H.map F (freeAb.map ((testOfPoint A X).whiskerLeft (reprMap φ))) n x) := by
    refine (t k n).injective (.trans (κ.map_pull_eq_pull_map (a := freeAbMap (u c))
      (a' := freeAb.map (Subfunctor.fromPreimage _ (Functor.whiskerLeft _ (reprMap φ))))
      (by exact freeAb.hom_ext fun _ _ ↦ rfl) n _).symm ?_)
    have pullback {d : TestOver A} (y : H (freeAb (testOfPoint A X ⋙ reprBy d)) F n) :
        κ.pull (freeAbMap (u d)) n (e y) = H.map F (freeAb.map (U d).ι) n y :=
      (ofBijective _ (t d n)).apply_symm_apply _
    refine (congrArg _ (pullback x)).trans (Eq.trans ?_ (pullback _).symm)
    rw [H.map_map, H.map_map]
    rfl
  refine ⟨fun c n x ↦ ?_, fun V k φ a b n ↦ ?_⟩
  · simpa only [← e.map_eq_zero_iff, ← w] using!
      hs.isOpen_zero_set_and_eq_zero InvertsPrime.isUnit_prime ⟨of _, c.property⟩ (x := e x)
  · exact (Comparison.bijective_iff_of_comm_sq (w φ n) e.bijective e.bijective).2
      (hs.isCohomEquiv_field_extension InvertsPrime.isUnit_prime _ a b V.property.toIsAIC
          k.property.toIsAIC n)

end GRH
