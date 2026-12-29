/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Hodge.CupProduct
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.Etale.ClosedClasses

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Functor-of-points basics: open and separated subfunctors, étale charts, atlases,
complements of points. -/

@[expose] public section

namespace GRH

open CategoryTheory Function Set MonoidalCategory CommAlgCat RingHom Ideal Quotient


attribute [local simp] eq_zero_iff_mem Ideal.map_top range_comp
attribute [local simp ←] map_eq_bot_iff_le_ker map_mapₐ map_span comap_map_of_surjective'
variable {C} [Category C] (k) [CommRing k] (d : outParam ℕ)

/-- A test for Hodge cohomology over k: a commutative k-algebra A and a finite index set ι,
standing for the pair (A, M) with M = A^ι. -/
structure HodgeTest where
  /-- The base commutative k-algebra. -/
  baseAlg : CommAlg k
  /-- The indices for the standard basis of the test module. -/
  (Index)
  [fintypeIndex : Fintype Index]
  [linearOrderIndex : LinearOrder Index]

attribute [instance] HodgeTest.fintypeIndex HodgeTest.linearOrderIndex

/-- Affine d-space: the functor A ↦ A^d on k-algebras. -/
def affineSpace : CommAlg k ⥤ Type 1 := .mk (ULift <| Fin d → ·) fun f ↦ ↾(⟨f ∘ ·.down⟩)

variable {k} {X Y : CommAlg k ⥤ Type 1} (V : Subfunctor X) {A B : CommAlg k} (P : ∀ K, X K → _)

/-- The subfunctor of affine d-space of vectors whose entries generate the unit ideal: the
complement of the origin. -/
def unimodular {d} : Subfunctor (affineSpace k d) :=
  ⟨fun _ ↦ {v | span (range v.down) = ⊤}, fun i v h ↦ by
    change span (range (i.hom ∘ v.down)) = ⊤
    rw [Set.range_comp]
    exact (Ideal.map_span i.hom.toRingHom _).symm.trans
      ((congrArg (Ideal.map i.hom.toRingHom) h).trans (Ideal.map_top _))⟩

/-- The structure map k → A of a k-algebra A. -/
@[simp] abbrev structureMap : of k k ⟶ A := ofHom (Algebra.ofId ..)

/-- The subfunctor of points x in X(A) whose image in X(K) satisfies P for every map from A to a
field K. -/
def fieldLocus : Subfunctor X := ⟨fun _ ↦ {x | ∀ K φ, IsField K.carrier → P K (X.map φ x)},
  by grind [=_ X.map_comp_apply]⟩

/-- For a set s of k-points of X and a k-algebra K, the point x of X(K) is the image of some
point of s. -/
def ComesFromPoints (s : Set _) K (x : X K) := ∃ z ∈ s, x = X.map structureMap z

/-- For a set s of k-points of X, the subfunctor of points none of whose values in fields comes
from s. -/
def offPoints s := @fieldLocus k _ X (¬ComesFromPoints s · ·)

/-- V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A such that, for φ: A → B,
φ(x) ∈ V(B) iff φ(I)B = B. -/
def IsOpenSub := ∀ A x, ∃ I, ∀ B φ, @X.map A B φ x ∈ V B ↔ map φ.hom.toRingHom I = ⊤

variable (X) (ι : C ⥤ CommAlg k)

/-- X is separated: for x, y in X(A) there is an ideal J of A such that φ: A → B makes x and y
equal exactly when φ kills J. -/
class IsSepFunctor where
  exists_ideal A x y : ∃ J, ∀ B φ, @X.map A B φ x = X.map φ y ↔ J ≤ ker φ.hom.toRingHom

/-- The functor X on k-algebras is separated, and for some k-algebra B and y in X(B) the map h_B
→ X given by y is onto at every algebra ι(c). -/
def IsAffinelyCovered X := IsSepFunctor X ∧ ∃ B y,
  IsPointwiseSurjective (ι.whiskerLeft (@pointMap _ _ X B y))

/-- Every k-algebra B with a map to some ι(c) has a map y : B → ι(c') such that each map B →
ι(A) is ι(f) ∘ y for some f : c' → A. -/
class HasCoveringPoints where
  exists_surjective_point B {c} (z : (ι ⋙ reprBy B) c) : ∃ c', ∃ (y : (ι ⋙ reprBy B) c'),
    IsPointwiseSurjective (pointMap y)

/-- The complement of the diagonal in X × X: pairs of points whose values in every field are
distinct. -/
def offDiagonal := @fieldLocus k _ (X ⊗ X) fun _ x ↦ x.1 ≠ x.2

/-- A chart of X: a k-algebra R with finitely many étale coordinates and a point y in X(R) that
embeds Spec R as an open subfunctor. -/
structure EtaleChart where
  /-- The coordinate ring of the chart. -/
  R : CommAlg k
  /-- The point defining the map from the chart to the functor. -/
  point : X R
  /-- The elements defining the étale map from the polynomial ring. -/
  coordinate : Fin d → R
  etale : (MvPolynomial.aeval (R := k) coordinate).toRingHom.Etale
  injective A : Injective (@X.map R A · point)
  isOpenSub : IsOpenSub (.range (pointMap point))

variable {X P d V} (a : EtaleChart d X) (I : Ideal A) (φ : A ⟶ B) {v : Fin d → A}

/-- φ: A → B is a square-zero extension: surjective, with kernel of square zero. -/
def IsSquareZero := Surjective φ ∧ ker φ.hom.toRingHom ^ 2 = ⊥

/-- For a chart (R,y) of X, the open subfunctor that is the image of Spec R → X, φ ↦ φ(y). -/
abbrev EtaleChart.locus := Subfunctor.range (pointMap a.point)

instance EtaleChart.mono_pointMap : Mono (pointMap a.point) :=
  mono_of_app_injective (a.injective · |>.comp ULift.down_injective)

lemma EtaleChart.eq_comp_of_map_point_eq {ψ χ} (e : X.map χ a.point = X.map φ (X.map ψ a.point)) :
  χ = ψ ≫ φ := a.injective _ (by simp [e])

lemma projSpace.span_eq_top_of_isUnit i : IsUnit (v i) → span (range v) = ⊤ :=
  eq_top_of_isUnit_mem _ (by bound)

lemma map_eq_top_iff_fields : I.map φ.hom.toRingHom = ⊤ ↔ ∀ K (ψ : B ⟶ K), IsField K → ¬I ≤
  ker (φ ≫ ψ).hom.toRingHom := by simpa using ⟨by aesop, (ne_top_iff_exists_maximal.not_right.2
  fun ⟨m, _, l⟩ ↦ · _ (ofHom (mkₐ ..)) (Quotient.field m).toIsField (map_mk_eq_bot_of_le l))⟩

lemma IsOpenSub.fieldLocus_le : IsOpenSub V → fieldLocus (fun K x ↦ x ∈ V K) ≤ V := by
  intro h A x hx
  obtain ⟨I, hI⟩ := h A x
  rw [← show X.map (𝟙 A) x = x by simp]
  apply (hI A (𝟙 A)).2
  rw [map_eq_top_iff_fields]
  intro K ψ hK
  simpa using (map_eq_top_iff_fields I ψ).1 ((hI K ψ).1 (hx K ψ hK)) K (𝟙 K) hK

lemma IsOpenSub.exists_basicOpen (h : IsOpenSub V) x (k : IsField B) (e : X.map φ x ∈ V B) : ∃ f,
  φ f ≠ 0 ∧ ∀ B ψ, IsUnit (ψ f) → X.map ψ x ∈ V B := (h A x).elim fun I _ ↦ (not_subset.1
  (by aesop : ¬I ≤ ker φ.hom.toRingHom)).imp
  (by aesop (add safe [eq_top_of_isUnit_mem, mem_map_of_mem]))

lemma isOpenSub_fieldLocus (h : ∀ A x, ∃ J, ∀ K φ, IsField K.carrier →
  (P K (@X.map A K φ x) ↔ ¬J ≤ ker φ.hom.toRingHom)) :
  IsOpenSub (fieldLocus P) := by
  intro A x
  obtain ⟨J, hJ⟩ := h A x
  refine ⟨J, fun B φ ↦ ?_⟩
  change (∀ K ψ, IsField K.carrier → P K (X.map ψ (X.map φ x))) ↔ _
  rw [map_eq_top_iff_fields]
  refine forall_congr' fun K ↦ forall_congr' fun ψ ↦ imp_congr_right fun hK ↦ ?_
  rw [← X.map_comp_apply]
  exact hJ K (φ ≫ ψ) hK

lemma IsOpenSub.mem_of_isSquareZero (h : IsOpenSub V) (s : IsSquareZero φ) x : X.map φ x ∈ V B →
  x ∈ V A := (h A x).elim fun I h m ↦ by
  have sum : I ⊔ ker φ.hom.toRingHom = ⊤ := by
    rw [← comap_map_of_surjective' _ s.1, (h _ φ).1 m, comap_top]
  have full := I.sup_pow_eq_top (n := 2) sum
  rw [show ker φ.hom.toRingHom ^ 2 = ⊥ from s.2, sup_bot_eq] at full
  simpa [full] using h _ (𝟙 A)

lemma IsOpenSub.inf {W} (h : IsOpenSub V) (h' : IsOpenSub W) : IsOpenSub (V ⊓ W) := fun _ x ↦
  (h _ x).elim fun I _ ↦ (h' _ x).imp' (I * ·) (by simp_all [I.map_mul, ← one_eq_top])

lemma IsOpenSub.preimage (h : IsOpenSub V) u : @IsOpenSub _ _ Y (V.preimage u) := by aesop_cat

lemma IsOpenSub.whisker_restrictAlg {E} [CommRing E] [Algebra k E] (h : IsOpenSub V) :
  IsOpenSub (V.whisker (restrictAlg k E)) := fun _ x ↦ (h _ x).imp fun _ H _ _ ↦ H _ _

@[simp] lemma map_map_structureMap z : X.map φ (X.map structureMap z) = X.map structureMap z :=
  X.map_comp_apply .. ▸ by rcongr

lemma isOpenSub_offPoints [IsSepFunctor X] {s : Set _} [Finite s] :
  @IsOpenSub _ _ X (offPoints s) := isOpenSub_fieldLocus fun _ x ↦ by
  choose J hJ using (IsSepFunctor.exists_ideal _ x <| X.map structureMap ·)
  refine ⟨s.toFinite.toFinset.inf J, fun K φ hK ↦ ?_⟩
  let _ := hK.toField
  change (¬ ∃ z ∈ s, X.map φ x = X.map structureMap z) ↔ _
  simp only [← map_map_structureMap φ, hJ]
  rw [(ker_isPrime φ.hom.toRingHom).inf_le']
  simp only [Set.Finite.mem_toFinset]

lemma isOpenSub_offDiagonal [IsSepFunctor X] : IsOpenSub (offDiagonal X) :=
  isOpenSub_fieldLocus fun _ ⟨x, y⟩ ↦ by
    obtain ⟨J, hJ⟩ := IsSepFunctor.exists_ideal _ x y
    exact ⟨J, fun K φ _ ↦ (hJ K φ).not⟩

lemma mem_offDiagonal_of_ne [IsSepFunctor X] (k : IsField A) {x y} (e : x ≠ y) : (x,
  y) ∈ offDiagonal X A := (IsSepFunctor.exists_ideal _ x y).elim fun _ H _ _ _ ↦ let := k.toField
  (H ..).1.mt (by simpa [LE.le, *] using H _ (𝟙 A))

/-- Let Θ: C → k-algebras and T ⊂ X∘Θ be such that each field point of X lies in an open O with
O∘Θ ⊂ T. Then for y in X(Θc) and m maximal in Θc, some f ∉ m has y in T wherever f becomes a
unit. -/
lemma isLocallyEverything_of_open_cover {Θ : C ⥤ _} {T} (H : ∀ K, IsField K.carrier → ∀ x, ∃ O,
  @IsOpenSub _ _ X O ∧ x ∈ O K ∧ O.whisker Θ ≤ T) : IsLocallyEverything (Θ ⋙ forget₂ ..) T :=
  fun _ y m _ ↦ have := (Quotient.field m).toIsField
  (H _ this _).elim fun _ ⟨o, p, _⟩ ↦ (o.exists_basicOpen (ofHom (mkₐ ..)) y this p).imp (by aesop)

variable (d X)

/-- X is covered by charts with d étale coordinates: every point of X with values in a k-algebra
that is a field lies in such a chart. -/
class IsChartCovered where
  exists_chart K : IsField K.carrier → ∀ x, ∃ a : EtaleChart d X, x ∈ a.locus K

/-- X is separated and has finitely many charts, each with exactly d étale coordinates, that
contain every field-valued point. -/
class HasAtlas extends IsSepFunctor X where
  exists_finite_charts : ∃ n, ∃ (a : Fin n → EtaleChart d X), ∀ K, IsField K.carrier → ∀ x, ∃ i,
    x ∈ (a i).locus K

end GRH
