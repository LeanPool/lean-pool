/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Topology.UniformSpace.Uniformizable
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.CoprimeValuation
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Analysis.OstrowskiTaussky

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Topology of completions and finite adeles: local compactness, density of field,
conjugation. -/

@[expose] public section

namespace GRH

open Nat Set Fact IsIntegralClosure IsLocalRing NumberField RestrictedProduct Valued WithZero
  WithZeroTopology IsDedekindDomain.HeightOneSpectrum integer

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E) (x : 𝔸f E) {a : 𝓞 E}

/-- Two elements a, b of the valuation ring of a valuation v on a field have the same image in
the residue field if and only if v(a − b) < 1. -/
lemma residue_eq_iff_valuation_sub_lt_one {F Γ} [Field F] [LinearOrderedCommGroupWithZero Γ] {v :
  Valuation F Γ} {a b : v.valuationSubring} :
  residue _ a = residue _ b ↔ v (a - b) < 1 := Ideal.Quotient.eq.trans v.mem_maximalIdeal_iff

@[simp] lemma algebraMap_ResField_eq_zero {w x} :
    algebraMap (𝓞 E) (ResField w) x = 0 ↔ x ∈ w.asIdeal :=
  residue_eq_iff_valuation_sub_lt_one.trans (by simp [valuation_lt_one_iff_mem])

lemma isOpen_v_lt γ : IsOpen {x : LocField w | v x < γ} := isOpen_lt continuous_v (by fun_prop)

lemma exists_int_approx (x : LocInt w) n : ∃ a : 𝓞 E, v (algebraMap E _ a - x.val) < exp n := by
  have ⟨y, hy, h⟩ := (w.denseRange_algebraMap E).exists_mem_open (((isOpen_v_lt w (exp n)).preimage
    (continuous_sub_right ↑x)).inter (isOpen_integer _)) ⟨x, by aesop⟩
  obtain ⟨a, close⟩ :=
    w.exists_valuation_sub_lt_of_integer ((v_algebraMap_eq_valuation _).ge.trans h) (expEquiv _)
  exact ⟨a, by simpa using v.map_add_lt ((v_algebraMap_eq_valuation _).substr close) hy⟩

lemma algebraMap_ResField_surjective : (⇑(algebraMap (𝓞 E) (ResField w))).Surjective := Quot.ind
    (exists_int_approx w · 0 |>.imp fun _ ↦ residue_eq_iff_valuation_sub_lt_one.2)

lemma card_ResField : .card (ResField w) = w.q := by
  have kernel : RingHom.ker (algebraMap (𝓞 E) (ResField w)) = w.asIdeal := by
    ext a
    exact algebraMap_ResField_eq_zero
  calc
    _ = Nat.card (𝓞 E ⧸ RingHom.ker (algebraMap (𝓞 E) (ResField w))) :=
      (card_congr
        (RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).toEquiv).symm
    _ = _ := by rw [kernel, ← Ideal.absNorm_eq_natCard]

instance instFiniteResField : Finite (ResField w) :=
  finite_of_card_ne_zero (by rw [card_ResField]; exact (zero_lt_one.trans w.one_lt_q).ne')

instance : ProperSpace (LocField w) :=
    properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.2
    ⟨inferInstance, v.valuationSubring_isDiscreteValuationRing, instFiniteResField w⟩

instance compactSpace_LocInt : CompactSpace (LocInt w) :=
  properSpace_iff_compactSpace_integer.1 inferInstance

lemma isCompact_LocInt : IsCompact (LocInt w : Set (LocField w)) :=
  isCompact_iff_compactSpace.2 (compactSpace_LocInt w)

instance : CharZero (LocField w) := algebraRat.charZero _

deriving instance PolishSpace for LocField

instance (priority := low) : Countable E := (integralBasis E).repr.injective.countable

instance : Countable (FinPlace E) := .of_preimage_singleton
    (Ring.HasFiniteQuotients.finite_absNorm_eq · |>.countable.preimage asIdeal_injective)

instance : Fact (∀ w : FinPlace E, IsOpen (LocInt w).carrier) := ⟨(isOpen_integer <| LocField ·)⟩

deriving instance T0Space, LocallyCompactSpace for 𝔸f E

lemma isCompact_Ô : IsCompact (Ô E : Set (𝔸f E)) := by
  let embed : (∀ w : FinPlace E, LocInt w) → 𝔸f E :=
    structureMap (fun w ↦ LocField w) (fun w ↦ LocInt w) Filter.cofinite
  let : ∀ w : FinPlace E, CompactSpace (LocInt w) := compactSpace_LocInt
  have compact := isCompact_range (f := embed) isEmbedding_structureMap.continuous
  have range_eq : Set.range embed = (Ô E : Set (𝔸f E)) := by
    change Set.range (structureMap _ _ _) = _
    rw [range_structureMap]
    exact Set.ext fun _ ↦ mem_Ô.symm
  rwa [range_eq] at compact

lemma isOpen_Ô : IsOpen (Ô E : Set (𝔸f E)) := by
  have openSet : IsOpen {a : 𝔸f E | ∀ w : FinPlace E, a w ∈ LocInt w} := isOpen_forall_mem out
  convert openSet using 1
  ext x
  exact mem_Ô

@[fun_prop] lemma continuous_evalAt : Continuous (evalAt w) := continuous_eval w

@[fun_prop] lemma continuous_singleAdele : Continuous (singleAdele w) := by
  exact (continuous_dom.1 (@continuous_id (𝔸f E) _) {w}ᶜ (by simp)).comp (f := (⟨singleAdele w ·,
    by aesop⟩)) (continuous_rng_of_principal.2 (continuous_single w))

@[simp] lemma algebraMap_mem_Ô {x : E} : ↑x ∈ Ô E ↔ IsIntegral ℤ x := by simpa [mem_Ô] using
  ⟨isIntegral_iff.2 ∘ mem_integers_of_valuation_le_one E x, fun h w ↦ w.valuation_le_one ⟨x, h⟩⟩

lemma coe_mem_Ô (a : 𝓞 E) : ↑a ∈ Ô E := by simpa using! a.property

lemma isUnit_natCast_finAdele {d : ℕ} (hd : d ≠ 0) :
    IsUnit (d : 𝔸f E) := mod_cast (cast_ne_zero.2 hd).isUnit.map (algebraMap E _)

/-- Let M be a module over the finite adeles of E with a topology making scalar multiplication
continuous. For K compact and U a neighbourhood of 0 in M, some nonzero natural number N has
Nx in U for all x in K. -/
lemma exists_natCast_smul_mem_of_isCompact E [Field E] [NumberField E] {M} [AddCommMonoid M] [Module
  (𝔸f E) M] [TopologicalSpace M] [ContinuousSMul (𝔸f E) M] {K U} (hK : @IsCompact M _ K) (hU :
  U ∈ nhds 0) : ∃ N ≠ 0, ∀ x ∈ K, (N.cast : 𝔸f E) • x ∈ U := by simpa [one_le_iff_ne_zero] using!
  ((@mapClusterPt_zero_atTop_nsmul (Ô E) _ _ isCompact_Ô.compactSpace _
  1).frequently (hK.eventually_forall_mem (· • ·) _ (by aesop))).forall_exists_of_atTop 1

lemma mem_nhds_zero_finAdele_iff {U} : U ∈ nhds 0 ↔ ∃ N ≠ 0, ∀ x ∈ Ô E, N.cast * x ∈ U :=
    ⟨exists_natCast_smul_mem_of_isCompact E isCompact_Ô, fun ⟨_, n, _⟩ ↦ mem_nhds_iff.2
    ⟨_, by simpa, (isUnit_natCast_finAdele (E := E) n).isOpenMap_smul _ isOpen_Ô, by aesop⟩⟩

lemma exists_forall_mul_mem_Ô {ι} [Finite ι] (x : ι → _) : ∃ N ≠ 0, ∀ i, N.cast * x i ∈ Ô E := by
  simpa using
    exists_natCast_smul_mem_of_isCompact E (finite_range x).isCompact (isOpen_Ô.mem_nhds (by simp))

@[simp] lemma finAdele_mul_apply y w : (x * y) w = x w * y w := rfl

/-- A finite adele x equals c y for some integral finite adele y if and only if |x_w| ≤ |c_w| at
every finite place w. -/
lemma exists_eq_mul_iff_v_le {x c} : (∃ y ∈ Ô E, x = c * y) ↔ ∀ w, v (x w) ≤ v (c w) :=
    ⟨by simp_all [mul_le_of_le_one_right, mem_Ô], fun h ↦ by
    choose a e using (v.isEquiv_valuation_valuationSubring .. |>.1 <| h ·)
    use structureMap _ _ _ a, mem_Ô.2 (a · |>.property),
      RestrictedProduct.ext _ _ (e · ▸ mul_comm ..)⟩

noncomputable instance : Algebra (𝓞 E) (Ô E) := ((algebraMap ..).codRestrict _ coe_mem_Ô).toAlgebra

@[simp] lemma coe_algebraMap_Ô x : (algebraMap (𝓞 E) (Ô E) x).val = x := rfl

/-- For a nonzero a in O_E, every integral finite adele x in Ô is congruent modulo aÔ to an
element of O_E (Chinese remainder theorem). -/
lemma exists_dvd_sub_algebraMap (h : a ≠ 0) x : ∃ b,
  algebraMap _ (Ô E) a ∣ algebraMap (𝓞 E) _ b - x := by
  choose c A using (exists_int_approx _ ⟨_, mem_Ô.1 x.property ·⟩ _)
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (Ideal.finite_factors (I := .span {a}) (by simpa)).toFinset)
    asIdeal _ (by simp [prime]) (by grind +extAll) (c ·)
  refine ⟨b, ?_⟩
  simpa [dvd_def, Subtype.ext_iff, exists_eq_mul_iff_v_le, intValuation_eq_exp_neg_multiplicity, h,
    valuation_of_algebraMap] using! fun w ↦
    v.map_add_le (A w).le ((v_algebraMap_eq_intValuation (_ - _)).substr
    ((intValuation_le_pow_iff_mem ..).2 (by_cases (hb w)
      (by simp_all [multiplicity_eq_zero_of_not_dvd]))))

lemma dense_Ô : DenseRange (algebraMap (𝓞 E) (Ô E)) := fun x ↦ by
  simpa [↓closure_subtype, mem_closure_iff_nhds_zero, mem_nhds_zero_finAdele_iff] using fun U N h ↦
    (exists_dvd_sub_algebraMap N.cast_add_one_ne_zero x).imp (by simp_all [dvd_def,
    Subtype.ext_iff])

lemma denseRange_algebraMap_finAdele : DenseRange ((↑) : E → 𝔸f E) := (exists_forall_mul_mem_Ô ![·]
  |>.rec fun N n ↦ ((Algebra.linearMap ..).range.closure.smul_mem_iff (S := E) (cast_ne_zero.2
  n.1)).1 (closure_mono (by simp) (Subtype.dense_iff.1 dense_Ô (mod_cast by aesop))))

lemma exists_sub_mem_Ô : ∃ a : E, x - a ∈ Ô E :=
  denseRange_algebraMap_finAdele.exists_mem_open (isOpen_Ô.preimage (by fun_prop)) ⟨x, by simp⟩

attribute [local instance] IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  IsTopologicalAddGroup.rightUniformSpace isUniformAddGroup_of_addCommGroup

variable [IsCMField E] (x : E)

instance : PolishSpace (𝔸f E) := have := (@denseRange_algebraMap_finAdele E _ _).separableSpace'
  have := @IsUniformAddGroup.uniformity_countably_generated (𝔸f E) _ _ _
    ((nhds_zero_eq_map_structureMap _ out).substr (Filter.map.isCountablyGenerated ..)); {}

noncomputable instance : StarRing (𝔸f E) :=
  starRingOfInvolution (adeleMap (starRingEnd E)) denseRange_algebraMap_finAdele.eq

@[simp] lemma finAdele_star_apply (x : 𝔸f E) : star x w = conjLoc (star_star w) (x (star w)) := rfl

instance : ContinuousStar (𝔸f E) := ⟨continuous_adeleMap _⟩

@[simp] lemma star_algebraMap_finAdele : star (x : 𝔸f E) = star x := adeleMap_algebraMap ..

@[simp] lemma star_toAdele [PlaceEmbedding E] : star (toAdele x) = star x := by aesop

lemma star_mem_Ô {x} (h : x ∈ Ô E) : star x ∈ Ô E := by simp_all [mem_Ô]

end GRH
