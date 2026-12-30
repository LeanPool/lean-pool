/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Spectral.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Riemann–Zariski space of a field extension

Points are all valuation subrings; the membership predicates form an open subbasis.
We also consider the subspace over an arbitrary set of elements (valuation subrings
containing them). This is spectral, e.g. directly by ultrafilters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Filter Topology TopologicalSpace Spectral

/-- Absolute Riemann–Zariski space. -/
@[ext]
structure RZ (K : Type*) [Field K] where
  /-- The valuation subring represented by a point of the Riemann–Zariski space. -/
  ring : ValuationSubring K

namespace RZ

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- Identify the underlying points with valuation subrings of the field. -/
def equiv : RZ K ≃ ValuationSubring K := ⟨ring, mk, fun _ => rfl, fun _ => rfl⟩

/-- The set `|x| ≤ 1`. -/
def basic (x : K) : Set (RZ K) := {v | x ∈ v.ring}

instance : TopologicalSpace (RZ K) := generateFrom (range basic)

@[simp] theorem mem_basic {v : RZ K} {x : K} : v ∈ basic x ↔ x ∈ v.ring := Iff.rfl

theorem isOpen_basic (x : K) : IsOpen (basic x) :=
  isOpen_generateFrom_of_mem (mem_range_self _)

/-- Relative Riemann–Zariski space: valuation rings containing `S`. -/
def over (S : Set K) : Set (RZ K) := {v | S ⊆ v.ring}

theorem mem_over {S : Set K} {v : RZ K} : v ∈ over S ↔ S ⊆ v.ring := Iff.rfl

theorem subbasis :
    (instTopologicalSpace : TopologicalSpace (RZ K)) = generateFrom (range basic) := rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RZ K} :
    Continuous f ↔ ∀ x, IsOpen (f ⁻¹' basic x) := by
  rw [subbasis, continuous_generateFrom_iff, forall_mem_range]

theorem specializes_iff {v w : RZ K} : v ⤳ w ↔ w.ring ≤ v.ring := by
  rw [specializes_iff_subbasis subbasis, forall_mem_range]
  exact ⟨fun h x hx => h x hx, fun h _ hx => h hx⟩

instance : T0Space (RZ K) := (t0Space_iff_inseparable _).mpr fun _ _ h =>
  equiv.injective (le_antisymm (specializes_iff.mp h.symm.specializes)
    (specializes_iff.mp h.specializes))

theorem basic_union_inv (x : K) : basic x ∪ basic (x⁻¹) = univ :=
  eq_univ_of_forall fun v => v.ring.mem_or_inv_mem x

private theorem ufp (u : Ultrafilter (RZ K)) :
    ∃ v, ∀ s ∈ range basic, v ∈ s ↔ s ∈ u := by
  let V : ValuationSubring K :=
    { carrier := {x | ∀ᶠ (v : RZ K) in u, x ∈ v.ring}
      zero_mem' := show ∀ᶠ (v : RZ K) in u, (0 : K) ∈ v.ring from
        .of_forall fun v => v.ring.zero_mem
      one_mem' := show ∀ᶠ (v : RZ K) in u, (1 : K) ∈ v.ring from
        .of_forall fun v => v.ring.one_mem
      add_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.ring.add_mem x y h.1 h.2
      mul_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.ring.mul_mem x y h.1 h.2
      neg_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x} hx => hx.mono fun v h => v.ring.neg_mem x h
      mem_or_inv_mem' := fun x => by
        change basic x ∈ u ∨ basic x⁻¹ ∈ u
        apply Ultrafilter.union_mem_iff.mp
        rw [basic_union_inv]
        exact Filter.univ_mem }
  refine ⟨⟨V⟩, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact Iff.rfl

instance : SpectralSpace (RZ K) := spectralSpace_of_subbasis subbasis ufp

theorem isCompact_basic (x : K) : IsCompact (basic x) :=
  isCompact_of_subbasis subbasis ufp (mem_range_self x)

theorem isPatchClosed_basic (x : K) : IsPatchClosed (basic x) :=
  isPatchClosed_of_isOpen (isOpen_basic x) (isCompact_basic x)

theorem isSpectralMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {f : X → RZ K} :
    IsSpectralMap f ↔ ∀ x, IsOpen (f ⁻¹' basic x) ∧ IsCompact (f ⁻¹' basic x) :=
  ⟨fun h x => ⟨(isOpen_basic x).preimage h.continuous,
      h.isCompact_preimage_of_isOpen (isOpen_basic x) (isCompact_basic x)⟩,
    fun h => isSpectralMap_of_subbasis subbasis (forall_mem_range.mpr h)⟩

/-! ## The relative space -/

theorem over_eq (S : Set K) : over S = ⋂ x ∈ S, basic x :=
  ext fun _ => by rw [mem_iInter₂]; exact Iff.rfl

theorem isPatchClosed_over (S : Set K) : IsPatchClosed (over S) := by
  rw [over_eq]
  exact isPatchClosed_iInter fun x => isPatchClosed_iInter fun _ => isPatchClosed_basic x

instance (S : Set K) : SpectralSpace (over S) := (isPatchClosed_over S).spectralSpace

theorem isCompact_over (S : Set K) : IsCompact (over S) :=
  (isPatchClosed_over S).isCompact

theorem isOpen_over {S : Set K} (hS : S.Finite) : IsOpen (over S) := by
  rw [over_eq]
  exact hS.isOpen_biInter fun x _ => isOpen_basic x

@[simp] theorem over_empty : over (∅ : Set K) = univ :=
  ext fun _ => iff_of_true (empty_subset _) trivial

@[simp] theorem over_singleton (x : K) : over {x} = basic x :=
  ext fun _ => singleton_subset_iff

theorem over_union (S T : Set K) : over (S ∪ T) = over S ∩ over T :=
  ext fun _ => union_subset_iff

theorem over_insert (x : K) (S : Set K) : over (insert x S) = basic x ∩ over S :=
  ext fun _ => insert_subset_iff

theorem over_anti : Antitone (over (K := K)) :=
  fun _ _ h _ hv => subset_trans h hv

theorem over_stableUnderGeneralization (S : Set K) : StableUnderGeneralization (over S) :=
  fun _ _ h hv _ hx => specializes_iff.mp h (hv hx)

theorem basis : IsTopologicalBasis (over '' {S : Set K | S.Finite}) := by
  refine (isTopologicalBasis_of_subbasis (subbasis (K := K))).of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨_, h, rfl⟩; exact isOpen_over h
  · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    rw [← image_univ] at hf'
    obtain ⟨S, -, hS, rfl⟩ := hf.exists_subset_finite_image_eq hf'
    exact ⟨S, hS, (over_eq S).trans (sInter_image _ _).symm⟩

theorem hasBasis_nhds (v : RZ K) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v ∈ over S) over := by
  refine hasBasis_iff.mpr fun t => ?_
  rw [basis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hv, h⟩; exact ⟨S, ⟨hS, hv⟩, h⟩
  · rintro ⟨S, ⟨hS, hv⟩, h⟩; exact ⟨_, ⟨S, hS, rfl⟩, hv, h⟩

theorem hasBasis_nhds_sub {U : Set (RZ K)} (v : U) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v.val ∈ over S) (fun S => Subtype.val ⁻¹' over S) := by
  rw [nhds_subtype]
  exact (hasBasis_nhds _).comap _

/-- The point corresponding to the whole field, generic for the Riemann–Zariski topology. -/
def generic : RZ K := ⟨⊤⟩

theorem generic_spec (v : RZ K) : generic ⤳ v :=
  specializes_iff.mpr (show _ ≤ ⊤ from le_top)

instance : IrreducibleSpace (RZ K) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (generic_spec v) (mem_univ v)).isIrreducible

/-- The generic point of the subspace of valuation subrings containing the specified subset. -/
def genericOver (S : Set K) : over S := ⟨generic, fun _ _ => trivial⟩

theorem genericOver_spec {S : Set K} (v : over S) : genericOver S ⤳ v :=
  IsInducing.subtypeVal.specializes_iff.mp (generic_spec v.val)

instance (S : Set K) : IrreducibleSpace (over S) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (genericOver_spec v) (mem_univ v)).isIrreducible

/-! ## Functoriality -/

/-- Restriction of valuations. -/
def restrict (f : K →+* L) : C(RZ L, RZ K) where
  toFun v := ⟨v.ring.comap f⟩
  continuous_toFun := continuous_iff.mpr (fun x => isOpen_basic (f x))

@[simp] theorem restrict_ring (f : K →+* L) (v : RZ L) :
    (restrict f v).ring = v.ring.comap f := rfl

@[simp] theorem restrict_id : restrict (RingHom.id K) = ContinuousMap.id (RZ K) := rfl

@[simp] theorem restrict_comp (f : K →+* L) (g : L →+* M) :
    restrict (g.comp f) = (restrict f).comp (restrict g) := rfl

@[simp] theorem restrict_preimage_basic (f : K →+* L) (x : K) :
    restrict f ⁻¹' basic x = basic (f x) := rfl

@[simp] theorem restrict_preimage_over (f : K →+* L) (S : Set K) :
    restrict f ⁻¹' over S = over (f '' S) :=
  Set.ext fun _ => by
    rw [mem_preimage, mem_over, mem_over, image_subset_iff]
    exact Iff.rfl

theorem isSpectralMap_restrict (f : K →+* L) : IsSpectralMap (restrict f) :=
  isSpectralMap_iff.mpr fun x => ⟨isOpen_basic (f x), isCompact_basic (f x)⟩

/-- The continuous map of Riemann–Zariski spaces obtained by restricting valuation subrings. -/
def map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    C(over T, over S) where
  toFun v := ⟨restrict f v.val, fun _ hx => v.property (h hx)⟩
  continuous_toFun := ((restrict f).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp] theorem map_val {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T)
    (v : over T) : (map f h v).val = restrict f v.val := rfl

theorem isSpectralMap_map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    IsSpectralMap (map f h) :=
  isSpectralMap_of_comp .subtypeVal
    ((isSpectralMap_restrict f).comp (isPatchClosed_over T).isSpectralMap)

section

open ValuationSubring

variable {A : ValuationSubring K} {B : ValuationSubring L}

theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]

/-- A ring map between valuation subrings over a field embedding is local iff the source
is precisely the restriction of the target. -/
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_tfae g).out 1 4
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).property)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx

/-- Restrict a field homomorphism to the valuation subrings when the image lies in the target.
-/
def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.property)

@[simp] theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl

instance (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl

theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩

end

theorem restrict_surjective (f : K →+* L) : Function.Surjective (restrict f) := fun v =>
  let ⟨W, h⟩ := exists_extension f v.ring
  ⟨⟨W⟩, equiv.injective h⟩

theorem map_surjective (f : K →+* L) (S : Set K) :
    Function.Surjective (map f (mapsTo_image f S)) := by
  intro v
  obtain ⟨w, hw⟩ := restrict_surjective f v.val
  have : w ∈ over (f '' S) := by
    rw [← restrict_preimage_over, mem_preimage, hw]
    exact v.property
  exact ⟨⟨w, this⟩, Subtype.ext hw⟩

/-! ## Everywhere regular functions -/

/-- The elements of `K` belonging to all valuations in `U`. -/
def regular (U : Set (RZ K)) : Subring K where
  carrier := {x | ∀ v ∈ U, x ∈ v.ring}
  zero_mem' v _ := v.ring.zero_mem
  one_mem' v _ := v.ring.one_mem
  add_mem' ha hb v hv := v.ring.add_mem _ _ (ha v hv) (hb v hv)
  neg_mem' ha v hv := v.ring.neg_mem _ (ha v hv)
  mul_mem' ha hb v hv := v.ring.mul_mem _ _ (ha v hv) (hb v hv)

theorem mem_regular {U : Set (RZ K)} {x : K} :
    x ∈ regular U ↔ ∀ v ∈ U, x ∈ v.ring := Iff.rfl

theorem regular_anti : Antitone (regular (K := K)) :=
  fun _ _ h _ hx v hv => hx v (h hv)

theorem over_regular {U : Set (RZ K)} {S : Set K} :
    U ⊆ over S ↔ S ⊆ regular U :=
  ⟨fun h _ hx _ hv => h hv hx, fun h _ hv _ hx => h hx _ hv⟩

theorem subset_regular_over (S : Set K) : S ⊆ regular (over S) :=
  over_regular.mp subset_rfl

theorem over_regular_over (S : Set K) : over (regular (over S) : Set K) = over S :=
  (over_anti (subset_regular_over S)).antisymm (over_regular.mpr subset_rfl)

@[simp] theorem over_closure (S : Set K) :
    over (Subring.closure S : Set K) = over S :=
  Set.ext fun v => Subring.closure_le (t := v.ring.toSubring)

theorem regular_over_eq (S : Set K) :
    regular (over S) = (integralClosure (Subring.closure S) K).toSubring := by
  rw [← iInf_valuationSubring_superset]
  refine SetLike.ext fun x => ?_
  rw [mem_regular, Subring.mem_iInf]
  exact ⟨fun h v => h ⟨v.val⟩ v.property, fun h v hv => h ⟨v.ring, hv⟩⟩

theorem mem_regular_over {S : Set K} {x : K} :
    x ∈ regular (over S) ↔ IsIntegral (Subring.closure S) x := by
  rw [regular_over_eq]
  exact mem_integralClosure_iff _ _

theorem mem_regular_over_subring {S : Subring K} {x : K} :
    x ∈ regular (over (S : Set K)) ↔ IsIntegral S x := by
  rw [mem_regular_over, Subring.closure_eq]

@[simp] theorem regular_over_valuation (V : ValuationSubring K) :
    regular (over (V : Set K)) = V.toSubring :=
  le_antisymm (fun _ hx => hx ⟨V⟩ (fun _ h => h)) (subset_regular_over (V : Set K))

theorem regular_restrict (f : K →+* L) (U : Set (RZ L)) :
    regular (restrict f '' U) = (regular U).comap f := by
  refine SetLike.ext fun x => ?_
  rw [mem_regular, forall_mem_image]
  exact Iff.rfl

theorem regular_restrict_over (f : K →+* L) (S : Set K) :
    regular (over S) = (regular (over (f '' S))).comap f := by
  rw [← regular_restrict, ← restrict_preimage_over,
    image_preimage_eq _ (restrict_surjective f)]

end RZ
end OAI.NumberTheory.Transcendence
