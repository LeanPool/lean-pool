/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

@[expose] public section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

open scoped Classical in
/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

open scoped Classical in
/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

open scoped Classical in
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

open scoped Classical in
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

open scoped Classical in
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

open scoped Classical in
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

open scoped Classical in
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

open scoped Classical in
/-- Regard a finite prime as a place of the number field. -/
abbrev place : Place K := .fin v

open scoped Classical in
/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

open scoped Classical in
/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

open scoped Classical in
/-- The local degree given by ramification index times inertia degree. -/
def deg : ℕ := v.e * v.f

open scoped Classical in
lemma e_pos : 0 < v.e := by
  exact Ideal.ramificationIdx_pos ..

open scoped Classical in
lemma f_pos : 0 < v.f := by
  exact Ideal.inertiaDeg_pos ..

open scoped Classical in
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

open scoped Classical in
/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

open scoped Classical in
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

open scoped Classical in
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

open scoped Classical in
/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

open scoped Classical in
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

open scoped Classical in
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

open scoped Classical in
/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

open scoped Classical in
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl

open scoped Classical in
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

open scoped Classical in
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

open scoped Classical in
/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

open scoped Classical in
/-- The place obtained by forgetting the specified residue characteristic. -/
def place (v : PPlace K p) : Place K := .fin v.val

open scoped Classical in
/-- Restrict the finite place along the field map, retaining its residue characteristic. -/
def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

open scoped Classical in
/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

open scoped Classical in
/-- The degree of a place, including the real or complex multiplicity at infinity. -/
def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

open scoped Classical in
/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

open scoped Classical in
/-- The predicate that the place is infinite. -/
def IsInf : Prop := v.base = none

open scoped Classical in
@[simp] lemma isInf_iff_base_eq_none : v.IsInf ↔ v.base = none := Iff.rfl

open scoped Classical in
/-- The normalized weight of a place in the product formula. -/
def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

open scoped Classical in
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
open scoped Classical in
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
open scoped Classical in
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
open scoped Classical in
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
open scoped Classical in
@[simp] lemma base_inf : (inf w).base = none := rfl
open scoped Classical in
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
open scoped Classical in
lemma isInf_inf : (inf w).IsInf := rfl
open scoped Classical in
lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
open scoped Classical in
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

open scoped Classical in
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

open scoped Classical in
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

open scoped Classical in
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => exact (h (by rfl)).elim
  | fin w => exact w.isNonarchimedean

open scoped Classical in
/-- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

open scoped Classical in
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
open scoped Classical in
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl

open scoped Classical in
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

open scoped Classical in
lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

open scoped Classical in
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

namespace Place

variable (v : Place K)

open scoped Classical in
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)

open scoped Classical in
/-- Wrapped completion of K. -/
structure Completion where
  /-- The representative in the underlying absolute-value completion. -/
  toRaw : AbsoluteValue.Completion v.abv

open scoped Classical in
/-- The equivalence with the underlying absolute-value completion. -/
def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

open scoped Classical in
/-- The ring equivalence with the underlying absolute-value completion. -/
def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

open scoped Classical in
instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

open scoped Classical in
instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

open scoped Classical in
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

open scoped Classical in
instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

open scoped Classical in
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x := by
  change ‖algebraMap K v.abv.Completion x‖ = v.abv x
  rw [AbsoluteValue.Completion.algebraMap_def]
  exact AbsoluteValue.Completion.norm_coe (WithAbs.toAbs v.abv x)

open scoped Classical in
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp
    (AbsoluteValue.Completion.denseRange_coe v.abv) e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  refine ⟨y.ofAbs, ?_⟩
  change v.completionEquiv.symm (algebraMap K v.abv.Completion y.ofAbs) =
    v.completionEquiv.symm (y : v.abv.Completion)
  rw [AbsoluteValue.Completion.algebraMap_def]
  rfl

open scoped Classical in
instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩

open scoped Classical in
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

open scoped Classical in
instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
open scoped Classical in
instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

open scoped Classical in
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

open scoped Classical in
/-- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp
      (AbsoluteValue.Completion.toCompletion.comp v.completionEquiv.toRingHom)

open scoped Classical in
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp
    ((AbsoluteValue.Completion.isometry_toCompletion v.abv).comp v.completionEquiv_isometry)

open scoped Classical in
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x := by
  unfold extend
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous
    (AbsoluteValue.Completion.toCompletion (algebraMap K v.abv.Completion x)) = f x
  rw [AbsoluteValue.Completion.toCompletion_algebraMap]
  exact UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

open scoped Classical in
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

open scoped Classical in
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
open scoped Classical in
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
open scoped Classical in
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
open scoped Classical in
lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
