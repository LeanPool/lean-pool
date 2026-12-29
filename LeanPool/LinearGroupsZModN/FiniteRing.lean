/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LinearGroupsZModN.Order
public import LeanPool.LinearGroupsZModN.Surjective
public import LeanPool.LinearGroupsZModN.Unimodular
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The orders of `GL(n, R)` and `SL(n, R)` for a finite commutative ring `R`

Let `R` be a finite commutative ring. For a maximal ideal `m` of `R` let `q_m = |R/m|`. Then

  `|GL(n, R)| = |R| ^ (n²) * ∏_m ∏_{i = 1}^{n} (1 - q_m⁻ⁱ)`,
  `|SL(n, R)| = |R| ^ (n² - 1) * ∏_m ∏_{i = 2}^{n} (1 - q_m⁻ⁱ)`   (`n ≥ 1`),

and the number of unimodular vectors of `Rⁿ` is `|R| ^ n * ∏_m (1 - q_m⁻ⁿ)`. The products are over
the maximal ideals of `R`. For a finite field there is one maximal ideal, zero, and these are the
orders over `𝔽_q`. For `ℤ/N` the maximal ideals correspond to the primes dividing `N`, and these are
the formulas of `LeanPool.LinearGroupsZModN.Order`. The zero ring has no maximal ideal, and the
formulas give `1`. These results are classical.

**Proof.** The homomorphism `R → ∏_m R/m` is surjective by the Chinese remainder theorem, and it
reflects units, since an element which is in no maximal ideal is a unit. The counts along such a
homomorphism (`LeanPool.LinearGroupsZModN.LocalLift`) reduce the statement to a product of finite
fields, where the order of `GL(n, 𝔽_q)` is in Mathlib.

## Main results

* `card_GL_finite_eq`, `card_GL_finite`: the order of `GL(n, R)`, in `ℕ` and in `ℚ`.
* `card_units_finite`: the number of units of `R`.
* `card_SL_finite`: the order of `SL(n, R)`.
* `card_GL_of_isLocalRing`, `card_SL_of_isLocalRing`: the case of a local ring.
* `card_isUnimodular_finite`: the number of unimodular vectors of `Rⁿ`.
* `index_ker_map`, `index_ker_map_eq`: the index of the kernel of `SL(n, A) → SL(n, R)`, for every
  surjective homomorphism `A → R` of commutative rings.
-/

@[expose] public section

namespace LeanPool.LinearGroupsZModN

open Matrix

section Residue

variable (R : Type*) [CommRing R]

/-- The homomorphism from `R` to the product of its residue fields `R/m`. -/
def residueMap : R →+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal :=
  RingHom.pi fun m ↦ Ideal.Quotient.mk m.asIdeal

@[simp] theorem residueMap_apply (x : R) (m : MaximalSpectrum R) :
    residueMap R x m = Ideal.Quotient.mk m.asIdeal x :=
  rfl

/-- An element of `R` which is nonzero in every residue field is a unit. -/
instance isLocalHom_residueMap : IsLocalHom (residueMap R) where
  map_nonunit x hx := by
    by_contra h
    obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits h
    have hm := (Pi.isUnit_iff.mp hx) ⟨M, hM⟩
    rw [residueMap_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hxM] at hm
    exact hM.ne_top (Ideal.Quotient.subsingleton_iff.mp (isUnit_zero_iff.mp hm |> fun e ↦
      subsingleton_of_zero_eq_one e))

/-- If `R` has finitely many maximal ideals, it maps onto the product of its residue fields. -/
theorem residueMap_surjective [Finite (MaximalSpectrum R)] :
    Function.Surjective (residueMap R) := by
  have h : Pairwise (Function.onFun IsCoprime fun m : MaximalSpectrum R ↦ m.asIdeal) :=
    fun m n hmn ↦ Ideal.isCoprime_of_isMaximal fun e ↦ hmn (MaximalSpectrum.ext e)
  intro y
  obtain ⟨x, hx⟩ := Ideal.pi_mkQ_surjective h y
  exact ⟨x, hx⟩

end Residue

section Orders

variable {R : Type*} [CommRing R] [Finite R] [Fintype (MaximalSpectrum R)]

omit [Fintype (MaximalSpectrum R)] in
/-- The residue field at a maximal ideal of a finite ring is finite. -/
theorem finite_quotient (m : MaximalSpectrum R) : Finite (R ⧸ m.asIdeal) :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective

omit [Fintype (MaximalSpectrum R)] in
/-- The number of elements of the residue field at a maximal ideal of a finite ring is positive. -/
theorem card_quotient_ne_zero (m : MaximalSpectrum R) : Nat.card (R ⧸ m.asIdeal) ≠ 0 :=
  have := finite_quotient m
  Nat.card_pos.ne'

/-- The order of a finite ring is the order of the kernel of `R → ∏_m R/m` times the product of
the orders of the residue fields. -/
theorem card_eq_card_ker_residueMap_mul :
    Nat.card R = Nat.card (RingHom.ker (residueMap R)) *
      ∏ m : MaximalSpectrum R, Nat.card (R ⧸ m.asIdeal) := by
  rw [card_eq_card_ker_mul _ (residueMap_surjective R), Nat.card_pi]

variable (R) in
/-- **The order of `GL(n, R)`, in `ℕ`.** For a finite commutative ring `R`, it is
`|J| ^ (n²) ∏_m ∏_{i < n} (q_mⁿ - q_mⁱ)`, with `J` the kernel of `R → ∏_m R/m`. -/
theorem card_GL_finite_eq (n : ℕ) :
    Nat.card (GL (Fin n) R) = Nat.card (RingHom.ker (residueMap R)) ^ (n * n) *
      ∏ m : MaximalSpectrum R, ∏ i : Fin n,
        (Nat.card (R ⧸ m.asIdeal) ^ n - Nat.card (R ⧸ m.asIdeal) ^ (i : ℕ)) := by
  classical
  rw [card_GL_of_isLocalHom _ (residueMap_surjective R), Fintype.card_fin,
    Nat.card_congr (GeneralLinearGroup.piEquiv (n := Fin n)
      fun m : MaximalSpectrum R ↦ R ⧸ m.asIdeal).toEquiv, Nat.card_pi]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have := finite_quotient m
  let _ : Fintype (R ⧸ m.asIdeal) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := R ⧸ m.asIdeal)]
  exact card_GL_field n

variable (R) in
/-- **The order of `GL(n, R)`:** `|GL(n, R)| = |R| ^ (n²) ∏_m ∏_{i = 1}^{n} (1 - q_m⁻ⁱ)` for every
finite commutative ring `R` and every `n`, with `m` the maximal ideals of `R` and
`q_m = |R/m|`. -/
theorem card_GL_finite (n : ℕ) :
    (Nat.card (GL (Fin n) R) : ℚ) = (Nat.card R : ℚ) ^ (n * n) *
      ∏ m : MaximalSpectrum R, ∏ i ∈ Finset.Icc 1 n,
        (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ i)⁻¹) := by
  rw [card_GL_finite_eq, card_eq_card_ker_residueMap_mul (R := R), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_mul, mul_pow, mul_assoc, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun m _ ↦ prod_pow_sub_pow_eq _ (card_quotient_ne_zero m)

variable (R) in
/-- **The number of units of a finite commutative ring:** `|Rˣ| = |R| ∏_m (1 - q_m⁻¹)`. -/
theorem card_units_finite :
    (Nat.card Rˣ : ℚ) = (Nat.card R : ℚ) *
      ∏ m : MaximalSpectrum R, (1 - (Nat.card (R ⧸ m.asIdeal) : ℚ)⁻¹) := by
  classical
  have h : Nat.card Rˣ = Nat.card (RingHom.ker (residueMap R)) *
      ∏ m : MaximalSpectrum R, (Nat.card (R ⧸ m.asIdeal) - 1) := by
    rw [card_units_of_isLocalHom _ (residueMap_surjective R),
      Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact Nat.card_units (R ⧸ m.asIdeal)
  rw [h, card_eq_card_ker_residueMap_mul (R := R), Nat.cast_mul, Nat.cast_mul, mul_assoc,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have h0 : (Nat.card (R ⧸ m.asIdeal) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (card_quotient_ne_zero m)
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (card_quotient_ne_zero m)), mul_sub, mul_one,
    mul_inv_cancel₀ h0, Nat.cast_one]

variable (R) in
/-- **The order of `SL(n, R)`:** `|SL(n, R)| = |R| ^ (n² - 1) ∏_m ∏_{i = 2}^{n} (1 - q_m⁻ⁱ)` for
every finite commutative ring `R` and every `n ≥ 1`, with `m` the maximal ideals of `R` and
`q_m = |R/m|`. -/
theorem card_SL_finite (n : ℕ) [NeZero n] :
    (Nat.card (SpecialLinearGroup (Fin n) R) : ℚ) = (Nat.card R : ℚ) ^ (n * n - 1) *
      ∏ m : MaximalSpectrum R, ∏ i ∈ Finset.Icc 2 n,
        (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ i)⁻¹) := by
  have hu : (Nat.card Rˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq : (Nat.card (SpecialLinearGroup (Fin n) R) : ℚ) * (Nat.card Rˣ : ℚ) =
      Nat.card (GL (Fin n) R) := by
    exact_mod_cast card_SL_mul_card_units (n := Fin n) (R := R)
  have hnn : n * n = (n * n - 1) + 1 :=
    (Nat.sub_one_add_one (mul_ne_zero (NeZero.ne n) (NeZero.ne n))).symm
  apply mul_right_cancel₀ hu
  rw [hq, card_GL_finite, card_units_finite]
  simp_rw [prod_Icc_one_eq_mul (NeZero.ne n), pow_one, Finset.prod_mul_distrib]
  conv_lhs => rw [hnn, pow_succ]
  ac_rfl

end Orders

section LocalRing

variable (R : Type*) [CommRing R] [Finite R] [IsLocalRing R]

/-- **The order of `GL(n, R)` for a finite local ring** with residue field of order `q`:
`|R| ^ (n²) ∏_{i = 1}^{n} (1 - q⁻ⁱ)`. -/
theorem card_GL_of_isLocalRing (n : ℕ) :
    (Nat.card (GL (Fin n) R) : ℚ) = (Nat.card R : ℚ) ^ (n * n) *
      ∏ i ∈ Finset.Icc 1 n, (1 - ((Nat.card (IsLocalRing.ResidueField R) : ℚ) ^ i)⁻¹) := by
  let _ : Unique (MaximalSpectrum R) :=
    ⟨⟨⟨IsLocalRing.maximalIdeal R, inferInstance⟩⟩,
      fun m ↦ MaximalSpectrum.ext (IsLocalRing.eq_maximalIdeal m.isMaximal)⟩
  rw [card_GL_finite, Fintype.prod_unique]
  rfl

/-- **The order of `SL(n, R)` for a finite local ring** with residue field of order `q`:
`|R| ^ (n² - 1) ∏_{i = 2}^{n} (1 - q⁻ⁱ)`, for `n ≥ 1`. -/
theorem card_SL_of_isLocalRing (n : ℕ) [NeZero n] :
    (Nat.card (SpecialLinearGroup (Fin n) R) : ℚ) = (Nat.card R : ℚ) ^ (n * n - 1) *
      ∏ i ∈ Finset.Icc 2 n, (1 - ((Nat.card (IsLocalRing.ResidueField R) : ℚ) ^ i)⁻¹) := by
  let _ : Unique (MaximalSpectrum R) :=
    ⟨⟨⟨IsLocalRing.maximalIdeal R, inferInstance⟩⟩,
      fun m ↦ MaximalSpectrum.ext (IsLocalRing.eq_maximalIdeal m.isMaximal)⟩
  rw [card_SL_finite, Fintype.prod_unique]
  rfl

end LocalRing

section Unimodular

/-- A vector over `R` is unimodular if and only if it is nonzero modulo every maximal ideal. -/
theorem isUnimodular_iff_forall_maximal {ι : Type*} [Finite ι] {R : Type*} [CommRing R]
    (v : ι → R) : Module.IsUnimodular R v ↔
      ∀ m : MaximalSpectrum R, (fun i ↦ Ideal.Quotient.mk m.asIdeal (v i)) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  rw [isUnimodular_iff_dotProduct]
  constructor
  · rintro ⟨w, hw⟩ m h0
    refine m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [← hw]
    exact Submodule.sum_mem _ fun i _ ↦
      Ideal.mul_mem_left _ _ (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 i))
  · intro h
    have htop : Ideal.span (Set.range v) = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      exact h ⟨M, hM⟩ (funext fun i ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨i, rfl⟩)))
    obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      ((Ideal.eq_top_iff_one _).mp htop)
    exact ⟨w, hw⟩

/-- **The number of unimodular vectors of `Rⁿ`:** `|R| ^ n ∏_m (1 - q_m⁻ⁿ)` for every finite
commutative ring `R`, with `m` the maximal ideals of `R` and `q_m = |R/m|`. -/
theorem card_isUnimodular_finite (R : Type*) [CommRing R] [Finite R]
    [Fintype (MaximalSpectrum R)] (n : ℕ) :
    (Nat.card {v : Fin n → R // Module.IsUnimodular R v} : ℚ) = (Nat.card R : ℚ) ^ n *
      ∏ m : MaximalSpectrum R, (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ n)⁻¹) := by
  classical
  have hsurj : Function.Surjective
      ((residueMap R : R →+ ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal).compLeft (Fin n)) := fun x ↦ by
    choose y hy using fun i ↦ residueMap_surjective R (x i)
    exact ⟨y, funext hy⟩
  have key := card_preimage_of_surjective _ hsurj {x | ∀ m, (fun i ↦ x i m) ≠ 0}
  have hne (m : MaximalSpectrum R) :
      Nat.card {x : Fin n → R ⧸ m.asIdeal // x ≠ 0} = Nat.card (R ⧸ m.asIdeal) ^ n - 1 := by
    have := finite_quotient m
    have h := Nat.card_congr (Equiv.optionSubtypeNe (0 : Fin n → R ⧸ m.asIdeal))
    rw [Finite.card_option, Nat.card_fun, Nat.card_fin] at h
    omega
  have hprod : Nat.card {x : Fin n → ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal //
      ∀ m, (fun i ↦ x i m) ≠ 0} =
        ∏ m : MaximalSpectrum R, (Nat.card (R ⧸ m.asIdeal) ^ n - 1) := by
    let e : {x : Fin n → ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal // ∀ m, (fun i ↦ x i m) ≠ 0} ≃
        ∀ m : MaximalSpectrum R, {x : Fin n → R ⧸ m.asIdeal // x ≠ 0} :=
      { toFun x m := ⟨fun i ↦ x.val i m, x.property m⟩
        invFun y := ⟨fun i m ↦ (y m).val i, fun m ↦ (y m).property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr e, Nat.card_pi]
    exact Finset.prod_congr rfl fun m _ ↦ hne m
  have hcount : Nat.card {v : Fin n → R // Module.IsUnimodular R v} =
      (∏ m : MaximalSpectrum R, (Nat.card (R ⧸ m.asIdeal) ^ n - 1)) *
        Nat.card (RingHom.ker (residueMap R)) ^ n := by
    rw [Nat.card_congr (kerCompLeftEquiv (residueMap R)), Nat.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at key
    rw [← hprod]
    refine Eq.trans ?_ key
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ isUnimodular_iff_forall_maximal v)
  rw [hcount, card_eq_card_ker_residueMap_mul (R := R), Nat.cast_mul, Nat.cast_mul, mul_pow,
    mul_comm, mul_assoc, Nat.cast_pow, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have h0 : (Nat.card (R ⧸ m.asIdeal) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (card_quotient_ne_zero m)
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (card_quotient_ne_zero m))), mul_sub,
    mul_one, mul_inv_cancel₀ (pow_ne_zero n h0), Nat.cast_pow, Nat.cast_one]

end Unimodular

section Index

variable {A R : Type*} [CommRing A] [CommRing R] {φ : A →+* R}

/-- **The index of a principal congruence subgroup.** For a surjective homomorphism `φ : A → R` of
commutative rings, `R` with finitely many maximal ideals, the kernel of `SL(ι, A) → SL(ι, R)` has
index `|SL(ι, R)|`. -/
theorem index_ker_map [Finite (MaximalSpectrum R)] (hφ : Function.Surjective φ) (ι : Type*)
    [Fintype ι] [DecidableEq ι] :
    (SpecialLinearGroup.map (n := ι) φ).ker.index = Nat.card (SpecialLinearGroup ι R) := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (map_surjective_of_surjective hφ ι),
    Subgroup.card_top]

/-- **The index of a principal congruence subgroup, closed form.** If `φ : A → R` is surjective and
`R` is finite, the kernel of `SL(n, A) → SL(n, R)` has index
`|R| ^ (n² - 1) ∏_m ∏_{i = 2}^{n} (1 - q_m⁻ⁱ)`, for `n ≥ 1`. -/
theorem index_ker_map_eq [Finite R] [Fintype (MaximalSpectrum R)] (hφ : Function.Surjective φ)
    (n : ℕ) [NeZero n] :
    ((SpecialLinearGroup.map (n := Fin n) φ).ker.index : ℚ) = (Nat.card R : ℚ) ^ (n * n - 1) *
      ∏ m : MaximalSpectrum R, ∏ i ∈ Finset.Icc 2 n,
        (1 - ((Nat.card (R ⧸ m.asIdeal) : ℚ) ^ i)⁻¹) := by
  rw [index_ker_map hφ, card_SL_finite]

end Index

end LeanPool.LinearGroupsZModN
