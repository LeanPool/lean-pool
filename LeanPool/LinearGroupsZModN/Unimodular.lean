/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.LinearGroupsZModN.Order
public import LeanPool.LinearGroupsZModN.Surjective
public import Mathlib.LinearAlgebra.Unimodular
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Unimodular vectors of `(ℤ/N)ⁿ`

A vector `v` over a commutative ring is *unimodular* when its coordinates generate the unit
ideal, that is `w · v = 1` for some `w`. Over `ℤ/N` these are the possible first columns of
invertible matrices, and they are counted by Jordan's totient:

  `#{v ∈ (ℤ/N)ⁿ unimodular} = N ^ n ∏_{p ∣ N} (1 - p⁻ⁿ)`.

The count follows the same pattern as the orders of `GL` and `SL`: over a finite ring with a
surjective local homomorphism `φ` onto a field `K`, a vector is unimodular exactly when its image
is nonzero, so there are `(|K| ^ n - 1) |ker φ| ^ n` of them; at a prime power this is
`p ^ ((e - 1) n) (pⁿ - 1)`, and the count is multiplicative in `N` by the Chinese remainder
theorem.

Moreover, for `n ≥ 2` every unimodular vector of `(ℤ/N)ⁿ` is the reduction of the first column
of a matrix of `SL(n, ℤ)`, so in particular of a primitive integral vector; this is the column
step of the proof that reduction `SL(n, ℤ) → SL(n, ℤ/N)` is surjective.

## Main results

* `isUnimodular_iff_of_isLocalHom`, `card_isUnimodular_of_isLocalHom`: the local count.
* `card_isUnimodular_zmod_prime_pow`, `card_isUnimodular_zmod_mul`: prime powers and coprime
  moduli.
* `card_isUnimodular_zmod`: Jordan's totient formula.
* `exists_col_eq_of_surjective`: along a surjective homomorphism `A → B`, `B` with finitely many
  maximal ideals, unimodular vectors over `B` are images of columns of matrices of `SL(n, A)`.
* `exists_col_eq_of_isUnimodular`: the case `ℤ → ℤ/N`.
-/

@[expose] public section

namespace LeanPool.LinearGroupsZModN

open Matrix

variable {ι : Type*}

/-- A vector is unimodular when its scalar product with some vector is one. -/
theorem isUnimodular_iff_dotProduct [Fintype ι] {R : Type*} [CommRing R] (v : ι → R) :
    Module.IsUnimodular R v ↔ ∃ w : ι → R, w ⬝ᵥ v = 1 := by
  classical
  rw [Module.isUnimodular_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(dotProductEquiv R ι).symm f, ?_⟩
    change (dotProductEquiv R ι ((dotProductEquiv R ι).symm f)) v = 1
    rw [LinearEquiv.apply_symm_apply, hf]
  · rintro ⟨w, hw⟩
    exact ⟨dotProductEquiv R ι w, hw⟩

section Local

variable {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) [IsLocalHom φ]

/-- Along a local homomorphism to a field, a vector is unimodular exactly when its image is
nonzero. -/
theorem isUnimodular_iff_of_isLocalHom [Finite ι] (v : ι → R) :
    Module.IsUnimodular R v ↔ φ ∘ v ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  rw [isUnimodular_iff_dotProduct]
  constructor
  · rintro ⟨w, hw⟩ h0
    have h := congrArg φ hw
    rw [map_one, RingHom.map_dotProduct] at h
    rw [h0, dotProduct_zero] at h
    exact zero_ne_one h
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hu : IsUnit (v i) := (isUnit_map_iff φ _).mp (isUnit_iff_ne_zero.mpr hi)
    refine ⟨Pi.single i ↑hu.unit⁻¹, ?_⟩
    rw [single_dotProduct, IsUnit.val_inv_mul]

/-- The kernel of coordinatewise reduction is the vectors with coordinates in `ker φ`. -/
def kerCompLeftEquiv {S : Type*} [CommRing S] (ψ : R →+* S) :
    ((ψ : R →+ S).compLeft ι).ker ≃ (ι → RingHom.ker ψ) where
  toFun v i := ⟨v.val i, congrFun (AddMonoidHom.mem_ker.mp v.property) i⟩
  invFun x := ⟨fun i ↦ (x i : R), AddMonoidHom.mem_ker.mpr <| funext fun i ↦
    RingHom.mem_ker.mp (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each vector in a prescribed set of reductions has the same number of lifts. -/
theorem card_preimage_compLeft_of_surjective [Fintype ι] [Finite R] {S : Type*} [CommRing S]
    (ψ : R →+* S) (hψ : Function.Surjective ψ) (P : (ι → S) → Prop) :
    Nat.card {v : ι → R // P (ψ ∘ v)} =
      Nat.card {x : ι → S // P x} * Nat.card (RingHom.ker ψ) ^ Fintype.card ι := by
  classical
  have h := card_preimage_of_surjective ((ψ : R →+ S).compLeft ι) hψ.comp_left {x | P x}
  rw [Nat.card_congr (kerCompLeftEquiv ψ), Nat.card_pi, Finset.prod_const, Finset.card_univ] at h
  exact h

/-- The number of nonzero vectors over a finite type with zero. -/
theorem card_nonzero_vectors [Fintype ι] {S : Type*} [Zero S] [Finite S] :
    Nat.card {x : ι → S // x ≠ 0} = Nat.card S ^ Fintype.card ι - 1 := by
  classical
  have h := Nat.card_congr (Equiv.optionSubtypeNe (0 : ι → S))
  rw [Finite.card_option, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)] at h
  omega

/-- **Counting unimodular vectors along a surjective local homomorphism to a field:**
`(|K| ^ |ι| - 1) |ker φ| ^ |ι|` of them. -/
theorem card_isUnimodular_of_isLocalHom [Fintype ι] [Finite R] (hφ : Function.Surjective φ) :
    Nat.card {v : ι → R // Module.IsUnimodular R v} =
      (Nat.card K ^ Fintype.card ι - 1) * Nat.card (RingHom.ker φ) ^ Fintype.card ι := by
  classical
  have : Finite K := Finite.of_surjective φ hφ
  rw [← card_nonzero_vectors (S := K) (ι := ι),
    ← card_preimage_compLeft_of_surjective φ hφ (fun x : ι → K ↦ x ≠ 0)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ isUnimodular_iff_of_isLocalHom φ v)

end Local

section ZMod

/-- **Unimodular vectors at a prime power:** `(pⁿ - 1) p ^ ((e - 1) n)` of them in
`(ℤ/pᵉ)ⁿ`, `e ≥ 1`. -/
theorem card_isUnimodular_zmod_prime_pow [Fintype ι] {p e : ℕ} [hp : Fact p.Prime]
    (he : e ≠ 0) :
    Nat.card {v : ι → ZMod (p ^ e) // Module.IsUnimodular (ZMod (p ^ e)) v} =
      (p ^ Fintype.card ι - 1) * p ^ ((e - 1) * Fintype.card ι) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have := ZMod.isLocalHom_castHom_pow (n := p) he
  rw [card_isUnimodular_of_isLocalHom _ (ZMod.castHom_surjective (dvd_pow_self p he)),
    card_ker_castHom_pow he, Nat.card_zmod, ← pow_mul]

/-- Unimodularity is preserved by ring isomorphisms. -/
theorem isUnimodular_map_iff [Finite ι] {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (v : ι → R) : Module.IsUnimodular S (e ∘ v) ↔ Module.IsUnimodular R v := by
  let _ := Fintype.ofFinite ι
  simp only [isUnimodular_iff_dotProduct]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨e.symm ∘ w, ?_⟩
    calc (e.symm ∘ w) ⬝ᵥ v = (e.symm : S →+* R) (w ⬝ᵥ e ∘ v) := by
          rw [RingHom.map_dotProduct]; congr 1; ext i; simp
      _ = 1 := by rw [hw, map_one]
  · rintro ⟨w, hw⟩
    refine ⟨e ∘ w, ?_⟩
    calc (e ∘ w) ⬝ᵥ (e ∘ v) = (e : R →+* S) (w ⬝ᵥ v) := by
          rw [RingHom.map_dotProduct]; rfl
      _ = 1 := by rw [hw, map_one]

/-- A vector over a product of rings is unimodular when both components are. -/
theorem isUnimodular_prod_iff [Finite ι] {R S : Type*} [CommRing R] [CommRing S] (v : ι → R × S) :
    Module.IsUnimodular (R × S) v ↔
      Module.IsUnimodular R (fun i ↦ (v i).1) ∧ Module.IsUnimodular S (fun i ↦ (v i).2) := by
  let _ := Fintype.ofFinite ι
  simp only [isUnimodular_iff_dotProduct]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨fun i ↦ (w i).1, ?_⟩, ⟨fun i ↦ (w i).2, ?_⟩⟩
    · simpa [dotProduct, Prod.fst_sum] using congrArg Prod.fst hw
    · simpa [dotProduct, Prod.snd_sum] using congrArg Prod.snd hw
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨fun i ↦ (w₁ i, w₂ i), Prod.ext ?_ ?_⟩
    · simpa [dotProduct, Prod.fst_sum] using hw₁
    · simpa [dotProduct, Prod.snd_sum] using hw₂

/-- **Multiplicativity:** the number of unimodular vectors of `(ℤ/ab)ⁿ` is the product of the
numbers for `a` and `b`, for coprime `a` and `b`. -/
theorem card_isUnimodular_zmod_mul [Finite ι] {a b : ℕ} (h : a.Coprime b) :
    Nat.card {v : ι → ZMod (a * b) // Module.IsUnimodular (ZMod (a * b)) v} =
      Nat.card {v : ι → ZMod a // Module.IsUnimodular (ZMod a) v} *
        Nat.card {v : ι → ZMod b // Module.IsUnimodular (ZMod b) v} := by
  set e := ZMod.chineseRemainder h
  have e₁ : {v : ι → ZMod (a * b) // Module.IsUnimodular (ZMod (a * b)) v} ≃
      {v : ι → ZMod a × ZMod b // Module.IsUnimodular (ZMod a × ZMod b) v} :=
    (Equiv.arrowCongr (Equiv.refl ι) e.toEquiv).subtypeEquiv fun v ↦
      (isUnimodular_map_iff e v).symm
  have e₂ : {v : ι → ZMod a × ZMod b // Module.IsUnimodular (ZMod a × ZMod b) v} ≃
      {v : (ι → ZMod a) × (ι → ZMod b) // Module.IsUnimodular (ZMod a) v.1 ∧
        Module.IsUnimodular (ZMod b) v.2} :=
    (Equiv.arrowProdEquivProdArrow ι _ _).subtypeEquiv fun v ↦ isUnimodular_prod_iff v
  rw [← Nat.card_prod]
  exact Nat.card_congr ((e₁.trans e₂).trans Equiv.subtypeProdEquivProd)

/-- Over the zero ring every vector is unimodular. -/
theorem card_isUnimodular_zmod_one :
    Nat.card {v : ι → ZMod 1 // Module.IsUnimodular (ZMod 1) v} = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
      ⟨⟨0, Module.isUnimodular_of_apply_eq_one (f := 0) (Subsingleton.elim _ _)⟩⟩⟩

/-- **Jordan's totient counts unimodular vectors:**
`#{v ∈ (ℤ/N)ⁿ unimodular} = N ^ n ∏_{p ∣ N} (1 - p⁻ⁿ)` for `N ≥ 1`. -/
theorem card_isUnimodular_zmod {n N : ℕ} (hN : N ≠ 0) :
    (Nat.card {v : Fin n → ZMod N // Module.IsUnimodular (ZMod N) v} : ℚ) =
      (N : ℚ) ^ n * ∏ p ∈ N.primeFactors, (1 - ((p : ℚ) ^ n)⁻¹) := by
  rw [Nat.multiplicative_factorization
      (fun N ↦ Nat.card {v : Fin n → ZMod N // Module.IsUnimodular (ZMod N) v})
    (fun _ _ h ↦ card_isUnimodular_zmod_mul h) card_isUnimodular_zmod_one hN, Finsupp.prod,
    Nat.support_factorization, Nat.cast_prod, cast_eq_prod_primeFactors hN, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hv : N.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [card_isUnimodular_zmod_prime_pow hv, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_sub (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)]
  push_cast
  rw [← pow_mul, show N.factorization p * n = (N.factorization p - 1) * n + n by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_one_add_one hv], pow_add]
  field_simp

end ZMod

section Columns

/-- **Unimodular vectors are columns of matrices of determinant one.** Let `φ : A → B` be a
surjective homomorphism of commutative rings, `B` with finitely many maximal ideals. For at least
two coordinates, every unimodular vector of `B^ι` is the image of the column `s` of a matrix of
`SL(ι, A)`. -/
theorem exists_col_eq_of_surjective [Fintype ι] [DecidableEq ι] {A B : Type*} [CommRing A]
    [CommRing B] [Finite (MaximalSpectrum B)] {φ : A →+* B} (hφ : Function.Surjective φ) {s j : ι}
    (hj : j ≠ s) {c : ι → B} (hc : Module.IsUnimodular B c) :
    ∃ γ : SpecialLinearGroup ι A, ∀ i, φ ((γ : Matrix ι ι A) i s) = c i := by
  obtain ⟨w, hw⟩ := (isUnimodular_iff_dotProduct c).mp hc
  obtain ⟨g, ⟨γ, hγ⟩, hgc⟩ := reach_single hφ hj hw
  refine ⟨γ⁻¹, fun i ↦ ?_⟩
  have h : ((g⁻¹ : SpecialLinearGroup ι B) : Matrix ι ι B) *ᵥ (Pi.single s 1) = c := by
    rw [← hgc, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, one_mulVec]
  rw [← hγ, ← map_inv] at h
  have h' := congrFun h i
  rw [mulVec_single_one] at h'
  rw [← h']
  rfl

/-- **Unimodular vectors are columns of `SL(n, ℤ)` modulo `N`.** For at least two coordinates
and `N ≠ 0`, every unimodular vector of `(ℤ/N)^ι` is the reduction of the column `s` of a
matrix of `SL(ι, ℤ)`. -/
theorem exists_col_eq_of_isUnimodular [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : N ≠ 0) {s j : ι}
    (hj : j ≠ s) {c : ι → ZMod N} (hc : Module.IsUnimodular (ZMod N) c) :
    ∃ γ : SpecialLinearGroup ι ℤ, ∀ i, (((γ : Matrix ι ι ℤ) i s : ℤ) : ZMod N) = c i := by
  have : NeZero N := ⟨hN⟩
  exact exists_col_eq_of_surjective (φ := Int.castRingHom (ZMod N)) ZMod.intCast_surjective hj hc

end Columns

end LeanPool.LinearGroupsZModN
