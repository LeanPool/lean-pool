/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFactorialMetricReversal
public import LeanPool.BoseHubbardRootIdentification.C143ActualPermittedAdjointWords
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets

/-!
Unit A only. Actual factorial-normalized finite occupation matrices.
The finite Hamiltonian join uses annihilated kets inside the cutoff. No general
multiplicativity of compression and no finite-cutoff CCR is asserted or assumed.
-/

@[expose] public section

noncomputable section
namespace AbPhLean.C143ActualFiniteFock
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualRootProgram
open AbPhLean.C143ActualPermittedAdjointWords
open scoped BigOperators ComplexConjugate Matrix
universe u v
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The total number of particles in an occupation profile. -/
def quanta (m : Option V →₀ ℕ) : ℕ := ∑ i : Option V, m i

/-- The condition that every nonzero monomial of a polynomial lies within the cutoff. -/
def Supported (s : ℕ) (p : Poly V) : Prop :=
  ∀ m ∈ p.support, quanta m ≤ s

/-- Occupation profiles of total particle number at most `Q`. -/
def Occ (V : Type u) [Fintype V] (Q : ℕ) :=
  {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}

/-- The cutoff occupation profiles form a finite subtype. -/
local instance (Q : ℕ) : Fintype (Occ V Q) := by
  classical
  change Fintype {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}
  exact Subtype.fintype _

/-- Complex vectors indexed by finite occupation profiles. -/
abbrev Vec (V : Type u) [Fintype V] (Q : ℕ) := Occ V Q → ℂ

/-- Square matrices in the cutoff occupation basis. -/
abbrev Mat (V : Type u) [Fintype V] (Q : ℕ) := Matrix (Occ V Q) (Occ V Q) ℂ

/-- Read a finite-cutoff index as a finitely supported occupation profile. -/
def occ {Q : ℕ} (n : Occ V Q) : Option V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (n.val i).val)

/-- The cutoff basis index with zero occupation at every site. -/
def vacIndex (Q : ℕ) : Occ V Q := ⟨fun _ => 0, by simp⟩

/-- The positive square root of the factorial weight, cast to the complex scalars. -/
def normFactor (m : Option V →₀ ℕ) : ℂ :=
  (Real.sqrt (weight m : ℝ) : ℂ)

/-- The polynomial monomial normalized to unit factorial norm. -/
def ket (m : Option V →₀ ℕ) : Poly V :=
  MvPolynomial.monomial m (normFactor m)⁻¹

/-- Read the normalized occupation coordinates of a polynomial within the cutoff. -/
def encodeQ (Q : ℕ) (p : Poly V) : Vec V Q :=
  fun n => normFactor (occ n) * p.coeff (occ n)

/-- Form a polynomial from a finite vector of normalized occupation coordinates. -/
def decodeQ (Q : ℕ) (x : Vec V Q) : Poly V :=
  ∑ n : Occ V Q, x n • ket (occ n)

/-- Compress a polynomial-core endomorphism to its cutoff occupation matrix. -/
def matrixQ (Q : ℕ) (A : Op V) : Mat V Q :=
  fun m n => encodeQ Q (A (ket (occ n))) m

/-- The cutoff annihilation matrix with the usual square-root weights. -/
def annMatrix (Q : ℕ) (i : Option V) : Mat V Q :=
  fun m n => if occ n = occ m + Finsupp.single i 1
    then (Real.sqrt ((occ n i : ℕ) : ℝ) : ℂ) else 0

/-- The cutoff creation matrix, defined as the adjoint of cutoff annihilation. -/
def creMatrix (Q : ℕ) (i : Option V) : Mat V Q := (annMatrix Q i)ᴴ

/-- The finite occupation matrix for the literal ordered hopping and onsite interaction. -/
def hMatrix (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) : Mat V Q :=
  (J : ℂ) • (∑ i : Option V, ∑ j : Option V,
    if G.Adj i j then creMatrix Q i * annMatrix Q j else 0) +
  ((U : ℂ) / 2) • (∑ i : Option V, (creMatrix Q i) ^ 2 * (annMatrix Q i) ^ 2)

/-- The finite matrices for the three normalized control settings. -/
def settingMatrix (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) : Setting → Mat V Q
  | .k0 => (J : ℂ)⁻¹ • hMatrix Q G J U
  | .k1 => (J : ℂ)⁻¹ • hMatrix Q G J U + (annMatrix Q none + creMatrix Q none)
  | .k2 => (J : ℂ)⁻¹ • hMatrix Q G J U + Complex.I • (creMatrix Q none - annMatrix Q none)

/-- The entry of a matrix between two cutoff vacuum vectors. -/
def vacEntry (Q : ℕ) (A : Mat V Q) : ℂ := A (vacIndex Q) (vacIndex Q)

/-! Private scalar and finite-sum bookkeeping; no new scientific premises. -/

private theorem sqrt_nat_sq (n : ℕ) :
    (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

private theorem normFactor_conj (m : Option V →₀ ℕ) :
    conj (normFactor m) = normFactor m := by
  simp [normFactor]

private theorem normFactor_succ (m : Option V →₀ ℕ) (i : Option V) :
    normFactor (m + Finsupp.single i 1) =
      (Real.sqrt ((m i + 1 : ℕ) : ℝ) : ℂ) * normFactor m := by
  unfold normFactor
  rw [weight_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]

private theorem form_sum_right_finite {ι : Type*} (s : Finset ι)
    (p : Poly V) (q : ι → Poly V) :
    form p (∑ i ∈ s, q i) = ∑ i ∈ s, form p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, form_add_right, ih]

private theorem form_sum_left_finite {ι : Type*} (s : Finset ι)
    (p : ι → Poly V) (q : Poly V) :
    form (∑ i ∈ s, p i) q = ∑ i ∈ s, form (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, form_add_left, ih]

private theorem occ_quanta {Q : ℕ} (n : Occ V Q) : quanta (occ n) ≤ Q := by
  simpa only [quanta, occ, Finsupp.coe_equivFunOnFinite_symm] using n.property

private theorem occ_vac (Q : ℕ) : occ (vacIndex (V := V) Q) = 0 := by
  ext i
  rfl

private theorem ket_zero : ket (0 : Option V →₀ ℕ) = 1 := by
  simp [ket, normFactor]

theorem occ_injective (Q : ℕ) : Function.Injective (occ (V := V) (Q := Q)) := by
  intro m n h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrArg (fun f : Option V →₀ ℕ => f i) h

theorem occ_range (Q : ℕ) (m : Option V →₀ ℕ) :
  (∃ n : Occ V Q, occ n = m) ↔ quanta m ≤ Q := by
  classical
  constructor
  · rintro ⟨n, rfl⟩
    exact occ_quanta n
  · intro hm
    have hcoord (i : Option V) : m i < Q + 1 := by
      have hi : m i ≤ quanta m :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
      omega
    let n : Occ V Q := ⟨fun i => ⟨m i, hcoord i⟩, by simpa [quanta] using hm⟩
    refine ⟨n, ?_⟩
    ext i
    rfl

theorem normFactor_nonzero (m : Option V →₀ ℕ) : normFactor m ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply (Real.sqrt_ne_zero (Nat.cast_nonneg _)).mpr
  exact_mod_cast (weight_pos m).ne'

theorem normFactor_sq (m : Option V →₀ ℕ) :
  normFactor m * normFactor m = (weight m : ℂ) := by
  exact sqrt_nat_sq (weight m)

theorem ket_form (m n : Option V →₀ ℕ) :
  form (ket m) (ket n) = if m = n then 1 else 0 := by
  classical
  rw [ket, ket, form_monomials]
  by_cases h : m = n
  · subst n
    simp only [ite_true, map_inv₀, normFactor_conj]
    rw [← normFactor_sq m]
    field_simp [normFactor_nonzero m]
  · simp [h, Ne.symm h]

theorem annihilate_ket (i : Option V) (m : Option V →₀ ℕ) :
  annihilate i (ket m) =
    (Real.sqrt ((m i : ℕ) : ℝ) : ℂ) • ket (m - Finsupp.single i 1) := by
  classical
  rw [ket, annihilate_monomial, ket, ← map_smul]
  congr 1
  by_cases hm : m i = 0
  · simp [hm]
  · let n : Option V →₀ ℕ := m - Finsupp.single i 1
    have hrestore : n + Finsupp.single i 1 = m :=
      Finsupp.sub_add_single_one_cancel hm
    have hcoord : n i + 1 = m i := by
      have h := congrArg (fun t : Option V →₀ ℕ => t i) hrestore
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using h
    have hnorm : normFactor m =
        (Real.sqrt ((m i : ℕ) : ℝ) : ℂ) * normFactor n := by
      simpa only [hrestore, hcoord] using normFactor_succ n i
    have hsqrt : (Real.sqrt ((m i : ℕ) : ℝ) : ℂ) ≠ 0 := by
      intro hz
      apply normFactor_nonzero m
      rw [hnorm, hz, zero_mul]
    change (normFactor m)⁻¹ * (m i : ℂ) =
      (Real.sqrt ((m i : ℕ) : ℝ) : ℂ) * (normFactor n)⁻¹
    calc
      (normFactor m)⁻¹ * (m i : ℂ) =
          ((Real.sqrt ((m i : ℕ) : ℝ) : ℂ) * normFactor n)⁻¹ *
            ((Real.sqrt ((m i : ℕ) : ℝ) : ℂ) *
              (Real.sqrt ((m i : ℕ) : ℝ) : ℂ)) := by
        rw [hnorm, sqrt_nat_sq (m i)]
      _ = (Real.sqrt ((m i : ℕ) : ℝ) : ℂ) * (normFactor n)⁻¹ := by
        field_simp [hsqrt, normFactor_nonzero n]

theorem create_ket (i : Option V) (m : Option V →₀ ℕ) :
  create i (ket m) =
    (Real.sqrt (((m i + 1 : ℕ) : ℝ)) : ℂ) • ket (m + Finsupp.single i 1) := by
  classical
  rw [ket, create_monomial, ket, ← map_smul]
  congr 1
  have hsqrt : (Real.sqrt ((m i + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_ne_zero (Nat.cast_nonneg _)).mpr (by positivity)
  change (normFactor m)⁻¹ =
    (Real.sqrt ((m i + 1 : ℕ) : ℝ) : ℂ) * (normFactor (m + Finsupp.single i 1))⁻¹
  rw [normFactor_succ]
  field_simp [hsqrt, normFactor_nonzero m]

theorem encode_decode (Q : ℕ) (x : Vec V Q) : encodeQ Q (decodeQ Q x) = x := by
  classical
  funext m
  change normFactor (occ m) * (∑ n : Occ V Q, x n • ket (occ n)).coeff (occ m) = x m
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · simp only [MvPolynomial.coeff_smul, ket, MvPolynomial.coeff_monomial,
      ite_true, smul_eq_mul]
    field_simp [normFactor_nonzero (occ m)]
  · intro n hn hnm
    have hocc : occ n ≠ occ m := fun h => hnm (occ_injective Q h)
    simp [ket, hocc]
  · simp

theorem decode_encode (Q : ℕ) (p : Poly V) (hp : Supported Q p) :
  decodeQ Q (encodeQ Q p) = p := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : ∃ n : Occ V Q, occ n = m
  · obtain ⟨n, rfl⟩ := hm
    have h := congrFun (encode_decode Q (encodeQ Q p)) n
    exact (mul_left_cancel₀ (normFactor_nonzero (occ n))) h
  · have hnot (n : Occ V Q) : occ n ≠ m := fun h => hm ⟨n, h⟩
    have hpzero : p.coeff m = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      exact hm ((occ_range Q m).mpr (hp m hmem))
    simp [decodeQ, ket, hnot, hpzero]

theorem decode_form (Q : ℕ) (x y : Vec V Q) :
  form (decodeQ Q x) (decodeQ Q y) = ∑ n : Occ V Q, conj (x n) * y n := by
  classical
  have hk (m n : Occ V Q) :
      form (ket (occ m)) (ket (occ n)) = if m = n then 1 else 0 := by
    rw [ket_form]
    simp only [(occ_injective Q).eq_iff]
  unfold decodeQ
  rw [form_sum_left_finite]
  simp_rw [form_smul_left, form_sum_right_finite, form_smul_right, hk]
  simp

theorem encoding_form (Q : ℕ) (p q : Poly V)
    (hp : Supported Q p) (hq : Supported Q q) :
  form p q = ∑ n : Occ V Q, conj (encodeQ Q p n) * encodeQ Q q n := by
  have h := decode_form Q (encodeQ Q p) (encodeQ Q q)
  rw [decode_encode Q p hp, decode_encode Q q hq] at h
  exact h

theorem matrix_entry_eq_form (Q : ℕ) (A : Op V) (m n : Occ V Q) :
  matrixQ Q A m n = form (ket (occ m)) (A (ket (occ n))) := by
  rw [ket, form_monomial_left, map_inv₀, normFactor_conj, ← normFactor_sq (occ m)]
  change normFactor (occ m) * (A (ket (occ n))).coeff (occ m) =
    (normFactor (occ m))⁻¹ * (A (ket (occ n))).coeff (occ m) *
      (normFactor (occ m) * normFactor (occ m))
  field_simp [normFactor_nonzero (occ m)]

theorem matrix_pair (Q : ℕ) (A B : Op V) (hAB : Pair A B) :
  (matrixQ Q A)ᴴ = matrixQ Q B := by
  classical
  ext m n
  change conj (matrixQ Q A n m) = matrixQ Q B m n
  rw [matrix_entry_eq_form, matrix_entry_eq_form, ← form_hermitian, hAB]

theorem matrix_annihilate (Q : ℕ) (i : Option V) :
  matrixQ Q (annihilate i) = annMatrix Q i := by
  classical
  ext m n
  rw [matrix_entry_eq_form, annihilate_ket, form_smul_right, ket_form]
  change (Real.sqrt ((occ n i : ℕ) : ℝ) : ℂ) *
      (if occ m = occ n - Finsupp.single i 1 then 1 else 0) =
    if occ n = occ m + Finsupp.single i 1 then
      (Real.sqrt ((occ n i : ℕ) : ℝ) : ℂ) else 0
  by_cases hn : occ n i = 0
  · have hne : occ n ≠ occ m + Finsupp.single i 1 := by
      intro h
      have hi := congrArg (fun t : Option V →₀ ℕ => t i) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
      omega
    simp only [hn, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, ite_eq_right hne]
  · have he : occ m = occ n - Finsupp.single i 1 ↔
        occ n = occ m + Finsupp.single i 1 := by
      constructor
      · intro h
        rw [h]
        exact (Finsupp.sub_add_single_one_cancel hn).symm
      · intro h
        rw [h, add_tsub_cancel_right]
    by_cases h : occ m = occ n - Finsupp.single i 1
    · rw [ite_eq_left h, ite_eq_left (he.mp h), mul_one]
    · have hne : occ n ≠ occ m + Finsupp.single i 1 :=
        fun h' => h (he.mpr h')
      rw [ite_eq_right h, ite_eq_right hne, mul_zero]

theorem matrix_create (Q : ℕ) (i : Option V) :
  matrixQ Q (create i) = creMatrix Q i := by
  rw [← matrix_pair Q (annihilate i) (create i) (pair_annihilate_create i), matrix_annihilate]
  rfl

/-!
Private, A-local support facts for the specific one/two annihilations needed
by the literal Hamiltonian. These are not word/cutoff support theorems.
-/

private theorem quanta_lower (m : Option V →₀ ℕ) (i : Option V) :
    quanta (m - Finsupp.single i 1) ≤ quanta m := by
  classical
  apply Finset.sum_le_sum
  intro j hj
  simp only [Finsupp.tsub_apply]
  exact Nat.sub_le _ _

private theorem supported_scalar_ket (Q : ℕ) (z : ℂ) (m : Option V →₀ ℕ)
    (hm : quanta m ≤ Q) : Supported Q (z • ket m) := by
  classical
  intro n hn
  have hcoeff : (z • ket m).coeff n ≠ 0 := MvPolynomial.mem_support_iff.mp hn
  have hnm : m = n := by
    by_contra h
    exact hcoeff (by simp [ket, h])
  simpa only [← hnm] using hm

private theorem annihilated_ket_supported (Q : ℕ) (i : Option V) (n : Occ V Q) :
    Supported Q (annihilate i (ket (occ n))) := by
  rw [annihilate_ket]
  exact supported_scalar_ket Q _ _ ((quanta_lower (occ n) i).trans (occ_quanta n))

private theorem twice_annihilated_ket_supported (Q : ℕ) (i : Option V) (n : Occ V Q) :
    Supported Q (((annihilate i) ^ 2) (ket (occ n))) := by
  change Supported Q (annihilate i (annihilate i (ket (occ n))))
  rw [annihilate_ket, map_smul, annihilate_ket, smul_smul]
  exact supported_scalar_ket Q _ _
    ((quanta_lower (occ n - Finsupp.single i 1) i).trans
      ((quanta_lower (occ n) i).trans (occ_quanta n)))

private theorem matrix_annihilate_square (Q : ℕ) (i : Option V) :
    matrixQ Q ((annihilate i) ^ 2) = (annMatrix Q i) ^ 2 := by
  classical
  ext m n
  have hexpand := decode_encode Q (annihilate i (ket (occ n)))
    (annihilated_ket_supported Q i n)
  rw [matrix_entry_eq_form]
  change form (ket (occ m)) (annihilate i (annihilate i (ket (occ n)))) = _
  rw [← hexpand]
  unfold decodeQ
  rw [map_sum, form_sum_right_finite]
  simp_rw [map_smul, form_smul_right]
  rw [pow_two, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← matrix_entry_eq_form, matrix_annihilate]
  change encodeQ Q (annihilate i (ket (occ n))) k * annMatrix Q i m k =
    annMatrix Q i m k * annMatrix Q i k n
  rw [show encodeQ Q (annihilate i (ket (occ n))) k = annMatrix Q i k n from
    congrFun (congrFun (matrix_annihilate Q i) k) n]
  exact mul_comm _ _

private theorem matrix_hop_entry (Q : ℕ) (i j : Option V) (m n : Occ V Q) :
    matrixQ Q (create i * annihilate j) m n =
      (creMatrix Q i * annMatrix Q j) m n := by
  classical
  rw [matrix_entry_eq_form]
  change form (ket (occ m)) (create i (annihilate j (ket (occ n)))) = _
  rw [← pair_annihilate_create i (ket (occ m)) (annihilate j (ket (occ n)))]
  rw [encoding_form Q _ _ (annihilated_ket_supported Q i m)
    (annihilated_ket_supported Q j n)]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  change conj (matrixQ Q (annihilate i) k m) * matrixQ Q (annihilate j) k n = _
  rw [matrix_annihilate, matrix_annihilate]
  rfl

private theorem matrix_kerr_entry (Q : ℕ) (i : Option V) (m n : Occ V Q) :
    matrixQ Q ((create i) ^ 2 * (annihilate i) ^ 2) m n =
      ((creMatrix Q i) ^ 2 * (annMatrix Q i) ^ 2) m n := by
  classical
  rw [matrix_entry_eq_form, mul_apply_eq_comp]
  rw [← pair_pow (pair_annihilate_create i) 2 (ket (occ m))
    (((annihilate i) ^ 2) (ket (occ n)))]
  rw [encoding_form Q _ _ (twice_annihilated_ket_supported Q i m)
    (twice_annihilated_ket_supported Q i n)]
  have hstar : ((annMatrix Q i) ^ 2)ᴴ = (creMatrix Q i) ^ 2 := by
    rw [Matrix.conjTranspose_pow]
    rfl
  rw [← hstar, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hm : encodeQ Q (((annihilate i) ^ 2) (ket (occ m))) k =
      ((annMatrix Q i) ^ 2) k m :=
    congrFun (congrFun (matrix_annihilate_square Q i) k) m
  have hn : encodeQ Q (((annihilate i) ^ 2) (ket (occ n))) k =
      ((annMatrix Q i) ^ 2) k n :=
    congrFun (congrFun (matrix_annihilate_square Q i) k) n
  rw [hm, hn]
  rfl

private theorem matrixQ_zero (Q : ℕ) : matrixQ Q (0 : Op V) = 0 := by
  ext m n
  simp [matrixQ, encodeQ]

private theorem matrixQ_add (Q : ℕ) (A B : Op V) :
    matrixQ Q (A + B) = matrixQ Q A + matrixQ Q B := by
  ext m n
  simp [matrixQ, encodeQ, mul_add]

private theorem matrixQ_smul (Q : ℕ) (z : ℂ) (A : Op V) :
    matrixQ Q (z • A) = z • matrixQ Q A := by
  ext m n
  simp [matrixQ, encodeQ, mul_left_comm]

private theorem matrixQ_sum (Q : ℕ) {ι : Type*} (s : Finset ι) (A : ι → Op V) :
    matrixQ Q (∑ i ∈ s, A i) = ∑ i ∈ s, matrixQ Q (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixQ_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, matrixQ_add, ih]

private theorem matrixQ_sub (Q : ℕ) (A B : Op V) :
    matrixQ Q (A - B) = matrixQ Q A - matrixQ Q B := by
  ext m n
  change normFactor (occ m) * ((A - B) (ket (occ n))).coeff (occ m) =
    normFactor (occ m) * (A (ket (occ n))).coeff (occ m) -
      normFactor (occ m) * (B (ket (occ n))).coeff (occ m)
  rw [LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub]

theorem matrix_hamiltonian (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
  matrixQ Q (hamiltonian G (J : ℂ) (U : ℂ)) = hMatrix Q G J U := by
  classical
  have hhop : matrixQ Q (graphHopping G) =
      ∑ i : Option V, ∑ j : Option V,
        if G.Adj i j then creMatrix Q i * annMatrix Q j else 0 := by
    rw [graphHopping_eq_ordered_sum, matrixQ_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [matrixQ_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs
    · ext m n
      exact matrix_hop_entry Q i j m n
    · exact matrixQ_zero Q
  have hkerr : matrixQ Q (graphKerr : Op V) =
      (1 / 2 : ℂ) • ∑ i : Option V,
        (creMatrix Q i) ^ 2 * (annMatrix Q i) ^ 2 := by
    rw [graphKerr_eq_site_sum, matrixQ_smul, matrixQ_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ext m n
    exact matrix_kerr_entry Q i m n
  rw [hamiltonian, matrixQ_add, matrixQ_smul, matrixQ_smul, hhop, hkerr, smul_smul]
  change (J : ℂ) • _ + ((U : ℂ) * (1 / 2 : ℂ)) • _ = hMatrix Q G J U
  simp only [hMatrix, div_eq_mul_inv, one_mul]

theorem matrix_setting (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) (k : Setting) :
  matrixQ Q (setting G (J : ℂ) (U : ℂ) k) = settingMatrix Q G J U k := by
  cases k <;>
    simp only [setting, settingMatrix, matrixQ_add, matrixQ_smul, matrixQ_sub,
      matrix_hamiltonian, a, c, matrix_annihilate, matrix_create]

theorem setting_hermitian (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) (k : Setting) :
  (settingMatrix Q G J U k).IsHermitian := by
  have hbase : Pair
      ((J : ℂ)⁻¹ • hamiltonian G (J : ℂ) (U : ℂ))
      ((J : ℂ)⁻¹ • hamiltonian G (J : ℂ) (U : ℂ)) := by
    simpa using pair_smul ((J : ℂ)⁻¹) (pair_hamiltonian_real G J U)
  have hsum : Pair ((a : Op V) + c) (a + c) := by
    simpa only [add_comm] using pair_add (pair_a_c (V := V)) pair_c_a
  have hquad : Pair (Complex.I • ((c : Op V) - a)) (Complex.I • (c - a)) := by
    have hdrive : Complex.I • ((c : Op V) - a) =
        Complex.I • c + conj Complex.I • a := by
      calc
        Complex.I • ((c : Op V) - a) =
            Complex.I • c - Complex.I • a := smul_sub _ _ _
        _ = Complex.I • c + -(Complex.I • a) := sub_eq_add_neg _ _
        _ = Complex.I • c + (-Complex.I) • a :=
          congrArg (fun t : Op V => Complex.I • c + t)
            (neg_smul Complex.I (a : Op V)).symm
        _ = Complex.I • c + conj Complex.I • a :=
          congrArg (fun z : ℂ => Complex.I • c + z • (a : Op V))
            Complex.conj_I.symm
    simpa only [hdrive] using (pair_coherent_drive (V := V) Complex.I)
  have hsetting : Pair (setting G (J : ℂ) (U : ℂ) k)
      (setting G (J : ℂ) (U : ℂ) k) := by
    cases k
    · exact hbase
    · exact pair_add hbase hsum
    · exact pair_add hbase hquad
  simpa only [matrix_setting, Matrix.IsHermitian] using
    (matrix_pair Q _ _ hsetting)

theorem vacuum_matrix (Q : ℕ) (A : Op V) :
  vacEntry Q (matrixQ Q A) = vacuum A := by
  change normFactor (occ (vacIndex Q)) *
    (A (ket (occ (vacIndex Q)))).coeff (occ (vacIndex Q)) = vacuum A
  rw [occ_vac, ket_zero]
  simp [normFactor, vacuum]

theorem physical_alphabet (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) :
  (J : ℂ) • settingMatrix Q G J U .k0 = hMatrix Q G J U ∧
  (J : ℂ) • settingMatrix Q G J U .k1 =
    hMatrix Q G J U + (J : ℂ) • (annMatrix Q none + creMatrix Q none) ∧
  (J : ℂ) • settingMatrix Q G J U .k2 =
    hMatrix Q G J U + ((J : ℂ) * Complex.I) • (creMatrix Q none - annMatrix Q none) := by
  have hJc : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
  simp [settingMatrix, smul_add, smul_smul, hJc]

end AbPhLean.C143ActualFiniteFock
