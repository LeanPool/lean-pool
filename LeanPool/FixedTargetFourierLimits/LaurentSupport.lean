/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleCH
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Tactic

/-! Laurent Support for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Matrix Polynomial
open scoped LaurentPolynomial Pointwise Ring

namespace C153.LaurentSupport

local notation "LP" => LaurentPolynomial ℂ

/-- Every nonzero Laurent monomial lies in the prescribed spatial band. -/
def InBand (d : ℕ) (p : LP) : Prop :=
  ∀ r ∈ p.coeff.support, -(d : ℤ) ≤ r ∧ r ≤ (d : ℤ)

private theorem inBand_zero (d : ℕ) : InBand d (0 : LP) := by
  simp [InBand]

private theorem inBand_add (d : ℕ) {p q : LP}
    (hp : InBand d p) (hq : InBand d q) : InBand d (p + q) := by
  intro r hr
  have hs : r ∈ p.coeff.support ∪ q.coeff.support := Finsupp.support_add hr
  rcases Finset.mem_union.mp hs with h | h
  · exact hp r h
  · exact hq r h

private theorem inBand_mul (d e : ℕ) {p q : LP}
    (hp : InBand d p) (hq : InBand e q) : InBand (d + e) (p * q) := by
  intro r hr
  have hs : r ∈ p.coeff.support + q.coeff.support :=
    AddMonoidAlgebra.support_coeff_mul_subset p q hr
  rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, hab⟩
  obtain ⟨ha1, ha2⟩ := hp a ha
  obtain ⟨hb1, hb2⟩ := hq b hb
  subst r
  constructor <;> omega

private theorem inBand_one : InBand 0 (1 : LP) := by
  simp [InBand]

private theorem inBand_neg (d : ℕ) {p : LP} (hp : InBand d p) : InBand d (-p) := by
  intro r hr
  exact hp r (by simpa using hr)

private theorem inBand_sub (d : ℕ) {p q : LP}
    (hp : InBand d p) (hq : InBand d q) : InBand d (p - q) := by
  simpa [sub_eq_add_neg] using inBand_add d hp (inBand_neg d hq)

private theorem inBand_C (c : ℂ) : InBand 0 (LaurentPolynomial.C c) := by
  intro r hr
  have hs : r = 0 := by
    by_contra h
    have hc : (LaurentPolynomial.C c).coeff r = 0 := by simp [LaurentPolynomial.C_apply, h]
    exact (Finsupp.mem_support_iff.mp hr) hc
  subst r
  simp

private theorem inBand_monomial (d : ℕ) (r : ℤ) (hr : -(d : ℤ) ≤ r ∧ r ≤ (d : ℤ))
    (c : ℂ) : InBand d (LaurentPolynomial.C c * LaurentPolynomial.T r) := by
  intro t ht
  have hs : t ∈ ({r} : Finset ℤ) := LaurentPolynomial.support_C_mul_T c r ht
  have : t = r := by simpa using hs
  subst t
  exact hr

private theorem inBand_prod {ι : Type*}
    (s : Finset ι) (f : ι → LP) (d : ℕ)
    (hf : ∀ i ∈ s, InBand d (f i)) :
    InBand (s.card * d) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inBand_one
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, InBand d (f j) := by
      intro j hj
      exact hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul,
      add_comm, add_left_comm, add_assoc] using
      (inBand_mul d (s.card * d) hfi (ih hfs))

private theorem inBand_sum {ι : Type*}
    (s : Finset ι) (f : ι → LP) (d : ℕ)
    (hf : ∀ i ∈ s, InBand d (f i)) :
    InBand d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inBand_zero d
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, InBand d (f j) := by
      intro j hj
      exact hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using inBand_add d hfi (ih hfs)

private theorem inBand_mono {d e : ℕ} (hde : d ≤ e) {p : LP}
    (hp : InBand d p) : InBand e p := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := hp r hr
  constructor <;> omega

private theorem inBand_det {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι LP) (d : ℕ)
    (hA : ∀ a b, InBand d (A a b)) :
    InBand (Fintype.card ι * d) A.det := by
  rw [Matrix.det_apply']
  apply inBand_sum
  intro σ hσ
  have hprod : InBand (Fintype.card ι * d) (∏ i : ι, A (σ i) i) := by
    simpa using inBand_prod Finset.univ (fun i : ι => A (σ i) i) d
      (by intro i hi; exact hA (σ i) i)
  have hc : InBand 0 ((Equiv.Perm.sign σ : ℤ) : LP) := by
    change InBand 0 (LaurentPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ))
    exact inBand_C _
  have hm := inBand_mul 0 (Fintype.card ι * d) hc hprod
  simpa using hm

/-- A spatial-band bound for the coefficients of a characteristic polynomial.
The coefficient of u^(q-k) uses at most k matrix entries. -/
theorem charpoly_coeff_band {q : ℕ} (M : Matrix (Fin q) (Fin q) LP)
    (d k : ℕ) (hk : k ≤ q)
    (hM : ∀ a b, InBand d (M a b)) :
    InBand (k * d) (M.charpoly.coeff (q - k)) := by
  have hformula : M.charpoly.coeff (q - k) =
      (-1) ^ k * ∑ s ∈ Finset.univ.powersetCard k,
        (M.submatrix (Subtype.val : s → Fin q) (Subtype.val : s → Fin q)).det := by
    simpa using Matrix.charpoly_coeff_eq_sum_minors M k (by simpa using hk)
  rw [hformula]
  have hsum : InBand (k * d)
      (∑ s ∈ Finset.univ.powersetCard k,
        (M.submatrix (Subtype.val : s → Fin q) (Subtype.val : s → Fin q)).det) := by
    apply inBand_sum
    intro s hs
    have hcard : Fintype.card s = k := by
      simpa using (Finset.mem_powersetCard.mp hs).2
    have hdet := inBand_det
      (M.submatrix (Subtype.val : s → Fin q) (Subtype.val : s → Fin q)) d
      (by intro a b; exact hM a b)
    simpa [hcard] using hdet
  have hsign : InBand 0 ((-1 : LP) ^ k) := by
    have : InBand 0 (LaurentPolynomial.C ((-1 : ℂ) ^ k)) := inBand_C _
    simpa using this
  have hmul := inBand_mul 0 (k * d) hsign hsum
  simpa using hmul

/-- The same marked generator, now over Laurent polynomials. -/
def laurentTilted {q R : ℕ} (m : C153.FiniteSampleCH.Model q R) :
    Matrix (Fin q) (Fin q) LP :=
  fun a b =>
    (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      LaurentPolynomial.C (m.rates a b r : ℂ) * LaurentPolynomial.T r) -
      if a = b then LaurentPolynomial.C (m.exitRate b : ℂ) else 0

theorem laurentTilted_band {q R : ℕ}
    (m : C153.FiniteSampleCH.Model q R) (a b : Fin q) :
    InBand R ((laurentTilted m) a b) := by
  unfold laurentTilted
  have hsum : InBand R
      (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        LaurentPolynomial.C (m.rates a b r : ℂ) * LaurentPolynomial.T r) := by
    apply inBand_sum
    intro r hr
    exact inBand_monomial R r (Finset.mem_Icc.mp hr) _
  have hconst : InBand R
      (if a = b then LaurentPolynomial.C (m.exitRate b : ℂ) else 0) := by
    split_ifs
    · exact inBand_mono (Nat.zero_le R) (inBand_C _)
    · exact inBand_zero R
  exact inBand_sub R hsum hconst

/-- The generator characteristic coefficient of u^(q-k) uses only exponents
from -R*k through R*k, including self events and the diagonal exit term. -/
theorem generator_charpoly_coeff_band {q R : ℕ}
    (m : C153.FiniteSampleCH.Model q R) (k : ℕ) (hk : k ≤ q) :
    InBand (k * R) ((laurentTilted m).charpoly.coeff (q - k)) :=
  charpoly_coeff_band (laurentTilted m) R k hk (laurentTilted_band m)

/-- Evaluating the Laurent generator at a nonzero Fourier parameter recovers
the literal physical marked generator. -/
theorem laurentTilted_eval {q R : ℕ}
    (m : C153.FiniteSampleCH.Model q R) (x : ℂˣ) (a b : Fin q) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) x (laurentTilted m a b) =
      m.tilted (x : ℂ) a b := by
  simp [laurentTilted, C153.FiniteSampleCH.Model.tilted,
    LaurentPolynomial.eval₂_C_mul_T]
  split_ifs <;> simp

/-- The bounded Laurent coefficients specialize to the actual generator
characteristic polynomial at any nonzero Fourier parameter. -/
theorem generator_charpoly_coeff_eval {q R : ℕ}
    (m : C153.FiniteSampleCH.Model q R) (x : ℂˣ) (s : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) x
      ((laurentTilted m).charpoly.coeff s) =
      (m.tilted (x : ℂ)).charpoly.coeff s := by
  let φ := LaurentPolynomial.eval₂ (RingHom.id ℂ) x
  have hM : (laurentTilted m).map φ = m.tilted (x : ℂ) := by
    ext a b
    exact laurentTilted_eval m x a b
  rw [← hM, Matrix.charpoly_map]
  simp [φ]

theorem generator_charpoly_coeff_band_at {q R : ℕ}
    (m : C153.FiniteSampleCH.Model q R) (s : ℕ) (hs : s ≤ q) :
    InBand ((q - s) * R) ((laurentTilted m).charpoly.coeff s) := by
  have h := generator_charpoly_coeff_band m (q - s) (Nat.sub_le q s)
  simpa [Nat.sub_sub_self hs] using h

/-- The bounded coefficient is an explicit finite Laurent vector. -/
theorem inBand_reconstruct {d : ℕ} {p : LP} (hp : InBand d p) :
    p = ∑ r ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      LaurentPolynomial.C (p.coeff r) * LaurentPolynomial.T r := by
  let s := Finset.Icc (-(d : ℤ)) (d : ℤ)
  have hs : p.coeff = Finsupp.indicator s (fun r _ => p.coeff r) := by
    ext t
    by_cases ht : t ∈ s
    · simp [Finsupp.indicator_apply, ht]
    · have hz : p.coeff t = 0 := by
        by_contra hn
        have hh : t ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hn
        exact ht (Finset.mem_Icc.mpr (hp t hh))
      simp [Finsupp.indicator_apply, ht, hz]
  apply LaurentPolynomial.ext
  intro t
  conv_lhs => rw [hs, Finsupp.indicator_eq_sum_single]
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  simp [s]

/-- Explicit finite coefficient coordinates with the exact source band
`-R(q-s) ≤ r ≤ R(q-s)`. No normalization or subsequence is asserted. -/
theorem generator_charpoly_finite_laurent {q R : ℕ}
    (m : C153.FiniteSampleCH.Model q R) (s : ℕ) (hs : s ≤ q) :
    (laurentTilted m).charpoly.coeff s =
      ∑ r ∈ Finset.Icc (-(((q - s) * R : ℕ) : ℤ)) (((q - s) * R : ℕ) : ℤ),
        LaurentPolynomial.C (((laurentTilted m).charpoly.coeff s).coeff r) *
          LaurentPolynomial.T r :=
  inBand_reconstruct (generator_charpoly_coeff_band_at m s hs)

/-- The unnormalized generator polynomial is monic and hence nonzero,
before the sequence-dependent coefficient normalization. -/
theorem generator_charpoly_leading_one {q R : ℕ}
    (m : C153.FiniteSampleCH.Model q R) :
    (laurentTilted m).charpoly.coeff q = 1 := by
  simpa using (Matrix.charpoly_monic (laurentTilted m)).coeff_natDegree

end C153.LaurentSupport
