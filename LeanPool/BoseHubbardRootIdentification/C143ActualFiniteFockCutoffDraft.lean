/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFiniteFock

/-!
Unit B only: actual bounded-support transport for the SAME physical alphabet
and the SAME accepted signed recipeWords.
There is no arbitrary-cutoff CCR, compression-product law, supplied transport
identity, dynamics/derivative assertion or norm bound.
-/

@[expose] public section

noncomputable section
namespace AbPhLean.C143ActualFiniteFockCutoff
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualRootProgram
open AbPhLean.C143ActualPermittedAdjointWords
open AbPhLean.C143ActualFiniteFock
open scoped BigOperators ComplexConjugate Matrix
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The cutoff occupation profiles form a finite subtype. -/
local instance (Q : ℕ) : Fintype (Occ V Q) := by
  classical
  change Fintype {m : Option V → Fin (Q + 1) // ∑ i : Option V, (m i).val ≤ Q}
  exact Subtype.fintype _

/-- The root annihilation matrix with columns above the root cutoff removed. -/
def readoutAnn (Q R : ℕ) : Mat V Q :=
  fun m n => if occ n none ≤ R then annMatrix Q none m n else 0

/-- The normalized real quadrature of the capped root annihilation matrix. -/
def qMatrix (Q R : ℕ) : Mat V Q :=
  ((2 : ℂ) * (Real.sqrt (R : ℝ) : ℂ))⁻¹ • (readoutAnn Q R + (readoutAnn Q R)ᴴ)

/-- The normalized imaginary quadrature of the capped root annihilation matrix. -/
def pMatrix (Q R : ℕ) : Mat V Q :=
  (Complex.I * ((2 : ℂ) * (Real.sqrt (R : ℝ) : ℂ))⁻¹) •
    ((readoutAnn Q R)ᴴ - readoutAnn Q R)

/-- The commutator of two cutoff occupation matrices. -/
def matComm {Q : ℕ} (A B : Mat V Q) : Mat V Q := A * B - B * A

/-- Evaluate an iterated matrix commutator on a seed observable. -/
def matrixWord {Q : ℕ} (K : Setting → Mat V Q) : Word → Mat V Q → Mat V Q
  | [], A => A
  | k :: w, A => matComm (K k) (matrixWord K w A)

/-- Sum the iterated matrix commutators weighted by the given word list. -/
def matrixWords {Q : ℕ} (K : Setting → Mat V Q) : WordList → Mat V Q → Mat V Q
  | [], _ => 0
  | (z, w) :: L, A => z • matrixWord K w A + matrixWords K L A

/- Finite-support bookkeeping only. No auxiliary scientific definition. -/

private theorem quanta_succ (m : Option V →₀ ℕ) (i : Option V) :
    quanta (m + Finsupp.single i 1) = quanta m + 1 := by
  classical
  simp [quanta, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem quanta_lower (m : Option V →₀ ℕ) (i : Option V) :
    quanta (m - Finsupp.single i 1) ≤ quanta m := by
  classical
  apply Finset.sum_le_sum
  intro j hj
  simp only [Finsupp.tsub_apply]
  exact Nat.sub_le _ _

private theorem coordinate_le_quanta (m : Option V →₀ ℕ) (i : Option V) :
    m i ≤ quanta m := by
  classical
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)

private theorem supported_zero (s : ℕ) : Supported s (0 : Poly V) := by
  intro m hm
  simp at hm

private theorem supported_mono (s t : ℕ) (hst : s ≤ t) (p : Poly V)
    (hp : Supported s p) : Supported t p := by
  intro m hm
  exact (hp m hm).trans hst

private theorem supported_monomial (s : ℕ) (m : Option V →₀ ℕ) (z : ℂ)
    (hm : quanta m ≤ s) : Supported s (MvPolynomial.monomial m z) := by
  classical
  intro n hn
  have hcoeff := MvPolynomial.mem_support_iff.mp hn
  have hmn : m = n := by
    by_contra h
    exact hcoeff (by simp [h])
  simpa only [← hmn] using hm

private theorem supported_add (s : ℕ) (p q : Poly V)
    (hp : Supported s p) (hq : Supported s q) : Supported s (p + q) := by
  classical
  intro m hm
  by_cases hpm : p.coeff m = 0
  · have hqm : q.coeff m ≠ 0 := by
      intro hzero
      exact (MvPolynomial.mem_support_iff.mp hm) (by simp [hpm, hzero])
    exact hq m (MvPolynomial.mem_support_iff.mpr hqm)
  · exact hp m (MvPolynomial.mem_support_iff.mpr hpm)

private theorem supported_smul (s : ℕ) (z : ℂ) (p : Poly V)
    (hp : Supported s p) : Supported s (z • p) := by
  classical
  intro m hm
  have hpm : p.coeff m ≠ 0 := by
    intro hzero
    exact (MvPolynomial.mem_support_iff.mp hm) (by simp [hzero])
  exact hp m (MvPolynomial.mem_support_iff.mpr hpm)

private theorem supported_sub (s : ℕ) (p q : Poly V)
    (hp : Supported s p) (hq : Supported s q) : Supported s (p - q) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    supported_add s p ((-1 : ℂ) • q) hp (supported_smul s (-1) q hq)

private theorem supported_sum {ι : Type*} (s : ℕ) (S : Finset ι) (p : ι → Poly V)
    (hp : ∀ i ∈ S, Supported s (p i)) : Supported s (∑ i ∈ S, p i) := by
  classical
  revert hp
  induction S using Finset.induction_on with
  | empty => intro _; simpa using supported_zero (V := V) s
  | @insert i S hi ih =>
    intro hp
    rw [Finset.sum_insert hi]
    exact supported_add s _ _ (hp i (Finset.mem_insert_self i S))
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem supported_map_from_monomials (A : Op V) (s t : ℕ)
    (p : Poly V) (hp : Supported s p)
    (hmono : ∀ (m : Option V →₀ ℕ) (z : ℂ), quanta m ≤ s →
      Supported t (A (MvPolynomial.monomial m z))) : Supported t (A p) := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  exact supported_sum t p.support _ fun m hm => hmono m (p.coeff m) (hp m hm)

theorem annihilate_supported (s : ℕ) (p : Poly V) (hp : Supported s p) (i : Option V) :
  Supported s (annihilate i p) := by
  apply supported_map_from_monomials (annihilate i) s s p hp
  intro m z hm
  rw [annihilate_monomial]
  exact supported_monomial s _ _ ((quanta_lower m i).trans hm)

theorem create_supported (s : ℕ) (p : Poly V) (hp : Supported s p) (i : Option V) :
  Supported (s + 1) (create i p) := by
  apply supported_map_from_monomials (create i) s (s + 1) p hp
  intro m z hm
  rw [create_monomial]
  apply supported_monomial
  rw [quanta_succ]
  exact Nat.add_le_add_right hm 1

private theorem hop_monomial_supported (s : ℕ) (m : Option V →₀ ℕ) (z : ℂ)
    (hm : quanta m ≤ s) (i j : Option V) :
    Supported s ((create i * annihilate j) (MvPolynomial.monomial m z)) := by
  classical
  change Supported s (create i (annihilate j (MvPolynomial.monomial m z)))
  rw [annihilate_monomial, create_monomial]
  by_cases hj : m j = 0
  · simpa [hj] using (supported_zero (V := V) s)
  · have hrestore := Finsupp.sub_add_single_one_cancel hj
    have hsum : quanta (m - Finsupp.single j 1) + 1 = quanta m := by
      rw [← quanta_succ _ j, hrestore]
    apply supported_monomial
    rw [quanta_succ, hsum]
    exact hm

private theorem kerr_monomial_supported (s : ℕ) (m : Option V →₀ ℕ) (z : ℂ)
    (hm : quanta m ≤ s) (i : Option V) :
    Supported s (((create i) ^ 2 * (annihilate i) ^ 2)
      (MvPolynomial.monomial m z)) := by
  classical
  change Supported s (create i (create i
    (annihilate i (annihilate i (MvPolynomial.monomial m z)))))
  rw [annihilate_monomial, annihilate_monomial, create_monomial, create_monomial]
  by_cases hfirst : m i = 0
  · simpa [hfirst] using (supported_zero (V := V) s)
  · by_cases hsecond : (m - Finsupp.single i 1 : Option V →₀ ℕ) i = 0
    · have hsecond_nat : m i - 1 = 0 := by
        simpa only [Finsupp.tsub_apply, Finsupp.single_eq_same] using hsecond
      simpa [hsecond_nat] using (supported_zero (V := V) s)
    · rw [Finsupp.sub_add_single_one_cancel hsecond,
        Finsupp.sub_add_single_one_cancel hfirst]
      exact supported_monomial s m _ hm

theorem hamiltonian_supported (s : ℕ) (p : Poly V) (hp : Supported s p)
    (G : SimpleGraph (Option V)) (J U : ℂ) :
  Supported s (hamiltonian G J U p) := by
  classical
  have hhop : Supported s (graphHopping G p) := by
    rw [graphHopping_eq_ordered_sum]
    simp only [LinearMap.sum_apply]
    apply supported_sum s Finset.univ
    intro i hi
    apply supported_sum s Finset.univ
    intro j hj
    by_cases hadj : G.Adj i j
    · simp only [ite_eq_left hadj]
      exact supported_map_from_monomials (create i * annihilate j) s s p hp
        (fun m z hm => hop_monomial_supported s m z hm i j)
    · simpa only [ite_eq_right hadj, LinearMap.zero_apply] using (supported_zero (V := V) s)
  have hkerr : Supported s ((graphKerr : Op V) p) := by
    rw [graphKerr_eq_site_sum]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    apply supported_smul s (1 / 2 : ℂ)
    apply supported_sum s Finset.univ
    intro i hi
    exact supported_map_from_monomials ((create i) ^ 2 * (annihilate i) ^ 2) s s p hp
      (fun m z hm => kerr_monomial_supported s m z hm i)
  change Supported s (J • graphHopping G p + U • (graphKerr : Op V) p)
  exact supported_add s _ _ (supported_smul s J _ hhop) (supported_smul s U _ hkerr)

theorem setting_supported (s : ℕ) (p : Poly V) (hp : Supported s p)
    (G : SimpleGraph (Option V)) (J U : ℂ) (k : Setting) :
  Supported (s + 1) (setting G J U k p) := by
  have hh := supported_mono s (s + 1) (by omega) _
    (supported_smul s J⁻¹ _ (hamiltonian_supported s p hp G J U))
  have ha := supported_mono s (s + 1) (by omega) _
    (annihilate_supported s p hp none)
  have hc := create_supported s p hp none
  cases k
  · exact hh
  · change Supported (s + 1) (J⁻¹ • hamiltonian G J U p + (a p + c p))
    exact supported_add (s + 1) _ _ hh (supported_add (s + 1) _ _ ha hc)
  · change Supported (s + 1)
      (J⁻¹ • hamiltonian G J U p + Complex.I • (c p - a p))
    exact supported_add (s + 1) _ _ hh
      (supported_smul (s + 1) Complex.I _ (supported_sub (s + 1) _ _ hc ha))

theorem matrix_action (Q : ℕ) (A : Op V) (p : Poly V) (hp : Supported Q p) :
  matrixQ Q A *ᵥ encodeQ Q p = encodeQ Q (A p) := by
  classical
  calc
    matrixQ Q A *ᵥ encodeQ Q p = encodeQ Q (A (decodeQ Q (encodeQ Q p))) := by
      funext m
      rw [Matrix.mulVec_apply_eq_sum]
      change
        (∑ n : Occ V Q,
          (normFactor (occ m) * (A (ket (occ n))).coeff (occ m)) *
            (normFactor (occ n) * p.coeff (occ n))) =
        normFactor (occ m) *
          (A (∑ n : Occ V Q,
            (normFactor (occ n) * p.coeff (occ n)) • ket (occ n))).coeff (occ m)
      rw [map_sum, MvPolynomial.coeff_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [LinearMap.map_smul, MvPolynomial.coeff_smul]
      change _ = normFactor (occ m) *
        ((normFactor (occ n) * p.coeff (occ n)) * (A (ket (occ n))).coeff (occ m))
      ring
    _ = encodeQ Q (A p) := congrArg (fun q : Poly V => encodeQ Q (A q))
      (decode_encode Q p hp)

theorem readout_hermitian (Q R : ℕ) :
  (qMatrix (V := V) Q R).IsHermitian ∧ (pMatrix (V := V) Q R).IsHermitian := by
  constructor
  · unfold Matrix.IsHermitian
    ext m n
    simp [qMatrix, Matrix.conjTranspose_apply, add_comm]
    ring
  · unfold Matrix.IsHermitian
    ext m n
    simp [pMatrix, Matrix.conjTranspose_apply]
    ring

theorem readout_reconstruct (Q R : ℕ) (hR : 0 < R) :
  (Real.sqrt (R : ℝ) : ℂ) • (qMatrix (V := V) Q R + Complex.I • pMatrix Q R) =
    readoutAnn Q R := by
  have hsqrt : (Real.sqrt (R : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_ne_zero (Nat.cast_nonneg R)).mpr (by exact_mod_cast hR.ne')
  ext m n
  change (Real.sqrt (R : ℝ) : ℂ) *
    ((((2 : ℂ) * (Real.sqrt (R : ℝ) : ℂ))⁻¹) *
        (readoutAnn Q R m n + conj (readoutAnn Q R n m)) +
      Complex.I * ((Complex.I * ((2 : ℂ) * (Real.sqrt (R : ℝ) : ℂ))⁻¹) *
        (conj (readoutAnn Q R n m) - readoutAnn Q R m n))) = readoutAnn Q R m n
  field_simp [hsqrt]
  simp
  ring

private theorem encode_sub (Q : ℕ) (p q : Poly V) :
    encodeQ Q (p - q) = encodeQ Q p - encodeQ Q q := by
  funext n
  change normFactor (occ n) * (p - q).coeff (occ n) =
    normFactor (occ n) * p.coeff (occ n) - normFactor (occ n) * q.coeff (occ n)
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub]

/- The paired seed calculation is an entrywise finite sum, including R=0
   as a definition; its safe action hypotheses imply s+1≤R. The adjoint uses
   the OUTPUT root occupation bound. It does not assume a readout intertwiner. -/
private theorem readout_action_pair (Q R s : ℕ) (p : Poly V)
    (hp : Supported s p) (hQ : s + 1 ≤ Q) (hR : s + 1 ≤ R) :
    readoutAnn Q R *ᵥ encodeQ Q p = encodeQ Q ((a : Op V) p) ∧
    (readoutAnn Q R)ᴴ *ᵥ encodeQ Q p = encodeQ Q ((c : Op V) p) := by
  classical
  have hpQ : Supported Q p := supported_mono s Q (by omega) p hp
  constructor
  · calc
      readoutAnn Q R *ᵥ encodeQ Q p = annMatrix Q none *ᵥ encodeQ Q p := by
        funext m
        rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hz : p.coeff (occ n) = 0
        · simp [encodeQ, hz]
        · have hroot : occ n none ≤ R :=
            ((coordinate_le_quanta (occ n) none).trans
              (hp (occ n) (MvPolynomial.mem_support_iff.mpr hz))).trans (by omega)
          simp only [readoutAnn, ite_eq_left hroot]
      _ = encodeQ Q ((a : Op V) p) := by
        rw [← matrix_annihilate]
        exact matrix_action Q (annihilate none) p hpQ
  · calc
      (readoutAnn Q R)ᴴ *ᵥ encodeQ Q p = creMatrix Q none *ᵥ encodeQ Q p := by
        funext m
        rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hz : p.coeff (occ n) = 0
        · simp [encodeQ, hz]
        · have hnroot : occ n none ≤ s :=
            (coordinate_le_quanta (occ n) none).trans
              (hp (occ n) (MvPolynomial.mem_support_iff.mpr hz))
          by_cases hmroot : occ m none ≤ R
          · change conj (if occ m none ≤ R then annMatrix Q none n m else 0) *
                encodeQ Q p n = conj (annMatrix Q none n m) * encodeQ Q p n
            rw [ite_eq_left hmroot]
          · have hno : occ m ≠ occ n + Finsupp.single none 1 := by
              intro heq
              have hcoord := congrArg (fun t : Option V →₀ ℕ => t none) heq
              simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hcoord
              omega
            change conj (if occ m none ≤ R then annMatrix Q none n m else 0) *
                encodeQ Q p n = conj (annMatrix Q none n m) * encodeQ Q p n
            simp [hmroot, annMatrix, hno]
      _ = encodeQ Q ((c : Op V) p) := by
        rw [← matrix_create]
        exact matrix_action Q (create none) p hpQ

/- Actual support of both seeds at every tail. The second commutator term
   consumes a setting first, so its input budget is s+1. -/
private theorem word_supported_pair (G : SimpleGraph (Option V)) (J U : ℂ)
    (w : Word) : ∀ (s : ℕ) (p : Poly V), Supported s p →
      Supported (s + w.length + 1) (wordAction (setting G J U) w (a : Op V) p) ∧
      Supported (s + w.length + 1) (wordAction (setting G J U) w (c : Op V) p) := by
  induction w with
  | nil =>
    intro s p hp
    constructor
    · change Supported (s + 1) (annihilate none p)
      exact supported_mono s (s + 1) (by omega) _
        (annihilate_supported s p hp none)
    · change Supported (s + 1) (create none p)
      exact create_supported s p hp none
  | cons k w ih =>
    intro s p hp
    have htail := ih s p hp
    have hkp := setting_supported s p hp G J U k
    have htailkp := ih (s + 1) (setting G J U k p) hkp
    have hlefta := setting_supported (s + w.length + 1) _ htail.1 G J U k
    have hleftc := setting_supported (s + w.length + 1) _ htail.2 G J U k
    constructor
    · change Supported (s + (k :: w).length + 1)
        (setting G J U k (wordAction (setting G J U) w (a : Op V) p) -
          wordAction (setting G J U) w (a : Op V) (setting G J U k p))
      exact supported_sub _ _ _
        (supported_mono _ _ (by simp only [List.length_cons]; omega) _ hlefta)
        (supported_mono _ _ (by simp only [List.length_cons]; omega) _ htailkp.1)
    · change Supported (s + (k :: w).length + 1)
        (setting G J U k (wordAction (setting G J U) w (c : Op V) p) -
          wordAction (setting G J U) w (c : Op V) (setting G J U k p))
      exact supported_sub _ _ _
        (supported_mono _ _ (by simp only [List.length_cons]; omega) _ hleftc)
        (supported_mono _ _ (by simp only [List.length_cons]; omega) _ htailkp.2)

/- A single paired finite-sum/support induction for both actual ladders.
   Every premise is a numerical support bound or the actual polynomial hp.
   No desired transport equation is an assumption. -/
private theorem word_cutoff_pair (Q R : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) : ∀ (s : ℕ) (p : Poly V),
      s + w.length + 1 ≤ Q → s + w.length + 1 ≤ R → Supported s p →
      (matrixWord (settingMatrix Q G J U) w (readoutAnn Q R) *ᵥ encodeQ Q p =
        encodeQ Q (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V) p)) ∧
      (matrixWord (settingMatrix Q G J U) w ((readoutAnn Q R)ᴴ) *ᵥ encodeQ Q p =
        encodeQ Q (wordAction (setting G (J : ℂ) (U : ℂ)) w (c : Op V) p)) := by
  induction w with
  | nil =>
    intro s p hQ hR hp
    exact readout_action_pair Q R s p hp (by simpa using hQ) (by simpa using hR)
  | cons k w ih =>
    intro s p hQ hR hp
    have htailQ : s + w.length + 1 ≤ Q := by
      simp only [List.length_cons] at hQ
      omega
    have htailR : s + w.length + 1 ≤ R := by
      simp only [List.length_cons] at hR
      omega
    have hnextQ : (s + 1) + w.length + 1 ≤ Q := by
      simp only [List.length_cons] at hQ
      omega
    have hnextR : (s + 1) + w.length + 1 ≤ R := by
      simp only [List.length_cons] at hR
      omega
    have hpQ := supported_mono s Q (by omega) p hp
    have hkp := setting_supported s p hp G (J : ℂ) (U : ℂ) k
    have htail := ih s p htailQ htailR hp
    have htailkp := ih (s + 1) (setting G (J : ℂ) (U : ℂ) k p) hnextQ hnextR hkp
    have hsup := word_supported_pair G (J : ℂ) (U : ℂ) w s p hp
    have hKa : settingMatrix Q G J U k *ᵥ encodeQ Q
        (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V) p) =
        encodeQ Q (setting G (J : ℂ) (U : ℂ) k
          (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V) p)) := by
      rw [← matrix_setting]
      exact matrix_action Q _ _ (supported_mono _ Q htailQ _ hsup.1)
    have hKc : settingMatrix Q G J U k *ᵥ encodeQ Q
        (wordAction (setting G (J : ℂ) (U : ℂ)) w (c : Op V) p) =
        encodeQ Q (setting G (J : ℂ) (U : ℂ) k
          (wordAction (setting G (J : ℂ) (U : ℂ)) w (c : Op V) p)) := by
      rw [← matrix_setting]
      exact matrix_action Q _ _ (supported_mono _ Q htailQ _ hsup.2)
    have hKp : settingMatrix Q G J U k *ᵥ encodeQ Q p =
        encodeQ Q (setting G (J : ℂ) (U : ℂ) k p) := by
      rw [← matrix_setting]
      exact matrix_action Q _ _ hpQ
    constructor
    · change
        (settingMatrix Q G J U k * matrixWord (settingMatrix Q G J U) w (readoutAnn Q R) -
          matrixWord (settingMatrix Q G J U) w (readoutAnn Q R) *
            settingMatrix Q G J U k) *ᵥ encodeQ Q p =
        encodeQ Q (setting G (J : ℂ) (U : ℂ) k
          (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V) p) -
            wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V)
              (setting G (J : ℂ) (U : ℂ) k p))
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        htail.1, hKp, hKa, htailkp.1, encode_sub]
    · change
        (settingMatrix Q G J U k * matrixWord (settingMatrix Q G J U) w ((readoutAnn Q R)ᴴ) -
          matrixWord (settingMatrix Q G J U) w ((readoutAnn Q R)ᴴ) *
            settingMatrix Q G J U k) *ᵥ encodeQ Q p =
        encodeQ Q (setting G (J : ℂ) (U : ℂ) k
          (wordAction (setting G (J : ℂ) (U : ℂ)) w (c : Op V) p) -
            wordAction (setting G (J : ℂ) (U : ℂ)) w (c : Op V)
              (setting G (J : ℂ) (U : ℂ) k p))
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        htail.2, hKp, hKc, htailkp.2, encode_sub]

theorem word_cutoff_ann (Q R s : ℕ) (w : Word)
    (hQ : s + w.length + 1 ≤ Q) (hR : s + w.length + 1 ≤ R)
    (G : SimpleGraph (Option V)) (J U : ℝ) (p : Poly V) (hp : Supported s p) :
  matrixWord (settingMatrix Q G J U) w (readoutAnn Q R) *ᵥ encodeQ Q p =
    encodeQ Q (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V) p) :=
  (word_cutoff_pair Q R G J U w s p hQ hR hp).1

theorem word_cutoff_cre (Q R s : ℕ) (w : Word)
    (hQ : s + w.length + 1 ≤ Q) (hR : s + w.length + 1 ≤ R)
    (G : SimpleGraph (Option V)) (J U : ℝ) (p : Poly V) (hp : Supported s p) :
  matrixWord (settingMatrix Q G J U) w ((readoutAnn Q R)ᴴ) *ᵥ encodeQ Q p =
    encodeQ Q (wordAction (setting G (J : ℂ) (U : ℂ)) w (c : Op V) p) :=
  (word_cutoff_pair Q R G J U w s p hQ hR hp).2

private theorem occ_vac (Q : ℕ) : occ (vacIndex (V := V) Q) = 0 := by
  ext i
  rfl

private theorem one_supported : Supported 0 (1 : Poly V) := by
  simpa using supported_monomial (V := V) 0 0 1 (by simp [quanta])

private theorem vacuum_action_entry (Q : ℕ) (A : Mat V Q) :
    (A *ᵥ encodeQ Q (1 : Poly V)) (vacIndex Q) = vacEntry Q A := by
  classical
  have hv : encodeQ Q (1 : Poly V) =
      (fun n : Occ V Q => if n = vacIndex Q then 1 else 0) := by
    funext n
    by_cases hn : n = vacIndex Q
    · subst n
      simp [encodeQ, occ_vac, normFactor]
    · have hocc : occ n ≠ 0 := by
        intro hz
        apply hn
        apply occ_injective Q
        rw [hz, occ_vac]
      simp [encodeQ, MvPolynomial.coeff_one, Ne.symm hocc, hn]
  rw [hv, Matrix.mulVec_apply_eq_sum]
  simp [vacEntry]

theorem word_vacuum_ann (Q R : ℕ) (w : Word)
    (hQ : w.length + 1 ≤ Q) (hR : w.length + 1 ≤ R)
    (G : SimpleGraph (Option V)) (J U : ℝ) :
  vacEntry Q (matrixWord (settingMatrix Q G J U) w (readoutAnn Q R)) =
    vacuum (wordAction (setting G (J : ℂ) (U : ℂ)) w (a : Op V)) := by
  have h := word_cutoff_ann Q R 0 w (by simpa using hQ) (by simpa using hR)
    G J U 1 one_supported
  have hv := congrFun h (vacIndex Q)
  rw [vacuum_action_entry] at hv
  simpa [encodeQ, occ_vac, normFactor, vacuum] using hv

theorem word_vacuum_cre (Q R : ℕ) (w : Word)
    (hQ : w.length + 1 ≤ Q) (hR : w.length + 1 ≤ R)
    (G : SimpleGraph (Option V)) (J U : ℝ) :
  vacEntry Q (matrixWord (settingMatrix Q G J U) w ((readoutAnn Q R)ᴴ)) =
    vacuum (wordAction (setting G (J : ℂ) (U : ℂ)) w (c : Op V)) := by
  have h := word_cutoff_cre Q R 0 w (by simpa using hQ) (by simpa using hR)
    G J U 1 one_supported
  have hv := congrFun h (vacIndex Q)
  rw [vacuum_action_entry] at hv
  simpa [encodeQ, occ_vac, normFactor, vacuum] using hv

theorem recipe_cutoff (Q R : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) (P : Recipe)
    (hQ : aDegree P + 10 ≤ Q) (hR : aDegree P + 10 ≤ R) :
  vacEntry Q (matrixWords (settingMatrix Q G J U)
    (recipeWords (J : ℂ) (U : ℂ) P) (readoutAnn Q R)) =
    -vacuum (Recipe.eval G (J : ℂ) (U : ℂ) P) := by
  have hlist : ∀ L : WordList,
      (∀ t ∈ L, t.2.length + 1 ≤ Q) → (∀ t ∈ L, t.2.length + 1 ≤ R) →
      vacEntry Q (matrixWords (settingMatrix Q G J U) L (readoutAnn Q R)) =
        vacuum (evalWords (setting G (J : ℂ) (U : ℂ)) L (a : Op V)) := by
    intro L
    induction L with
    | nil => intro _ _; simp [matrixWords, evalWords, vacEntry, vacuum]
    | cons t L ih =>
      rcases t with ⟨z, w⟩
      intro hLQ hLR
      have hwQ := hLQ (z, w) List.mem_cons_self
      have hwR := hLR (z, w) List.mem_cons_self
      have ht := ih (fun t ht => hLQ t (List.mem_cons_of_mem _ ht))
        (fun t ht => hLR t (List.mem_cons_of_mem _ ht))
      change z * vacEntry Q (matrixWord (settingMatrix Q G J U) w (readoutAnn Q R)) +
        vacEntry Q (matrixWords (settingMatrix Q G J U) L (readoutAnn Q R)) = _
      rw [word_vacuum_ann Q R w hwQ hwR G J U, ht]
      simp [evalWords, vacuum]
  have hbound := recipeWords_length (J : ℂ) (U : ℂ) P
  have hcut := hlist (recipeWords (J : ℂ) (U : ℂ) P)
    (fun t ht => by have hb := hbound t ht; omega)
    (fun t ht => by have hb := hbound t ht; omega)
  rw [hcut, recipeWords_action G (J : ℂ) (U : ℂ)
    (Complex.ofReal_ne_zero.mpr hJ) (Complex.ofReal_ne_zero.mpr hU) P]
  simp [vacuum]

end AbPhLean.C143ActualFiniteFockCutoff
