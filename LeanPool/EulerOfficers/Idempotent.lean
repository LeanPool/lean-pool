/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.EulerOfficers.FiniteField
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Existence of `k` orthogonal Latin squares, and idempotent families

`ExistsMols k n` says that there are `k` mutually orthogonal Latin squares of order `n`. MacNeish's
product construction carries it from two orders to their product; a family can be made idempotent at
the cost of one square.

Adapted from `PaperLib/Combinatorics/LatinSquare/IdempotentMols.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

public section

namespace EulerOfficers

namespace LatinSquare

section Transport

variable {ι ι' α β : Type*}

/-- Transporting by `e` and then `e.symm` recovers `L`. -/
@[simp]
lemma congr_symm_congr (L : LatinSquare α) (e : α ≃ β) :
    (L.congr e).congr e.symm = L := by
  ext x y
  simp

/-- Carrier and index transport preserve and reflect mutual orthogonality. -/
theorem areMutuallyOrthogonal_congr_iff (eι : ι ≃ ι') (eα : α ≃ β)
    {L : ι → LatinSquare α} :
    AreMutuallyOrthogonal (fun j ↦ (L (eι.symm j)).congr eα) ↔ AreMutuallyOrthogonal L :=
  ⟨fun h ↦ by
      simpa only [Equiv.symm_apply_apply, congr_symm_congr] using
        AreMutuallyOrthogonal.congr h eι eα.symm,
    fun h ↦ AreMutuallyOrthogonal.congr h eι.symm eα⟩

end Transport

section Idempotent

variable {α β : Type*}

/-- A Latin square `L` is idempotent when every diagonal entry satisfies `L x x = x`. -/
@[expose] def IsIdempotent (L : LatinSquare α) : Prop :=
  ∀ x : α, L x x = x

/-- Transporting an idempotent Latin square along `e : α ≃ β` preserves idempotence. -/
theorem IsIdempotent.congr {L : LatinSquare α} (h : L.IsIdempotent) (e : α ≃ β) :
    (L.congr e).IsIdempotent :=
  fun y ↦ by rw [congr_apply, h (e.symm y), e.apply_symm_apply]

end Idempotent

section ExistencePredicates

/-- Existence of `r` mutually orthogonal Latin squares of order `n`. -/
@[expose] def ExistsMols (r n : ℕ) : Prop :=
  ∃ L : Fin r → LatinSquare (Fin n), AreMutuallyOrthogonal L

/-- Characterization of `ExistsMols r n` as existence of a `Fin r`-indexed MOLS family on
`Fin n`. -/
@[simp, grind =]
lemma existsMols_iff {r n : ℕ} :
    ExistsMols r n ↔ ∃ L : Fin r → LatinSquare (Fin n), AreMutuallyOrthogonal L :=
  Iff.rfl

/-- Existence of `r` mutually orthogonal idempotent Latin squares of order `n`. -/
@[expose] def ExistsIdempotentMols (r n : ℕ) : Prop :=
  ∃ L : Fin r → LatinSquare (Fin n), AreMutuallyOrthogonal L ∧ ∀ i, (L i).IsIdempotent

/-- Equivalence transport for `ExistsMols`: existence of an `ι`-indexed MOLS family on `α` is
equivalent to `ExistsMols r n` whenever `ι ≃ Fin r` and `α ≃ Fin n`. -/
theorem existsMols_iff_of_equiv {ι α : Type*} {r n : ℕ} (eι : ι ≃ Fin r) (eα : α ≃ Fin n) :
    (∃ L : ι → LatinSquare α, AreMutuallyOrthogonal L) ↔ ExistsMols r n := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨fun j ↦ (L (eι.symm j)).congr eα, ?_⟩,
      fun ⟨L, hL⟩ ↦ ⟨fun i ↦ (L (eι i)).congr eα.symm, ?_⟩⟩
  · exact (areMutuallyOrthogonal_congr_iff eι eα).mpr hL
  · exact (areMutuallyOrthogonal_congr_iff eι.symm eα.symm).mpr hL

/-- Equivalence transport for `ExistsIdempotentMols`. -/
theorem existsIdempotentMols_iff_of_equiv {ι α : Type*} {r n : ℕ}
    (eι : ι ≃ Fin r) (eα : α ≃ Fin n) :
    (∃ L : ι → LatinSquare α, AreMutuallyOrthogonal L ∧ ∀ i, (L i).IsIdempotent) ↔
      ExistsIdempotentMols r n := by
  refine ⟨fun ⟨L, hL, hI⟩ ↦ ⟨fun j ↦ (L (eι.symm j)).congr eα,
        (areMutuallyOrthogonal_congr_iff eι eα).mpr hL,
        fun j ↦ (hI (eι.symm j)).congr eα⟩,
      fun ⟨L, hL, hI⟩ ↦ ⟨fun i ↦ (L (eι i)).congr eα.symm,
        (areMutuallyOrthogonal_congr_iff eι.symm eα.symm).mpr hL,
        fun i ↦ (hI (eι i)).congr eα.symm⟩⟩

/-- Cardinality transport for `ExistsMols` across finite types of cardinalities `r` and `n`. -/
theorem existsMols_iff_of_card {ι α : Type*} [Fintype ι] [Fintype α] {r n : ℕ}
    (hι : Fintype.card ι = r) (hα : Fintype.card α = n) :
    (∃ L : ι → LatinSquare α, AreMutuallyOrthogonal L) ↔ ExistsMols r n :=
  existsMols_iff_of_equiv (Fintype.equivFinOfCardEq hι) (Fintype.equivFinOfCardEq hα)

/-- Idempotent MOLS are in particular MOLS. -/
theorem ExistsIdempotentMols.existsMols {r n : ℕ} (h : ExistsIdempotentMols r n) :
    ExistsMols r n :=
  let ⟨L, hL, _⟩ := h
  ⟨L, hL⟩

/-- Monotonicity of `ExistsMols` in the number of squares `r`. -/
theorem ExistsMols.mono {r₁ r₂ n : ℕ} (hle : r₁ ≤ r₂) (h : ExistsMols r₂ n) :
    ExistsMols r₁ n := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun i ↦ L (Fin.castLE hle i), fun i j hij ↦ hL ?_⟩
  exact Fin.castLE_injective hle |>.ne hij

/-- Any number `r` of idempotent MOLS exist for the empty order `0`. -/
theorem existsIdempotentMols_zero_right (r : ℕ) : ExistsIdempotentMols r 0 := by
  refine ⟨fun _ ↦ ⟨fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun y ↦ Fin.elim0 y⟩,
    fun _ _ _ ↦ ?_, fun _ x ↦ Fin.elim0 x⟩
  exact ⟨fun p ↦ Fin.elim0 p.1, fun q ↦ Fin.elim0 q.1⟩

/-- Any number `r` of MOLS exist for the empty order `0`. -/
theorem existsMols_zero_right (r : ℕ) : ExistsMols r 0 :=
  (existsIdempotentMols_zero_right r).existsMols

/-- Any number `r` of idempotent MOLS exist for order `1`. -/
theorem existsIdempotentMols_one_right (r : ℕ) : ExistsIdempotentMols r 1 := by
  let L₁ : LatinSquare (Fin 1) :=
    ⟨fun _ _ ↦ 0, fun _ ↦ Function.bijective_of_subsingleton _,
      fun _ ↦ Function.bijective_of_subsingleton _⟩
  exact ⟨fun _ ↦ L₁, fun _ _ _ ↦ Function.bijective_of_subsingleton _,
    fun _ x ↦ Subsingleton.elim 0 x⟩

/-- Any number `r` of MOLS exist for order `1`. -/
theorem existsMols_one_right (r : ℕ) : ExistsMols r 1 :=
  (existsIdempotentMols_one_right r).existsMols

end ExistencePredicates

section IdempotentAndMacNeish

/-- Lindner--Rodger idempotent extraction on any nonempty carrier: `μ + 1` mutually orthogonal
Latin squares on a nonempty carrier `α` yield `μ` mutually orthogonal idempotent Latin squares
on `α`. -/
theorem exists_areMutuallyOrthogonal_isIdempotent_of_succ {μ : ℕ} {α : Type*}
    [Nonempty α] {L : Fin (μ + 1) → LatinSquare α} (hL : AreMutuallyOrthogonal L) :
    ∃ L' : Fin μ → LatinSquare α, AreMutuallyOrthogonal L' ∧ ∀ i, (L' i).IsIdempotent := by
  let s₀ : α := Classical.arbitrary α
  let L₀ : LatinSquare α := L 0
  let π : Equiv.Perm α :=
    { toFun := fun x ↦ L₀.ldiv x s₀
      invFun := fun y ↦ L₀.rdiv s₀ y
      left_inv := fun x ↦ L₀.rdiv_eq_iff.mpr (L₀.apply_ldiv x s₀)
      right_inv := fun y ↦ L₀.ldiv_eq_iff.mpr (L₀.apply_rdiv s₀ y) }
  have hT : ∀ r : Fin μ, (L r.succ).IsTransversal π :=
    fun r ↦ (hL (Fin.succ_ne_zero r).symm).symm.isTransversal_ldiv s₀
  let τ : Fin μ → Equiv.Perm α :=
    fun r ↦ Equiv.ofBijective (fun x ↦ L r.succ x (π x)) (hT r).2
  let L' : Fin μ → LatinSquare α :=
    fun r ↦ (L r.succ).isotopicMap (Equiv.refl α) π.symm (τ r).symm
  refine ⟨L', fun r₁ r₂ hne ↦ ?_, fun r x ↦ ?_⟩
  · exact (hL (Fin.succ_inj.ne.mpr hne)).isotopicMap
      (Equiv.refl α) π.symm (τ r₁).symm (τ r₂).symm
  · change (τ r).symm (L r.succ x (π x)) = x
    exact (τ r).symm_apply_apply x

/-- For `1 ≤ n`, existence of `μ + 1` MOLS of order `n` implies existence of `μ` idempotent MOLS
of order `n`. -/
theorem existsIdempotentMols_of_existsMols_succ {μ n : ℕ} (hn : 1 ≤ n)
    (h : ExistsMols (μ + 1) n) : ExistsIdempotentMols μ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨L, hL⟩ := h
  exact exists_areMutuallyOrthogonal_isIdempotent_of_succ hL

/-- Every prime power `q` admits `q - 1` mutually orthogonal Latin squares via the complete
affine MOLS family from `LeanPool.EulerOfficers.FiniteField`. -/
theorem existsMols_prime_pow {q : ℕ} (hq : IsPrimePow q) : ExistsMols (q - 1) q := by
  rcases (isPrimePow_nat_iff q).mp hq with ⟨p, k, hp, hk, rfl⟩
  exact existsCompleteMOLS_of_prime_pow hp hk.ne'

/-- MacNeish's product theorem for `ExistsMols`: if `r` MOLS exist of orders `m` and `n`, then `r`
MOLS exist of order `m * n`. -/
theorem existsMols_prod {r m n : ℕ} (hm : ExistsMols r m) (hn : ExistsMols r n) :
    ExistsMols r (m * n) := by
  obtain ⟨L, hL⟩ := hm
  obtain ⟨M, hM⟩ := hn
  exact (existsMols_iff_of_equiv (Equiv.refl (Fin r)) finProdFinEquiv).mp
    ⟨fun k ↦ (L k).prod (M k), hL.prod hM⟩

/-- MacNeish's prime-power lower bound: if `1 ≤ n` and every prime-power factor
`p ^ (n.factorization p)` is at least `r + 1`, then `r` mutually orthogonal Latin squares of order
`n` exist. -/
theorem existsMols_of_forall_prime_pow_ge {r n : ℕ} (hn : 1 ≤ n)
    (h : ∀ p ∈ n.primeFactors, r + 1 ≤ p ^ (n.factorization p)) : ExistsMols r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn1
    · exact existsMols_one_right r
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1.ne'
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
      have hpk_pos : 0 < n.factorization p := hp.factorization_pos_of_dvd (by omega) hpdvd
      have hpp : IsPrimePow (p ^ n.factorization p) :=
        (isPrimePow_nat_iff _).mpr ⟨p, n.factorization p, hp, hpk_pos, rfl⟩
      have hq : ExistsMols r (p ^ n.factorization p) :=
        (existsMols_prime_pow hpp).mono (by have := h p hpmem; omega)
      let m := ordCompl[p] n
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p (by omega)
      have hmul : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hpk_gt1 : 1 < p ^ n.factorization p := Nat.one_lt_pow hpk_pos.ne' hp.one_lt
      have hmn : m < n := by nlinarith
      have hm_fac : ∀ q ∈ m.primeFactors, r + 1 ≤ q ^ (m.factorization q) := by
        intro q hqmem
        have hqp : q ≠ p := by
          rintro rfl
          exact Nat.not_dvd_ordCompl hp (by omega) (Nat.dvd_of_mem_primeFactors hqmem)
        have hqmem_n : q ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqmem,
            (Nat.dvd_of_mem_primeFactors hqmem).trans (Nat.ordCompl_dvd n p), by omega⟩
        have hfac_eq : m.factorization q = n.factorization q := by
          change (ordCompl[p] n).factorization q = n.factorization q
          rw [Nat.factorization_ordCompl n p, Finsupp.erase_ne hqp]
        rw [hfac_eq]
        exact h q hqmem_n
      exact hmul ▸ existsMols_prod hq (ih m hmn hm_pos hm_fac)

/-- For every natural number `n` with `n % 4 ≠ 2`, there exist two orthogonal Latin squares of
order `n`. -/
theorem existsMols_two_of_not_two_mod_four {n : ℕ} (hn : n % 4 ≠ 2) : ExistsMols 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact existsMols_zero_right 2
  · refine existsMols_of_forall_prime_pow_ge hn_pos fun p hp_mem ↦ ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hfac_pos : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn_pos.ne' hpdvd
    rcases eq_or_ne p 2 with rfl | hp2
    · have hfac_ge2 : 2 ≤ n.factorization 2 := by
        by_contra hlt
        have hfac_eq1 : n.factorization 2 = 1 := by omega
        have hmul : 2 ^ n.factorization 2 * ordCompl[2] n = n :=
          Nat.ordProj_mul_ordCompl_eq_self n 2
        rw [hfac_eq1, pow_one] at hmul
        have hodd : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl hp hn_pos.ne'
        rw [hfac_eq1, pow_one] at hodd
        have hmod2 : (n / 2) % 2 = 1 :=
          Nat.mod_two_ne_zero.mp fun h0 ↦ hodd (Nat.dvd_of_mod_eq_zero h0)
        have hmod4 : (2 * (n / 2)) % 4 = 2 := by omega
        rw [hmul] at hmod4
        exact hn hmod4
      calc
        3 ≤ 2 ^ 2 := by decide
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by omega) hfac_ge2
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      calc
        3 ≤ p ^ 1 := by simpa using hp3
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp.pos hfac_pos

/-- Whenever `m` is coprime to `6`, four mutually orthogonal Latin squares of order `m` exist. -/
theorem existsMols_four_of_coprime_six {m : ℕ} (hm : Nat.Coprime m 6) : ExistsMols 4 m := by
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hm
  refine existsMols_of_forall_prime_pow_ge hm_pos fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd hpdvd (by decide)
    rw [hm] at h2
    revert h2
    decide
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h3 : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd hpdvd (by decide)
    rw [hm] at h3
    revert h3
    decide
  have hp5 : 5 ≤ p := by
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with
      rfl | rfl | rfl | rfl | rfl | hge
    · exact (hp.ne_zero rfl).elim
    · exact (hp.ne_one rfl).elim
    · exact (hp2 rfl).elim
    · exact (hp3 rfl).elim
    · exfalso; revert hp; decide
    · exact hge
  have hfac_pos : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd (by omega) hpdvd
  calc
    5 ≤ p ^ 1 := by simpa using hp5
    _ ≤ p ^ m.factorization p := Nat.pow_le_pow_right hp.pos hfac_pos

/-- Any prime power `q ≥ 4` admits two mutually orthogonal idempotent Latin squares. -/
theorem existsIdempotentMols_two_of_prime_pow {q : ℕ} (hq : IsPrimePow q) (hq4 : 4 ≤ q) :
    ExistsIdempotentMols 2 q :=
  existsIdempotentMols_of_existsMols_succ (by omega)
    ((existsMols_prime_pow hq).mono (by omega))

end IdempotentAndMacNeish

end LatinSquare

end EulerOfficers
