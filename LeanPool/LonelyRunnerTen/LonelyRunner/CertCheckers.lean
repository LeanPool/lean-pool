/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Tight
public import LeanPool.LonelyRunnerTen.LonelyRunner.ForcedDivisors

/-!
# Executable Certificate Checkers (`CertCheckers.lean`)

Executable (`Bool`-valued), kernel-verifiable (`decide +kernel`) certificate checkers and their
full soundness theorems for the three computational certificate families of the Lonely Runner
`K = 16` / `K = 17` pipeline:

1. **Tight-Orbit Interval-Witness Certificates (`TightModelCert`)**:
   * `checkNonDiagRefuted` (direct table `(Fin K → Fin d) → ℚ × ℚ × ℕ`) and `TightCertTree` /
     `checkTightCertTree` (coordinate decision tree avoiding `d^K` enumeration for large `d^K`
     such as `9^17`).
   * `diagLift_of_checkNonDiagRefuted`, `hypTightH_of_cert`, `hypTightH_17_of_certs`,
     `hasLR_tightLift17_of_certs` (and decision-tree counterparts).

2. **Prime-Power Divisibility Trees (`LiftTree` for `2^7`, `2^8`, `3^4`)**:
   * `LiftTree`, `checkLiftTree` (pure first-order data; supports divisibility leaves, explicit
     witness leaves, primitivity leaves, weighted-shift leaves, and `p_step`-adic branching with
     automatic grid-witness checking for omitted branches).
   * `prime_pow_dvd_prod_of_checkLiftTree`, `D16_dvd_of_trees`, `D17_dvd_of_trees`.

3. **Prime-Gate Dyadic Trees (`DyadicGateTree` for `q ∈ P16 / P17`)**:
   * `DyadicGateTree`, `checkDyadicGate` (supports both `requireCoprime = true` for prime `K + 1`
     such as `K = 16` and `requireCoprime = false` for composite `K + 1` such as `K = 17`).
   * `alt_of_checkDyadicGate`, `altTightH_of_checkDyadicGate`, `alt_of_checkDyadicGate_fold`,
     `altTightH_of_checkDyadicGate_fold`, `criterion_tightH`, `criterion_fold_tightH`.
-/

@[expose] public section

namespace LonelyRunner

/-! ## §0  First-order computable finite quantifiers and sums -/

/-- Check `p i = true` for all `i : Fin n` by structural recursion (no `Finset` quotients). -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨0, Nat.succ_pos n⟩ && allFin n (fun i => p i.succ)

/-- Check `p i = true` for some `i : Fin n` by structural recursion. -/
def anyFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨0, Nat.succ_pos n⟩ || anyFin n (fun i => p i.succ)

/-- Prepend `x` to `m : Fin K → α` by direct pattern matching on `Fin (K + 1)`. -/
def consVec {K : ℕ} {α : Type*} (x : α) (m : Fin K → α) : Fin (K + 1) → α
  | ⟨0, _⟩ => x
  | ⟨j + 1, hj⟩ => m ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Check `p m = true` for all `m : Fin K → Fin d` by structural recursion on `K`. -/
def allVec : (K d : ℕ) → ((Fin K → Fin d) → Bool) → Bool
  | 0, _, p => p Fin.elim0
  | K + 1, d, p => allFin d fun x => allVec K d fun m => p (consVec x m)

/-- Check `p δ = true` for all `δ : Fin K → Bool` by structural recursion on `K`. -/
def allBoolVec : (K : ℕ) → ((Fin K → Bool) → Bool) → Bool
  | 0, p => p Fin.elim0
  | K + 1, p =>
    (allBoolVec K fun δ => p (consVec false δ)) &&
    (allBoolVec K fun δ => p (consVec true δ))

/-- Compute `∑ i : Fin n, f i` by structural recursion on `n`. -/
def sumFin : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.succ_pos n⟩ + sumFin n (fun i => f i.succ)

theorem allFin_eq_true (n : ℕ) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [allFin, true_iff]
    intro i; exact i.elim0
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ ⟨_ | j, hj⟩
      · exact h0
      · exact hs ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    · intro h
      exact ⟨h ⟨0, Nat.succ_pos n⟩, fun j => h j.succ⟩

theorem anyFin_eq_true (n : ℕ) (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [anyFin, Bool.false_eq_true, false_iff]
    rintro ⟨i, _⟩; exact i.elim0
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_true, ih]
    constructor
    · rintro (h0 | ⟨j, hj⟩)
      · exact ⟨⟨0, Nat.succ_pos n⟩, h0⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨⟨_ | j, hj⟩, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, h⟩

theorem allVec_eq_true (K d : ℕ) (p : (Fin K → Fin d) → Bool) :
    allVec K d p = true ↔ ∀ m : Fin K → Fin d, p m = true := by
  induction K with
  | zero =>
    simp only [allVec]
    constructor
    · intro h m
      have hm : m = Fin.elim0 := by funext i; exact i.elim0
      rwa [hm]
    · intro h; exact h Fin.elim0
  | succ K ih =>
    simp only [allVec, allFin_eq_true, ih]
    constructor
    · intro h m
      have hm : consVec (m ⟨0, Nat.succ_pos K⟩) (fun i => m i.succ) = m := by
        funext i; rcases i with ⟨_ | j, hj⟩ <;> rfl
      rw [← hm]
      exact h _ _
    · intro h x m
      exact h (consVec x m)

theorem allBoolVec_eq_true (K : ℕ) (p : (Fin K → Bool) → Bool) :
    allBoolVec K p = true ↔ ∀ δ : Fin K → Bool, p δ = true := by
  induction K with
  | zero =>
    simp only [allBoolVec]
    constructor
    · intro h δ
      have hδ : δ = Fin.elim0 := by funext i; exact i.elim0
      rwa [hδ]
    · intro h; exact h Fin.elim0
  | succ K ih =>
    simp only [allBoolVec, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hf, ht⟩ δ
      have hδ : consVec (δ ⟨0, Nat.succ_pos K⟩) (fun i => δ i.succ) = δ := by
        funext i; rcases i with ⟨_ | j, hj⟩ <;> rfl
      rw [← hδ]
      cases δ ⟨0, Nat.succ_pos K⟩
      · exact hf _
      · exact ht _
    · intro h
      exact ⟨fun δ => h (consVec false δ), fun δ => h (consVec true δ)⟩

theorem sumFin_eq_sum (n : ℕ) (f : Fin n → ℕ) :
    sumFin n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := by ext; simp
    rw [sumFin, ih, Fin.sum_univ_succ, h0]

theorem sumFin_cost_eq_filter (K d : ℕ) (r : Fin K → ℕ) :
    sumFin K (fun i => if d ∣ r i then 0 else cost K d (r i)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ d ∣ r i), cost K d (r i) := by
  rw [sumFin_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d ∣ r i <;> simp [h]

/-! ## §1  Certificate Checker 1: `HypTightH K Q` via Interval-Witness Certificate -/

/-- Computable check that `m : Fin K → ℕ` is diagonal mod `d`:
`∃ j < d, ∀ i : Fin K, m i = (j * (i + 1)) % d`. -/
def isDiagMod (K d : ℕ) (m : Fin K → ℕ) : Bool :=
  anyFin d fun j =>
    allFin K fun i =>
      m i == (j.val * (i.val + 1)) % d

/-- Computable check that the rational open interval `(α, β)` and shift residue `s` refute
`WitnessFreeLift K Q d m` for all `Q ≥ Q0` via `Tight.interval_model`. -/
def checkIntervalWitness (K d Q0 : ℕ) (m : Fin K → ℕ) (α β : ℚ) (s : ℕ) : Bool :=
  decide (0 < Q0) &&
  decide ((0 : ℚ) ≤ α) &&
  decide (1 / (Q0 : ℚ) < β - α) &&
  allFin K fun i =>
    let ci : ℚ := (((K + 1) * (i.val + 1) : ℕ) : ℚ)
    let Ai : ℤ := Rat.floor (ci * α)
    decide (ci * β ≤ (Ai : ℚ) + 1) &&
      (let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (m i : ℤ)) % ((K + 1 : ℕ) : ℤ)
       (rem != 0) && (rem != (K : ℤ)))

/-- **Certificate Checker 1 (`TightModelCert`).**
Verifies that every `m : Fin K → Fin d` is either diagonal mod `d` or refuted for all `Q ≥ Q0` by
`cert m = (α, β, s)`. -/
def checkNonDiagRefuted (K d Q0 : ℕ) (cert : (Fin K → Fin d) → ℚ × ℚ × ℕ) : Bool :=
  allVec K d fun m =>
    isDiagMod K d (fun i => (m i).val) ||
      let (α, β, s) := cert m
      checkIntervalWitness K d Q0 (fun i => (m i).val) α β s

/-- Soundness of `checkIntervalWitness`: if `checkIntervalWitness K d Q0 m α β s = true` with
`d ∣ K + 1`, then `(fun i => (m i : ℤ))` cannot satisfy `WitnessFreeLift K Q d` for any `Q ≥ Q0`. -/
theorem not_witnessFreeLift_of_checkIntervalWitness {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {m : Fin K → ℕ} {α β : ℚ} {s : ℕ}
    (hw : checkIntervalWitness K d Q0 m α β s = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) :
    ¬ WitnessFreeLift K Q d (fun i => (m i : ℤ)) := by
  unfold checkIntervalWitness at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, bne_iff_ne] at hw
  obtain ⟨⟨⟨hQ0, _hα0⟩, hlenQ⟩, hall⟩ := hw
  intro hm
  have hlenR : 1 / (Q0 : ℝ) < (β : ℝ) - (α : ℝ) := by
    have h1 : ((1 / (Q0 : ℚ) : ℚ) : ℝ) < ((β - α : ℚ) : ℝ) := Rat.cast_lt.mpr hlenQ
    simpa using h1
  let A : Fin K → ℤ := fun i => Rat.floor ((((K + 1) * (i.val + 1) : ℕ) : ℚ) * α)
  have hA : ∀ τ : ℝ, (α : ℝ) < τ → τ < (β : ℝ) → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) < (A i : ℝ) + 1 := by
    intro τ hατ hτβ i
    set ci : ℚ := (((K + 1) * (i.val + 1) : ℕ) : ℚ)
    have hciR : (ci : ℝ) = ((K + 1 : ℕ) : ℝ) * (((i : ℕ) : ℝ) + 1) := by
      dsimp only [ci]; push_cast; ring
    have hci_pos : (0 : ℝ) < (ci : ℝ) := by
      rw [hciR]; positivity
    have hfl_eq : A i = ⌊ci * α⌋ := rfl
    have hlo_q : (A i : ℚ) ≤ ci * α := by
      rw [hfl_eq]; exact Int.floor_le (ci * α)
    have hlo_r : (A i : ℝ) ≤ (ci : ℝ) * (α : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr hlo_q
      simpa using this
    have hhi_q : ci * β ≤ (A i : ℚ) + 1 := (hall i).1
    have hhi_r : (ci : ℝ) * (β : ℝ) ≤ (A i : ℝ) + 1 := by
      have := Rat.cast_le (K := ℝ).mpr hhi_q
      simpa using this
    have hmul1 : (ci : ℝ) * (α : ℝ) < (ci : ℝ) * τ := mul_lt_mul_of_pos_left hατ hci_pos
    have hmul2 : (ci : ℝ) * τ < (ci : ℝ) * (β : ℝ) := mul_lt_mul_of_pos_left hτβ hci_pos
    have hprod : ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) = (ci : ℝ) * τ := by
      rw [hciR]; ring
    rw [hprod]
    exact ⟨lt_of_le_of_lt hlo_r hmul1, lt_of_lt_of_le hmul2 hhi_r⟩
  obtain ⟨i, hi⟩ := interval_model hd hQ0 hQ hm hlenR A hA (s : ℤ)
  obtain ⟨_, hne0, hneK⟩ := hall i
  rcases hi with h0 | hK
  · exact hne0 h0
  · apply hneK
    have hKeq : ((K + 1 : ℕ) : ℤ) - 1 = (K : ℤ) := by push_cast; ring
    rwa [hKeq] at hK

/-- Soundness of `checkNonDiagRefuted` for a single divisor `d ∣ K + 1`. -/
theorem diagLift_of_checkNonDiagRefuted {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {cert : (Fin K → Fin d) → ℚ × ℚ × ℕ}
    (hcert : checkNonDiagRefuted K d Q0 cert = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  let m₀ : Fin K → Fin d := fun i =>
    ⟨(m i % (d : ℤ)).toNat, by
      have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
      have h1 : m i % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
      omega⟩
  have hm₀_mod : ∀ i : Fin K, ((m₀ i).val : ℤ) ≡ m i [ZMOD (d : ℤ)] := by
    intro i
    have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
    have hcast : ((m₀ i).val : ℤ) = m i % (d : ℤ) := Int.toNat_of_nonneg h0
    change ((m₀ i).val : ℤ) % (d : ℤ) = m i % (d : ℤ)
    rw [hcast, Int.emod_emod]
  unfold checkNonDiagRefuted at hcert
  rw [allVec_eq_true] at hcert
  have hm₀_ok := hcert m₀
  rw [Bool.or_eq_true] at hm₀_ok
  rcases hm₀_ok with hdiag | hwit
  · unfold isDiagMod at hdiag
    simp only [anyFin_eq_true, allFin_eq_true, beq_iff_eq] at hdiag
    obtain ⟨j, hj⟩ := hdiag
    refine ⟨(j.val : ℤ), fun i => ?_⟩
    have hi : ((m₀ i).val : ℤ) = (((j.val * (i.val + 1)) % d : ℕ) : ℤ) := by
      exact_mod_cast hj i
    have hmod_j : (((j.val * (i.val + 1)) % d : ℕ) : ℤ) ≡
        (j.val : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)] := by
      change (((j.val * (i.val + 1)) % d : ℕ) : ℤ) % (d : ℤ) =
        ((j.val : ℤ) * (((i : ℕ) : ℤ) + 1)) % (d : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      push_cast; rfl
    exact (hm₀_mod i).symm.trans (hi ▸ hmod_j)
  · exfalso
    have hQ0 : 0 < Q0 := by
      unfold checkIntervalWitness at hwit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwit
      exact hwit.1.1.1
    have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
    have hm₀_wf : WitnessFreeLift K Q d (fun i => ((m₀ i).val : ℤ)) :=
      (witnessFreeLift_congr hdpos hQpos hm₀_mod).mpr hm
    exact not_witnessFreeLift_of_checkIntervalWitness hd hwit hQ hm₀_wf

/-- **Soundness of Certificate Checker 1 (`hypTightH_of_cert`).**
If for every maximal prime-power divisor `p ^ e ∣ K + 1` (`1 ≤ e`, `¬ p ^ (e + 1) ∣ K + 1`) there
is a certificate `cert` passing `checkNonDiagRefuted K (p ^ e) Q0 cert = true`, then
`HypTightH K Q` holds for every `Q ≥ Q0`. -/
theorem hypTightH_of_cert {K Q0 : ℕ}
    (hcerts : ∀ (p e : ℕ), p.Prime → 1 ≤ e → p ^ e ∣ K + 1 → ¬ p ^ (e + 1) ∣ K + 1 →
      ∃ cert : (Fin K → Fin (p ^ e)) → ℚ × ℚ × ℕ,
        checkNonDiagRefuted K (p ^ e) Q0 cert = true) :
    ∀ Q ≥ Q0, HypTightH K Q := by
  intro Q hQ p hp hp_dvd m hm
  set e := (K + 1).factorization p
  have he_pos : 1 ≤ e := by
    have hne0 : (K + 1).factorization p ≠ 0 := by
      intro h0
      have hmem : p ∈ (K + 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.succ_ne_zero K⟩
      exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) h0
    omega
  have hdvd : p ^ e ∣ K + 1 := Nat.ordProj_dvd (K + 1) p
  have hndvd : ¬ p ^ (e + 1) ∣ K + 1 :=
    Nat.pow_succ_factorization_not_dvd (Nat.succ_ne_zero K) hp
  obtain ⟨cert, hcert⟩ := hcerts p e hp he_pos hdvd hndvd
  exact diagLift_of_checkNonDiagRefuted hdvd hcert hQ hm

/-- Specialization of `hypTightH_of_cert` to `K = 17` (`K + 1 = 18 = 2 · 3^2`): only `d = 2` and
`d = 9` certificates are needed. -/
theorem hypTightH_17_of_certs {Q0 : ℕ}
    {cert2 : (Fin 17 → Fin 2) → ℚ × ℚ × ℕ}
    {cert9 : (Fin 17 → Fin 9) → ℚ × ℚ × ℕ}
    (hc2 : checkNonDiagRefuted 17 2 Q0 cert2 = true)
    (hc9 : checkNonDiagRefuted 17 9 Q0 cert9 = true) :
    ∀ Q ≥ Q0, HypTightH 17 Q := by
  apply hypTightH_of_cert
  intro p e hp he hdvd hndvd
  have hp18 : p ∣ 18 := (dvd_pow_self p (by omega : e ≠ 0)).trans hdvd
  have hp_cases : p = 2 ∨ p = 3 := by
    have hle : p ≤ 18 := Nat.le_of_dvd (by decide) hp18
    have hge : 2 ≤ p := hp.two_le
    interval_cases p <;> revert hp hp18 <;> decide
  rcases hp_cases with rfl | rfl
  · have he1 : e = 1 := by
      by_contra hne
      have he2 : 2 ≤ e := by omega
      have h4 : 4 ∣ 18 := (Nat.pow_dvd_pow 2 he2).trans hdvd
      revert h4; decide
    subst he1
    exact ⟨cert2, hc2⟩
  · have he2 : e = 2 := by
      by_cases hle1 : e ≤ 1
      · have h1 : e = 1 := by omega
        subst h1
        exact absurd (by decide : 3 ^ 2 ∣ 18) hndvd
      · by_contra hne
        have he3 : 3 ≤ e := by omega
        have h27 : 27 ∣ 18 := (Nat.pow_dvd_pow 3 he3).trans hdvd
        revert h27; decide
    subst he2
    exact ⟨cert9, hc9⟩

/-- Direct bridge from `d = 2` and `d = 9` certificates at `K = 17` to `HasLR v` for any primitive
tight lift `v : Fin 17 → ℕ` at modulus `Q ≥ Q0` (no coprimality of `Q` and `18` required). -/
theorem hasLR_tightLift17_of_certs {Q0 Q : ℕ}
    {cert2 : (Fin 17 → Fin 2) → ℚ × ℚ × ℕ}
    {cert9 : (Fin 17 → Fin 9) → ℚ × ℚ × ℕ}
    (hc2 : checkNonDiagRefuted 17 2 Q0 cert2 = true)
    (hc9 : checkNonDiagRefuted 17 9 Q0 cert9 = true)
    (hQ : Q0 ≤ Q) {v : Fin 17 → ℕ} (hprim : IsPrimitive v)
    (hlift : IsTightLift 17 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H (hypTightH_17_of_certs hc2 hc9 Q hQ) hprim hlift

/-! ### Compact Decision-Tree Variant (`TightCertTree`) for Large `(ℤ/d)^K` -/

/-- Coordinate decision tree over `m : Fin K → Fin d`, avoiding full `d^K` enumeration (e.g.
`9^17 ≈ 1.66 × 10^16` at `K = 17, d = 9`) when a refutation witness `(α, β, s)` only depends on a
few coordinates of `m`. -/
inductive TightCertTree (K : ℕ) where
  | diag (j : ℕ) : TightCertTree K
  | witness (α β : ℚ) (s : ℕ) : TightCertTree K
  | split (coord : Fin K) (branches : List (TightCertTree K)) : TightCertTree K

mutual
/-- Check a `TightCertTree K` under partial coordinate assignments `known : Fin K → Option ℕ`. -/
def checkTightCertTreeAux (K d Q0 : ℕ) (known : Fin K → Option ℕ) : TightCertTree K → Bool
  | .diag j =>
    decide (j < d) &&
    allFin K fun i => known i == some ((j * (i.val + 1)) % d)
  | .witness α β s =>
    decide (0 < Q0) &&
    decide ((0 : ℚ) ≤ α) &&
    decide (1 / (Q0 : ℚ) < β - α) &&
    allFin K fun i =>
      let ci : ℚ := (((K + 1) * (i.val + 1) : ℕ) : ℚ)
      let Ai : ℤ := Rat.floor (ci * α)
      decide (ci * β ≤ (Ai : ℚ) + 1) &&
        match known i with
        | some mi =>
          let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi : ℤ)) % ((K + 1 : ℕ) : ℤ)
          (rem != 0) && (rem != (K : ℤ))
        | none =>
          allFin d fun mi =>
            let rem := (Ai + (s : ℤ) * (((K + 1) / d : ℕ) : ℤ) * (mi.val : ℤ)) % ((K + 1 : ℕ) : ℤ)
            (rem != 0) && (rem != (K : ℤ))
  | .split coord branches =>
    (branches.length == d) &&
    checkTightBranches K d Q0 known coord 0 branches

/-- Check each branch `idx = 0, 1, …` of a `.split` node. -/
def checkTightBranches (K d Q0 : ℕ) (known : Fin K → Option ℕ) (coord : Fin K) (idx : ℕ) :
    List (TightCertTree K) → Bool
  | [] => true
  | sub :: rest =>
    (match known coord with
     | some v => if v == idx then checkTightCertTreeAux K d Q0 known sub else true
     | none =>
       checkTightCertTreeAux K d Q0 (fun i => if i = coord then some idx else known i) sub) &&
    checkTightBranches K d Q0 known coord (idx + 1) rest
end

/-- Top-level decision-tree checker starting with no constrained coordinates. -/
def checkTightCertTree (K d Q0 : ℕ) (t : TightCertTree K) : Bool :=
  checkTightCertTreeAux K d Q0 (fun _ => none) t

private theorem checkTightBranches_get {K d Q0 : ℕ} {known : Fin K → Option ℕ} {coord : Fin K}
    {m : Fin K → Fin d} (hm : ∀ i, ∀ v, known i = some v → (m i).val = v)
    (idx : ℕ) (branches : List (TightCertTree K))
    (hbr : checkTightBranches K d Q0 known coord idx branches = true)
    (k : ℕ) (hk : k < branches.length) (hval : (m coord).val = idx + k) :
    ∃ known' : Fin K → Option ℕ,
      (∀ i, ∀ v, known' i = some v → (m i).val = v) ∧
      checkTightCertTreeAux K d Q0 known' (branches[k]'hk) = true := by
  induction branches generalizing idx k with
  | nil => simp at hk
  | cons sub rest ih =>
    unfold checkTightBranches at hbr
    rw [Bool.and_eq_true] at hbr
    rcases k with _ | k'
    · simp only [Nat.add_zero] at hval
      simp only [List.getElem_cons_zero]
      cases hkc : known coord with
      | some v =>
        simp only [hkc] at hbr
        have hv : v = idx := by
          have := hm coord v hkc
          omega
        subst hv
        simp only [beq_self_eq_true, ↓reduceIte] at hbr
        exact ⟨known, hm, hbr.1⟩
      | none =>
        simp only [hkc] at hbr
        refine ⟨fun i => if i = coord then some idx else known i, ?_, hbr.1⟩
        intro i v hiv
        by_cases hic : i = coord
        · subst hic
          simp only [↓reduceIte, Option.some.injEq] at hiv
          omega
        · simp only [hic, ↓reduceIte] at hiv
          exact hm i v hiv
    · simp only [List.getElem_cons_succ]
      exact ih (idx + 1) hbr.2 k' (Nat.lt_of_succ_lt_succ hk) (by omega)

private theorem diagLift_of_checkTightCertTreeAux {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m₀ : Fin K → Fin d}
    (hm₀_wf : 0 < Q0 → WitnessFreeLift K Q d (fun i => ((m₀ i).val : ℤ))) :
    ∀ (t : TightCertTree K) (known : Fin K → Option ℕ),
      (∀ i, ∀ v, known i = some v → (m₀ i).val = v) →
      checkTightCertTreeAux K d Q0 known t = true →
      ∃ j : Fin d, ∀ i : Fin K, (m₀ i).val = (j.val * (i.val + 1)) % d
  | .diag j, known, hm, ht => by
    unfold checkTightCertTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true, beq_iff_eq] at ht
    exact ⟨⟨j, ht.1⟩, fun i => hm i _ (ht.2 i)⟩
  | .witness α β s, known, hm, ht => by
    exfalso
    unfold checkTightCertTreeAux at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨⟨hQ0, hα0⟩, hlen⟩, hall⟩ := ht
    have hw : checkIntervalWitness K d Q0 (fun i => (m₀ i).val) α β s = true := by
      unfold checkIntervalWitness
      simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true]
      refine ⟨⟨⟨hQ0, hα0⟩, hlen⟩, fun i => ?_⟩
      obtain ⟨hβ, hrem⟩ := hall i
      refine ⟨hβ, ?_⟩
      cases hki : known i with
      | some mi =>
        rw [hki, Bool.and_eq_true] at hrem
        have hmi : (m₀ i).val = mi := hm i mi hki
        rwa [hmi]
      | none =>
        rw [hki, allFin_eq_true] at hrem
        have hr := hrem (m₀ i)
        rwa [Bool.and_eq_true] at hr
    exact not_witnessFreeLift_of_checkIntervalWitness hd hw hQ (hm₀_wf hQ0)
  | .split coord branches, known, hm, ht => by
    unfold checkTightCertTreeAux at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    have hk : (m₀ coord).val < branches.length := by rw [ht.1]; exact (m₀ coord).isLt
    obtain ⟨known', hm', hsub⟩ :=
      checkTightBranches_get hm 0 branches ht.2 (m₀ coord).val hk (by omega)
    exact diagLift_of_checkTightCertTreeAux hd hQ hm₀_wf (branches[(m₀ coord).val]'hk) known' hm'
        hsub
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem (List.getElem_mem hk)
  simp_wf
  omega

/-- Soundness of `checkTightCertTree` for a divisor `d ∣ K + 1`. -/
theorem diagLift_of_checkTightCertTree {K d Q0 : ℕ} (hd : d ∣ K + 1)
    {t : TightCertTree K} (ht : checkTightCertTree K d Q0 t = true)
    {Q : ℕ} (hQ : Q0 ≤ Q) {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    DiagLift K d m := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  let m₀ : Fin K → Fin d := fun i =>
    ⟨(m i % (d : ℤ)).toNat, by
      have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
      have h1 : m i % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
      omega⟩
  have hm₀_mod : ∀ i : Fin K, ((m₀ i).val : ℤ) ≡ m i [ZMOD (d : ℤ)] := by
    intro i
    have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
    change ((m₀ i).val : ℤ) % (d : ℤ) = m i % (d : ℤ)
    rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  have hm₀_wf : ∀ hQ0 : 0 < Q0, WitnessFreeLift K Q d (fun i => ((m₀ i).val : ℤ)) := fun hQ0 =>
    (witnessFreeLift_congr hdpos (lt_of_lt_of_le hQ0 hQ) hm₀_mod).mpr hm
  obtain ⟨j, hj⟩ := diagLift_of_checkTightCertTreeAux hd hQ hm₀_wf t (fun _ => none)
    (by intro _ _ h; simp at h) ht
  refine ⟨(j.val : ℤ), fun i => ?_⟩
  have hi : ((m₀ i).val : ℤ) = (((j.val * (i.val + 1)) % d : ℕ) : ℤ) := by exact_mod_cast hj i
  have hmod_j : (((j.val * (i.val + 1)) % d : ℕ) : ℤ) ≡
      (j.val : ℤ) * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)] := by
    change (((j.val * (i.val + 1)) % d : ℕ) : ℤ) % (d : ℤ) =
      ((j.val : ℤ) * (((i : ℕ) : ℤ) + 1)) % (d : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
    push_cast; rfl
  exact (hm₀_mod i).symm.trans (hi ▸ hmod_j)

/-- Specialization of `TightCertTree` soundness to `K = 17` (`d = 2` and `d = 9`). -/
theorem hypTightH_17_of_trees {Q0 : ℕ} {t2 t9 : TightCertTree 17}
    (ht2 : checkTightCertTree 17 2 Q0 t2 = true)
    (ht9 : checkTightCertTree 17 9 Q0 t9 = true) :
    ∀ Q ≥ Q0, HypTightH 17 Q := by
  intro Q hQ p hp hp18 m hm
  have hp_cases : p = 2 ∨ p = 3 := by
    have hle : p ≤ 18 := Nat.le_of_dvd (by decide) hp18
    have hge : 2 ≤ p := hp.two_le
    interval_cases p <;> revert hp hp18 <;> decide
  rcases hp_cases with rfl | rfl
  · have hf2 : (18 : ℕ).factorization 2 = 1 := by
      have h1 : 2 ^ (18 : ℕ).factorization 2 ∣ 18 := Nat.ordProj_dvd 18 2
      have h2 : ¬ 2 ^ ((18 : ℕ).factorization 2 + 1) ∣ 18 :=
        Nat.pow_succ_factorization_not_dvd (by decide) Nat.prime_two
      by_cases h0 : (18 : ℕ).factorization 2 = 0
      · rw [h0] at h2; exact absurd (by decide : 2 ^ 1 ∣ 18) h2
      · by_contra hne
        have hge2 : 2 ≤ (18 : ℕ).factorization 2 := by omega
        have h4 : 4 ∣ 18 := (Nat.pow_dvd_pow 2 hge2).trans h1
        revert h4; decide
    rw [hf2] at hm ⊢
    exact diagLift_of_checkTightCertTree (by decide : 2 ∣ 18) ht2 hQ hm
  · have hf3 : (18 : ℕ).factorization 3 = 2 := by
      have h1 : 3 ^ (18 : ℕ).factorization 3 ∣ 18 := Nat.ordProj_dvd 18 3
      have h2 : ¬ 3 ^ ((18 : ℕ).factorization 3 + 1) ∣ 18 :=
        Nat.pow_succ_factorization_not_dvd (by decide) Nat.prime_three
      by_cases hle1 : (18 : ℕ).factorization 3 ≤ 1
      · interval_cases (18 : ℕ).factorization 3
        · exact absurd (by decide : 3 ^ 1 ∣ 18) h2
        · exact absurd (by decide : 3 ^ 2 ∣ 18) h2
      · by_contra hne
        have hge3 : 3 ≤ (18 : ℕ).factorization 3 := by omega
        have h27 : 27 ∣ 18 := (Nat.pow_dvd_pow 3 hge3).trans h1
        revert h27; decide
    rw [hf3] at hm ⊢
    exact diagLift_of_checkTightCertTree (by decide : 9 ∣ 18) ht9 hQ hm

/-- Direct bridge from `TightCertTree` certificates for `d = 2, 9` at `K = 17` to `HasLR v`. -/
theorem hasLR_tightLift17_of_trees {Q0 Q : ℕ} {t2 t9 : TightCertTree 17}
    (ht2 : checkTightCertTree 17 2 Q0 t2 = true)
    (ht9 : checkTightCertTree 17 9 Q0 t9 = true)
    (hQ : Q0 ≤ Q) {v : Fin 17 → ℕ} (hprim : IsPrimitive v)
    (hlift : IsTightLift 17 Q (fun i => (v i : ℤ))) :
    HasLR v :=
  tight_lift_hasLR_of_H (hypTightH_17_of_trees ht2 ht9 Q hQ) hprim hlift

/-! ### Kernel Test for Certificate Checker 1 (`K = 2, d = 3, Q0 = 7`) -/

/-- Witness table refuting all 6 non-diagonal lifts in `(ℤ/3)^2` for `Q0 = 7`. -/
def exampleTightCertK2 : (Fin 2 → Fin 3) → ℚ × ℚ × ℕ := fun m =>
  match (m 0).val, (m 1).val with
  | 1, 1 => (0, 1 / 6, 1)
  | 2, 2 => (0, 1 / 6, 2)
  | 1, 0 => (1 / 6, 1 / 3, 1)
  | 2, 0 => (1 / 6, 1 / 3, 2)
  | 0, 1 => (1 / 2, 2 / 3, 1)
  | 0, 2 => (1 / 2, 2 / 3, 2)
  | _, _ => (0, 0, 0)

theorem exampleTightCert_K2_valid :
    checkNonDiagRefuted 2 3 7 exampleTightCertK2 = true := by
  decide +kernel

theorem hypTightH_2_of_ge7 : ∀ Q ≥ 7, HypTightH 2 Q := by
  apply hypTightH_of_cert
  intro p e hp he hdvd hndvd
  have hp3 : p ∣ 3 := (dvd_pow_self p (by omega : e ≠ 0)).trans hdvd
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p hp3 with rfl | rfl
  · exact absurd rfl hp.ne_one
  · have he1 : e = 1 := by
      by_contra hne
      have he2 : 2 ≤ e := by omega
      have h9 : 9 ∣ 3 := (Nat.pow_dvd_pow 3 he2).trans hdvd
      revert h9; decide
    subst he1
    exact ⟨exampleTightCertK2, exampleTightCert_K2_valid⟩

/-! ## §2  Certificate Checker 2: Prime-Power Divisibility Tree (`LiftTree`) -/

/-- First-order `p`-adic lifting certificate tree proving `p ^ targetExp ∣ ∏ i, v i` for every
primitive counterexample `v : Fin K → ℕ` under `HypH K`. -/
inductive LiftTree (K : ℕ) where
  | dvdLeaf : LiftTree K
  | witnessLeaf (T : ℕ) : LiftTree K
  | allDivLeaf (d : ℕ) : LiftTree K
  | shiftLeaf (d : ℕ) : LiftTree K
  | step (p_step : ℕ) (children : List ((Fin K → ℕ) × LiftTree K)) : LiftTree K

/-- Largest exponent `e ≤ fuel` constructed by testing `p ^ (e + 1) ∣ g` up to `fuel`. -/
def maxPowDvd (p g : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    let e := maxPowDvd p g fuel
    if p ^ (e + 1) ∣ g then e + 1 else e

theorem pow_maxPowDvd_dvd (p g : ℕ) : ∀ fuel : ℕ, p ^ maxPowDvd p g fuel ∣ g
  | 0 => by simp [maxPowDvd]
  | fuel + 1 => by
    unfold maxPowDvd
    dsimp only
    split_ifs with h
    · exact h
    · exact pow_maxPowDvd_dvd p g fuel

/-- Check whether `T` is a `1 / M` grid witness for any `v` with `v i ≡ r i [MOD M]`. -/
def isGridWitnessAt (K M : ℕ) (r : Fin K → ℕ) (T : ℕ) : Bool :=
  decide (0 < M) &&
  allFin K fun i =>
    let rem := (T * (r i % M)) % M
    decide (M ≤ (K + 1) * rem) && decide (M ≤ (K + 1) * (M - rem))

/-- Search `T ∈ {0, …, M - 1}` for a `1 / M` grid witness for `r` mod `M`. -/
def hasGridWitness (K M : ℕ) (r : Fin K → ℕ) : Bool :=
  anyFin M fun T => isGridWitnessAt K M r T.val

/-- Check whether `r'` mod `M'` appears among `children`. -/
def inLiftChildren (K M' : ℕ) (r' : Fin K → ℕ) : List ((Fin K → ℕ) × LiftTree K) → Bool
  | [] => false
  | (rc, _) :: rest =>
    (allFin K fun i => rc i % M' == r' i % M') || inLiftChildren K M' r' rest

mutual
/-- **Certificate Checker 2 (`checkLiftTree`).**
Executable `Bool` checker verifying a `LiftTree K` at modulus `M` and residue vector `r`. -/
def checkLiftTree (K p targetExp M : ℕ) (r : Fin K → ℕ) : LiftTree K → Bool
  | .dvdLeaf =>
    decide (targetExp ≤ sumFin K (fun i => maxPowDvd p (Nat.gcd (r i) M) targetExp))
  | .witnessLeaf T =>
    isGridWitnessAt K M r T
  | .allDivLeaf d =>
    decide (2 ≤ d) && decide (d ∣ M) && allFin K (fun i => decide (d ∣ r i))
  | .shiftLeaf d =>
    decide (2 ≤ d) && decide (d ∣ M) &&
    anyFin K (fun i => decide (¬ d ∣ r i)) &&
    decide (sumFin K (fun i => if d ∣ r i then 0 else cost K d (r i)) < d)
  | .step p_step children =>
    let M' := p_step * M
    decide (0 < M) && decide (0 < p_step) &&
    checkLiftChildren K p targetExp M' children &&
    allVec K p_step fun δ =>
      let r' : Fin K → ℕ := fun i => r i % M + M * (δ i).val
      inLiftChildren K M' r' children || hasGridWitness K M' r'

/-- Recursively check every child subtree in `children`. -/
def checkLiftChildren (K p targetExp M' : ℕ) : List ((Fin K → ℕ) × LiftTree K) → Bool
  | [] => true
  | (rc, sub) :: rest =>
    checkLiftTree K p targetExp M' rc sub && checkLiftChildren K p targetExp M' rest
end

/-- Soundness of `isGridWitnessAt`: if `isGridWitnessAt K M r T = true` and `v i ≡ r i [MOD M]`,
then `t = T / M` witnesses `HasLR v`. -/
theorem hasLR_of_isGridWitnessAt {K M T : ℕ} {r v : Fin K → ℕ}
    (hw : isGridWitnessAt K M r T = true) (hmod : ∀ i, v i ≡ r i [MOD M]) :
    HasLR v := by
  unfold isGridWitnessAt at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at hw
  obtain ⟨hM, hall⟩ := hw
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine ⟨(T : ℝ) / (M : ℝ), fun i => ?_⟩
  obtain ⟨hlo, hhi⟩ := hall i
  set rem : ℕ := (T * (r i % M)) % M
  have hrem_eq : (T * v i) % M = rem := by
    dsimp only [rem]
    have h1 : T * v i ≡ T * (r i % M) [MOD M] :=
      ((hmod i).trans (Nat.mod_modEq (r i) M).symm).mul_left T
    exact h1
  have hrem_lt : rem < M := Nat.mod_lt _ hM
  have hdiv : T * v i = M * ((T * v i) / M) + rem := by
    rw [← hrem_eq]
    exact (Nat.div_add_mod (T * v i) M).symm
  have hreal : (T : ℝ) / (M : ℝ) * (v i : ℝ) =
      ((((T * v i) / M : ℕ) : ℤ) : ℝ) + (rem : ℝ) / (M : ℝ) := by
    have hcast : ((T * v i : ℕ) : ℝ) = (M : ℝ) * (((T * v i) / M : ℕ) : ℝ) + (rem : ℝ) := by
      exact_mod_cast hdiv
    have hmul : (T : ℝ) / (M : ℝ) * (v i : ℝ) = ((T * v i : ℕ) : ℝ) / (M : ℝ) := by
      push_cast; ring
    rw [hmul, hcast, Int.cast_natCast]
    field_simp
  rw [hreal]
  apply le_dist1_of_mem (((T * v i) / M : ℕ) : ℤ)
  · rw [div_le_div_iff₀ hKR hMR]
    have hloR : (M : ℝ) ≤ ((K : ℝ) + 1) * (rem : ℝ) := by exact_mod_cast hlo
    linarith
  · have hsub : 1 - 1 / ((K : ℝ) + 1) = (K : ℝ) / ((K : ℝ) + 1) := by field_simp; ring
    rw [hsub, div_le_div_iff₀ hMR hKR]
    have hhi' : M + (K + 1) * rem ≤ (K + 1) * M := by
      calc M + (K + 1) * rem
          ≤ (K + 1) * (M - rem) + (K + 1) * rem := Nat.add_le_add_right hhi _
        _ = (K + 1) * (M - rem + rem) := (Nat.mul_add _ _ _).symm
        _ = (K + 1) * M := by rw [Nat.sub_add_cancel hrem_lt.le]
    have hhiR : (M : ℝ) + ((K : ℝ) + 1) * (rem : ℝ) ≤ ((K : ℝ) + 1) * (M : ℝ) := by
      exact_mod_cast hhi'
    nlinarith

private theorem exists_mem_of_inLiftChildren {K M' : ℕ} {r' : Fin K → ℕ} :
    ∀ children : List ((Fin K → ℕ) × LiftTree K),
      inLiftChildren K M' r' children = true →
      ∃ rc sub, (rc, sub) ∈ children ∧ ∀ i : Fin K, rc i % M' = r' i % M'
  | [], h => by simp [inLiftChildren] at h
  | (rc, sub) :: rest, h => by
    unfold inLiftChildren at h
    rw [Bool.or_eq_true] at h
    rcases h with hhead | htail
    · simp only [allFin_eq_true, beq_iff_eq] at hhead
      exact ⟨rc, sub, List.mem_cons_self, hhead⟩
    · obtain ⟨rc', sub', hmem, heq⟩ := exists_mem_of_inLiftChildren rest htail
      exact ⟨rc', sub', List.mem_cons_of_mem _ hmem, heq⟩

private theorem checkLiftTree_of_mem_children {K p targetExp M' : ℕ}
    {rc : Fin K → ℕ} {sub : LiftTree K} :
    ∀ children : List ((Fin K → ℕ) × LiftTree K),
      checkLiftChildren K p targetExp M' children = true →
      (rc, sub) ∈ children →
      checkLiftTree K p targetExp M' rc sub = true
  | [], _, hmem => by simp at hmem
  | (rc₀, sub₀) :: rest, hchk, hmem => by
    unfold checkLiftChildren at hchk
    rw [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; exact hchk.1
    · exact checkLiftTree_of_mem_children rest hchk.2 htail

/-- Inductive soundness of `checkLiftTree` at arbitrary modulus `M` and residue vector `r`. -/
theorem prime_pow_dvd_prod_of_checkLiftTree_aux {K p targetExp : ℕ}
    (H : HypH K) {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ (t : LiftTree K) (M : ℕ) (r : Fin K → ℕ),
      (∀ i, v i ≡ r i [MOD M]) →
      checkLiftTree K p targetExp M r t = true →
      p ^ targetExp ∣ ∏ i, v i
  | .dvdLeaf, M, r, hmod, ht => by
    unfold checkLiftTree at ht
    rw [decide_eq_true_eq, sumFin_eq_sum] at ht
    let exps : Fin K → ℕ := fun i => maxPowDvd p (Nat.gcd (r i) M) targetExp
    have hdvd_i : ∀ i : Fin K, p ^ exps i ∣ v i := by
      intro i
      have h1 : p ^ exps i ∣ Nat.gcd (r i) M := pow_maxPowDvd_dvd p (Nat.gcd (r i) M) targetExp
      have h2 : Nat.gcd (r i) M = Nat.gcd (v i) M := (hmod i).symm.gcd_eq
      rw [h2] at h1
      exact h1.trans (Nat.gcd_dvd_left (v i) M)
    have hprod_dvd : (∏ i : Fin K, p ^ exps i) ∣ ∏ i : Fin K, v i :=
      Finset.prod_dvd_prod_of_dvd (fun i => p ^ exps i) v (fun i _ => hdvd_i i)
    rw [Finset.prod_pow_eq_pow_sum] at hprod_dvd
    exact (Nat.pow_dvd_pow p ht).trans hprod_dvd
  | .witnessLeaf T, M, r, hmod, ht => by
    exfalso
    exact hv.2 (hasLR_of_isGridWitnessAt ht hmod)
  | .allDivLeaf d, M, r, hmod, ht => by
    exfalso
    unfold checkLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    obtain ⟨⟨hd2, hdM⟩, hall⟩ := ht
    have hdv : ∀ i : Fin K, d ∣ v i := by
      intro i
      have hmod_d : v i ≡ r i [MOD d] := (hmod i).of_dvd hdM
      exact (hmod_d.dvd_iff (dvd_refl d)).mpr (hall i)
    have hd1 := hprim d hdv
    omega
  | .shiftLeaf d, M, r, hmod, ht => by
    exfalso
    unfold checkLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, anyFin_eq_true] at ht
    obtain ⟨⟨⟨hd2, hdM⟩, ⟨i₀, hi₀⟩⟩, hcost⟩ := ht
    rw [sumFin_cost_eq_filter] at hcost
    have hmod_d : ∀ i : Fin K, r i ≡ v i [MOD d] := fun i => ((hmod i).of_dvd hdM).symm
    have hE : ∃ i : Fin K, ¬ d ∣ v i :=
      ⟨i₀, fun h => hi₀ (((hmod_d i₀).dvd_iff (dvd_refl d)).mpr h)⟩
    have hcost_v : ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ d ∣ v i), cost K d (v i) < d := by
      rwa [← cost_sum_congr hmod_d]
    exact hv.2 (weighted_shift H v hv.1 d hd2 hE hcost_v)
  | .step p_step children, M, r, hmod, ht => by
    unfold checkLiftTree at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allVec_eq_true] at ht
    obtain ⟨⟨⟨hM, hp_step⟩, hch⟩, hcov⟩ := ht
    set M' := p_step * M
    let δ : Fin K → Fin p_step := fun i => ⟨(v i / M) % p_step, Nat.mod_lt _ hp_step⟩
    let r' : Fin K → ℕ := fun i => r i % M + M * (δ i).val
    have hmod' : ∀ i : Fin K, v i ≡ r' i [MOD M'] := by
      intro i
      dsimp only [r', δ, M']
      have hvi_mod : v i % M = r i % M := hmod i
      have hdiv1 : v i = M * (v i / M) + r i % M := by
        rw [← hvi_mod]; exact (Nat.div_add_mod (v i) M).symm
      have hdiv2 : v i / M = p_step * ((v i / M) / p_step) + (v i / M) % p_step :=
        (Nat.div_add_mod (v i / M) p_step).symm
      have hvi_eq : v i = (p_step * M) * ((v i / M) / p_step) +
          (r i % M + M * ((v i / M) % p_step)) := by
        calc v i = M * (p_step * ((v i / M) / p_step) + (v i / M) % p_step) + r i % M := by
              rw [← hdiv2]; exact hdiv1
          _ = (p_step * M) * ((v i / M) / p_step) + (r i % M + M * ((v i / M) % p_step)) := by
              ring
      have hr'_lt : r i % M + M * ((v i / M) % p_step) < p_step * M := by
        have h1 : r i % M < M := Nat.mod_lt _ hM
        have h2 : (v i / M) % p_step + 1 ≤ p_step := Nat.succ_le_of_lt (Nat.mod_lt _ hp_step)
        calc r i % M + M * ((v i / M) % p_step)
            < M + M * ((v i / M) % p_step) := Nat.add_lt_add_right h1 _
          _ = M * (((v i / M) % p_step) + 1) := by ring
          _ ≤ M * p_step := Nat.mul_le_mul_left M h2
          _ = p_step * M := Nat.mul_comm _ _
      change v i % (p_step * M) = (r i % M + M * ((v i / M) % p_step)) % (p_step * M)
      conv_lhs => rw [hvi_eq, Nat.mul_add_mod_self_left]
    have hδ := hcov δ
    rw [Bool.or_eq_true] at hδ
    rcases hδ with hin | hwit
    · obtain ⟨rc, sub, hmem, hrc⟩ := exists_mem_of_inLiftChildren children hin
      have hsub_ok : checkLiftTree K p targetExp M' rc sub = true :=
        checkLiftTree_of_mem_children children hch hmem
      have hmod_rc : ∀ i : Fin K, v i ≡ rc i [MOD M'] := fun i => (hmod' i).trans (hrc i).symm
      exact prime_pow_dvd_prod_of_checkLiftTree_aux H hv hprim sub M' rc hmod_rc hsub_ok
    · exfalso
      unfold hasGridWitness at hwit
      rw [anyFin_eq_true] at hwit
      obtain ⟨T, hT⟩ := hwit
      exact hv.2 (hasLR_of_isGridWitnessAt hT hmod')
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem hmem
  simp only [Prod.mk.sizeOf_spec] at hsz
  simp_wf
  omega

/-- **Soundness of Certificate Checker 2 (`prime_pow_dvd_prod_of_checkLiftTree`).**
If `checkLiftTree K p targetExp 1 (fun _ => 0) tree = true`, then under `HypH K`, every primitive
counterexample `v : Fin K → ℕ` satisfies `p ^ targetExp ∣ ∏ i, v i`. -/
theorem prime_pow_dvd_prod_of_checkLiftTree {K p targetExp : ℕ} {tree : LiftTree K}
    (htree : checkLiftTree K p targetExp 1 (fun _ => 0) tree = true)
    (H : HypH K) {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    p ^ targetExp ∣ ∏ i, v i :=
  prime_pow_dvd_prod_of_checkLiftTree_aux H hv hprim tree 1 (fun _ => 0)
    (fun i => Nat.mod_one (v i)) htree

/-- **Forced divisor `D16 = 882161280` from verified `2^7` and `3^4` trees.** -/
theorem D16_dvd_of_trees {t2 t3 : LiftTree 16}
    (ht2 : checkLiftTree 16 2 7 1 (fun _ => 0) t2 = true)
    (ht3 : checkLiftTree 16 3 4 1 (fun _ => 0) t3 = true)
    (H : HypH 16) {v : Fin 16 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    882161280 ∣ ∏ i, v i :=
  D16_dvd_of_two_three hv
    (prime_pow_dvd_prod_of_checkLiftTree ht2 H hv hprim)
    (prime_pow_dvd_prod_of_checkLiftTree ht3 H hv hprim)

/-- **Forced divisor `D17 = 1764322560` from verified `2^8` and `3^4` trees.** -/
theorem D17_dvd_of_trees {t2 t3 : LiftTree 17}
    (ht2 : checkLiftTree 17 2 8 1 (fun _ => 0) t2 = true)
    (ht3 : checkLiftTree 17 3 4 1 (fun _ => 0) t3 = true)
    (H : HypH 17) {v : Fin 17 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    1764322560 ∣ ∏ i, v i :=
  D17_dvd_of_two_three hv
    (prime_pow_dvd_prod_of_checkLiftTree ht2 H hv hprim)
    (prime_pow_dvd_prod_of_checkLiftTree ht3 H hv hprim)

/-! ## §3  Certificate Checker 3: Prime-Gate Dyadic Tree (`DyadicGateTree`) -/

/-- Dyadic lifting certificate tree verifying a root residue vector `r` mod `q` across binary
levels `M = 2 ^ e * q`. -/
inductive DyadicGateTree (K : ℕ) where
  | allEven : DyadicGateTree K
  | closed (d : ℕ) : DyadicGateTree K
  | tight (e' : ℕ) (b b' : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)) : DyadicGateTree K
  | branch (children : List ((Fin K → ℕ) × DyadicGateTree K)) : DyadicGateTree K

mutual
/-- Maximum lifting depth of a `DyadicGateTree`. -/
def DyadicGateTree.depth {K : ℕ} : DyadicGateTree K → ℕ
  | .allEven => 0
  | .closed _ => 0
  | .tight _ _ _ _ _ => 0
  | .branch children => DyadicGateTree.childrenDepth children + 1

/-- Maximum depth across a list of child subtrees. -/
def DyadicGateTree.childrenDepth {K : ℕ} : List ((Fin K → ℕ) × DyadicGateTree K) → ℕ
  | [] => 0
  | (_, sub) :: rest => max sub.depth (DyadicGateTree.childrenDepth rest)
end

/-- Check whether `T` is a `1 / M` grid witness for an integer vector `w : Fin K → ℤ`. -/
def isIntGridWitnessAt (K M : ℕ) (w : Fin K → ℤ) (T : ℕ) : Bool :=
  decide (0 < M) &&
  allFin K fun i =>
    let rem := ((T : ℤ) * w i) % (M : ℤ)
    decide ((M : ℤ) ≤ ((K + 1 : ℕ) : ℤ) * rem) &&
    decide ((M : ℤ) ≤ ((K + 1 : ℕ) : ℤ) * ((M : ℤ) - rem))

/-- Search odd times `T = 2 * k + 1 < 2 ^ (e + 1) * q` for a grid witness refuting `w'`. -/
def hasOddGridWitness (K q e : ℕ) (w' : Fin K → ℤ) : Bool :=
  let N := 2 ^ e * q
  let N' := 2 ^ (e + 1) * q
  anyFin N fun k => isIntGridWitnessAt K N' w' (2 * k.val + 1)

/-- Check whether `w'` mod `N'` appears among `children`. -/
def inDyadicChildren (K N' : ℕ) (w' : Fin K → ℤ) :
    List ((Fin K → ℕ) × DyadicGateTree K) → Bool
  | [] => false
  | (wc, _) :: rest =>
    (allFin K fun i => ((wc i : ℤ) % (N' : ℤ) == w' i % (N' : ℤ))) ||
    inDyadicChildren K N' w' rest

mutual
/-- **Certificate Checker 3 (`checkDyadicGate`).**
Executable `Bool` checker verifying a `DyadicGateTree K` at level `e` (`M = 2 ^ e * q`).
When `requireCoprime = true`, tight leaves enforce `Nat.Coprime (2 ^ e' * q) (K + 1)` (matching
`Criterion.Alt`). When `requireCoprime = false`, coprimality is omitted (supporting composite
`K + 1` such as `K = 17` via `HypTightH`). -/
def checkDyadicGate (K q Q0 : ℕ) (requireCoprime : Bool) (e : ℕ) (w : Fin K → ℤ) :
    DyadicGateTree K → Bool
  | .allEven =>
    decide (1 ≤ e) && allFin K fun i => decide ((2 : ℤ) ∣ w i)
  | .closed d =>
    decide (2 ≤ d) && decide (d ∣ 2 ^ e) &&
    let ρ : Fin K → ℕ := fun i => (w i % (d : ℤ)).toNat
    anyFin K (fun i => decide (¬ d ∣ ρ i)) &&
    decide (sumFin K (fun i => if d ∣ ρ i then 0 else cost K d (ρ i)) < d)
  | .tight e' b b' ε σ =>
    let Q := 2 ^ e' * q
    decide (e' ≤ e) && decide (Q0 ≤ Q) &&
    (!requireCoprime || decide (Nat.Coprime Q (K + 1))) &&
    ((b * b') % (Q : ℤ) == (1 : ℤ) % (Q : ℤ)) &&
    allFin K (fun i => (ε i == 1) || (ε i == -1)) &&
    allFin K (fun i =>
      (w i % (Q : ℤ) == (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) % (Q : ℤ)))
  | .branch children =>
    let N := 2 ^ e * q
    let N' := 2 ^ (e + 1) * q
    decide (0 < q) &&
    checkDyadicChildren K q Q0 requireCoprime (e + 1) children &&
    allBoolVec K fun δ =>
      let w' : Fin K → ℤ := fun i => w i % (N : ℤ) + (if δ i then (N : ℤ) else 0)
      inDyadicChildren K N' w' children || hasOddGridWitness K q e w'

/-- Recursively check every child subtree in `children` at level `e'`. -/
def checkDyadicChildren (K q Q0 : ℕ) (requireCoprime : Bool) (e' : ℕ) :
    List ((Fin K → ℕ) × DyadicGateTree K) → Bool
  | [] => true
  | (wc, sub) :: rest =>
    checkDyadicGate K q Q0 requireCoprime e' (fun i => (wc i : ℤ)) sub &&
    checkDyadicChildren K q Q0 requireCoprime e' rest
end

/-- Composite-`K + 1` counterpart of `Criterion.Alt`, omitting `Nat.Coprime (2 ^ e' * q) (K + 1)`
in alternative (iii) when `HypTightH K Q` is available. -/
def AltTightH (K q Q0 e : ℕ) (w : Fin K → ℤ) : Prop :=
  (1 ≤ e ∧ ∀ i, (2 : ℤ) ∣ w i) ∨
  Closed K (2 ^ e) w ∨
  ∃ e' : ℕ, e' ≤ e ∧ Q0 ≤ 2 ^ e' * q ∧ IsTightLift K (2 ^ e' * q) w

/-- Unified alternative predicate parameterized by `requireCoprime : Bool`. -/
def AltGen (K q Q0 : ℕ) (requireCoprime : Bool) (e : ℕ) (w : Fin K → ℤ) : Prop :=
  (1 ≤ e ∧ ∀ i, (2 : ℤ) ∣ w i) ∨
  Closed K (2 ^ e) w ∨
  ∃ e' : ℕ, e' ≤ e ∧ Q0 ≤ 2 ^ e' * q ∧
    (requireCoprime = true → Nat.Coprime (2 ^ e' * q) (K + 1)) ∧
    IsTightLift K (2 ^ e' * q) w

theorem altGen_true_iff {K q Q0 e : ℕ} {w : Fin K → ℤ} :
    AltGen K q Q0 true e w ↔ Alt K q Q0 e w := by
  unfold AltGen Alt
  simp

theorem altGen_false_iff {K q Q0 e : ℕ} {w : Fin K → ℤ} :
    AltGen K q Q0 false e w ↔ AltTightH K q Q0 e w := by
  unfold AltGen AltTightH
  simp

/-- Monotonicity + congruence of `AltGen` across any `e₁ ≤ e₂` (generalizes `Alt.lift`). -/
theorem AltGen.mono_congr {K q Q0 : ℕ} {requireCoprime : Bool} {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂)
    {w₁ w₂ : Fin K → ℤ} (h : AltGen K q Q0 requireCoprime e₁ w₁)
    (hcong : ∀ i, w₂ i ≡ w₁ i [ZMOD ((2 ^ e₁ * q : ℕ) : ℤ)]) :
    AltGen K q Q0 requireCoprime e₂ w₂ := by
  rcases h with ⟨he, heven⟩ | ⟨d, ρ, hd, hdl, hρ, hE, hsum⟩ |
    ⟨e', he', hQ, hcop, b, b', ε, σ, hbb, hε, hw⟩
  · left
    refine ⟨by omega, fun i => ?_⟩
    have h2N : (2 : ℤ) ∣ ((2 ^ e₁ * q : ℕ) : ℤ) := by
      push_cast
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have hmod2 : w₂ i ≡ w₁ i [ZMOD 2] := Int.ModEq.of_dvd h2N (hcong i)
    exact Int.modEq_zero_iff_dvd.mp (hmod2.trans (Int.modEq_zero_iff_dvd.mpr (heven i)))
  · right; left
    have hdN : (d : ℤ) ∣ ((2 ^ e₁ * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hdl q)
    exact ⟨d, ρ, hd, hdl.trans (Nat.pow_dvd_pow 2 hle),
      fun i => (hρ i).trans (Int.ModEq.of_dvd hdN (hcong i)).symm, hE, hsum⟩
  · right; right
    have hdvd : ((2 ^ e' * q : ℕ) : ℤ) ∣ ((2 ^ e₁ * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 he') (dvd_refl q))
    exact ⟨e', by omega, hQ, hcop, b, b', ε, σ, hbb, hε,
      fun i => (Int.ModEq.of_dvd hdvd (hcong i)).trans (hw i)⟩

/-- Soundness of `isIntGridWitnessAt`: refutes `WitnessFree K M w` at time `(T : ℤ)`. -/
theorem not_witnessFree_of_isIntGridWitnessAt {K M T : ℕ} {w : Fin K → ℤ}
    (hw : isIntGridWitnessAt K M w T = true) :
    ¬ WitnessFree K M w := by
  unfold isIntGridWitnessAt at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at hw
  obtain ⟨hM, hall⟩ := hw
  intro hWF
  obtain ⟨i, hi⟩ := hWF (T : ℤ)
  unfold BadAt at hi
  obtain ⟨hlo, hhi⟩ := hall i
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set rem : ℤ := ((T : ℤ) * w i) % (M : ℤ)
  set quot : ℤ := ((T : ℤ) * w i) / (M : ℤ)
  have hdiv : (T : ℤ) * w i = (M : ℤ) * quot + rem :=
    (Int.mul_ediv_add_emod ((T : ℤ) * w i) (M : ℤ)).symm
  have hreal : (((T : ℤ) * w i : ℤ) : ℝ) / (M : ℝ) = (quot : ℝ) + (rem : ℝ) / (M : ℝ) := by
    have hcast : (((T : ℤ) * w i : ℤ) : ℝ) = (M : ℝ) * (quot : ℝ) + (rem : ℝ) := by
      exact_mod_cast hdiv
    rw [hcast]
    field_simp
  have hge : 1 / ((K : ℝ) + 1) ≤ dist1 ((((T : ℤ) * w i : ℤ) : ℝ) / (M : ℝ)) := by
    rw [hreal]
    apply le_dist1_of_mem quot
    · rw [div_le_div_iff₀ hKR hMR]
      have hloR : (M : ℝ) ≤ ((K : ℝ) + 1) * (rem : ℝ) := by
        have h1 : ((M : ℤ) : ℝ) ≤ (((K + 1 : ℕ) : ℤ) * rem : ℤ) := by exact_mod_cast hlo
        push_cast at h1
        linarith
      linarith
    · have hsub : 1 - 1 / ((K : ℝ) + 1) = (K : ℝ) / ((K : ℝ) + 1) := by field_simp; ring
      rw [hsub, div_le_div_iff₀ hMR hKR]
      have hhi' : (M : ℤ) + ((K + 1 : ℕ) : ℤ) * rem ≤ ((K + 1 : ℕ) : ℤ) * (M : ℤ) := by
        linarith
      have hhiR : ((M : ℤ) : ℝ) + (((K + 1 : ℕ) : ℤ) * rem : ℤ) ≤
          (((K + 1 : ℕ) : ℤ) * (M : ℤ) : ℤ) := by exact_mod_cast hhi'
      push_cast at hhiR
      nlinarith
  linarith

private theorem exists_mem_of_inDyadicChildren {K N' : ℕ} {w' : Fin K → ℤ} :
    ∀ children : List ((Fin K → ℕ) × DyadicGateTree K),
      inDyadicChildren K N' w' children = true →
      ∃ wc sub, (wc, sub) ∈ children ∧ ∀ i : Fin K, (wc i : ℤ) ≡ w' i [ZMOD (N' : ℤ)]
  | [], h => by simp [inDyadicChildren] at h
  | (wc, sub) :: rest, h => by
    unfold inDyadicChildren at h
    rw [Bool.or_eq_true] at h
    rcases h with hhead | htail
    · simp only [allFin_eq_true, beq_iff_eq] at hhead
      exact ⟨wc, sub, List.mem_cons_self, hhead⟩
    · obtain ⟨wc', sub', hmem, heq⟩ := exists_mem_of_inDyadicChildren rest htail
      exact ⟨wc', sub', List.mem_cons_of_mem _ hmem, heq⟩

private theorem checkDyadicGate_of_mem_children {K q Q0 : ℕ} {requireCoprime : Bool} {e' : ℕ}
    {wc : Fin K → ℕ} {sub : DyadicGateTree K} :
    ∀ children : List ((Fin K → ℕ) × DyadicGateTree K),
      checkDyadicChildren K q Q0 requireCoprime e' children = true →
      (wc, sub) ∈ children →
      checkDyadicGate K q Q0 requireCoprime e' (fun i => (wc i : ℤ)) sub = true
  | [], _, hmem => by simp at hmem
  | (wc₀, sub₀) :: rest, hchk, hmem => by
    unfold checkDyadicChildren at hchk
    rw [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; exact hchk.1
    · exact checkDyadicGate_of_mem_children rest hchk.2 htail

private theorem depth_le_childrenDepth {K : ℕ} {wc : Fin K → ℕ} {sub : DyadicGateTree K} :
    ∀ children : List ((Fin K → ℕ) × DyadicGateTree K),
      (wc, sub) ∈ children →
      sub.depth ≤ DyadicGateTree.childrenDepth children
  | [], hmem => by simp at hmem
  | (_, sub₀) :: rest, hmem => by
    unfold DyadicGateTree.childrenDepth
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; exact le_max_left _ _
    · exact (depth_le_childrenDepth rest htail).trans (le_max_right _ _)

/-- Repeated `WitnessFree.of_double` across `e₁ ≤ e₂` (works even without `0 < q`). -/
private theorem witnessFree_of_pow_le {K q e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) {w : Fin K → ℤ}
    (h : WitnessFree K (2 ^ e₂ * q) w) : WitnessFree K (2 ^ e₁ * q) w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    have heq : 2 ^ (e₁ + (k + 1)) * q = 2 * (2 ^ (e₁ + k) * q) := by
      rw [show e₁ + (k + 1) = (e₁ + k) + 1 by omega, pow_succ']; ring
    rw [heq] at h
    exact WitnessFree.of_double h

/-- Inductive soundness of `checkDyadicGate` at any level `e` and target depth `E ≥ e + t.depth`. -/
theorem altGen_of_checkDyadicGate_aux {K q Q0 : ℕ} {requireCoprime : Bool} :
    ∀ (t : DyadicGateTree K) (e E : ℕ) (w w_top : Fin K → ℤ),
      e + t.depth ≤ E →
      checkDyadicGate K q Q0 requireCoprime e w t = true →
      (∀ i, w_top i ≡ w i [ZMOD ((2 ^ e * q : ℕ) : ℤ)]) →
      WitnessFree K (2 ^ E * q) w_top →
      AltGen K q Q0 requireCoprime E w_top
  | .allEven, e, E, w, w_top, hE, ht, hcong, _ => by
    unfold DyadicGateTree.depth at hE
    unfold checkDyadicGate at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_eq_true] at ht
    exact AltGen.mono_congr (by omega) (Or.inl ⟨ht.1, ht.2⟩) hcong
  | .closed d, e, E, w, w_top, hE, ht, hcong, _ => by
    unfold DyadicGateTree.depth at hE
    unfold checkDyadicGate at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, anyFin_eq_true] at ht
    obtain ⟨⟨hd2, hdl⟩, ⟨i₀, hi₀⟩, hcost⟩ := ht
    rw [sumFin_cost_eq_filter] at hcost
    let ρ : Fin K → ℕ := fun i => (w i % (d : ℤ)).toNat
    have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
    have hρ : ∀ i : Fin K, (ρ i : ℤ) ≡ w i [ZMOD (d : ℤ)] := by
      intro i
      change (ρ i : ℤ) % (d : ℤ) = w i % (d : ℤ)
      dsimp only [ρ]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ.ne'), Int.emod_emod]
    have hClosed : Closed K (2 ^ e) w := ⟨d, ρ, hd2, hdl, hρ, ⟨i₀, hi₀⟩, hcost⟩
    exact AltGen.mono_congr (by omega) (Or.inr (Or.inl hClosed)) hcong
  | .tight e' b b' ε σ, e, E, w, w_top, hE, ht, hcong, _ => by
    unfold DyadicGateTree.depth at hE
    unfold checkDyadicGate at ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      allFin_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨⟨he', hQ0⟩, hcop⟩, hbb'⟩, hε⟩, hw⟩ := ht
    have hcop' : requireCoprime = true → Nat.Coprime (2 ^ e' * q) (K + 1) := by
      intro hreq
      rcases hcop with hf | hc
      · rw [hreq] at hf; cases hf
      · exact hc
    have hTight : AltGen K q Q0 requireCoprime e w :=
      Or.inr (Or.inr ⟨e', he', hQ0, hcop', b, b', ε, σ, hbb', hε, hw⟩)
    exact AltGen.mono_congr (by omega) hTight hcong
  | .branch children, e, E, w, w_top, hE, ht, hcong, hWF => by
    unfold DyadicGateTree.depth at hE
    unfold checkDyadicGate at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, allBoolVec_eq_true] at ht
    obtain ⟨⟨hq, hch⟩, hcov⟩ := ht
    set N := 2 ^ e * q
    set N' := 2 ^ (e + 1) * q
    have hN_pos : 0 < N := Nat.mul_pos (by positivity) hq
    have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
    have hN'_eq : (N' : ℤ) = 2 * (N : ℤ) := by
      dsimp only [N', N]
      rw [pow_succ']
      push_cast; ring
    have hN'_pos : 0 < N' := Nat.mul_pos (by positivity) hq
    have hN'Z : (0 : ℤ) < (N' : ℤ) := by exact_mod_cast hN'_pos
    have hWF_N' : WitnessFree K N' w_top :=
      witnessFree_of_pow_le (by omega : e + 1 ≤ E) hWF
    let δ : Fin K → Bool := fun i => decide ((N : ℤ) ≤ w_top i % (N' : ℤ))
    let w' : Fin K → ℤ := fun i => w i % (N : ℤ) + (if δ i then (N : ℤ) else 0)
    have hw_top_w' : ∀ i : Fin K, w_top i ≡ w' i [ZMOD (N' : ℤ)] := by
      intro i
      set r₁ : ℤ := w_top i % (N' : ℤ)
      have hr₁_lo : 0 ≤ r₁ := Int.emod_nonneg _ hN'Z.ne'
      have hr₁_hi : r₁ < 2 * (N : ℤ) := by
        rw [← hN'_eq]; exact Int.emod_lt_of_pos _ hN'Z
      have hr₁_N : r₁ % (N : ℤ) = w i % (N : ℤ) := by
        have h1 : r₁ ≡ w_top i [ZMOD (N' : ℤ)] := Int.emod_emod (w_top i) (N' : ℤ)
        have h2 : r₁ ≡ w_top i [ZMOD (N : ℤ)] :=
          Int.ModEq.of_dvd ⟨2, by rw [hN'_eq]; ring⟩ h1
        exact h2.trans (hcong i)
      have hr₁_eq_w' : r₁ = w' i := by
        have hδ_val : δ i = decide ((N : ℤ) ≤ r₁) := rfl
        dsimp only [w']
        rw [hδ_val]
        by_cases hge : (N : ℤ) ≤ r₁
        · rw [decide_eq_true hge]
          simp only [↓reduceIte]
          have hsub_eq : (r₁ - (N : ℤ)) % (N : ℤ) = r₁ - (N : ℤ) :=
            Int.emod_eq_of_lt (by linarith) (by linarith)
          have hsub_mod : (r₁ - (N : ℤ)) % (N : ℤ) = r₁ % (N : ℤ) :=
            Int.sub_emod_right r₁ (N : ℤ)
          linarith
        · rw [decide_eq_false hge]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [add_zero, ← hr₁_N]
          exact (Int.emod_eq_of_lt hr₁_lo (by linarith)).symm
      change w_top i % (N' : ℤ) = w' i % (N' : ℤ)
      change r₁ = w' i % (N' : ℤ)
      rw [← hr₁_eq_w']
      exact (Int.emod_eq_of_lt hr₁_lo (by rwa [hN'_eq])).symm
    have hδ := hcov δ
    rw [Bool.or_eq_true] at hδ
    rcases hδ with hin | hwit
    · obtain ⟨wc, sub, hmem, hwc⟩ := exists_mem_of_inDyadicChildren children hin
      have hsub_ok : checkDyadicGate K q Q0 requireCoprime (e + 1) (fun i => (wc i : ℤ)) sub =
        true :=
        checkDyadicGate_of_mem_children children hch hmem
      have hsub_depth : sub.depth ≤ DyadicGateTree.childrenDepth children :=
        depth_le_childrenDepth children hmem
      have hcong_sub : ∀ i : Fin K, w_top i ≡ (wc i : ℤ) [ZMOD (N' : ℤ)] :=
        fun i => (hw_top_w' i).trans (hwc i).symm
      exact altGen_of_checkDyadicGate_aux sub (e + 1) E (fun i => (wc i : ℤ)) w_top
        (by omega) hsub_ok hcong_sub hWF
    · exfalso
      unfold hasOddGridWitness at hwit
      rw [anyFin_eq_true] at hwit
      obtain ⟨k, hk⟩ := hwit
      have hWF_w' : WitnessFree K N' w' :=
        (witnessFree_congr hN'_pos hw_top_w').mp hWF_N'
      exact not_witnessFree_of_isIntGridWitnessAt hk hWF_w'
termination_by t => sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem hmem
  simp only [Prod.mk.sizeOf_spec] at hsz
  simp_wf
  omega

/-- **Soundness of Certificate Checker 3 (`alt_of_checkDyadicGate`, `requireCoprime = true`).**
If `checkDyadicGate K q Q0 true 0 r t = true`, then at `e_max = t.depth`, every `w'` with
`w' ≡ r (mod q)` and `WitnessFree K (2 ^ t.depth * q) w'` satisfies `Alt K q Q0 t.depth w'`. -/
theorem alt_of_checkDyadicGate {K q Q0 : ℕ} {r : Fin K → ℤ} {t : DyadicGateTree K}
    (h : checkDyadicGate K q Q0 true 0 r t = true) :
    ∀ w' : Fin K → ℤ, (∀ i, w' i ≡ r i [ZMOD (q : ℤ)]) →
      WitnessFree K (2 ^ t.depth * q) w' → Alt K q Q0 t.depth w' := by
  intro w' hcong hWF
  rw [← altGen_true_iff]
  refine altGen_of_checkDyadicGate_aux t 0 t.depth r w' (by omega) h ?_ hWF
  simpa using hcong

/-- **Soundness of Certificate Checker 3 (`altTightH_of_checkDyadicGate`, `requireCoprime =
false`).**
Composite-`K + 1` variant (for `K = 17`): if `checkDyadicGate K q Q0 false 0 r t = true`, then
every `w'` with `w' ≡ r (mod q)` and `WitnessFree K (2 ^ t.depth * q) w'` satisfies
`AltTightH K q Q0 t.depth w'`. -/
theorem altTightH_of_checkDyadicGate {K q Q0 : ℕ} {r : Fin K → ℤ} {t : DyadicGateTree K}
    (h : checkDyadicGate K q Q0 false 0 r t = true) :
    ∀ w' : Fin K → ℤ, (∀ i, w' i ≡ r i [ZMOD (q : ℤ)]) →
      WitnessFree K (2 ^ t.depth * q) w' → AltTightH K q Q0 t.depth w' := by
  intro w' hcong hWF
  rw [← altGen_false_iff]
  refine altGen_of_checkDyadicGate_aux t 0 t.depth r w' (by omega) h ?_ hWF
  simpa using hcong

/-! ### Symmetry invariance (`foldClasses`) and Composite-`K+1` Divisibility Criterion -/

/-- `AltGen` is invariant under signed coordinate permutations (`w₁ i = ε i * w (σ i)`). -/
theorem AltGen.of_signs_perm {K q Q0 : ℕ} {requireCoprime : Bool} {e : ℕ}
    {w : Fin K → ℤ} {ε : Fin K → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {σ : Equiv.Perm (Fin K)}
    (h : AltGen K q Q0 requireCoprime e (fun i => ε i * w (σ i))) :
    AltGen K q Q0 requireCoprime e w := by
  have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
    intro i z; rcases hε i with h1 | h1 <;> rw [h1] <;> ring
  rcases h with ⟨he, heven⟩ | ⟨d, ρ, hd2, hdl, hρ, hE, hsum⟩ |
    ⟨e', he', hQ0, hcop, b, b', ε', σ', hbb', hε', hw⟩
  · left
    refine ⟨he, fun j => ?_⟩
    have h1 := heven (σ.symm j)
    have h2 : (2 : ℤ) ∣ ε (σ.symm j) * (ε (σ.symm j) * w (σ (σ.symm j))) :=
      dvd_mul_of_dvd_right h1 _
    rwa [hεsq, σ.apply_symm_apply] at h2
  · right; left
    have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
    let ρ' : Fin K → ℕ := fun j => (w j % (d : ℤ)).toNat
    have hρ' : ∀ j : Fin K, (ρ' j : ℤ) ≡ w j [ZMOD (d : ℤ)] := by
      intro j
      change (ρ' j : ℤ) % (d : ℤ) = w j % (d : ℤ)
      dsimp only [ρ']
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ.ne'), Int.emod_emod]
    have hgcd_eq : ∀ i : Fin K, Nat.gcd (ρ i) d = Nat.gcd (ρ' (σ i)) d := by
      intro i
      have hcong_i : (ρ i : ℤ) ≡ ε i * (ρ' (σ i) : ℤ) [ZMOD (d : ℤ)] :=
        (hρ i).trans ((hρ' (σ i)).symm.mul_left (ε i))
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong_i
      have h1 : (Int.gcd (ρ i : ℤ) (d : ℤ) : ℤ) ∣ (ρ' (σ i) : ℤ) := by
        have hg1 : (Int.gcd (ρ i : ℤ) (d : ℤ) : ℤ) ∣ (ρ i : ℤ) := Int.gcd_dvd_left _ _
        have hg2 : (Int.gcd (ρ i : ℤ) (d : ℤ) : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_right _ _
        have h3 : (Int.gcd (ρ i : ℤ) (d : ℤ) : ℤ) ∣ ε i * (ρ' (σ i) : ℤ) := by
          have heq : ε i * (ρ' (σ i) : ℤ) = (ρ i : ℤ) + (d : ℤ) * k := by linarith
          rw [heq]; exact dvd_add hg1 (dvd_mul_of_dvd_left hg2 k)
        have h4 := dvd_mul_of_dvd_right h3 (ε i)
        rwa [hεsq] at h4
      have h2 : (Int.gcd (ρ' (σ i) : ℤ) (d : ℤ) : ℤ) ∣ (ρ i : ℤ) := by
        have hg1 : (Int.gcd (ρ' (σ i) : ℤ) (d : ℤ) : ℤ) ∣ (ρ' (σ i) : ℤ) := Int.gcd_dvd_left _ _
        have hg2 : (Int.gcd (ρ' (σ i) : ℤ) (d : ℤ) : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_right _ _
        have heq : (ρ i : ℤ) = ε i * (ρ' (σ i) : ℤ) - (d : ℤ) * k := by linarith
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_left hg2 k)
      have hdvd1 : Nat.gcd (ρ i) d ∣ Nat.gcd (ρ' (σ i)) d := by
        apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
        exact Int.natCast_dvd_natCast.mp (by simpa [Int.gcd_natCast_natCast] using h1)
      have hdvd2 : Nat.gcd (ρ' (σ i)) d ∣ Nat.gcd (ρ i) d := by
        apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
        exact Int.natCast_dvd_natCast.mp (by simpa [Int.gcd_natCast_natCast] using h2)
      exact Nat.dvd_antisymm hdvd1 hdvd2
    have hdvd_iff : ∀ i : Fin K, d ∣ ρ i ↔ d ∣ ρ' (σ i) := by
      intro i
      rw [← Nat.gcd_eq_right_iff_dvd, ← Nat.gcd_eq_right_iff_dvd, hgcd_eq i]
    have hcost_eq : ∀ i : Fin K, cost K d (ρ i) = cost K d (ρ' (σ i)) := by
      intro i; unfold cost; rw [hgcd_eq i]
    obtain ⟨i₀, hi₀⟩ := hE
    refine ⟨d, ρ', hd2, hdl, hρ', ⟨σ i₀, fun h => hi₀ ((hdvd_iff i₀).mpr h)⟩, ?_⟩
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬ d ∣ ρ' j), cost K d (ρ' j) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ d ∣ ρ i), cost K d (ρ i) := by
      simp_rw [Finset.sum_filter]
      rw [← Equiv.sum_comp σ]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hd_i : d ∣ ρ i
      · have hd_i' : d ∣ ρ' (σ i) := (hdvd_iff i).mp hd_i
        simp [hd_i, hd_i']
      · have hd_i' : ¬ d ∣ ρ' (σ i) := fun h => hd_i ((hdvd_iff i).mpr h)
        simp [hd_i, hd_i', hcost_eq i]
    rw [hsum_eq]
    exact hsum
  · right; right
    refine ⟨e', he', hQ0, hcop, b, b',
      fun j => ε (σ.symm j) * ε' (σ.symm j), σ.symm.trans σ', hbb', ?_, ?_⟩
    · intro j
      rcases hε (σ.symm j) with h1 | h1 <;> rcases hε' (σ.symm j) with h2 | h2 <;>
        simp [h1, h2]
    · intro j
      have hw_i := (hw (σ.symm j)).mul_left (ε (σ.symm j))
      rw [hεsq, σ.apply_symm_apply] at hw_i
      have heq : ε (σ.symm j) * (b * (ε' (σ.symm j) * (((σ' (σ.symm j) : ℕ) : ℤ) + 1))) =
          b * ((ε (σ.symm j) * ε' (σ.symm j)) * ((((σ.symm.trans σ') j : ℕ) : ℤ) + 1)) := by
        simp only [Equiv.trans_apply]
        ring
      rwa [heq] at hw_i

private theorem exists_equiv_of_finset_map_eq {α β γ : Type*}
    {f : α → γ} {g : β → γ} (s : Finset α) :
    ∀ t : Finset β, s.val.map f = t.val.map g →
      ∃ e : {x // x ∈ s} ≃ {y // y ∈ t}, ∀ x, g (e x).val = f x.val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t h
    have ht0 : t.val.map g = 0 := h.symm
    have ht_emp : t = ∅ := Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp ht0)
    subst ht_emp
    exact ⟨{ toFun := fun x => nomatch x.property
             invFun := fun y => nomatch y.property
             left_inv := fun x => nomatch x.property
             right_inv := fun y => nomatch y.property },
           fun x => nomatch x.property⟩
  | @insert a s ha ih =>
    intro t h
    have hins_s : (insert a s).val = a ::ₘ s.val := Finset.insert_val_of_notMem ha
    rw [hins_s, Multiset.map_cons] at h
    have hfa_mem : f a ∈ t.val.map g := by
      rw [← h]; exact Multiset.mem_cons_self (f a) _
    obtain ⟨b, hb_val, hgb⟩ := Multiset.mem_map.mp hfa_mem
    have hb : b ∈ t := hb_val
    have ht_eq : insert b (t.erase b) = t := Finset.insert_erase hb
    have hb_not : b ∉ t.erase b := Finset.notMem_erase b t
    have hins_t : t.val = b ::ₘ (t.erase b).val := by
      conv_lhs => rw [← ht_eq]
      exact Finset.insert_val_of_notMem hb_not
    rw [hins_t, Multiset.map_cons, hgb] at h
    have htail : s.val.map f = (t.erase b).val.map g :=
      (Multiset.cons_inj_right (f a)).mp h
    obtain ⟨e', he'⟩ := ih (t.erase b) htail
    refine ⟨{
      toFun := fun x =>
        if hxa : x.val = a then ⟨b, hb⟩
        else
          let y := e' ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hxa⟩
          ⟨y.val, Finset.mem_of_mem_erase y.property⟩
      invFun := fun y =>
        if hyb : y.val = b then ⟨a, Finset.mem_insert_self a s⟩
        else
          let x := e'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hyb, y.property⟩⟩
          ⟨x.val, Finset.mem_insert_of_mem x.property⟩
      left_inv := fun x => by
        dsimp only
        by_cases hxa : x.val = a
        · simp only [hxa, ↓reduceDIte]
          ext; exact hxa.symm
        · simp only [hxa, ↓reduceDIte]
          have hne_b : (e' ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hxa⟩).val ≠ b :=
              by
            intro heq
            have hmem_eb := (e' ⟨x.val,
                (Finset.mem_insert.mp x.property).resolve_left hxa⟩).property
            rw [heq] at hmem_eb
            exact hb_not hmem_eb
          simp only [hne_b, ↓reduceDIte]
          let x' : {z // z ∈ s} := ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hxa⟩
          exact Subtype.ext (congrArg (fun z : {z // z ∈ s} => z.val) (e'.symm_apply_apply x'))
      right_inv := fun y => by
        dsimp only
        by_cases hyb : y.val = b
        · simp only [hyb, ↓reduceDIte]
          exact Subtype.ext hyb.symm
        · simp only [hyb, ↓reduceDIte]
          have hne_a : (e'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hyb, y.property⟩⟩).val ≠ a := by
            intro heq
            have hmem_s := (e'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hyb, y.property⟩⟩).property
            rw [heq] at hmem_s
            exact ha hmem_s
          simp only [hne_a, ↓reduceDIte]
          let y' : {z // z ∈ t.erase b} := ⟨y.val, Finset.mem_erase.mpr ⟨hyb, y.property⟩⟩
          exact Subtype.ext (congrArg (fun z : {z // z ∈ t.erase b} => z.val) (e'.apply_symm_apply
            y'))
    }, fun x => ?_⟩
    simp only [Equiv.coe_fn_mk]
    split_ifs with hxa
    · dsimp only
      rw [hxa]
      exact hgb
    · exact he' ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hxa⟩

/-- Equal folded class multisets mod `q > 0` imply congruence mod `q` up to signs and a
coordinate permutation. -/
theorem exists_signs_perm_of_foldClasses_eq {K q : ℕ} (hq : 0 < q) {w r : Fin K → ℤ}
    (hfold : foldClasses q w = foldClasses q r) :
    ∃ (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, ε i * w (σ i) ≡ r i [ZMOD (q : ℤ)] := by
  unfold foldClasses at hfold
  obtain ⟨e, he⟩ :=
    exists_equiv_of_finset_map_eq (Finset.univ : Finset (Fin K)) Finset.univ hfold.symm
  let σ : Equiv.Perm (Fin K) :=
    { toFun := fun i => (e ⟨i, Finset.mem_univ i⟩).val
      invFun := fun j => (e.symm ⟨j, Finset.mem_univ j⟩).val
      left_inv := fun i => by simp
      right_inv := fun j => by simp }
  have hcls : ∀ i : Fin K, classOf q (w (σ i)) = classOf q (r i) :=
    fun i => he ⟨i, Finset.mem_univ i⟩
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hex : ∀ i : Fin K, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * w (σ i) ≡ r i [ZMOD (q : ℤ)] := by
    intro i
    have hci := hcls i
    unfold classOf at hci
    set a := (w (σ i) % (q : ℤ)).toNat
    set b := (r i % (q : ℤ)).toNat
    have ha_lo : 0 ≤ w (σ i) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have ha_hi : w (σ i) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
    have hb_lo : 0 ≤ r i % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have hb_hi : r i % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
    have haZ : (a : ℤ) = w (σ i) % (q : ℤ) := Int.toNat_of_nonneg ha_lo
    have hbZ : (b : ℤ) = r i % (q : ℤ) := Int.toNat_of_nonneg hb_lo
    have ha_lt : a < q := by omega
    have hb_lt : b < q := by omega
    have hab : a = b ∨ a + b = q := by omega
    rcases hab with heq | hsum
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_mul]
      change w (σ i) % (q : ℤ) = r i % (q : ℤ)
      rw [← haZ, ← hbZ, heq]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hsumZ : (a : ℤ) + (b : ℤ) = (q : ℤ) := by exact_mod_cast hsum
      have h1 : (-1 : ℤ) * w (σ i) ≡ -(a : ℤ) [ZMOD (q : ℤ)] := by
        have hm : w (σ i) ≡ (a : ℤ) [ZMOD (q : ℤ)] := by
          change w (σ i) % (q : ℤ) = (a : ℤ) % (q : ℤ)
          rw [haZ, Int.emod_emod]
        simpa using hm.mul_left (-1 : ℤ)
      have h2 : -(a : ℤ) ≡ (b : ℤ) [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨1, by linarith⟩
      have h3 : (b : ℤ) ≡ r i [ZMOD (q : ℤ)] := by
        change (b : ℤ) % (q : ℤ) = r i % (q : ℤ)
        rw [hbZ, Int.emod_emod]
      exact (h1.trans h2).trans h3
  choose ε hε_sign hε_mod using hex
  exact ⟨ε, σ, hε_sign, hε_mod⟩

/-- `foldClasses`-level soundness of `checkDyadicGate` (`requireCoprime = true`): certifying one
representative vector `r` certifies the entire folded multiset class `foldClasses q r`. -/
theorem alt_of_checkDyadicGate_fold {K q Q0 : ℕ} (hq : 0 < q) {r : Fin K → ℤ}
    {t : DyadicGateTree K} (h : checkDyadicGate K q Q0 true 0 r t = true) :
    ∀ w : Fin K → ℤ, WitnessFree K (2 ^ t.depth * q) w →
      foldClasses q w = foldClasses q r → Alt K q Q0 t.depth w := by
  intro w hWF hfold
  obtain ⟨ε, σ, hε, hcong⟩ := exists_signs_perm_of_foldClasses_eq hq hfold
  have hWF' : WitnessFree K (2 ^ t.depth * q) (fun i => ε i * w (σ i)) :=
    (hWF.perm σ).signs ε hε
  have hAlt' : Alt K q Q0 t.depth (fun i => ε i * w (σ i)) :=
    alt_of_checkDyadicGate h _ hcong hWF'
  exact altGen_true_iff.mp (AltGen.of_signs_perm hε (altGen_true_iff.mpr hAlt'))

/-- `foldClasses`-level soundness of `checkDyadicGate` (`requireCoprime = false`): composite-`K + 1`
variant certifying the entire folded multiset class `foldClasses q r`. -/
theorem altTightH_of_checkDyadicGate_fold {K q Q0 : ℕ} (hq : 0 < q) {r : Fin K → ℤ}
    {t : DyadicGateTree K} (h : checkDyadicGate K q Q0 false 0 r t = true) :
    ∀ w : Fin K → ℤ, WitnessFree K (2 ^ t.depth * q) w →
      foldClasses q w = foldClasses q r → AltTightH K q Q0 t.depth w := by
  intro w hWF hfold
  obtain ⟨ε, σ, hε, hcong⟩ := exists_signs_perm_of_foldClasses_eq hq hfold
  have hWF' : WitnessFree K (2 ^ t.depth * q) (fun i => ε i * w (σ i)) :=
    (hWF.perm σ).signs ε hε
  have hAlt' : AltTightH K q Q0 t.depth (fun i => ε i * w (σ i)) :=
    altTightH_of_checkDyadicGate h _ hcong hWF'
  exact altGen_false_iff.mp (AltGen.of_signs_perm hε (altGen_false_iff.mpr hAlt'))

/-- **Composite-`K + 1` Divisibility Criterion (`criterion_tightH`).**
Generalizes `Criterion.criterion` by replacing `Tight K Q0` + `Nat.Coprime (2 ^ e' * q) (K + 1)`
with `∀ Q ≥ Q0, HypTightH K Q` + `AltTightH`, directly supporting `K = 17` (`K + 1 = 18`). -/
theorem criterion_tightH {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K) (Q0 : ℕ)
    (hTH : ∀ Q ≥ Q0, HypTightH K Q) {α : Type*} (cls : (Fin K → ℤ) → α)
    (hcls : ∀ w w' : Fin K → ℤ, (∀ i, w i ≡ w' i [ZMOD (q : ℤ)]) → cls w = cls w')
    (R : Set α)
    (hR : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, cls (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin K → ℤ,
      WitnessFree K (2 ^ e * q) w → cls w = r → AltTightH K q Q0 e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact h
  have hq2 : q ≠ 2 := by omega
  by_contra hnd
  have hnd' : ∀ i, ¬ (q : ℤ) ∣ ((v i : ℕ) : ℤ) := by
    intro i hi
    exact hnd ((Int.natCast_dvd_natCast.mp hi).trans
      (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  have hWF1 : WitnessFree K q (fun i => (v i : ℤ)) := witnessFree_of_counterexample v hv.2 q
  obtain ⟨a, hmem⟩ := hR (fun i => (v i : ℤ)) hnd' hWF1
  obtain ⟨e, he⟩ := hcert _ hmem
  have hcopN : Nat.Coprime (2 ^ e) q :=
    Nat.Coprime.pow_left e ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  obtain ⟨x0, y0, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcopN
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℤ, b0 = a * (x0 * ((2 ^ e : ℕ) : ℤ)) + y0 * (q : ℤ) := ⟨_, rfl⟩
  have hb0q : b0 ≡ a [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨a * y0 - y0, by rw [hb0]; linear_combination -a * hxy⟩
  have hb0l : b0 ≡ 1 [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨x0 - a * x0, by rw [hb0]; linear_combination -hxy⟩
  have hWF : WitnessFree K (2 ^ e * q) (fun i => b0 * (v i : ℤ)) :=
    (witnessFree_of_counterexample v hv.2 (2 ^ e * q)).smul b0
  have hclsEq : cls (fun i => b0 * (v i : ℤ)) = cls (fun i => a * (v i : ℤ)) :=
    hcls _ _ (fun i => hb0q.mul_right _)
  rcases he _ hWF hclsEq with ⟨he1, heven⟩ | ⟨d, ρ, hd2, hdl, hρ, hEx, hsum⟩ |
    ⟨e', he'e, hQ0, b, b', ε, σ, hbb', hε, hw⟩
  · have h2dvd : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
      push_cast; exact dvd_pow_self 2 (by omega)
    have hb0two : b0 ≡ 1 [ZMOD 2] := Int.ModEq.of_dvd h2dvd hb0l
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hb0two
    have hcop2 : IsCoprime (2 : ℤ) b0 := ⟨k, 1, by linear_combination (-1 : ℤ) * hk⟩
    have hall : ∀ i, 2 ∣ v i := by
      intro i
      exact_mod_cast hcop2.dvd_of_dvd_mul_left (heven i)
    have h21 := hprim 2 hall
    omega
  · have hdL : (d : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdl
    have hmod : ∀ i, ρ i ≡ v i [MOD d] := by
      intro i
      have h2 : b0 * (v i : ℤ) ≡ (v i : ℤ) [ZMOD (d : ℤ)] := by
        simpa using (Int.ModEq.of_dvd hdL hb0l).mul_right (v i : ℤ)
      exact Int.natCast_modEq_iff.mp ((hρ i).trans h2)
    have hE' : ∃ i, ¬ d ∣ v i :=
      hEx.imp fun i hi h => hi (((hmod i).dvd_iff (dvd_refl d)).mpr h)
    have hcost' : ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ v i), cost K d (v i) < d := by
      rwa [← cost_sum_congr hmod]
    exact hv.2 (weighted_shift H v hv.1 d hd2 hE' hcost')
  · -- Tight lift at `Q = 2 ^ e' * q`: show `b0` is invertible mod `Q` and apply
    -- `tight_lift_hasLR_of_H`
    set Q := 2 ^ e' * q
    have hqQ : (q : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left q (2 ^ e'))
    have hnd_b0 : ¬ (q : ℤ) ∣ b0 := by
      intro hqb0
      let i₀ : Fin K := ⟨0, hKpos⟩
      have hw0_q : b0 * (v i₀ : ℤ) ≡ b * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1)) [ZMOD (q : ℤ)] :=
        Int.ModEq.of_dvd hqQ (hw i₀)
      have hbb'_q : b * b' ≡ 1 [ZMOD (q : ℤ)] := Int.ModEq.of_dvd hqQ hbb'
      have hdvd_rhs : (q : ℤ) ∣ b * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1)) :=
        Int.modEq_zero_iff_dvd.mp
          (hw0_q.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hqb0 _)))
      have hdvd_b' : (q : ℤ) ∣ b * b' * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1)) := by
        have h1 := dvd_mul_of_dvd_right hdvd_rhs b'
        rwa [show b' * (b * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1))) =
          b * b' * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1)) by ring] at h1
      have hdvd_eps : (q : ℤ) ∣ ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1) := by
        have hmod0 : b * b' * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1)) ≡
            1 * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1)) [ZMOD (q : ℤ)] :=
          hbb'_q.mul_right _
        rw [one_mul] at hmod0
        exact Int.modEq_zero_iff_dvd.mp (hmod0.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_b'))
      have hεsq : ε i₀ * (ε i₀ * (((σ i₀ : ℕ) : ℤ) + 1)) = ((σ i₀ : ℕ) : ℤ) + 1 := by
        rcases hε i₀ with h1 | h1 <;> rw [h1] <;> ring
      have hdvd_coord : (q : ℤ) ∣ ((σ i₀ : ℕ) : ℤ) + 1 := by
        have h1 := dvd_mul_of_dvd_right hdvd_eps (ε i₀)
        rwa [hεsq] at h1
      have hdvd_nat : q ∣ (σ i₀ : ℕ) + 1 := by exact_mod_cast hdvd_coord
      have hle : q ≤ (σ i₀ : ℕ) + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd_nat
      have hlt : (σ i₀ : ℕ) < K := (σ i₀).isLt
      omega
    have hcop_b0_q : IsCoprime b0 (q : ℤ) := by
      have hnd_nat : ¬ q ∣ b0.natAbs := fun h => hnd_b0 (Int.natCast_dvd.mpr h)
      have hcop_nat : Nat.Coprime b0.natAbs q := (hq.coprime_iff_not_dvd.mpr hnd_nat).symm
      obtain ⟨u, v', huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_nat
      rcases Int.natAbs_eq b0 with hb0_pos | hb0_neg
      · exact ⟨u, v', by rw [hb0_pos]; exact huv⟩
      · have hneg : (b0.natAbs : ℤ) = -b0 := by omega
        exact ⟨-u, v', by rw [hneg] at huv; linear_combination huv⟩
    have hcop_b0_2 : IsCoprime b0 ((2 ^ e' : ℕ) : ℤ) := by
      have hdvd2 : ((2 ^ e' : ℕ) : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 he'e)
      have hb0_2' : b0 ≡ 1 [ZMOD ((2 ^ e' : ℕ) : ℤ)] := Int.ModEq.of_dvd hdvd2 hb0l
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hb0_2'
      exact ⟨1, k, by linear_combination -hk⟩
    have hcop_b0_Q : IsCoprime b0 (Q : ℤ) := by
      have hQcast : (Q : ℤ) = ((2 ^ e' : ℕ) : ℤ) * (q : ℤ) := by push_cast [Q]; ring
      rw [hQcast]
      exact hcop_b0_2.mul_right hcop_b0_q
    obtain ⟨b0', yQ, hb0'⟩ := hcop_b0_Q
    have hb0_inv : b0 * b0' ≡ 1 [ZMOD (Q : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨yQ, by linear_combination -hb0'⟩
    have hlift_v : IsTightLift K Q (fun i => (v i : ℤ)) := by
      refine ⟨b0' * b, b' * b0, ε, σ, ?_, hε, fun i => ?_⟩
      · have hprod : (b0' * b) * (b' * b0) = (b0 * b0') * (b * b') := by ring
        rw [hprod]
        simpa using hb0_inv.mul hbb'
      · have h1 : b0' * (b0 * (v i : ℤ)) ≡
            b0' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) [ZMOD (Q : ℤ)] :=
          (hw i).mul_left b0'
        have h2 : (v i : ℤ) ≡ b0' * (b0 * (v i : ℤ)) [ZMOD (Q : ℤ)] := by
          have hm := (hb0_inv.symm).mul_right (v i : ℤ)
          simpa [mul_comm, mul_left_comm, mul_assoc] using hm
        exact h2.trans (by simpa [mul_assoc] using h1)
    exact hv.2 (tight_lift_hasLR_of_H (hTH Q hQ0) hprim hlift_v)

/-- `foldClasses` specialization of `criterion_tightH` for composite `K + 1` (such as `K = 17`). -/
theorem criterion_fold_tightH {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K) (Q0 : ℕ)
    (hTH : ∀ Q ≥ Q0, HypTightH K Q) (R : Set (Multiset ℕ))
    (hR : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin K → ℤ,
      WitnessFree K (2 ^ e * q) w → foldClasses q w = r → AltTightH K q Q0 e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  criterion_tightH hq hqK H Q0 hTH (foldClasses q) foldClasses_congr R hR hcert v hv hprim

end LonelyRunner
