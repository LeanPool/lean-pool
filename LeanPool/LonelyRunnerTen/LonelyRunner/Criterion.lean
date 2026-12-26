/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.Push
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift

/-!
# T4  Divisibility criterion

Vectors mod `N` are represented by integer vectors `w : Fin K → ℤ`; every notion below depends only
on `w` mod the relevant modulus (`badAt_congr`, `witnessFree_congr`), so this is the same as
working in `(ℤ/N)^K`.  Levels are `l = 2^e`, moduli `N = 2^e * q`.

* `BadAt K N w T i`, `WitnessFree K N w`.
* Lemma A  `witnessFree_of_counterexample`  (any modulus `N`).
* Lemma B  `WitnessFree.smul` (any integer multiplier), `witnessFree_smul_iff` (units),
           `WitnessFree.signs`, `WitnessFree.perm`.
* Lemma C  `even_times_bad`;  monotonicity `WitnessFree.of_double`.
* `Closed K l w`       : the weighted shift lemma applies to `w` mod `d` for some `d ∣ l`, `d ≥ 2`.
* `Tight K Q0`         : the Tight lemma, as a named hypothesis.
* `IsTightLift K Q w`  : `w ≡ b·(ε_i·σ(i))` mod `Q` with `b` a unit mod `Q`.
* `Alt K q Q0 e w`     : the three alternatives (i), (ii), (iii) at level `2^e`.
* `Alt.lift`           : the alternatives are inherited by lifts to level `2^(e+1)`.
* `criterion`          : the theorem.

## Two corrections to the statement in the brief (see README, "Findings")

1. Alternative (i) "all coordinates of `w` are even" is stated **with `e ≥ 1`** (level `l ≥ 2`).
   At level 1 the modulus `q` is odd and parity is not defined mod `q`.
2. Alternative (iii) is stated **with `gcd(l'q, K+1) = 1`**.  The proof needs it twice (CRT for
   `c ≡ 1 mod K+1`, and `Tight_K` only speaks about `Q` coprime to `K+1`).  For `K = 16` it is
   automatic (`coprime_two_pow_mul_of_prime`); for `K = 17` it forces `l' = 1`.

Two generalisations that cost nothing:
* the classes of a vector are abstracted to any map `cls` that only depends on `w` mod `q`
  (`foldClasses` is the brief's folding `c ~ -c` to `1..(q-1)/2`);
* "R meets every orbit under units mod q" is only used in the form: every level-one cover `c`
  has *some* integer multiple `a·c` with classes in `R`.
-/

@[expose] public section

namespace LonelyRunner

/-- `w` is bad at time `T` in coordinate `i`, at modulus `N`: `‖T w_i / N‖ < 1/(K+1)`. -/
def BadAt (K N : ℕ) (w : Fin K → ℤ) (T : ℤ) (i : Fin K) : Prop :=
  dist1 (((T * w i : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)

/-- Witness-free at modulus `N`: every time has a bad coordinate. -/
def WitnessFree (K N : ℕ) (w : Fin K → ℤ) : Prop := ∀ T : ℤ, ∃ i, BadAt K N w T i

/-- Badness only depends on `w` mod `N`. -/
theorem badAt_congr {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ}
    (h : ∀ i, w i ≡ w' i [ZMOD (N : ℤ)]) (T : ℤ) (i : Fin K) :
    BadAt K N w T i ↔ BadAt K N w' T i := by
  unfold BadAt
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hk' : (w' i : ℝ) = (w i : ℝ) + (N : ℝ) * (k : ℝ) := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at h1
    linarith
  have e : ((T * w' i : ℤ) : ℝ) / (N : ℝ)
      = ((T * w i : ℤ) : ℝ) / (N : ℝ) + ((T * k : ℤ) : ℝ) := by
    rw [div_add' _ _ _ hNr]
    congr 1
    push_cast
    rw [hk']
    ring
  rw [e, dist1_add_int]

theorem witnessFree_congr {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ}
    (h : ∀ i, w i ≡ w' i [ZMOD (N : ℤ)]) : WitnessFree K N w ↔ WitnessFree K N w' := by
  unfold WitnessFree
  exact forall_congr' fun T => exists_congr fun i => badAt_congr hN h T i

/-- **Lemma A (reduction).**  A vector without the LR property is witness-free at every modulus. -/
theorem witnessFree_of_counterexample {K : ℕ} (v : Fin K → ℕ) (hv : ¬ HasLR v) (N : ℕ) :
    WitnessFree K N (fun i => (v i : ℤ)) := by
  intro T
  by_contra hcon
  push Not at hcon
  apply hv
  refine ⟨(T : ℝ) / (N : ℝ), fun i => ?_⟩
  have h := hcon i
  unfold BadAt at h
  have h' := not_lt.mp h
  have e : (T : ℝ) / (N : ℝ) * (v i : ℝ) = ((T * (v i : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
    push_cast
    ring
  rw [e]
  exact h'

/-- **Lemma B (multiplication).**  Witness-freeness is preserved by multiplying all coordinates by
an integer `b` (time `T` for `b·w` is time `b T` for `w`). -/
theorem WitnessFree.smul {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K N w) (b : ℤ) :
    WitnessFree K N (fun i => b * w i) := by
  intro T
  obtain ⟨i, hi⟩ := h (T * b)
  refine ⟨i, ?_⟩
  have e : T * (b * w i) = T * b * w i := by ring
  change dist1 (((T * (b * w i) : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)
  rw [e]
  exact hi

/-- Lemma B for units: multiplying by `b` invertible mod `N` preserves witness-freeness. -/
theorem witnessFree_smul_iff {K N : ℕ} (hN : 0 < N) {w : Fin K → ℤ} {b c : ℤ}
    (hbc : b * c ≡ 1 [ZMOD (N : ℤ)]) :
    WitnessFree K N (fun i => b * w i) ↔ WitnessFree K N w := by
  constructor
  · intro h
    have h1 : WitnessFree K N (fun i => c * (b * w i)) := h.smul c
    refine (witnessFree_congr hN (fun i => ?_)).mp h1
    have h2 := hbc.mul_right (w i)
    rw [one_mul] at h2
    have e : c * (b * w i) = b * c * w i := by ring
    change c * (b * w i) ≡ w i [ZMOD (N : ℤ)]
    rw [e]
    exact h2
  · intro h
    exact h.smul b

/-- **Lemma B (signs).** -/
theorem WitnessFree.signs {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K N w) (ε : Fin K → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : WitnessFree K N (fun i => ε i * w i) := by
  intro T
  obtain ⟨i, hi⟩ := h T
  refine ⟨i, ?_⟩
  unfold BadAt at hi
  change dist1 (((T * (ε i * w i) : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)
  rcases hε i with h1 | h1
  · rw [h1, one_mul]
    exact hi
  · have e : ((T * (-1 * w i) : ℤ) : ℝ) / (N : ℝ) = -(((T * w i : ℤ) : ℝ) / (N : ℝ)) := by
      push_cast
      ring
    rw [h1, e, dist1_neg]
    exact hi

/-- **Lemma B (permutations).** -/
theorem WitnessFree.perm {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K N w)
    (σ : Equiv.Perm (Fin K)) : WitnessFree K N (fun i => w (σ i)) := by
  intro T
  obtain ⟨i, hi⟩ := h T
  refine ⟨σ.symm i, ?_⟩
  change dist1 (((T * w (σ (σ.symm i)) : ℤ) : ℝ) / (N : ℝ)) < 1 / ((K : ℝ) + 1)
  rw [Equiv.apply_symm_apply]
  exact hi

/-- Time `2T` on the `2N` grid is time `T` on the `N` grid. -/
theorem badAt_double {K N : ℕ} (w : Fin K → ℤ) (T : ℤ) (i : Fin K) :
    BadAt K (2 * N) w (2 * T) i ↔ BadAt K N w T i := by
  unfold BadAt
  have e : ((2 * T * w i : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) = ((T * w i : ℤ) : ℝ) / (N : ℝ) := by
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [e]

/-- **Lemma C (even times).**  If `w` is witness-free mod `N` and `w' ≡ w` mod `N`, then `w'` is bad
at every even time of the `2N` grid. -/
theorem even_times_bad {K N : ℕ} (hN : 0 < N) {w w' : Fin K → ℤ} (h : WitnessFree K N w)
    (hcong : ∀ i, w' i ≡ w i [ZMOD (N : ℤ)]) (T : ℤ) : ∃ i, BadAt K (2 * N) w' (2 * T) i := by
  obtain ⟨i, hi⟩ := h T
  exact ⟨i, (badAt_double w' T i).mpr ((badAt_congr hN hcong T i).mpr hi)⟩

/-- **Monotonicity.**  Witness-free mod `2N` implies witness-free mod `N`. -/
theorem WitnessFree.of_double {K N : ℕ} {w : Fin K → ℤ} (h : WitnessFree K (2 * N) w) :
    WitnessFree K N w := by
  intro T
  obtain ⟨i, hi⟩ := h (2 * T)
  exact ⟨i, (badAt_double w T i).mp hi⟩

/-! ### The three alternatives -/

/-- (ii) `w` mod `l` is closed: for some `d ∣ l`, `d ≥ 2`, the weighted shift lemma applies to the
residues `ρ` of `w` mod `d`. -/
def Closed (K l : ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ (d : ℕ) (ρ : Fin K → ℕ), 2 ≤ d ∧ d ∣ l ∧ (∀ i, (ρ i : ℤ) ≡ w i [ZMOD (d : ℤ)]) ∧
    (∃ i, ¬ d ∣ ρ i) ∧
    ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ ρ i), cost K d (ρ i) < d

/-- The Tight lemma `Tight_K(Q0)`, as a named hypothesis. -/
def Tight (K Q0 : ℕ) : Prop :=
  ∀ Q : ℕ, Q0 ≤ Q → Nat.Coprime Q (K + 1) → ∀ x : Fin K → ℤ,
    (∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) →
    (¬ ∀ j, ((K + 1 : ℕ) : ℤ) ∣ x j) →
    ∃ t : ℝ, ∀ j, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x j : ℝ))

/-- (iii) tight lift at modulus `Q`: `w ≡ b·(ε_1 σ(1), …, ε_K σ(K))` with `b` a unit mod `Q`
(`b'` is its inverse), signs `ε`, and a permutation `σ` (coordinates are `1..K`, hence the `+1`). -/
def IsTightLift (K Q : ℕ) (w : Fin K → ℤ) : Prop :=
  ∃ (b b' : ℤ) (ε : Fin K → ℤ) (σ : Equiv.Perm (Fin K)),
    b * b' ≡ 1 [ZMOD (Q : ℤ)] ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i, w i ≡ b * (ε i * (((σ i : ℕ) : ℤ) + 1)) [ZMOD (Q : ℤ)]

/-- The three alternatives at level `l = 2^e` for a vector `w` mod `2^e q`. -/
def Alt (K q Q0 e : ℕ) (w : Fin K → ℤ) : Prop :=
  (1 ≤ e ∧ ∀ i, (2 : ℤ) ∣ w i) ∨
  Closed K (2 ^ e) w ∨
  ∃ e' : ℕ, e' ≤ e ∧ Q0 ≤ 2 ^ e' * q ∧ Nat.Coprime (2 ^ e' * q) (K + 1) ∧
    IsTightLift K (2 ^ e' * q) w

/-- **Inheritance.**  If an alternative holds for `w` at level `2^e`, it holds at level `2^(e+1)`
for every lift `w' ≡ w (mod 2^e q)`.  Together with `WitnessFree.of_double` this is what lets a
depth-first lifting stop at the first level where an alternative holds. -/
theorem Alt.lift {K q Q0 e : ℕ} {w w' : Fin K → ℤ} (h : Alt K q Q0 e w)
    (hcong : ∀ i, w' i ≡ w i [ZMOD ((2 ^ e * q : ℕ) : ℤ)]) : Alt K q Q0 (e + 1) w' := by
  unfold Alt at h ⊢
  rcases h with ⟨he, heven⟩ | ⟨d, ρ, hd, hdl, hρ, hE, hsum⟩ |
    ⟨e', he', hQ, hcop, b, b', ε, σ, hbb, hε, hw⟩
  · left
    refine ⟨by omega, fun i => ?_⟩
    have h2N : (2 : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) := by
      push_cast
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have hmod2 : w' i ≡ w i [ZMOD 2] := Int.ModEq.of_dvd h2N (hcong i)
    exact Int.modEq_zero_iff_dvd.mp (hmod2.trans (Int.modEq_zero_iff_dvd.mpr (heven i)))
  · right; left
    have hdN : (d : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hdl q)
    exact ⟨d, ρ, hd, hdl.trans (pow_dvd_pow 2 (Nat.le_add_right e 1)),
      fun i => (hρ i).trans (Int.ModEq.of_dvd hdN (hcong i)).symm, hE, hsum⟩
  · right; right
    have hdvd : ((2 ^ e' * q : ℕ) : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul (pow_dvd_pow 2 he') (dvd_refl q))
    exact ⟨e', by omega, hQ, hcop, b, b', ε, σ, hbb, hε,
      fun i => (Int.ModEq.of_dvd hdvd (hcong i)).trans (hw i)⟩

/-- The weighted cost sum only depends on the residues mod `d`. -/
theorem cost_sum_congr {K d : ℕ} {ρ v : Fin K → ℕ} (h : ∀ i, ρ i ≡ v i [MOD d]) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ ρ i), cost K d (ρ i) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ v i), cost K d (v i) := by
  have hf : Finset.univ.filter (fun i => ¬ d ∣ ρ i)
      = Finset.univ.filter (fun i => ¬ d ∣ v i) := by
    apply Finset.filter_congr
    intro i _
    rw [(h i).dvd_iff (dvd_refl d)]
  rw [hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold cost
  rw [(h i).gcd_eq]

/-- For `K + 1` an odd prime (e.g. `K = 16`) the coprimality in alternative (iii) is automatic. -/
theorem coprime_two_pow_mul_of_prime {K q : ℕ} (hK : (K + 1).Prime) (hK2 : K + 1 ≠ 2)
    (hq : q.Prime) (hqK : K + 1 < q) (e : ℕ) : Nat.Coprime (2 ^ e * q) (K + 1) := by
  have h1 : Nat.Coprime (K + 1) (2 ^ e) :=
    Nat.Coprime.pow_right e ((Nat.coprime_primes hK Nat.prime_two).mpr hK2)
  have h2 : Nat.Coprime (K + 1) q := (Nat.coprime_primes hK hq).mpr (by omega)
  exact (Nat.Coprime.mul_right h1 h2).symm

/-! ### The criterion -/

/-- **Divisibility criterion (T4).**  Assume (H_K) and `Tight_K(Q0)`.  Let `cls` assign to a vector
its classes mod `q`, let `R` be a set of classes such that every level-one cover has an integer
multiple with classes in `R`, and suppose that for each `r ∈ R` there is a level `2^e` at which
every witness-free vector with classes `r` satisfies one of the alternatives (i), (ii), (iii).
Then every primitive counterexample `v` has `q ∣ ∏ v`. -/
theorem criterion {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K) (Q0 : ℕ)
    (hT : Tight K Q0) {α : Type*} (cls : (Fin K → ℤ) → α)
    (hcls : ∀ w w' : Fin K → ℤ, (∀ i, w i ≡ w' i [ZMOD (q : ℤ)]) → cls w = cls w')
    (R : Set α)
    (hR : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, cls (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin K → ℤ,
      WitnessFree K (2 ^ e * q) w → cls w = r → Alt K q Q0 e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  -- `K ≥ 1`, hence `q ≥ 3`
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      exact (hv.2 ⟨0, fun i => i.elim0⟩).elim
    · exact h
  have hq2 : q ≠ 2 := by omega
  by_contra hnd
  have hnd' : ∀ i, ¬ (q : ℤ) ∣ ((v i : ℕ) : ℤ) := by
    intro i hi
    exact hnd ((Int.natCast_dvd_natCast.mp hi).trans
      (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  -- level one: the classes of `a·v` lie in `R`
  have hWF1 : WitnessFree K q (fun i => (v i : ℤ)) := witnessFree_of_counterexample v hv.2 q
  obtain ⟨a, hmem⟩ := hR (fun i => (v i : ℤ)) hnd' hWF1
  obtain ⟨e, he⟩ := hcert _ hmem
  -- CRT: `b0 ≡ a (mod q)`, `b0 ≡ 1 (mod 2^e)`
  have hcopN : Nat.Coprime (2 ^ e) q :=
    Nat.Coprime.pow_left e ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  obtain ⟨x0, y0, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcopN
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℤ, b0 = a * (x0 * ((2 ^ e : ℕ) : ℤ)) + y0 * (q : ℤ) := ⟨_, rfl⟩
  have hb0q : b0 ≡ a [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr (Dvd.intro (a * y0 - y0) (by rw [hb0]; linear_combination a * hxy))
  have hb0l : b0 ≡ 1 [ZMOD ((2 ^ e : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr (Dvd.intro (x0 - a * x0) (by rw [hb0]; linear_combination hxy))
  -- the vector `w = b0·v` at level `2^e`
  have hWF : WitnessFree K (2 ^ e * q) (fun i => b0 * (v i : ℤ)) :=
    (witnessFree_of_counterexample v hv.2 (2 ^ e * q)).smul b0
  have hclsEq : cls (fun i => b0 * (v i : ℤ)) = cls (fun i => a * (v i : ℤ)) :=
    hcls _ _ (fun i => hb0q.mul_right _)
  rcases he _ hWF hclsEq with ⟨he1, heven⟩ | ⟨d, ρ, hd2, hdl, hρ, hEx, hsum⟩ |
    ⟨e', _, hQ0, hcopQ, b, b', ε, σ, hbb', hε, hw⟩
  · -- (i) all coordinates even: contradicts primitivity, because `b0` is odd
    have h2dvd : (2 : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := by
      push_cast
      exact dvd_pow_self 2 (by omega)
    have hb0two : b0 ≡ 1 [ZMOD 2] := Int.ModEq.of_dvd h2dvd hb0l
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hb0two
    have hcop2 : IsCoprime (2 : ℤ) b0 := ⟨k, 1, by linear_combination (-1 : ℤ) * hk⟩
    have hall : ∀ i, 2 ∣ v i := by
      intro i
      have h1 : (2 : ℤ) ∣ b0 * (v i : ℤ) := heven i
      have h2 : (2 : ℤ) ∣ (v i : ℤ) := hcop2.dvd_of_dvd_mul_left h1
      exact_mod_cast h2
    have h21 := hprim 2 hall
    omega
  · -- (ii) closed: the weighted shift lemma gives `v` the LR property
    have hdL : (d : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdl
    have hmod : ∀ i, ρ i ≡ v i [MOD d] := by
      intro i
      have h1 : (ρ i : ℤ) ≡ b0 * (v i : ℤ) [ZMOD (d : ℤ)] := hρ i
      have h2 : b0 * (v i : ℤ) ≡ (v i : ℤ) [ZMOD (d : ℤ)] := by
        have h3 := (Int.ModEq.of_dvd hdL hb0l).mul_right (v i : ℤ)
        rw [one_mul] at h3
        exact h3
      exact Int.natCast_modEq_iff.mp (h1.trans h2)
    have hE' : ∃ i, ¬ d ∣ v i :=
      hEx.imp fun i hi h => hi (((hmod i).dvd_iff (dvd_refl d)).mpr h)
    have hcost' : ∑ i ∈ Finset.univ.filter (fun i => ¬ d ∣ v i), cost K d (v i) < d := by
      rw [← cost_sum_congr hmod]
      exact hsum
    exact hv.2 (weighted_shift H v hv.1 d hd2 hE' hcost')
  · -- (iii) tight lift: reduce to `Tight_K`
    obtain ⟨x2, y2, h2⟩ := Nat.isCoprime_iff_coprime.mpr hcopQ
    obtain ⟨c, hc⟩ : ∃ c : ℤ,
        c = b' * b0 * (y2 * ((K + 1 : ℕ) : ℤ)) + x2 * ((2 ^ e' * q : ℕ) : ℤ) := ⟨_, rfl⟩
    have hcQ : c ≡ b' * b0 [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr (Dvd.intro (b' * b0 * x2 - x2)
        (by rw [hc]; linear_combination (b' * b0) * h2))
    have hcK : c ≡ 1 [ZMOD ((K + 1 : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr (Dvd.intro (y2 - b' * b0 * y2)
        (by rw [hc]; linear_combination h2))
    have hw' : ∀ i, b0 * (v i : ℤ) ≡ b * (ε i * (((σ i : ℕ) : ℤ) + 1))
        [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := hw
    have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
      intro i z
      rcases hε i with h | h <;> rw [h] <;> ring
    -- the vector `x_j = ε_i · c · v_i` with `i = σ⁻¹ j`
    obtain ⟨x, hxdef⟩ : ∃ x : Fin K → ℤ,
        x = fun j => ε (σ.symm j) * (c * (v (σ.symm j) : ℤ)) := ⟨_, rfl⟩
    have hxσ : ∀ i, x (σ i) = ε i * (c * (v i : ℤ)) := by
      intro i
      rw [hxdef]
      simp
    have hxmod : ∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := by
      intro j
      obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
      rw [hxσ i]
      have h1 : c * (v i : ℤ) ≡ b' * b0 * (v i : ℤ) [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] :=
        hcQ.mul_right _
      have h2' : b' * b0 * (v i : ℤ) ≡ b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1)))
          [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := by
        have h := (hw' i).mul_left b'
        rw [← mul_assoc] at h
        exact h
      have h3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) ≡ ε i * (((σ i : ℕ) : ℤ) + 1)
          [ZMOD ((2 ^ e' * q : ℕ) : ℤ)] := by
        have h := hbb'.mul_right (ε i * (((σ i : ℕ) : ℤ) + 1))
        rw [one_mul] at h
        have e3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1)))
            = b * b' * (ε i * (((σ i : ℕ) : ℤ) + 1)) := by ring
        rw [e3]
        exact h
      have h4 := ((h1.trans h2').trans h3).mul_left (ε i)
      rw [hεsq] at h4
      exact h4
    have hxnd : ¬ ∀ j, ((K + 1 : ℕ) : ℤ) ∣ x j := by
      intro hall
      have hdiv : ∀ i, K + 1 ∣ v i := by
        intro i
        have h1 : ((K + 1 : ℕ) : ℤ) ∣ ε i * (c * (v i : ℤ)) := by
          have h := hall (σ i)
          rw [hxσ i] at h
          exact h
        have h2' : ((K + 1 : ℕ) : ℤ) ∣ c * (v i : ℤ) := by
          have h := Dvd.dvd.mul_left h1 (ε i)
          rw [hεsq] at h
          exact h
        have h3 : ((K + 1 : ℕ) : ℤ) ∣ (1 - c) * (v i : ℤ) :=
          Dvd.dvd.mul_right (Int.modEq_iff_dvd.mp hcK) _
        have h4 : ((K + 1 : ℕ) : ℤ) ∣ c * (v i : ℤ) + (1 - c) * (v i : ℤ) := dvd_add h2' h3
        have e4 : c * (v i : ℤ) + (1 - c) * (v i : ℤ) = (v i : ℤ) := by ring
        rw [e4] at h4
        exact Int.natCast_dvd_natCast.mp h4
      have hK1 := hprim (K + 1) hdiv
      omega
    obtain ⟨t, ht⟩ := hT (2 ^ e' * q) hQ0 hcopQ x hxmod hxnd
    apply hv.2
    refine ⟨t * (c : ℝ), fun i => ?_⟩
    have h := ht (σ i)
    rw [hxσ i] at h
    rcases hε i with h1 | h1
    · rw [h1] at h
      have e5 : t * ((1 * (c * (v i : ℤ)) : ℤ) : ℝ) = t * (c : ℝ) * (v i : ℝ) := by
        push_cast
        ring
      rw [e5] at h
      exact h
    · rw [h1] at h
      have e5 : t * ((-1 * (c * (v i : ℤ)) : ℤ) : ℝ) = -(t * (c : ℝ) * (v i : ℝ)) := by
        push_cast
        ring
      rw [e5, dist1_neg] at h
      exact h

/-! ### The concrete classes of the brief -/

/-- The class of a residue mod `q`, folded by `c ~ -c` to `0..(q-1)/2`. -/
def classOf (q : ℕ) (x : ℤ) : ℕ := min (x % (q : ℤ)).toNat (q - (x % (q : ℤ)).toNat)

/-- The multiset of classes of a vector. -/
def foldClasses {K : ℕ} (q : ℕ) (w : Fin K → ℤ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin K)).val.map (fun i => classOf q (w i))

theorem foldClasses_congr {K q : ℕ} (w w' : Fin K → ℤ)
    (h : ∀ i, w i ≡ w' i [ZMOD (q : ℤ)]) : foldClasses q w = foldClasses q w' := by
  unfold foldClasses
  congr 1
  funext i
  unfold classOf
  rw [show w i % (q : ℤ) = w' i % (q : ℤ) from h i]

/-- The criterion with the classes of the brief (`K`-multisets of folded residues). -/
theorem criterion_fold {K q : ℕ} (hq : q.Prime) (hqK : K + 1 < q) (H : HypH K) (Q0 : ℕ)
    (hT : Tight K Q0) (R : Set (Multiset ℕ))
    (hR : ∀ c : Fin K → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree K q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin K → ℤ,
      WitnessFree K (2 ^ e * q) w → foldClasses q w = r → Alt K q Q0 e w)
    (v : Fin K → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  criterion hq hqK H Q0 hT (foldClasses q) foldClasses_congr R hR hcert v hv hprim

end LonelyRunner
