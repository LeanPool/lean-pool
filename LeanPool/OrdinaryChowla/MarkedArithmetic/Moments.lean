/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Erase.CRT
public import LeanPool.OrdinaryChowla.MarkedArithmetic.CRT
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Patterns
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moments -/

@[expose] public section
noncomputable section

/-! ## Radical -/

section

open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} {P U H N : ℝ}

/-- Squarefree product of the primes in `S` when `S` consists of primes. -/
def rad (S : Finset ℕ) := Erase.modulus S

lemma rad_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) : 0 < rad S :=
  Erase.modulus_pos hs

lemma rad_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) {x : ℤ}
    (h : ∀ p ∈ S, (p : ℤ) ∣ x) : (rad S : ℤ) ∣ x := by
  rw [rad, Erase.modulus, Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p : ℤ))
    (fun p hp q hq hn => ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hn).isCoprime) h

lemma cost_bound (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (rad S : ℝ)⁻¹ ≤ cost R S := by
  rw [rad, Erase.modulus, Nat.cast_prod, ← prod_inv_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  unfold exceptionalCost
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).pos)
  · exact le_rfl

lemma cost_saving (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hpr : p ∈ R) (hp : p ∈ S) (hl : P ≤ p) (hp0 : 0 < P) :
    (rad S : ℝ)⁻¹ ≤ P⁻¹ * cost R S := by
  have he : rad S = p * rad (S.erase p) := (mul_prod_erase _ _ hp).symm
  have hc : cost R S = cost R (S.erase p) := by
    unfold cost
    rw [← mul_prod_erase S _ hp, show exceptionalCost R p = 1 from ite_eq_left hpr, one_mul]
  rw [he, hc, Nat.cast_mul, mul_inv]
  exact mul_le_mul (inv_anti₀ hp0 hl)
    (cost_bound _ _ (fun q hq => hs _ (mem_of_mem_erase hq))) (by positivity) (by positivity)

variable [Fintype ι] {A : ι → Finset ℕ}

lemma Data.rad_mod (h : Data A P U H N) (v : Tuple A) :
    rad (primes v) ∣ modulus v := by
  apply Int.natCast_dvd_natCast.mp
  apply rad_dvd (fun p hp => (h.mem v hp).1)
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun i => (v i : ℕ)) hi)

lemma Data.repeated (h : Data A P U H N) (v : Tuple A) {i j : ι} (hne : i ≠ j)
    (he : (v i : ℕ) = v j) :
    (v i : ℕ) * rad (primes v) ∣ modulus v := by
  classical
  have ha : rad (primes v) ∣ ∏ k ∈ univ.erase i, (v k : ℕ) := by
    apply Int.natCast_dvd_natCast.mp
    apply rad_dvd (fun p hp => (h.mem v hp).1)
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    apply Int.natCast_dvd_natCast.mpr
    by_cases hki : k = i
    · rw [hki, he]
      exact dvd_prod_of_mem (fun k => (v k : ℕ)) (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
    · exact dvd_prod_of_mem (fun k => (v k : ℕ)) (mem_erase.mpr ⟨hki, hk⟩)
  rw [modulus, ← mul_prod_erase _ _ (mem_univ i)]
  exact mul_dvd_mul_left _ ha

lemma Data.repeated_saving (h : Data A P U H N) (R : Finset ℕ) (v : Tuple A)
    {i j : ι} (hne : i ≠ j) (he : (v i : ℕ) = v j) :
    (modulus v : ℝ)⁻¹ ≤ P⁻¹ * cost R (primes v) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hv : 0 < (v i : ℕ) * rad (primes v) :=
    Nat.mul_pos (h.prime i _ (v i).property).pos (rad_pos (fun p hp => (h.mem v hp).1))
  have hle := Nat.le_of_dvd (h.mod_pos v) (h.repeated v hne he)
  apply (inv_anti₀ (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hle)).trans
  rw [Nat.cast_mul, mul_inv]
  exact mul_le_mul (inv_anti₀ hp (h.minimum i _ (v i).property))
    (cost_bound _ _ (fun p hp => (h.mem v hp).1)) (by positivity) (by positivity)

end Chowla.MarkedArithmetic

end

/-! ## Shared -/

section

open Finset
namespace Chowla.MarkedArithmetic

open Real
variable {κ ι : Type} [Fintype κ] [Fintype ι]
variable {A : ι → Finset ℕ} {P U H N : ℝ}

/-- The exceptional primes are the prime divisors of nonzero pair differences. -/
def bad (z : κ → ℤ) := (univ : Finset (κ × κ)).biUnion
  (fun e => (z e.1 - z e.2).natAbs.primeFactors)

lemma bad_mem {z : κ → ℤ} (hz : Function.Injective z) {i j : κ} (hij : i ≠ j)
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ z i - z j) :
    p ∈ bad z := by
  refine mem_biUnion.mpr ⟨(i, j), mem_univ _, Nat.mem_primeFactors.mpr ⟨hp, ?_, ?_⟩⟩
  · simpa using Int.natAbs_dvd_natAbs.mpr hd
  · exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hz.ne hij))

lemma card_factors_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hn : (n : ℝ) ≤ exp L) :
    (n.primeFactors.card : ℝ) ≤ 2 * L := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp only [h, Nat.primeFactors_zero, card_empty, Nat.cast_zero]; positivity
  have h2 : 2 ^ (n.primeFactors.card) ≤ n := by
    apply le_trans _ (Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have he := log_le_log (show (0 : ℝ) < 2 ^ n.primeFactors.card by positivity)
    ((show (2 : ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast h2).trans hn)
  rw [log_pow, log_exp] at he
  have hlog := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [log_inv] at hlog
  have hh : (1 : ℝ) / 2 ≤ log 2 := by linarith only [hlog]
  linarith only [he, mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg n.primeFactors.card : (0 : ℝ) ≤ n.primeFactors.card)]

lemma bad_card {z : κ → ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i j, ((z i - z j).natAbs : ℝ) ≤ exp L) :
    ((bad z).card : ℝ) ≤ (Fintype.card κ : ℝ) ^ 2 * (2 * L) := by
  unfold bad
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have he : (Fintype.card κ : ℝ) ^ 2 * (2 * L) = ∑ _i : κ × κ, 2 * L := by
    simp [Fintype.card_prod, sq]
  rw [he]
  exact sum_le_sum fun i _ => card_factors_le hL (hz i.1 i.2)

/-- Tuple modulus associated to each row. -/
def row (v : κ → Tuple A) := fun k => modulus (v k)

omit [Fintype κ] in
lemma slot_dvd (v : κ → Tuple A) (k : κ) (i : ι) : (v k i : ℕ) ∣ row v k :=
  dvd_prod_of_mem (fun i => (v k i : ℕ)) (mem_univ i)

lemma Data.coset (h : Data A P U H N) (v : κ → Tuple A) (z : κ → ℤ)
    {x y : ℤ} (hx : ∀ k, (row v k : ℤ) ∣ x + z k) (hy : ∀ k, (row v k : ℤ) ∣ y + z k) :
    (rad (primes (flatten κ A v)) : ℤ) ∣ x - y := by
  apply rad_dvd (fun p hp => ((h.matrix κ).mem _ hp).1)
  intro p hp
  obtain ⟨⟨k, i⟩, _, rfl⟩ := mem_image.mp hp
  have hd := Int.natCast_dvd_natCast.mpr (slot_dvd v k i)
  simpa only [add_sub_add_right_eq_sub] using! hd.trans (dvd_sub (hx k) (hy k))

lemma Data.event_upper (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsol : ∀ x : ℤ, (∀ k, (row v k : ℤ) ∣ x + z k) →
      (rad (primes (flatten κ A v)) : ℝ)⁻¹ ≤ c) :
    ∑ t ∈ range n, event (row v) z (a + t) ≤ 1 + n * c := by
  by_cases hx : ∃ x : ℤ, ∀ k, (row v k : ℤ) ∣ x + z k
  · obtain ⟨x, hx⟩ := hx
    let d := rad (primes (flatten κ A v))
    have hd : 0 < d := rad_pos (fun p hp => ((h.matrix κ).mem _ hp).1)
    calc
      (∑ t ∈ range n, event (row v) z (a + t)) ≤ ∑ t ∈ range n, if (d : ℤ) ∣ a - x + t then
        (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro t ht
        by_cases ht' : ∀ k, (row v k : ℤ) ∣ a + t + z k
        · rw [event_yes ht', ← add_sub_right_comm a (t : ℤ) x, ite_eq_left (h.coset v z ht' hx)]
        · rw [event_no ht']
          split <;> simp
      _ ≤ n * (d : ℝ)⁻¹ + 1 := Divisors.sum_shift_dvd_le _ _ hd
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsol x hx) (by positivity))
  · push Not at hx
    have hzero (t : ℕ) : event (row v) z (a + t) = 0 :=
      event_no (fun hh => by obtain ⟨k, hk⟩ := hx (a + t); exact hk (hh k))
    simp only [hzero, sum_const_zero]
    positivity

/-- A repeated label in two different rows is the only obstruction to
the exact independent density formula. Repeated labels within one row
are kept with their full powers, covered by Chinese remaindering. -/
lemma Data.event_distinct (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (hz : Function.Injective z) (a : ℤ) (n : ℕ) :
    |(∑ t ∈ range n, event (row v) z (a + t)) -
      n * (modulus (flatten κ A v) : ℝ)⁻¹| ≤
      1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hc : 0 ≤ P⁻¹ * cost (bad z) (primes (flatten κ A v)) :=
    mul_nonneg (by positivity) (cost_nonneg ..)
  by_cases hne : ∀ k m : κ, k ≠ m → ∀ i j : ι, (v k i : ℕ) ≠ v m j
  · have hco : Pairwise (Function.onFun Nat.Coprime (row v)) := by
      intro k m hkm
      apply Nat.Coprime.prod_right (s:=fun j => (v m j : ℕ))
      intro j _
      apply Nat.Coprime.prod_left (s:=fun i => (v k i : ℕ))
      intro i _
      exact (Nat.coprime_primes (h.prime _ _ (v k i).property)
        (h.prime _ _ (v m j).property)).mpr (hne _ _ hkm _ _)
    rw [modulus_flatten]
    exact (abs_sum_event_crt (fun k => h.mod_pos (v k)) hco z a n).trans
      (le_add_of_nonneg_right (by positivity))
  · push Not at hne
    obtain ⟨k, m, hkm, i, j, he⟩ := hne
    have H1 := (h.matrix κ).repeated_saving (bad z) (flatten κ A v)
      (show (k, i) ≠ (m, j) from fun e => hkm (congrArg Prod.fst e)) he
    have H2 : ∑ t ∈ range n, event (row v) z (a + t) ≤
        1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
      apply h.event_upper _ _ _ _ hc
      intro x hx
      have hk := (Int.natCast_dvd_natCast.mpr (slot_dvd v k i)).trans (hx k)
      have hm := (Int.natCast_dvd_natCast.mpr (slot_dvd v m j)).trans (hx m)
      rw [← he] at hm
      have hd := dvd_sub hk hm
      rw [add_sub_add_left_eq_sub] at hd
      have hb := bad_mem hz hkm (h.prime _ _ (v k i).property) hd
      have hmem : (v k i : ℕ) ∈ primes (flatten κ A v) :=
        mem_image.mpr ⟨(k, i), mem_univ _, rfl⟩
      exact cost_saving _ _ (fun p hp => ((h.matrix κ).mem _ hp).1) hb hmem
        (h.minimum _ _ (v k i).property) hp
    have hl : 0 ≤ ∑ t ∈ range n, event (row v) z (a + t) :=
      sum_nonneg fun _ _ => event_nonneg _ _ _
    exact abs_le.mpr ⟨by linarith only [hl, mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg n)],
      (sub_le_self _ (by positivity)).trans H2⟩

end Chowla.MarkedArithmetic

end

open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Finset ℕ} {P U H N L : ℝ}

/-- Prime bands repeated across all the rows of the moment expansion. -/
abbrev rows (κ : Type) (A : ι → Finset ℕ) (i : κ × ι) := A i.2

/-- Unnormalized count of the simultaneous divisibility events after flattening the tuples. -/
def raw (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ w : Tuple (rows κ A),
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a + t)

omit [DecidableEq κ] in
/-- Mixed moment of the normalized weights at the specified shifts. -/
def moment (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ t ∈ range n, ∏ k, ρ A (a + t + z k)

omit [DecidableEq κ] in
lemma moment_nonneg (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    0 ≤ moment A z a n := sum_nonneg fun _t _ => prod_nonneg fun _k _ => ρ_nonneg ..

omit [DecidableEq ι] [DecidableEq κ] in
lemma combined_rows (A : ι → Finset ℕ) :
    combined (rows κ A) = (combined A) ^ Fintype.card κ := by
  unfold combined rows
  rw [Fintype.prod_prod_type]
  simp

lemma moment_eq (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n = (combined (rows κ A))⁻¹ * raw A z a n := by
  rw [moment, raw, sum_comm (s:=univ), mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← Equiv.sum_comp (flatten κ A), combined_rows]
  simp only [ρ, prod_mul_distrib, prod_const, card_univ, inv_pow, Equiv.symm_apply_apply]
  rw [Fintype.prod_sum]
  rfl

/-- Explicit finite moment bound. R is an upper bound for the number of
rows and K bounds the total number of slots. The final multiplier is 1/P
for the independent-density estimate and 1 for the unrestricted upper bound. -/
def budget (R K n : ℕ) (U H N L d : ℝ) : ℝ :=
  H ^ K * (N ^ K + n * d * (1 + U + K + (R : ℝ) ^ 2 * (2 * L)) ^ K)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma Data.budget_nonneg (h : Data A P U H N) (R K n : ℕ) (hL : 0 ≤ L) {d : ℝ}
    (hd : 0 ≤ d) : 0 ≤ budget R K n U H N L d := by
  have hH := zero_le_one.trans h.hpos
  have hN := zero_le_one.trans h.npos
  have hU := h.upos
  unfold budget
  positivity

private lemma Data.cost_sum (h : Data A P U H N) {R K n : ℕ}
    (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L) {d : ℝ} (hd : 0 ≤ d)
    (B : Finset ℕ) (hb : (B.card : ℝ) ≤ (R : ℝ) ^ 2 * (2 * L)) :
    (combined (rows κ A))⁻¹ *
      (∑ w : Tuple (rows κ A), (1 + n * (d * cost B (primes w)))) ≤
      budget R K n U H N L d := by
  have hm := h.matrix κ
  have hH := zero_le_one.trans h.hpos
  have hU := h.upos
  have hs : (combined (rows κ A))⁻¹ ≤ H ^ K :=
    hm.combined_inv_le.trans (pow_le_pow_right₀ h.hpos hK)
  have hn : (Fintype.card (Tuple (rows κ A)) : ℝ) ≤ N ^ K :=
    hm.tuple_count.trans (pow_le_pow_right₀ h.npos hK)
  have he : U + (Fintype.card (κ × ι) : ℝ) + B.card ≤ 1 + U + K + (R : ℝ) ^ 2 * (2 * L) := by
    linarith only [hb, (Nat.cast_le.mpr hK : (Fintype.card (κ × ι) : ℝ) ≤ K)]
  have hc : 1 ≤ 1 + U + K + (R : ℝ) ^ 2 * (2 * L) := by
    linarith only [he, hU, Nat.cast_nonneg (Fintype.card (κ × ι)) (α:=ℝ),
      Nat.cast_nonneg B.card (α:=ℝ), hL, show (0 : ℝ) ≤ (R : ℝ) ^ 2 * (2 * L) by
        positivity, Nat.cast_nonneg K (α:=ℝ)]
  have hcost := (sum_cost B (rows κ A) hU hm.massLe).trans
    ((pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀ hc hK))
  apply mul_le_mul hs _ (sum_nonneg fun w _ =>
    add_nonneg zero_le_one (mul_nonneg (by positivity) (mul_nonneg hd (cost_nonneg ..))))
    (by positivity)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum, ← mul_sum, mul_assoc]
  exact add_le_add hn (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost hd)
    (by positivity))

omit [DecidableEq κ] in
/-- Arbitrary repeated shifts. -/
theorem Data.moment_upper (h : Data A P U H N) {R K : ℕ} (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n ≤ budget R K n U H N L 1 := by
  classical
  rw [moment_eq]
  refine le_trans ?_ (h.cost_sum hK hL zero_le_one ∅ (by
    simp only [card_empty, Nat.cast_zero]
    positivity))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (h.matrix κ).combined_pos.le)
  apply sum_le_sum
  intro w _
  rw [one_mul]
  apply h.event_upper _ _ _ _ (cost_nonneg _ _)
  intro x hx
  rw [Equiv.apply_symm_apply]
  exact cost_bound _ _ fun p hp => ((h.matrix κ).mem w hp).1

omit [DecidableEq κ] in
/-- Distinct shifts. Exact reciprocal product as main term, with a power
saving in the smallest label size. This allows arbitrarily many slots. -/
theorem Data.moment_distinct (h : Data A P U H N) {R K : ℕ}
    (hR : Fintype.card κ ≤ R) (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L)
    (z : κ → ℤ) (hz : Function.Injective z) (hz' : ∀ i j, ((z i - z j).natAbs : ℝ) ≤ Real.exp L)
    (a : ℤ) (n : ℕ) :
    |moment A z a n - n| ≤ budget R K n U H N L P⁻¹ := by
  classical
  have hp := zero_le_one.trans h.ppos
  have hb := (bad_card hL hz').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hR) 2) (by positivity))
  let V := combined (rows κ A)
  have hv : 0 < V := (h.matrix κ).combined_pos
  have hc (m : ℕ) :
      (m : ℝ) = V⁻¹ * ∑ w : Tuple (rows κ A), m * (modulus w : ℝ)⁻¹ := by
    rw [← mul_sum, sum_reciprocal, mul_left_comm, inv_mul_cancel₀ hv.ne', mul_one]
  have he : moment A z a n - n = V⁻¹ * ∑ w : Tuple (rows κ A),
      ((∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a + t)) -
      n * (modulus w : ℝ)⁻¹) := by
    rw [sum_sub_distrib, mul_sub, ← hc n, moment_eq]
    rfl
  rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le)]
  refine le_trans ?_ (h.cost_sum hK hL (inv_nonneg.mpr hp) (bad z) hb)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro w _
  simpa only [Equiv.apply_symm_apply] using!
    (h.event_distinct ((flatten κ A).symm w) z hz a n)

end Chowla.MarkedArithmetic
