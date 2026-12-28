/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.CoordDim

/-! Bounds on rare events in sequential sampling and on finite algebraic fibres. -/

@[expose] public section

noncomputable section
namespace Thresholds.Geo

open Thresholds.Clean

variable {A : ℕ → Type*} {n : ℕ} {p : ℝ}
variable (E : (i : ℕ) → ((j : Fin i) → A j) → Set (A i))

open scoped Classical in
/-- Indices at which a sample meets its specified event. -/
def hits (x : (j : Fin n) → A j) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ∈ E i (fun j => x (Fin.castLE i.isLt.le j))

open scoped Classical in
theorem hits_succ (x : (j : Fin (n + 1)) → A j) :
    (hits E x).card = (hits E (n := n) (fun i => x i.castSucc)).card +
      if x (Fin.last n) ∈ E n (fun i => x i.castSucc) then 1 else 0 := by
  unfold hits
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

open scoped Classical in
/-- Indicator of membership in the event used for a cut. -/
def mark {α : Type*} (S : Set α) (a : α) : ℝ := if a ∈ S then 1 else 0

open scoped Classical in
theorem sum_mark {α : Type*} [Fintype α] (S : Set α) :
    ∑ a, mark S a = (S.ncard : ℝ) := by
  simp only [mark, Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext a
  simp

open scoped Classical in
theorem prob_slice {α β γ : Type*} [Finite α] [Fintype β] [Finite γ]
    (e : α × β ≃ γ) (S : Set γ) :
    prob S = (∑ b, prob {a | e (a, b) ∈ S}) / Nat.card β := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite γ
  unfold prob
  simp_rw [← sum_mark]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, ← Nat.card_congr e,
    Nat.card_prod, Nat.cast_mul, ← Finset.sum_div]
  have hmark (a : α) (b : β) : mark S (e (a, b)) = mark {a | e (a, b) ∈ S} a := rfl
  simp_rw [hmark]
  ring

open scoped Classical in
theorem prob_le_one {α : Type*} [Finite α] [Nonempty α] (S : Set α) : prob S ≤ 1 := by
  unfold prob
  rw [div_le_iff₀ (by exact_mod_cast Nat.card_pos (α := α) : (0 : ℝ) < Nat.card α), one_mul]
  exact_mod_cast S.ncard_le_card

open scoped Classical in
private def atLeast (n r : ℕ) : Set ((j : Fin n) → A j) :=
  {x | r ≤ (hits E x).card}

open scoped Classical in
private theorem no_hits (r : ℕ) : prob (atLeast E 0 (r + 1)) = 0 := by
  have h : atLeast E 0 (r + 1) = ∅ := by
    ext x
    simp [atLeast, hits]
  rw [h]
  simp [prob]

variable [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]

open scoped Classical in
private theorem hits_step (hp : 0 ≤ p) (h : ∀ y, prob (E n y) ≤ p) (r : ℕ) :
    prob (atLeast E (n + 1) (r + 1)) ≤ prob (atLeast E n (r + 1)) + p * prob (atLeast E n r) := by
  let _ (i : ℕ) := Fintype.ofFinite (A i)
  let e : A n × ((j : Fin n) → A j) ≃ ((j : Fin (n + 1)) → A j) :=
    Fin.snocEquiv (fun j : Fin (n + 1) => A j)
  have he (a : A n) (y : (j : Fin n) → A j) :
      (hits E (e (a, y))).card = (hits E y).card + if a ∈ E n y then 1 else 0 := by
    have hprefix : (fun i : Fin n => e (a, y) i.castSucc) = y :=
      funext fun i => Fin.snoc_castSucc (α := fun j : Fin (n + 1) => A j) a y i
    have hlast : e (a, y) (Fin.last n) = a :=
      Fin.snoc_last (α := fun j : Fin (n + 1) => A j) a y
    rw [hits_succ, hprefix, hlast]
  have hslice (y : (j : Fin n) → A j) :
      prob {a | e (a, y) ∈ atLeast E (n + 1) (r + 1)} ≤
        mark (atLeast E n (r + 1)) y + p * mark (atLeast E n r) y := by
    by_cases hu : r + 1 ≤ (hits E y).card
    · have hv : r ≤ (hits E y).card := by omega
      simp only [mark, atLeast, Set.mem_ofPred_eq, hu, hv, ↓reduceIte, mul_one]
      exact (prob_le_one _).trans (le_add_of_nonneg_right hp)
    by_cases hv : r ≤ (hits E y).card
    · have hset : {a | e (a, y) ∈ atLeast E (n + 1) (r + 1)} = E n y := by
        ext a
        change r + 1 ≤ (hits E (e (a, y))).card ↔ a ∈ E n y
        rw [he]
        by_cases ha : a ∈ E n y <;> simp [ha, hu, hv]
      rw [hset]
      simpa only [mark, atLeast, Set.mem_ofPred_eq, hu, hv, ↓reduceIte, mul_one, zero_add] using h y
    have hset : {a | e (a, y) ∈ atLeast E (n + 1) (r + 1)} = ∅ := by
      ext a
      change r + 1 ≤ (hits E (e (a, y))).card ↔ False
      rw [he, iff_false]
      split <;> omega
    rw [hset]
    simp only [mark, atLeast, Set.mem_ofPred_eq, hu, hv, ↓reduceIte, mul_zero, zero_add]
    simp [prob]
  rw [prob_slice e]
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => hslice y))
    (Nat.cast_nonneg _)).trans_eq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_mark, sum_mark]
  unfold prob
  ring

open scoped Classical in
/-- Pascal's recurrence counts the possible positions of r hits, including
the zero bound when there are fewer than r trials. -/
theorem hits_choose (hp : 0 ≤ p) (h : ∀ i < n, ∀ y, prob (E i y) ≤ p) (r : ℕ) :
    prob {x : (j : Fin n) → A j | r ≤ (hits E x).card} ≤ n.choose r * p ^ r := by
  change prob (atLeast E n r) ≤ _
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simpa using prob_le_one (atLeast E 0 0)
    | succ r => simp [no_hits]
  | succ n ih =>
    cases r with
    | zero => simpa using prob_le_one (atLeast E (n + 1) 0)
    | succ r =>
      have ih' := ih (fun i hi => h i (by omega))
      apply (hits_step E hp (h n (by omega)) r).trans
      apply (add_le_add (ih' (r + 1)) (mul_le_mul_of_nonneg_left (ih' r) hp)).trans_eq
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring

open scoped Classical in
theorem any_hit (hp : 0 ≤ p) (h : ∀ i < n, ∀ y, prob (E i y) ≤ p) :
    prob {x : (j : Fin n) → A j | (hits E x).Nonempty} ≤ n * p := by
  simpa only [← Finset.card_pos, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero,
    Nat.choose_one_right, pow_one] using hits_choose E hp h 1

end Thresholds.Geo
end

/-! Prefix ideals and incidences between a new equation and an old component. -/

noncomputable section
namespace Thresholds.Geo
open MvPolynomial

variable {K σ : Type*} [Field K] {A : ℕ → Type*} {n : ℕ}

open scoped Classical in
/-- Ideal obtained by adjoining an initial segment of the sampled equations. -/
def stage (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (x : (i : Fin n) → A i) : Ideal (MvPolynomial σ K) :=
  I ⊔ Ideal.span (Set.range (fun i : Fin n => g i (x i)))

open scoped Classical in
/-- Next equations that vanish on a minimal component satisfying the given predicate. -/
def incident (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (E : ℕ → Ideal (MvPolynomial σ K) → Prop)
    (i : ℕ) (x : (j : Fin i) → A j) : Set (A i) :=
  {a | ∃ p ∈ (stage I g x).minimalPrimes, E i p ∧ g i a ∈ p}

end Thresholds.Geo
end

namespace Thresholds.Geo

open Thresholds.Clean

variable {A : ℕ → Type*} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {n : ℕ}

variable {K σ : Type*} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
  {g : ∀ i, A i → MvPolynomial σ K} {E : ℕ → Ideal (MvPolynomial σ K) → Prop}
  {C r : ℝ}

open scoped Classical in
private theorem incident_at {i : ℕ} (y : (j : Fin i) → A j) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ p ∈ (stage I g y).minimalPrimes, E i p → prob {a | g i a ∈ p} ≤ r) :
    prob (incident I g E i y) ≤ C * r := by
  let _ := Fintype.ofFinite σ
  let P := (stage I g y).minimalPrimes
  let : Fintype P := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (stage I g y)).fintype
  let T (p : P) := {a | E i p.val ∧ g i a ∈ p.val}
  have hT (p : P) : prob (T p) ≤ r := by
    by_cases he : E i p.val
    · simpa [T, he] using hp p.val p.property he
    · simpa [T, he, prob] using hr
  have hcover : ∀ a ∈ incident I g E i y, ∃ p : P, a ∈ T p := by
    rintro a ⟨p, hmem, hE, hg⟩
    exact ⟨⟨p, hmem⟩, hE, hg⟩
  apply (prob_cover _ T hcover).trans
  apply (Finset.sum_le_sum (fun p _ => hT p)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  exact mul_le_mul hc le_rfl hr hC

open scoped Classical in
/-- Union over the minimal primes that satisfy the prescribed test. -/
theorem incident_bound (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      E i p → prob {a | g i a ∈ p} ≤ r) :
    ∀ i < n, ∀ y : (j : Fin i) → A j, prob (incident I g E i y) ≤ C * r :=
  fun i hi y => incident_at y hC hr (hc i hi y) (hp i hi y)

open scoped Classical in
theorem incident_any (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      E i p → prob {a | g i a ∈ p} ≤ r) :
    prob {x : (j : Fin n) → A j | (hits (incident I g E) x).Nonempty} ≤ n * (C * r) :=
  any_hit _ (mul_nonneg hC hr) (incident_bound hC hr hc hp)

end Thresholds.Geo

namespace Thresholds.Geo

open MvPolynomial

variable {K σ : Type*} [Field K] {A : ℕ → Type*} {n : ℕ}

open scoped Classical in
theorem stage_zero (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (x : (j : Fin 0) → A j) : stage I g x = I := by
  simp [stage]

open scoped Classical in
theorem stage_succ (I : Ideal (MvPolynomial σ K)) (g : ∀ i, A i → MvPolynomial σ K)
    (x : (j : Fin (n + 1)) → A j) :
    stage I g x = stage I g (n := n) (fun i => x i.castSucc) ⊔
      Ideal.span {g n (x (Fin.last n))} := by
  have hr (f : Fin (n + 1) → MvPolynomial σ K) :
      Set.range f = insert (f (Fin.last n)) (Set.range (Fin.init f)) :=
    (congrArg Set.range (Fin.snoc_init_self f).symm).trans (Fin.range_snoc _ _)
  rw [stage, hr, Ideal.span_insert, stage, sup_comm (Ideal.span {_}) _, sup_assoc]
  rfl

variable [Fintype σ] {I : Ideal (MvPolynomial σ K)} {g : ∀ i, A i → MvPolynomial σ K}
    {x : (i : Fin n) → A i} {p : Ideal (MvPolynomial σ K)} {D : ℕ}

open scoped Classical in
/-- Follow a final component backwards. At each cut either its dimension
drops or the equation vanishes on the previous component. -/
theorem chain_bound (E : ℕ → Ideal (MvPolynomial σ K) → Prop)
    (hi : ∀ q ∈ I.minimalPrimes, dim q ≤ D) (hp : p ∈ (stage I g x).minimalPrimes)
    (he : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ q ∈ (stage I g y).minimalPrimes,
      q ≤ p → E i q) :
    dim p + n ≤ D + (hits (incident I g E) x).card := by
  induction n generalizing p with
  | zero =>
    rw [stage_zero] at hp
    exact (hi p hp).trans (Nat.le_add_right _ _)
  | succ n ih =>
    let y : (j : Fin n) → A j := fun i => x i.castSucc
    have hprime : p.IsPrime := hp.1.1
    have hle := hp.1.2
    rw [stage_succ, sup_le_iff, Ideal.span_singleton_le_iff_mem] at hle
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hle.1
    have hprev := ih hq (fun i hi' z r hr hrq =>
      he i (by omega) z r hr (hrq.trans hqp))
    rw [hits_succ]
    rcases hqp.eq_or_lt with heq | hlt
    · subst q
      have hhit : x (Fin.last n) ∈ incident I g E n y :=
        ⟨p, hq, he n (by omega) y p hq le_rfl, hle.2⟩
      rw [ite_eq_left hhit]
      omega
    · have hdim := dim_strict hq.1.1 hprime hlt
      omega

end Thresholds.Geo

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

variable {K σ : Type*} [Field K] [Fintype σ] {A : ℕ → Type*}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {n : ℕ}
    {I : Ideal (MvPolynomial σ K)} {g : ∀ i, A i → MvPolynomial σ K}
    {C r : ℝ} {D : ℕ}

open scoped Classical in
theorem trace_one (hi : ∀ q ∈ I.minimalPrimes, dim q ≤ D)
    (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      prob {a | g i a ∈ p} ≤ r) :
    prob {x : (j : Fin n) → A j | ∃ p ∈ (stage I g x).minimalPrimes, D < dim p + n} ≤
      n * (C * r) := by
  let E : ℕ → Ideal (MvPolynomial σ K) → Prop := fun _ _ => True
  refine (prob_mono ?_).trans (incident_any (E := E) hC hr hc
    (fun i hi' y p h _ => hp i hi' y p h))
  rintro x ⟨p, h, hu⟩
  have h' := chain_bound E hi h (fun _ _ _ _ _ _ => trivial)
  exact Finset.card_pos.mp (show 0 < (hits (incident I g E) x).card by omega)

open scoped Classical in
theorem finite_failure [IsAlgClosed K] (hi : ∀ q ∈ I.minimalPrimes, dim q ≤ n)
    (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hc : ∀ i < n, ∀ y : (j : Fin i) → A j, ((stage I g y).minimalPrimes.ncard : ℝ) ≤ C)
    (hp : ∀ i < n, ∀ y : (j : Fin i) → A j, ∀ p ∈ (stage I g y).minimalPrimes,
      prob {a | g i a ∈ p} ≤ r) :
    prob {x : (j : Fin n) → A j | ¬ (zeroLocus K (stage I g x)).Finite} ≤
      n * (C * r) := by
  refine (prob_mono ?_).trans (trace_one hi hC hr hc hp)
  intro x hx
  by_contra hn
  apply hx
  apply Bezout.finite_of_point_minimal
  intro p h
  exact dim_zero_point h.1.1 (Nat.eq_zero_of_not_pos
    (fun hdim => hn ⟨p, h, by omega⟩))

end Thresholds.Geo
end
