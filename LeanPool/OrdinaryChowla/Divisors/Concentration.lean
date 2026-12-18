/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Basic
public import LeanPool.OrdinaryChowla.Divisors.Subsets
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concentration -/

@[expose] public section
noncomputable section

/-! ## Laws -/

section

open Finset Chowla.Law
namespace Chowla.Divisors

/-- Forward translation invariance implies the same identity for integer shifts
if one supplies a bounded observation on all of ℤ. -/
lemma I_translate (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) (a : ℤ) :
    I u b (fun _ n => F ((n : ℤ) + a)) = I u b (fun _ n => F n) := by
  let f : Obs := fun _ n => F ((n : ℤ) + a)
  let g : Obs := fun _ n => F n
  have hf : Bdd f := ⟨C, fun _ _ => hF _⟩
  have hg : Bdd g := ⟨C, fun _ _ => hF _⟩
  change I u b f = I u b g
  rw [← I_shift u b hf (-a).toNat, ← I_shift u b hg a.toNat]
  apply I_congr
  intro X n _ _
  unfold f g
  congr 1
  omega

/-- Push the integer shift onto the residue condition. -/
lemma I_progression (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) {d : ℕ} (hd : 0 < d) (a : ℤ) :
    I u b (fun _ n => F ((d : ℤ) * n + a)) =
      I u (d * b) (fun _ n => if (d : ℤ) ∣ (n : ℤ) - a then F n else 0) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hF 0)
  let g : ℤ → ℝ := fun z => if (d : ℤ) ∣ z - a then F z else 0
  have hg : ∀ z, |g z| ≤ C := by
    intro z
    unfold g
    split
    · exact hF z
    · simpa using hc
  rw [← I_translate u (d * b) hg a]
  simp only [g, add_sub_cancel_right, Int.natCast_dvd_natCast]
  rw [I_dilate u b (fun _ n => F ((n : ℤ) + a)) hd]
  simp only [Int.natCast_mul]

lemma I_mono_time (u : Cut) {a b : ℕ} (hab : a ≤ b) {f : Obs}
    (hf : Bdd f) (h : ∀ X n, 0 ≤ f X n) : I u a f ≤ I u b f := by
  rw [← I_restrict u hab f]
  obtain ⟨C, hC⟩ := hf
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  refine I_mono u b ⟨C, fun X n => ?_⟩ ⟨C, hC⟩ (fun X n => ?_)
  · dsimp only
    split
    · exact hC _ _
    · simpa using hc
  · split
    · exact le_rfl
    · exact h _ _

lemma w_eq_card (A : Finset ℕ) (z : ℤ) :
    w A z = ((A.filter (fun p : ℕ => (p : ℤ) ∣ z)).card : ℝ) := by
  simp [w]

lemma I_affine_eq (u : Cut) (b : ℕ) (A : Finset ℕ) {d : ℕ}
    (ha : ∀ p ∈ A, p.Prime) (hd : ∀ p ∈ A, ¬p ∣ d)
    (F : ℝ → ℝ) (C : ℝ) (hF : ∀ z : ℤ, |F (w A z)| ≤ C) (a : ℤ) :
    I u b (fun _ n => F (w A ((d : ℤ) * n + a))) = I u b (fun _ n => F (w A n)) := by
  have hc : Nat.Coprime d (∏ p ∈ A, p) :=
    Nat.Coprime.prod_right (t := A) (s := fun p => p) fun p hp =>
      ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).symm
  obtain ⟨x, y, hxy⟩ := hc.isCoprime
  rw [← I_translate u b (F := fun z => F (w A z)) hF (x * a)]
  apply I_congr
  intro X n _ _
  apply congrArg F
  apply sum_congr rfl
  intro p hp
  have hpa : (p : ℤ) ∣ (↑(∏ p ∈ A, p) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun q => q) hp)
  have hdiv : (p : ℤ) ∣ (d : ℤ) * n + a - d * ((n : ℤ) + x * a) := by
    have he : (d : ℤ) * n + a - d * ((n : ℤ) + x * a) = y * (↑(∏ p ∈ A, p) : ℤ) * a := by
      linear_combination -a * hxy
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa y) a
  have hp' := ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).isCoprime
  have hdvd : (p : ℤ) ∣ (d : ℤ) * n + a ↔ (p : ℤ) ∣ (n : ℤ) + x * a :=
    (Int.modEq_iff_dvd.mpr hdiv).symm.dvd_iff.trans
      ⟨hp'.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h d⟩
  simp only [hdvd]

end Chowla.Divisors

end

/-! ## Rare -/

section

open Finset Chowla.Law
namespace Chowla.Divisors

/-- The expected number of size-m subsets of S dividing a random integer. -/
lemma I_factorial (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => ∑ h ∈ S.powersetCard m,
      if (∏ p ∈ h, p) ∣ n then (1 : ℝ) else 0) = b * elementary S m := by
  rw [I_sum u b _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1 : ℝ) else 0) (fun h _ => Swap.bdd_dvd _),
    elementary, mul_sum]
  exact sum_congr rfl fun h hh => Swap.I_dvd u b
    (prod_pos fun p hp => (hS p ((mem_powersetCard.mp hh).1 hp)).pos)

lemma prod_dvd_of_primes {h : Finset ℕ} {n : ℕ}
    (hp : ∀ p ∈ h, p.Prime) (hd : ∀ p ∈ h, p ∣ n) : (∏ p ∈ h, p) ∣ n := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p : ℤ))
    (fun p hp' q hq hn => ((Nat.coprime_primes (hp p hp') (hp q hq)).mpr hn).isCoprime)
    (fun p hp' => Int.natCast_dvd_natCast.mpr (hd p hp'))

lemma bdd_flag (P : ℕ → Prop) [DecidablePred P] :
    Bdd fun _ n => if P n then (1 : ℝ) else 0 := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only
  split <;> simp

lemma I_rare (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => if (m : ℝ) ≤ w S n then (1 : ℝ) else 0) ≤ b * elementary S m := by
  rw [← I_factorial u b S m hS]
  refine I_mono u b (bdd_flag _) (bdd_sum _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1 : ℝ) else 0) (fun h _ => Swap.bdd_dvd _)) ?_
  intro X n
  split
  · rename_i h
    rw [w_eq_card] at h
    have hc : m ≤ #(S.filter fun p : ℕ => (p : ℤ) ∣ n) := by exact_mod_cast h
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hc
    have hm : T ∈ S.powersetCard m := mem_powersetCard.mpr
      ⟨hT.trans (filter_subset _ _), hcard⟩
    have hdvd : (∏ p ∈ T, p) ∣ n :=
      prod_dvd_of_primes (fun p hp => hS p (mem_filter.mp (hT hp)).1)
        (fun p hp => Int.natCast_dvd_natCast.mp (mem_filter.mp (hT hp)).2)
    have he := single_le_sum (s := S.powersetCard m)
      (f := fun h => if (∏ p ∈ h, p) ∣ n then (1 : ℝ) else 0)
      (fun _ _ => by split <;> simp) hm
    rw [ite_eq_left hdvd] at he
    exact he
  · exact sum_nonneg fun _ _ => by split <;> simp

/-- The rare-event bound can be used for an arbitrary predicate lying over the tail. -/
lemma I_rare_sub (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → (m : ℝ) ≤ w S n) :
    I u b (fun _ n => if P n then (1 : ℝ) else 0) ≤ b * elementary S m := by
  refine (I_mono u b (bdd_flag P) (bdd_flag _) ?_).trans (I_rare u b S m hS)
  intro X n
  by_cases hp : P n
  · simp [hp, h n hp]
  · rw [ite_eq_right hp]
    split <;> simp

/-- On a rare unweighted set, at most U marked rows can contribute
at one common output. The shift may be chosen differently for each row. -/
lemma sum_rare (u : Cut) (b : ℕ) (A S : Finset ℕ) {Q : ℕ}
    (hA : ∀ d ∈ A, 0 < d ∧ d < 2 * Q)
    (hS : ∀ p ∈ S, p.Prime) (m : ℕ) (a : ℕ → ℤ)
    (P : ℤ → Prop) [DecidablePred P] {U : ℝ} (hU : 0 ≤ U)
    (hrare : ∀ z, P z → (m : ℝ) ≤ w S z)
    (hcap : ∀ z, P z →
      (∑ d ∈ A, if (d : ℤ) ∣ z - a d then (1 : ℝ) else 0) ≤ U) :
    (∑ d ∈ A, I u b (fun _ n => if P ((d : ℤ) * n + a d) then (1 : ℝ) else 0))
      ≤ U * ((2 * Q * b : ℕ) : ℝ) * elementary S m := by
  let H : ℕ → Obs := fun d _ n =>
    if (d : ℤ) ∣ (n : ℤ) - a d then if P n then 1 else 0 else 0
  have hH (d : ℕ) : Bdd (H d) := by
    refine ⟨1, fun _ _ => ?_⟩
    unfold H
    split_ifs <;> simp
  let F (z : ℤ) := if P z then (1 : ℝ) else 0
  have hF (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  calc
    _ ≤ ∑ d ∈ A, I u (2 * Q * b) (H d) := by
      apply sum_le_sum
      intro d hd
      change I u b (fun _ n => F ((d : ℤ) * n + a d)) ≤ _
      rw [I_progression u b hF (hA d hd).1 (a d)]
      exact I_mono_time u (Nat.mul_le_mul_right _ (hA d hd).2.le) (hH d)
        (fun _ _ => by unfold F; split_ifs <;> simp)
    _ = I u (2 * Q * b) (fun X n => ∑ d ∈ A, H d X n) :=
      (I_sum u _ _ _ (fun d _ => hH d)).symm
    _ ≤ I u (2 * Q * b) (fun _ n => U * F n) := by
      apply I_mono u _ (bdd_sum _ _ (fun d _ => hH d))
        ((bdd_const U).mul ⟨1, fun _ n => hF n⟩)
      intro X n
      by_cases hp : P n
      · simpa only [H, F, ite_eq_left hp, mul_one] using hcap _ hp
      · simp [H, F, hp]
    _ ≤ _ := by
      rw [I_const_mul u _ _ (show Bdd (fun _ n => F n) from ⟨1, fun _ n => hF n⟩), mul_assoc U]
      exact mul_le_mul_of_nonneg_left (I_rare_sub u (2 * Q * b) S m hS (fun n => P n)
        (fun n h => hrare _ h)) hU

end Chowla.Divisors

end

/-! ## Profile -/

section

open Finset Chowla.Law
namespace Chowla.Divisors

/-- Members of the prime set `S` dividing `z`. -/
def hits (S : Finset ℕ) (z : ℤ) := S.filter (fun p : ℕ => (p : ℤ) ∣ z)

lemma w_hits (S : Finset ℕ) (z : ℤ) : w S z = ((hits S z).card : ℝ) := w_eq_card _ _

lemma mem_hits {S : Finset ℕ} {p : ℕ} {z : ℤ} :
    p ∈ hits S z ↔ p ∈ S ∧ (p : ℤ) ∣ z := mem_filter

lemma mem_hits_nat {S : Finset ℕ} {p n : ℕ} :
    p ∈ hits S n ↔ p ∈ S ∧ p ∣ n := by
  rw [mem_hits, Int.natCast_dvd_natCast]

lemma hits_sub (S : Finset ℕ) (z : ℤ) : hits S z ⊆ S := filter_subset _ _

/-- The first m prime labels, a tag prime and a bounded cofactor. -/
def Tagged (D m : ℕ) (S T : Finset ℕ) (d : ℕ) : Prop :=
  ∃ h ∈ S.powersetCard m, ∃ r ∈ T, ∃ a ∈ Icc 1 16,
    d = D * (∏ p ∈ h, p) * r * a

/-- Size and primality conditions placing every tag prime above the core primes. -/
structure Separated (D m : ℕ) (S T : Finset ℕ) : Prop where
  pos : 0 < D
  small : ∀ p ∈ S, p.Prime ∧ 16 < p ∧ D < p ∧ m ≤ p
  large : ∀ r ∈ T, r.Prime ∧ 16 < r ∧ D < r ∧ ∀ p ∈ S, p < r

variable {D m d : ℕ} {S T h : Finset ℕ} {r a : ℕ}

lemma Tagged.full (ht : Tagged D m S T d) : D ∣ d := by
  obtain ⟨h, _, r, _, a, _, rfl⟩ := ht
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma Separated.hits_exact (hs : Separated D m S T) (hh : h ∈ S.powersetCard m)
    (hr : r ∈ T) (ha : a ∈ Icc 1 16) (he : d = D * (∏ p ∈ h, p) * r * a) :
    hits S d = h ∧ hits T d = {r} := by
  have hh' := (mem_powersetCard.mp hh).1
  have hr' := hs.large _ hr
  have hc : ∀ p : ℕ, p.Prime → 16 < p → D < p →
      (p ∣ d ↔ p ∈ h ∨ p = r) := by
    intro p hp hp16 hpD
    have hpn : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hs.pos hpD
    have hpa : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (mem_Icc.mp ha).1
      ((mem_Icc.mp ha).2.trans_lt hp16)
    have hph : p ∣ (∏ t ∈ h, t) ↔ p ∈ h := by
      constructor
      · intro hd
        by_contra hnot
        have hcop : Nat.Coprime p (∏ t ∈ h, t) := Nat.Coprime.prod_right
          (t := h) (s := fun i => i) fun i hi =>
            (Nat.coprime_primes hp (hs.small _ (hh' hi)).1).mpr
              (fun heq => hnot (heq ▸ hi))
        exact hp.coprime_iff_not_dvd.mp hcop hd
      · exact fun hm => dvd_prod_of_mem (fun t => t) hm
    have hpr : p ∣ r ↔ p = r := by
      constructor
      · intro hpd
        by_contra hne
        exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hr'.1).mpr hne) hpd
      · intro hpr
        rw [hpr]
    rw [he, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul, hph, hpr]
    simp [hpn, hpa]
  constructor
  · ext p
    rw [mem_hits_nat]
    by_cases hp : p ∈ S
    · obtain ⟨h₁, h₂, h₃, _⟩ := hs.small _ hp
      rw [hc _ h₁ h₂ h₃]
      simp [hp, (hr'.2.2.2 p hp).ne]
    · exact iff_of_false (fun hps => hp hps.1) (fun hph => hp (hh' hph))
  · ext p
    rw [mem_hits_nat, mem_singleton]
    by_cases hp : p ∈ T
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hs.large _ hp
      have hn : p ∉ h := fun hph => (lt_irrefl _) (h₄ p (hh' hph))
      rw [hc _ h₁ h₂ h₃]
      simp [hp, hn]
    · exact iff_of_false (fun hpt => hp hpt.1) (fun hpr => hp (hpr ▸ hr))

lemma Separated.hits_card (hs : Separated D m S T) (ht : Tagged D m S T d) :
    #(hits S d) = m ∧ #(hits T d) = 1 := by
  obtain ⟨h, hh, r, hr, a, ha, he⟩ := ht
  obtain ⟨hs₁, hs₂⟩ := hs.hits_exact hh hr ha he
  rw [hs₁, hs₂, card_singleton]
  exact ⟨(mem_powersetCard.mp hh).2, rfl⟩

lemma tagged_count_le (A : Finset ℕ) (ht : ∀ d ∈ A, Tagged D m S T d) (z : ℤ) :
    w A z ≤ ((#(hits S z)).choose m : ℝ) * w T z * 16 := by
  let good := ((hits S z).powersetCard m ×ˢ (hits T z)) ×ˢ Icc 1 16
  let out : (Finset ℕ × ℕ) × ℕ → ℕ :=
    fun x => D * (∏ p ∈ x.1.1, p) * x.1.2 * x.2
  have sub : hits A z ⊆ good.image out := by
    intro d hd
    obtain ⟨hdA, hdz⟩ := mem_hits.mp hd
    obtain ⟨h, hh, r, hr, a, ha, he⟩ := ht d hdA
    obtain ⟨hh', hc⟩ := mem_powersetCard.mp hh
    have aux : ∀ p : ℕ, p ∣ d → (p : ℤ) ∣ z :=
      fun p hp => (Int.natCast_dvd_natCast.mpr hp).trans hdz
    refine mem_image.mpr ⟨((h, r), a), mem_product.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨?_, hc⟩, mem_hits.mpr ⟨hr, aux _ ?_⟩⟩, ha⟩, he.symm⟩
    · intro p hp
      apply mem_hits.mpr
      refine ⟨hh' hp, aux _ ?_⟩
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun t => t) hp) _) _) _
    · rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hn := (card_le_card sub).trans card_image_le
  unfold good at hn
  rw [card_product, card_product, card_powersetCard, Nat.card_Icc] at hn
  rw [w_hits, w_hits]
  exact_mod_cast hn

end Chowla.Divisors

end

open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D d m : ℕ}

lemma I_affine_mean (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => w S ((d : ℤ) * n + a)) = b * mass S := by
  rw [I_affine_eq u b S hp hd (fun x => x) S.card (fun z => by
    rw [abs_of_nonneg (w_nonneg _ _)]; exact w_le_card _ _) a]
  exact I_w u b S fun p h => (hp _ h).pos

lemma bdd_sq_w (S : Finset ℕ) (z : ℕ → ℤ) :
    Bdd (fun _ n => (w S (z n) - mass S) ^ 2) := by
  simp only [sq]
  exact ((bdd_w S z).sub (bdd_const _)).mul ((bdd_w S z).sub (bdd_const _))

lemma I_affine_variance (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => (w S ((d : ℤ) * n + a) - mass S) ^ 2) ≤ b * mass S := by
  have hv (z : ℤ) : |(w S z - mass S) ^ 2| ≤ ((S.card : ℝ) + mass S) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (w_nonneg _ _), abs_of_nonneg (mass_nonneg _)]
    exact add_le_add (w_le_card _ _) le_rfl
  rw [I_affine_eq u b S hp hd (fun x => (x - mass S) ^ 2) _ hv a]
  simp only [w_nat, mass]
  exact Swap.I_prime_variance_le u b S hp

lemma forced_count {a : ℤ} (ha : ∀ p ∈ hits S d, (p : ℤ) ∣ a) (n : ℕ) :
    w S ((d : ℤ) * n + a) = ((hits S d).card : ℝ) + w (S \ hits S d) ((d : ℤ) * n + a) := by
  unfold w
  rw [← sum_sdiff (hits_sub S d), add_comm]
  congr 1
  calc
    _ = ∑ _p ∈ hits S d, (1 : ℝ) := by
      apply sum_congr rfl
      intro p hp
      exact ite_eq_left (dvd_add (dvd_mul_of_dvd_left (mem_hits.mp hp).2 _) (ha p hp))
    _ = _ := by simp

lemma mass_sdiff_le (S : Finset ℕ) (d : ℕ) : mass (S \ hits S d) ≤ mass S :=
  sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)

lemma Separated.mass_sdiff_ge (hs : Separated D m S T) (ht : Tagged D m S T d)
    (hm : 0 < m) : mass S - 1 ≤ mass (S \ hits S d) := by
  have he : mass (hits S d) ≤ 1 := by
    calc
      _ ≤ ∑ _p ∈ hits S d, (m : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        exact inv_anti₀ (by positivity : (0 : ℝ) < m)
          (by exact_mod_cast (hs.small p (hits_sub _ _ hp)).2.2.2)
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, (hs.hits_card ht).1]
        exact mul_inv_cancel₀ (by positivity)
  have he' : mass (S \ hits S d) + mass (hits S d) = mass S :=
    sum_sdiff (hits_sub _ _)
  linarith

lemma off_hits {p : ℕ} (h : p ∈ S \ hits S d) : ¬ p ∣ d :=
  fun hd => (mem_sdiff.mp h).2 (mem_hits_nat.mpr ⟨(mem_sdiff.mp h).1, hd⟩)

lemma Separated.I_intervalBad (u : Cut) (b : ℕ)
    (hs : Separated D m S T) (ht : Tagged D m S T d) (hm : 0 < m)
    {j l : ℕ} {t : ℝ} (ht0 : 0 < t)
    (hj : (j : ℝ) + 1 + t ≤ mass S) (hl : mass S + t ≤ l)
    {a : ℤ} (ha : ∀ p ∈ hits S d, (p : ℤ) ∣ a) :
    I u b (fun _ n => if ((m + j : ℕ) : ℝ) ≤ w S ((d : ℤ) * n + a) ∧
      w S ((d : ℤ) * n + a) ≤ ((m + l : ℕ) : ℝ) then (0 : ℝ) else 1) ≤
      (b : ℝ) * mass S / t ^ 2 := by
  let P (n : ℕ) := ((m + j : ℕ) : ℝ) ≤ w S ((d : ℤ) * n + a) ∧ w S ((d : ℤ) * n + a) ≤
    ((m + l : ℕ) : ℝ)
  have hP : Bdd fun _ n => if P n then (0 : ℝ) else 1 := by
    refine ⟨1, fun _ _ => ?_⟩
    dsimp only
    split <;> simp
  have h₁ := hs.mass_sdiff_ge ht hm
  have h₂ := mass_sdiff_le S d
  rw [le_div_iff₀ (by positivity), ← I_mul_const u b hP]
  refine (I_mono u b (hP.mul (bdd_const _)) (bdd_sq_w (S \ hits S d)
    (fun n => (d : ℤ) * n + a)) ?_).trans ((I_affine_variance u b
    (fun p hp => (hs.small p (mem_sdiff.mp hp).1).1) (fun p hp => off_hits hp) a).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  intro X n
  split
  · rw [zero_mul]; exact sq_nonneg _
  · rename_i hf
    rw [one_mul, ← sq_abs (w _ _ - _)]
    apply pow_le_pow_left₀ ht0.le
    unfold P at hf
    rw [forced_count ha n, (hs.hits_card ht).1, Nat.cast_add, Nat.cast_add] at hf
    by_cases hlo : (j : ℝ) ≤ w (S \ hits S d) ((d : ℤ) * n + a)
    · have hu : (l : ℝ) < w (S \ hits S d) ((d : ℤ) * n + a) := by
        by_contra! hh
        exact hf ⟨by linarith, by linarith⟩
      exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

end Chowla.Divisors
