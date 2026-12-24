/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Model
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative moments of the sieve

All constants are explicit. The comparison theorem takes as input a
cylinder discrepancy between the true sample and a residue experiment.
It allows one common cutoff independent of the tested cylinder.
-/

@[expose] public section
noncomputable section

/-! ## One prime in the independent residue experiment

A first and a second moment for the number of hits suffice.
No independence between three or more forms is required.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

/-- Indicator of a single hit in `A`. -/
def hit (i : ι) (A : Finset ι) : ℝ := if i ∈ A then 1 else 0

/-- Number of members of `S` that lie in `A`. -/
def number (S A : Finset ι) : ℕ := (S.filter fun i => i ∈ A).card

/-- Indicator that `S` has no hits in `A`. -/
def miss (S A : Finset ι) : ℝ := if number S A = 0 then 1 else 0

lemma number_le (S A : Finset ι) : number S A ≤ S.card := card_filter_le _ _

lemma number_eq (S A : Finset ι) : (number S A : ℝ) = ∑ i ∈ S, hit i A := by
  unfold number hit
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma number_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (A : Finset ι) :
    (number (insert i S) A : ℝ) = hit i A + number S A := by
  rw [number_eq, sum_insert hi, number_eq]

lemma hit_sq (i : ι) (A : Finset ι) : hit i A ^ 2 = hit i A := by
  unfold hit
  split <;> simp

lemma miss_bounds (S A : Finset ι) :
    1 - (number S A : ℝ) ≤ miss S A ∧
    miss S A ≤ 1 - (number S A : ℝ) + number S A * ((number S A : ℝ) - 1) := by
  unfold miss
  cases number S A with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    constructor
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · nlinarith [sq_nonneg (n : ℝ)]

lemma bernoulli_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    1 - n * u ≤ (1 - u) ^ n ∧ (1 - u) ^ n ≤ 1 - n * u + (n : ℝ) ^ 2 * u ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := sub_nonneg.mpr hu'
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 h, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sq_nonneg u)]
    · have hn := Nat.cast_nonneg (α := ℝ) n
      nlinarith [mul_le_mul_of_nonneg_right ih.2 h,
        mul_nonneg (sq_nonneg (n : ℝ)) (pow_nonneg hu 3), mul_nonneg hn (sq_nonneg u),
        sq_nonneg u]

section
variable {S : Finset ι} {X : Ω → Finset ι} {u : ℝ}

lemma expect_number (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (number S (X x) : ℝ)) = S.card * u := by
  simp only [number_eq]
  rw [expect_sum_comm]
  exact (sum_congr rfl h1).trans (by rw [sum_const, nsmul_eq_mul])

lemma expect_number_pairs (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    (𝔼 x, (number S (X x) : ℝ) * ((number S (X x) : ℝ) - 1)) =
      S.card * ((S.card : ℝ) - 1) * u ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [number]
  | @insert i S hi ih =>
    have hp : (𝔼 x, hit i (X x) * (number S (X x) : ℝ)) = S.card * u ^ 2 := by
      simp only [number_eq, mul_sum]
      rw [expect_sum_comm]
      have hij : ∀ j ∈ S, (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2 :=
        fun j hj => h2 i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (fun h => hi (h.symm ▸ hj))
      rw [sum_congr rfl hij, sum_const, nsmul_eq_mul]
    have he (x : Ω) :
        (number (insert i S) (X x) : ℝ) * ((number (insert i S) (X x) : ℝ) - 1) =
        number S (X x) * ((number S (X x) : ℝ) - 1) +
          2 * (hit i (X x) * number S (X x)) := by
      rw [number_insert hi]
      nlinarith [hit_sq i (X x)]
    simp only [he]
    rw [expect_add_distrib, ← mul_expect, hp, ih, card_insert_of_notMem hi, Nat.cast_succ]
    · ring
    · exact fun j hj k hk => h2 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)

variable [Nonempty Ω]

theorem miss_error (hu : 0 ≤ u) (hu' : u ≤ 1) (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u)
    (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    |(𝔼 x, miss S (X x)) - (1 - u) ^ S.card| ≤ (S.card : ℝ) ^ 2 * u ^ 2 := by
  have hle := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).1
  have hge := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).2
  rw [expect_sub_distrib, Fintype.expect_const, expect_number h1] at hle
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    expect_number h1, expect_number_pairs h2] at hge
  obtain ⟨hl, hr⟩ := bernoulli_bounds hu hu' S.card
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg u)]

theorem exponential_moment (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (4 : ℝ) ^ number S (X x)) ≤ 1 + 4 ^ S.card * (S.card * u) := by
  rw [← expect_number h1, mul_expect, ← Fintype.expect_const (ι := Ω) (1 : ℝ),
    ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h : number S (X x) = 0
  · simp [h]
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (number_le S (X x))
  have hn : (1 : ℝ) ≤ number S (X x) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact hpow.trans ((le_mul_of_one_le_right (by positivity) hn).trans
    (le_add_of_nonneg_left zero_le_one))

end
end Chowla.Sieve

end

/-! ## Finite independence over distinct prime moduli -/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι Ω V J : Type*} [Fintype Ω] [Nonempty Ω]

/-- Independence of arbitrary functions on disjoint blocks of primes. -/
def Independent (X : Ω → κ → V) : Prop :=
  ∀ (S T : Finset κ), Disjoint S T → ∀ (f g : (κ → V) → ℝ), Reads S f → Reads T g →
    (𝔼 x, f (X x) * g (X x)) = (𝔼 x, f (X x)) * (𝔼 x, g (X x))

lemma Independent.prod {X : Ω → κ → V} (hX : Independent X)
    (S : Finset J) (B : J → Finset κ) (f : J → (κ → V) → ℝ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hf : ∀ i, Reads (B i) (f i)) :
    (𝔼 x, ∏ i ∈ S, f i (X x)) = ∏ i ∈ S, 𝔼 x, f i (X x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hd : Disjoint (B i) (S.biUnion B) := by
      refine disjoint_left.mpr fun p hp hp' => ?_
      obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hp'
      exact disjoint_left.mp (hdis i j fun h => hi (h.symm ▸ hj)) hp hjp
    have hr : Reads (S.biUnion B) (fun x => ∏ j ∈ S, f j x) :=
      fun x y h => prod_congr rfl fun j hj =>
        hf j x y fun p hp => h p (mem_biUnion.mpr ⟨j, hj, hp⟩)
    simp only [prod_insert hi]
    exact (hX _ _ hd _ _ (hf i) hr).trans (congrArg ((𝔼 x, f i (X x)) * ·) ih)

lemma Independent.coord_prod {X : Ω → κ → V} (hX : Independent X)
    (B : Finset κ) (f : κ → V → ℝ) :
    (𝔼 x, ∏ p ∈ B, f p (X x p)) = ∏ p ∈ B, 𝔼 x, f p (X x p) := by
  classical
  exact hX.prod B (fun p => {p}) (fun p y => f p (y p))
    (fun i j hij => by simp [hij]) (fun p x y h => congrArg _ (h p (by simp)))

/-- Unit-size factors allow an additive telescoping error. -/
lemma prod_diff_le_sum (S : Finset J) (f g a : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (h : ∀ i, |f i - g i| ≤ a i) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hf' : |∏ i ∈ S, f i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hf j
    have he (u v x y : ℝ) : u * x - v * y = (u - v) * x + v * (x - y) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hf').trans (h i))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

/-- For factors close to one, the error is multiplicative. -/
lemma prod_diff_one (S : Finset J) (f a : J → ℝ)
    (h : ∀ i, |f i - 1| ≤ a i) :
    |(∏ i ∈ S, f i) - 1| ≤ (∏ i ∈ S, (1 + a i)) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hf : |∏ i ∈ S, f i| ≤ ∏ i ∈ S, (1 + a i) := by
      have ht := abs_add_le (∏ i ∈ S, f i - 1) 1
      rw [sub_add_cancel, abs_one] at ht
      linarith
    have he (u x : ℝ) : u * x - 1 = (u - 1) * x + (x - 1) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ht := mul_le_mul (h i) hf (abs_nonneg _) ((abs_nonneg _).trans (h i))
    linarith

variable [DecidableEq ι]

lemma block_reads (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Reads B (block q B r S) := by
  intro x y h
  unfold block
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have he : hits B x i = hits B y i := by
    unfold hits
    rw [filter_congr (show ∀ p ∈ B, i ∈ x p ↔ i ∈ y p from fun p hp => by rw [h p hp])]
  rw [he]

lemma total_hits (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    ∑ i ∈ S, hits B x i = ∑ p ∈ B, number S (x p) := by
  simp only [hits, number, card_filter]
  rw [sum_comm]

lemma no_hit_prod (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    (if ∑ i ∈ S, hits B x i = 0 then (1 : ℝ) else 0) = ∏ p ∈ B, miss S (x p) := by
  rw [total_hits]
  split
  next h =>
    symm
    refine prod_eq_one fun p hp => ?_
    have hz := (single_le_sum (f := fun p => number S (x p)) (fun _ _ => Nat.zero_le _) hp)
    simp [miss, Nat.eq_zero_of_le_zero (hz.trans h.le)]
  next h =>
    obtain ⟨p, hp, hp'⟩ := exists_ne_zero_of_sum_ne_zero h
    symm
    exact prod_eq_zero hp (by simp [miss, hp'])

/-- The first two moments at each prime, and independence over different primes. -/
structure ResidueLaw (q : κ → ℕ) (S : Finset ι) (X : Ω → κ → Finset ι) : Prop where
  indep : Independent X
  single : ∀ p, ∀ i ∈ S, (𝔼 x, hit i (X x p)) = (q p : ℝ)⁻¹
  pair : ∀ p, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x p) * hit j (X x p)) = ((q p : ℝ)⁻¹) ^ 2

end Chowla.Sieve

end

open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι Ω J Δ : Type*} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Error for one block and t distinct forms. -/
def blockError (q : κ → ℕ) (B : Finset κ) (r t : ℕ) : ℝ :=
  (density q B ^ t)⁻¹ *
    ((∏ p ∈ B, (1 + (4 : ℝ) ^ t * (t * (q p : ℝ)⁻¹))) / 2 ^ (2 * r) +
      ∑ p ∈ B, (t : ℝ) ^ 2 * ((q p : ℝ)⁻¹) ^ 2)

variable {q : κ → ℕ} {S : Finset ι} {X : Ω → κ → Finset ι}

lemma ResidueLaw.no_hit (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    |(𝔼 x, ∏ p ∈ B, miss S (X x p)) - density q B ^ S.card| ≤
      ∑ p ∈ B, (S.card : ℝ) ^ 2 * ((q p : ℝ)⁻¹) ^ 2 := by
  have hu (p : κ) : (q p : ℝ)⁻¹ ≤ 1 :=
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast show 1 < q p from hq p)).le
  rw [hX.indep.coord_prod B (fun _ => miss S), density, ← prod_pow]
  refine prod_diff_le_sum B _ _ _ ?_ ?_ ?_
  · intro p
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro x _
    unfold miss
    split <;> simp
  · intro p
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hu p)) _)]
    exact pow_le_one₀ (sub_nonneg.mpr (hu p)) (sub_le_self _ (by positivity))
  · intro p
    exact miss_error (X := fun x => X x p) (by positivity) (hu p)
      (hX.single p) (hX.pair p)

lemma ResidueLaw.moment (hX : ResidueLaw q S X) (B : Finset κ) :
    (𝔼 x, (4 : ℝ) ^ (∑ i ∈ S, hits B (X x) i)) ≤
      ∏ p ∈ B, (1 + (4 : ℝ) ^ S.card * (S.card * (q p : ℝ)⁻¹)) := by
  simp only [total_hits, ← prod_pow_eq_pow_sum]
  rw [hX.indep.coord_prod B (fun _ A => (4 : ℝ) ^ number S A)]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by positivity)
    fun p _ => exponential_moment (X := fun x => X x p) (hX.single p)

lemma ResidueLaw.truncation (hX : ResidueLaw q S X) (B : Finset κ) (r : ℕ) :
    |(𝔼 x, ∏ i ∈ S, trunc r (hits B (X x) i)) - (𝔼 x, ∏ p ∈ B, miss S (X x p))| ≤
      (∏ p ∈ B, (1 + (4 : ℝ) ^ S.card * (S.card * (q p : ℝ)⁻¹))) / 2 ^ (2 * r) := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (hX.moment B) (by positivity : 0 ≤
    (2 : ℝ) ^ (2 * r)))
  rw [div_eq_mul_inv, expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [← no_hit_prod, ← div_eq_mul_inv]
  exact trunc_prod_error S (hits B (X x)) r

theorem ResidueLaw.error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) :
    |(𝔼 x, block q B r S (X x)) - 1| ≤ blockError q B r S.card := by
  have hd : 0 < density q B ^ S.card := pow_pos (density_pos hq B) _
  simp only [block, blockError]
  conv_lhs => rw [← mul_expect, ← inv_mul_cancel₀ hd.ne', ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hd)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hd).le
  exact (abs_sub_le _ _ _).trans (add_le_add (hX.truncation B r) (hX.no_hit hq B))

variable [Fintype J]

/-- Error coming from the independent residue model. -/
def modelError (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  (∏ j, (1 + blockError q (B j) (r j) t)) - 1

/-- Sum of the absolute coefficients of the expansion weighted by modulus. -/
def expansionCost (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  ∏ j, (density q (B j) ^ t)⁻¹ * cost q (B j) (r j) ^ t

theorem ResidueLaw.mixed_error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    |(𝔼 x, ∏ j, block q (B j) (r j) S (X x)) - 1| ≤ modelError q B r S.card := by
  rw [hX.indep.prod univ B (fun j => block q (B j) (r j) S) hdis
    (fun j => block_reads q (B j) (r j) S)]
  exact prod_diff_one univ _ _ (fun j => hX.error hq (B j) (r j))

variable [Fintype Δ]

/-- A weighted observation of the actual divisibility table agrees
with the ideal model on every cylinder, to error δ times the modulus. -/
def Discrepancy (q : κ → ℕ) (Y : Δ → κ → Finset ι) (w : Δ → ℝ)
    (X : Δ → Ω → κ → Finset ι) (δ : ℝ) : Prop :=
  ∀ T f, Reads T f → (∀ x, |f x| ≤ 1) →
    |(𝔼 y, w y * f (Y y)) - (𝔼 y, w y * (𝔼 x, f (X y x)))| ≤
      δ * ∏ p ∈ T, (q p : ℝ)

theorem mixed_moment {X : Δ → Ω → κ → Finset ι} (hX : ∀ y, ResidueLaw q S (X y)) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (n : Δ → ι → ℕ) (w : Δ → ℝ) (hw : ∀ y, |w y| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    [Nonempty Δ] (h : Discrepancy q (fun y p => S.filter fun i => q p ∣ n y i) w X δ) :
    |(𝔼 y, w y * ∏ i ∈ S, majorant q B r (n y i)) - (𝔼 y, w y)| ≤
      δ * expansionCost q B r S.card + modelError q B r S.card := by
  let Y : Δ → κ → Finset ι := fun y p => S.filter fun i => q p ∣ n y i
  let A : ((κ → Finset ι) → ℝ) → ℝ := fun f => 𝔼 y, w y * f (Y y)
  let C : ((κ → Finset ι) → ℝ) → ℝ := fun f => (𝔼 y, w y * (𝔼 x, f (X y x)))
  let F : (κ → Finset ι) → ℝ := fun x => ∏ j, block q (B j) (r j) S x
  have hex : Expansion q F (expansionCost q B r S.card) :=
    Expansion.prod (fun p => (show 1 ≤ 2 by decide).trans (hq p)) univ
      (fun j => block q (B j) (r j) S) _ (fun j _ => expansion_block hq _ _ _)
  have hcomp : |A F - C F| ≤ δ * expansionCost q B r S.card := by
    apply hex.compare A C _ _ _ _ hδ h
    · intro f g
      simp only [A, mul_add, expect_add_distrib]
    · intro f g
      simp only [C, expect_add_distrib, mul_add]
    · intro c f
      simp only [A, mul_left_comm _ c, mul_expect]
    · intro c f
      simp only [C, ← mul_expect, mul_left_comm _ c]
  have hid : |C F - (𝔼 y, w y)| ≤ modelError q B r S.card := by
    unfold C
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro y _
    rw [← mul_sub_one, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw y)).trans
      ((hX y).mixed_error hq B r hdis)
  simp only [prod_majorant_eq]
  exact (abs_sub_le _ (C F) _).trans (add_le_add hcomp hid)

end Chowla.Sieve
