/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The block sieve and its divisor expansion -/

@[expose] public section
noncomputable section

/-! ## Even Bonferroni truncations for a block of primes

The only counting variable here is the number of divisors in one block.
The exponential remainder bound applies jointly to a finite family of
integers, without any assumption about independence between them.
-/

section

open Finset
namespace Chowla.Sieve

/-- Inclusion-exclusion through degree `2 * r`. -/
def trunc (r n : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), (-1 : ℝ) ^ a * (n.choose a : ℝ)

@[simp] theorem trunc_zero (r : ℕ) : trunc r 0 = 1 := by
  unfold trunc
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    simp

theorem trunc_succ (r n : ℕ) : trunc r (n + 1) = (n.choose (2 * r) : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * r))
  push_cast at h
  simpa [trunc, pow_mul] using h

theorem trunc_nonneg (r n : ℕ) : 0 ≤ trunc r n := by
  cases n with
  | zero => simp
  | succ n => rw [trunc_succ]; positivity

theorem trunc_le (r n : ℕ) : trunc r n ≤ (2 : ℝ) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ]
    exact_mod_cast (Nat.choose_le_two_pow n (2 * r)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))

theorem trunc_eq_indicator {r n : ℕ} (h : n ≤ 2 * r) :
    trunc r n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ, Nat.choose_eq_zero_of_lt (show n < 2 * r by omega)]
    simp

variable {ι : Type*}

theorem trunc_prod_le (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    (∏ i ∈ S, trunc r (n i)) ≤ (2 : ℝ) ^ (∑ i ∈ S, n i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => trunc_nonneg _ _) (fun i _ => trunc_le _ _)

theorem trunc_prod_indicator (S : Finset ι) (n : ι → ℕ) (r : ℕ)
    (h : ∑ i ∈ S, n i ≤ 2 * r) :
    (∏ i ∈ S, trunc r (n i)) = if ∑ i ∈ S, n i = 0 then 1 else 0 := by
  split
  next h0 =>
    exact prod_eq_one fun i hi =>
      by rw [show n i = 0 from Nat.eq_zero_of_le_zero
        ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h0.le), trunc_zero]
  next h0 =>
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h0
    refine prod_eq_zero hi ?_
    rw [trunc_eq_indicator ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h)]
    simp [hne]

/-- The numerator error is zero below the truncation threshold. Above
it a factor of two per hit absorbs the entire product. -/
theorem trunc_prod_error (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    |(∏ i ∈ S, trunc r (n i)) - (if ∑ i ∈ S, n i = 0 then 1 else 0)|
      ≤ (4 : ℝ) ^ (∑ i ∈ S, n i) / 2 ^ (2 * r) := by
  by_cases h : ∑ i ∈ S, n i ≤ 2 * r
  · rw [trunc_prod_indicator S n r h, sub_self, abs_zero]
    positivity
  have hn : ∑ i ∈ S, n i ≠ 0 := by omega
  rw [ite_eq_right hn, sub_zero, abs_of_nonneg (prod_nonneg fun i _ => trunc_nonneg _ _)]
  refine (trunc_prod_le S n r).trans ?_
  rw [le_div_iff₀ (by positivity), ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Chowla.Sieve

end

/-! ## From cylinder discrepancy to divisor polynomials

A cylinder of modulus Q uses only the coordinates indexed by the
prime divisors of Q. Its discrepancy is at most δ Q. A finite sum
of products of these tests inherits this bound with an explicit
cost obtained by addition and multiplication of moduli.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve

variable {κ V : Type*}

/-- The test only reads the indicated coordinates. -/
def Reads (S : Finset κ) (f : (κ → V) → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ S, x p = y p) → f x = f y

/-- A proof of a finite expansion costing at most c. -/
inductive Expansion (q : κ → ℕ) : ((κ → V) → ℝ) → ℝ → Prop
  | atom (S : Finset κ) (f : (κ → V) → ℝ)
      (hdep : Reads S f) (hbd : ∀ x, |f x| ≤ 1) :
      Expansion q f (∏ p ∈ S, (q p : ℝ))
  | add {f g : (κ → V) → ℝ} {a b : ℝ}
      (hf : Expansion q f a) (hg : Expansion q g b) :
      Expansion q (fun x => f x + g x) (a + b)
  | scale (b : ℝ) {f : (κ → V) → ℝ} {a : ℝ} (hf : Expansion q f a) :
      Expansion q (fun x => b * f x) (|b| * a)
  | mono {f : (κ → V) → ℝ} {a b : ℝ} (hf : Expansion q f a) (hle : a ≤ b) :
      Expansion q f b

namespace Expansion
variable {q : κ → ℕ} {f g : (κ → V) → ℝ} {a b : ℝ}

lemma nonneg (hf : Expansion q f a) : 0 ≤ a := by
  induction hf with
  | atom S f hdep hbd => exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  | add _ _ ih jh => exact add_nonneg ih jh
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | mono _ h ih => exact ih.trans h

lemma one (q : κ → ℕ) : Expansion q (fun _ : κ → V => (1 : ℝ)) 1 := by
  simpa using atom (q := q) ∅ (fun _ : κ → V => (1 : ℝ))
    (fun _ _ _ => rfl) (by simp)

lemma zero (q : κ → ℕ) : Expansion q (fun _ : κ → V => (0 : ℝ)) 0 := by
  simpa using scale (0 : ℝ) (one (V := V) q)

lemma mul_atom (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a)
    (S : Finset κ) (hdep : Reads S g) (hbd : ∀ x, |g x| ≤ 1) :
    Expansion q (fun x => f x * g x) (a * ∏ p ∈ S, (q p : ℝ)) := by
  classical
  induction hf with
  | atom T f hdep' hbd' =>
    refine (atom (q := q) (T ∪ S) (fun x => f x * g x) ?_ ?_).mono ?_
    · intro x y h
      dsimp only
      rw [hdep' x y (fun i hi => h i (mem_union_left S hi)),
        hdep x y (fun i hi => h i (mem_union_right T hi))]
    · intro x
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hbd' x)).trans (hbd x)
    · rw [← prod_union_inter]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        (one_le_prod₀ fun i _ => by exact_mod_cast hq i)
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh
  | scale b _ ih =>
    simpa only [mul_assoc] using ih.scale b
  | mono _ h ih =>
    exact ih.mono (mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => Nat.cast_nonneg _))

lemma mul (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a) (hg : Expansion q g b) :
    Expansion q (fun x => f x * g x) (a * b) := by
  induction hg with
  | atom S g hdep hbd => exact hf.mul_atom hq S hdep hbd
  | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | scale b _ ih => simpa only [mul_left_comm b, mul_left_comm |b|] using ih.scale b
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h hf.nonneg)

lemma sum {ι : Type*} (S : Finset ι) (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (V := V) q
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {ι : Type*} (hq : ∀ p, 1 ≤ q p) (S : Finset ι)
    (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∏ i ∈ S, f i x) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one (V := V) q
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact mul hq (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Comparison by testing the two linear functionals on cylinders. -/
lemma compare (hf : Expansion q f a) (A B : ((κ → V) → ℝ) → ℝ)
    (hA : ∀ f g, A (fun x => f x + g x) = A f + A g)
    (hB : ∀ f g, B (fun x => f x + g x) = B f + B g)
    (mA : ∀ (c : ℝ) f, A (fun x => c * f x) = c * A f)
    (mB : ∀ (c : ℝ) f, B (fun x => c * f x) = c * B f)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ S f, Reads S f → (∀ x, |f x| ≤ 1) →
      |A f - B f| ≤ δ * ∏ p ∈ S, (q p : ℝ)) :
    |A f - B f| ≤ δ * a := by
  induction hf with
  | atom S f hdep hbd => exact h S f hdep hbd
  | add hf hg ih jh =>
    rw [hA, hB, add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih jh)
  | scale c hf ih =>
    rw [mA, mB, ← mul_sub, abs_mul, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | mono hf hle ih => exact ih.trans (mul_le_mul_of_nonneg_left hle hδ)

end Expansion
end Chowla.Sieve

end

open Finset

namespace Chowla.Sieve

variable {κ ι J : Type*} [DecidableEq ι] [Fintype J]

/-- Fraction of residues that avoid the primes of the block in one coordinate. -/
def density (q : κ → ℕ) (B : Finset κ) : ℝ :=
  ∏ p ∈ B, (1 - (q p : ℝ)⁻¹)

lemma density_pos {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    0 < density q B := by
  refine prod_pos fun p _ => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
  exact_mod_cast show 1 < q p from hq p

/-- Number of hits at the vertex i in the block B. -/
def hits (B : Finset κ) (x : κ → Finset ι) (i : ι) : ℕ :=
  (B.filter fun p => i ∈ x p).card

/-- The block product evaluated on a table of divisibility events. -/
def block (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι)
    (x : κ → Finset ι) : ℝ :=
  (density q B ^ S.card)⁻¹ * ∏ i ∈ S, trunc r (hits B x i)

/-- The real majorant on natural arguments. A row uses ordinary divisibility. -/
def majorant (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (n : ℕ) : ℝ :=
  ∏ j, (density q (B j))⁻¹ * trunc (r j) ((B j).filter fun p => q p ∣ n).card

lemma majorant_nonneg {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : J → Finset κ)
    (r : J → ℕ) (n : ℕ) : 0 ≤ majorant q B r n := by
  exact prod_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (density_pos hq _).le) (trunc_nonneg _ _)

lemma majorant_eq_of_avoids {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ) {n : ℕ}
    (h : ∀ j, ∀ p ∈ B j, ¬ q p ∣ n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  rw [majorant, ← prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [filter_eq_empty_iff.mpr (h j)]
  simp

lemma majorant_prime {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ)
    (hq : ∀ p, 2 ≤ q p) {n : ℕ} (hn : n.Prime)
    (h : ∀ j, ∀ p ∈ B j, q p < n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  apply majorant_eq_of_avoids
  intro j p hp hd
  rcases (Nat.dvd_prime hn).mp hd with h1 | h2
  · have := hq p
    omega
  · exact (h j p hp).ne h2

lemma prod_majorant_eq {q : κ → ℕ} {B : J → Finset κ} {r : J → ℕ}
    (S : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ S, majorant q B r (n i)) =
    ∏ j, block q (B j) (r j) S (fun p => S.filter fun i => q p ∣ n i) := by
  simp only [majorant]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [block, prod_mul_distrib, prod_const, inv_pow]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [hits, hi]

/-- The size of a divisor expansion weighted by the modulus of each term. -/
def cost (q : κ → ℕ) (B : Finset κ) (r : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), ∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)

lemma cost_nonneg (q : κ → ℕ) (B : Finset κ) (r : ℕ) : 0 ≤ cost q B r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _

private lemma geom_le {w : ℝ} (hw : 0 ≤ w) (d : ℕ) :
    (∑ a ∈ range (d + 1), w ^ a) ≤ (1 + w) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ (1 + w), pow_succ w]
    have hpow := pow_le_pow_left₀ hw (show w ≤ 1 + w by linarith) d
    have hh := mul_le_mul_of_nonneg_right hpow hw
    linarith

lemma cost_le {q : κ → ℕ} {B : Finset κ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p ∈ B, (q p : ℝ) ≤ L) (r : ℕ) :
    cost q B r ≤ (1 + B.card * L) ^ (2 * r) := by
  refine le_trans ?_ (geom_le (w := B.card * L) (by positivity) (2 * r))
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _ ∈ B.powersetCard a, L ^ a := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht, hcard⟩ := mem_powersetCard.mp hT
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => h p (ht hp))
    _ = ((B.card.choose a : ℕ) : ℝ) * L ^ a := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow B.card a)
        (pow_nonneg hL _)

lemma hits_choose (B : Finset κ) (x : κ → Finset ι) (i : ι) (a : ℕ) :
    ((hits B x i).choose a : ℝ) =
      ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0 := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hits, ← card_powersetCard]
  congr 2
  ext T
  simp only [mem_filter, mem_powersetCard, subset_iff]
  grind

theorem expansion_trunc (q : κ → ℕ) (B : Finset κ) (r : ℕ) (i : ι) :
    Expansion q (fun x => trunc r (hits B x i)) (cost q B r) := by
  classical
  simp only [trunc, hits_choose, cost]
  refine Expansion.sum _ (fun a x => (-1 : ℝ) ^ a *
    ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
  intro a _
  have ht : Expansion q
      (fun x : κ → Finset ι => ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0)
      (∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)) := by
    refine Expansion.sum _ (fun T x => if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
    intro T _
    refine Expansion.atom T _ ?_ ?_
    · intro x y h
      dsimp only
      have hi : (∀ p ∈ T, i ∈ x p) ↔ ∀ p ∈ T, i ∈ y p :=
        forall_congr' fun p => forall_congr' fun hp => by rw [h p hp]
      simp only [hi]
    · intro x
      split <;> simp
  simpa only [abs_pow, abs_neg, abs_one, one_pow, one_mul] using ht.scale ((-1 : ℝ) ^ a)

theorem expansion_block {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Expansion q (block q B r S) ((density q B ^ S.card)⁻¹ * cost q B r ^ S.card) := by
  have he := Expansion.prod (q := q) (fun p => (show 1 ≤ 2 by decide).trans (hq p)) S
    (fun i x => trunc r (hits B x i)) (fun _ => cost q B r)
    (fun i _ => expansion_trunc q B r i)
  have hp := density_pos hq B
  unfold block
  simpa only [prod_const, abs_of_pos (show 0 < (density q B ^ S.card)⁻¹ by positivity)]
    using he.scale ((density q B ^ S.card)⁻¹)

end Chowla.Sieve
