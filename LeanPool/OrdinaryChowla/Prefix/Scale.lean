/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Period
public import LeanPool.OrdinaryChowla.Entropy.StageBins
public import LeanPool.OrdinaryChowla.Prefix.Weights
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Bounding the number and period of the prefix labels

Every label determines a nonempty set of possible prime products. Different
labels have disjoint sets of products. Their common length bound therefore
controls both the number of labels and every prime that can be chosen.
-/

@[expose] public section
noncomputable section

/-! ## The prior of the initial divisor

The full initial count is exactly the mixture of divisibility marks with
probabilities proportional to the reciprocal divisor. The mass deficit in
the ordinary initial estimate transfers to any common multiple of its period.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Divisors

/-- The initial divisor data from the first dictionary construction. -/
structure Seed (Q : ℕ) where
  /-- Finite set of candidate divisors. -/
  A : Finset ℕ
  /-- Lower cutoff on the divisor count. -/
  U : ℝ
  /-- Upper cutoff on the divisor count. -/
  V : ℝ
  pos : 0 < Q
  window : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q
  positive : 0 < mass A

namespace Seed

variable {Q : ℕ} (S : Seed Q)

/-- Choice of a divisor from the seed. -/
abbrev Letter := ↥S.A
/-- Probability proportional to the reciprocal of the divisor. -/
def prior (d : S.Letter) : ℝ := (d.val : ℝ)⁻¹ / mass S.A
/-- Truncated and normalized divisor count. -/
def weight (n : ℕ) : ℝ := W S.A S.U S.V n
/-- Normalized divisor count before truncation. -/
def uncut (n : ℕ) : ℝ := w S.A n / mass S.A

theorem d_pos (d : S.Letter) : 0 < d.val := S.pos.trans_le (S.window _ d.property).1

theorem d_dvd (d : S.Letter) : d.val ∣ (2 * Q).factorial :=
  Nat.dvd_factorial (S.d_pos d) (S.window _ d.property).2.le

theorem prior_nonneg (d : S.Letter) : 0 ≤ S.prior d :=
  div_nonneg (by positivity) S.positive.le

theorem prior_sum : ∑ d, S.prior d = 1 := by
  unfold prior
  rw [← sum_div, sum_coe_sort S.A (fun d => (d : ℝ)⁻¹)]
  exact div_self S.positive.ne'

theorem weight_period : Haar.Depends (2 * Q).factorial S.weight :=
  fun _ _ h => W_modEq S.pos S.window S.U S.V h

theorem uncut_period : Haar.Depends (2 * Q).factorial S.uncut :=
  fun _ _ h => congrArg (· / mass S.A) (w_modEq S.pos S.window h)

theorem weight_nonneg (n : ℕ) : 0 ≤ S.weight n := W_nonneg _ _ _ _

theorem weight_le (n : ℕ) : S.weight n ≤ S.uncut n := W_le _ _ _ _

theorem weight_mul {d : ℕ} (hd : d.Coprime (2 * Q).factorial) (n : ℕ) :
    S.weight (d * n) = S.weight n := W_coprime S.pos S.window S.U S.V hd n

theorem uncut_eq (n : ℕ) :
    S.uncut n = ∑ d : S.Letter, S.prior d * Erase.mark d.val n := by
  rw [uncut, w_nat, ← sum_coe_sort S.A (fun d => if d ∣ n then (1 : ℝ) else 0), sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hd := S.d_pos d
  have hm := S.positive
  by_cases h : d.val ∣ n
  · simp only [prior, Erase.mark, ite_eq_left h]
    field_simp
  · simp [prior, Erase.mark, h]

variable {M : ℕ} [NeZero M]

theorem uncut_mean (hd : (2 * Q).factorial ∣ M) : Haar.mean M S.uncut = 1 := by
  have he (d : S.Letter) := Haar.mean_mark M ((S.d_dvd d).trans hd)
  rw [show S.uncut = (fun n => ∑ d : S.Letter, S.prior d * Erase.mark d.val n)
    from funext S.uncut_eq, Haar.mean_sum M _ (fun d n => S.prior d * Erase.mark d.val n)]
  simp only [Haar.mean_const_mul, he, mul_one, S.prior_sum]

/-- Only the initial loss estimate on the unit grid is needed. -/
theorem weight_mass {u : Cut} {ε : ℝ} (hd : (2 * Q).factorial ∣ M)
    (hloss : I u 1 (fun _ n => S.uncut n - S.weight n) ≤ ε) :
    1 - ε ≤ Haar.mean M S.weight := by
  have hp : Haar.Depends M (fun n => S.uncut n - S.weight n) := fun x y h =>
    congrArg₂ (· - ·) (S.uncut_period.of_dvd hd x y h) (S.weight_period.of_dvd hd x y h)
  rw [Haar.I_eq_mean u 1 M hp, Nat.cast_one, one_mul, Haar.mean_sub, S.uncut_mean hd] at hloss
  linarith only [hloss]

end Seed

end Chowla.Prefix

end

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

/-- The length comparisons needed before selecting the suffix prime.
They allow nonintegral bin endpoints and rounding in earlier stages. -/
structure Scale {ι : Type*} [Fintype ι] (s : ι → Slot) (Q P K : ℕ) where
  /-- Interval length corresponding to a choice of bin labels. -/
  H : Label s → ℕ
  /-- Scale of the dilations corresponding to a choice of bin labels. -/
  T : Label s → ℕ
  separate : StageBins.Separate s
  start : 2 ≤ Q
  lower : ∀ p ∈ StageBins.S s, 2 * Q < p
  top : 3 * K < P
  time_pos : ∀ a, 0 < T a
  time_le : ∀ a, T a ≤ H a
  length : ∀ a, H a ≤ K
  lo : ∀ a c, T a ≤ Q * Fixed.d (chosen s a) c
  hi : ∀ a c, 2 * Q * Fixed.d (chosen s a) c ≤ 3 * T a

namespace Scale

variable {ι : Type*} [Fintype ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)

include G

theorem prod_le (a : Label s) (c : Fixed.Choice (chosen s a)) :
    Fixed.d (chosen s a) c ≤ K := by
  have hQ := G.start
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  exact (Nat.mul_le_mul_right _ (show 3 ≤ 2 * Q by omega)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem start_le : 2 * Q ≤ 3 * K := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Label s))
  obtain ⟨c⟩ := (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  exact (Nat.le_mul_of_pos_right _ (Fixed.d_pos _ c)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem upper {p : ℕ} (hp : p ∈ StageBins.S s) : p ≤ K := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  have hx (k : ι) : ∃ (a : (s k).Label) (r : ((s k).bin a).Letter), k = i → r.val = p := by
    by_cases h : k = i
    · subst k
      exact ⟨j, ⟨p, hj⟩, fun _ => rfl⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty (s k).Label)
      obtain ⟨r⟩ := (inferInstance : Nonempty ((s k).bin a).Letter)
      exact ⟨a, r, fun h' => (h h').elim⟩
  choose a c hc using hx
  have hd : p ∣ Fixed.d (chosen s a) c := by
    rw [← hc i rfl]
    exact dvd_prod_of_mem (fun k => (c k).val) (mem_univ i)
  exact (Nat.le_of_dvd (Fixed.d_pos _ c) hd).trans (G.prod_le a c)

/-- Recovering the bin label from any prime product uses only disjointness. -/
theorem label_eq {a a' : Label s} (c : Fixed.Choice (chosen s a))
    (c' : Fixed.Choice (chosen s a'))
    (he : Fixed.d (chosen s a) c = Fixed.d (chosen s a') c') : a = a' := by
  funext i
  by_contra h
  have hp := (chosen s a i).prime (c i)
  have hd : (c i).val ∣ Fixed.d (chosen s a') c' :=
    he ▸ (show (c i).val ∣ Fixed.d (chosen s a) c from
      dvd_prod_of_mem (fun j => (c j).val) (mem_univ i))
  refine (hp.coprime_iff_not_dvd.mp ?_) hd
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes hp ((chosen s a' j).prime (c' j))).mpr ?_
  intro heq
  by_cases hij : i = j
  · subst j
    exact disjoint_left.mp ((s i).disj (a i) (a' i) h) (c i).property
      (heq.symm ▸ (c' i).property)
  exact disjoint_left.mp (G.separate hij) ((s i).bin_subset (a i) (c i).property)
    (heq.symm ▸ (s j).bin_subset (a' j) (c' j).property)

theorem card_labels [DecidableEq ι] : Fintype.card (Label s) ≤ K := by
  let c (a : Label s) := Classical.choice (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  let index (a : Label s) : Fin K := ⟨Fixed.d (chosen s a) (c a) - 1, by
    have := G.prod_le a (c a)
    have := Fixed.d_pos _ (c a)
    omega⟩
  have hinj : Function.Injective index := by
    intro a a' h
    have hv := congrArg Fin.val h
    dsimp only [index] at hv
    apply G.label_eq (c a) (c a')
    have := Fixed.d_pos _ (c a)
    have := Fixed.d_pos _ (c a')
    omega
  exact (Fintype.card_le_of_injective index hinj).trans_eq (Fintype.card_fin _)

theorem q_dvd : StageBins.q s ∣ (3 * K).factorial :=
  G.separate.q_dvd <| fun p hp => Nat.dvd_factorial (StageBins.prime s hp).pos
    ((G.upper hp).trans (by omega))

theorem seed_dvd : (2 * Q).factorial ∣ (3 * K).factorial :=
  Nat.factorial_dvd_factorial G.start_le

theorem seed_coprime : (2 * Q).factorial.Coprime (StageBins.q s) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun j _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  have hs : p ∈ StageBins.S s :=
    mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j hp⟩
  exact ((StageBins.prime s hs).coprime_factorial_of_lt (G.lower p hs)).symm

theorem top_coprime {p : ℕ} (hp : p ∈ primes P) (r : ℕ) (hr : r ∈ StageBins.S s) :
    r.Coprime p := by
  obtain ⟨⟨hp', _⟩, hprime⟩ := mem_primes.mp hp
  exact (Nat.coprime_primes (StageBins.prime s hr) hprime).mpr
    (show r < p from by have := G.top; have := G.upper hr; omega).ne

end Scale

end Chowla.Prefix
