/-
Copyright (c) 2026 Sinity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sinity
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

import Mathlib.Algebra.BigOperators.Field

/-
Upstream NOTICE

Counting set families with odd upper counts
Author: Sinity

The whole repository, including the paper, is licensed under the Apache License, Version 2.0.
See LICENSE.

The author also makes the paper (paper/odd-upper-counts.tex and .pdf) available under the
Creative Commons Attribution 4.0 International licence (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/. This is an additional permission;
the Apache License applies to these files as well.
-/

/-!
# Families of sets with parity conditions

Source: https://mathoverflow.net/questions/420184
Original formalization of the family: @zarnab222-dev

The update to the question asks for existence and the exact value of the
limiting constant. The ground set is Fin n. The parity count includes X
itself, and the empty family counts. Thus log of the cardinality is
defined for all n, including n = 0.
-/

namespace OMA.OddUpperCounts

/-- The families S of subsets of Fin n in which every member lies in an odd number of members. -/
@[expose] public def F (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun S => ∀ X ∈ S, Odd ((S.filter (fun Y => X ⊆ Y)).card))

end OMA.OddUpperCounts

/-!
# Counting families with odd upper counts

Source: https://mathoverflow.net/questions/420184
Question by Mikhail Tikhomirov. Original family definition formalized by @zarnab222-dev.
Project directed by Sinity. OpenAI Codex (GPT-6.3 Astra)
developed the proof and formalization. Claude Fable 5.2
reviewed an earlier mathematical argument.

We evaluate the limiting constant asked for in the update to MathOverflow 420184.
The proof uses a binary transform D which counts strict supersets modulo two.
Averaging three local affine equations links the count to two estimates.

For the lower bound a descending construction repairs almost all random equations.
Its inputs are a covering lemma, a sparse upper set, and a rank estimate for
random restrictions of the incidence matrix of two consecutive layers.
For the upper bound we count the corresponding homogeneous solutions using
a probability law on supports. Comparison of opposite faces, concentration of
local dimensions and two mean value arguments bound its partition function.

Both bounds use a qualitative influence inequality. The sections Fair, Grid
and MonotoneLaw prove the needed form starting from the fair Boolean cube.
Compare Graham and Grimmett, Sharp thresholds for the random-cluster and
Ising models, Theorem 5.1 (arXiv:0903.1501). The proof here is self-contained
apart from Mathlib, including its four functions theorem and FKG inequality.
-/

namespace OMA.OddUpperCounts

def exactAsymptotic : Prop :=
  Filter.Tendsto (fun n : ℕ => Real.logb 2 ((F n).card : ℝ) / (2 : ℝ) ^ n)
    Filter.atTop (nhds (Real.logb 2 (3 / 2)))

theorem count_pos (n : ℕ) : 0 < (F n).card := by
  apply Finset.card_pos.mpr
  exact ⟨∅, by simp [F]⟩

theorem mem_iff_even_strict {n : ℕ} (S : Finset (Finset (Fin n))) :
    S ∈ F n ↔ ∀ X ∈ S, Even ((S.filter (fun Y => X ⊂ Y)).card) := by
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun X => forall_congr' fun hX => ?_
  have he : S.filter (fun Y => X ⊆ Y) = insert X (S.filter (fun Y => X ⊂ Y)) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hY, hXY⟩
      rcases eq_or_ssubset_of_subset hXY with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hY, h⟩
    · rintro (rfl | ⟨hY, hXY⟩)
      · exact ⟨hX, Finset.Subset.refl _⟩
      · exact ⟨hY, hXY.1⟩
  rw [he, Finset.card_insert_of_notMem (by simp)]
  rw [Nat.odd_iff, Nat.even_iff]
  omega

end OMA.OddUpperCounts

namespace Parity

open OMA.OddUpperCounts

abbrev Site (n : ℕ) := Finset (Fin n)
abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Site n → Bit

lemma bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  revert b
  decide

variable {n : ℕ}

def encode (S : Finset (Site n)) (i : Site n) : Bit := if i ∈ S then 1 else 0

theorem encode_bijective : Function.Bijective (encode (n := n)) := by
  constructor
  · intro S T h
    ext i
    have hi := congrFun h i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [encode]
  · intro x
    refine ⟨Finset.univ.filter (fun i => x i = 1), ?_⟩
    funext i
    rcases bit_cases (x i) with h | h <;> simp [encode, h]

def D (n : ℕ) : Word n →ₗ[Bit] Word n where
  toFun x i := ∑ j ∈ Finset.univ.filter (fun j => i ⊂ j), x j
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext i; simp [Finset.mul_sum]

lemma D_apply (x : Word n) (i : Site n) :
    D n x i = ∑ j ∈ Finset.univ.filter (fun j => i ⊂ j), x j := rfl

lemma D_encode (S : Finset (Site n)) (i : Site n) :
    D n (encode S) i = ((S.filter fun j => i ⊂ j).card : Bit) := by
  have he : (Finset.univ.filter (fun j => i ⊂ j)).filter (fun j => j ∈ S) =
      S.filter (fun j => i ⊂ j) := by ext; simp [and_comm]
  simp only [D_apply, encode, ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_one]

def good (x : Word n) : Prop := ∀ i, x i = 0 ∨ D n x i = 0

instance decGood (x : Word n) : Decidable (good x) := by unfold good; infer_instance

def words (n : ℕ) : Finset (Word n) := Finset.univ.filter good

theorem encode_good (S : Finset (Site n)) : S ∈ F n ↔ good (encode S) := by
  rw [mem_iff_even_strict]
  unfold good
  simp only [D_encode, ZMod.natCast_eq_zero_iff_even]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ S <;> simp [encode, h]

theorem count_words (n : ℕ) : (F n).card = (words n).card := by
  apply Finset.card_bijective encode encode_bijective
  intro S
  simp [words, encode_good]

lemma site_card (n : ℕ) : Fintype.card (Site n) = 2 ^ n := by
  simp [Site]

end Parity

namespace Parity.Labels

open Finset

abbrev K := ZMod 2
abbrev Label := Fin 3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : (ι → K) →ₗ[K] (ι → K))

def readout (x y : K) (l : Label) : K :=
  if l = 0 then x else if l = 1 then y else x + y

def rhs (l : Label) : K := if l = 2 then 1 else 0

def targets (x : ι → K) : Prop := ∀ i, x i = 0 ∨ D x i = 0

instance decTargets (x : ι → K) : Decidable (targets D x) := by unfold targets; infer_instance

def solutions : Finset (ι → K) := univ.filter (targets D)

def satisfies (rhs' : Label → K) (x : ι → K) (w : ι → Label) : Prop :=
  ∀ i, readout (x i) (D x i) (w i) = rhs' (w i)

instance decSat (rhs' : Label → K) (x : ι → K) (w : ι → Label) :
    Decidable (satisfies D rhs' x w) := by unfold satisfies; infer_instance

def fibre (rhs' : Label → K) (w : ι → Label) : Finset (ι → K) :=
  univ.filter fun x => satisfies D rhs' x w

def zeroSites (x : ι → K) : Finset ι :=
  univ.filter fun i => x i = 0 ∧ D x i = 0

theorem fibre_le (w : ι → Label) :
    (fibre D rhs w).card ≤ (fibre D 0 w).card := by
  by_cases h : (fibre D rhs w).Nonempty
  · obtain ⟨z, hz⟩ := h
    have hz' : satisfies D rhs z w := (mem_filter.mp hz).2
    apply card_le_card_of_injOn (fun x => x - z)
    · intro x hx
      have hx' : satisfies D rhs x w := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro i
      have sub (a b c d : K) (l : Label) :
          readout (a-c) (b-d) l = readout a b l - readout c d l := by
        unfold readout
        split_ifs <;> ring
      change readout ((x - z) i) (D (x - z) i) (w i) = 0
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, sub, hx' i, hz' i, sub_self]
    · intro x _ y _ hxy
      exact sub_left_inj.mp hxy
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

lemma fibre_sum (rhs' : Label → K) :
    ∑ w, (fibre D rhs' w).card =
      ∑ x : ι → K, ∏ i, (∑ l : Label, if readout (x i) (D x i) l = rhs' l then 1 else 0) := by
  simp only [fibre, Finset.card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : satisfies D rhs' x w
  · rw [ite_eq_left h]
    symm
    exact prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    unfold satisfies at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem affine_count :
    ∑ w, (fibre D rhs w).card = (solutions D).card * 2 ^ Fintype.card ι := by
  have localCount : ∀ x y : K, (∑ l : Label, if readout x y l = rhs l then 1 else 0) =
      if x = 0 ∨ y = 0 then (2 : ℕ) else 0 := by decide
  rw [fibre_sum, solutions, Finset.card_filter, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [localCount]
  by_cases h : targets D x
  · rw [ite_eq_left h, one_mul]
    simp [show ∀ i, x i = 0 ∨ D x i = 0 from h]
  · rw [ite_eq_right h, zero_mul]
    unfold targets at h
    push Not at h
    obtain ⟨i, h1, h2⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right (not_or.mpr ⟨h1, h2⟩))

theorem homogeneous_count :
    ∑ w, (fibre D 0 w).card = ∑ x : ι → K, 3 ^ (zeroSites D x).card := by
  have localCount : ∀ x y : K, (∑ l : Label, if readout x y l = 0 then 1 else 0) =
      if x = 0 ∧ y = 0 then (3 : ℕ) else 1 := by decide
  rw [fibre_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.zero_apply, localCount, ← prod_filter, prod_const, zeroSites]

theorem count_le :
    (solutions D).card * 2 ^ Fintype.card ι ≤ ∑ x : ι → K, 3 ^ (zeroSites D x).card := by
  rw [← affine_count, ← homogeneous_count]
  exact sum_le_sum fun w _ => fibre_le D w

end Parity.Labels

namespace Parity.Labels

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : (ι → K) →ₗ[K] (ι → K))

def misses (x : ι → K) (w : ι → Label) : ℕ :=
  (univ.filter fun i => readout (x i) (D x i) (w i) ≠ rhs (w i)).card

lemma weighted_sum (t : ℝ) (x : ι → K) (h : targets D x) :
    ∑ w : ι → Label, t ^ misses D x w = (2 + t) ^ Fintype.card ι := by
  have localCount (a b : K) (hab : a = 0 ∨ b = 0) :
      ∑ l : Label, (if readout a b l ≠ rhs l then t else 1) = 2 + t := by
    have bits : ∀ z : K, z = 0 ∨ z = 1 := by decide
    rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
      simp_all [Fin.sum_univ_succ, readout, rhs] <;> ring
  calc
    _ = ∏ i : ι, ∑ l : Label, (if readout (x i) (D x i) l ≠ rhs l then t else 1) := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun w _ => by rw [← prod_filter, prod_const]; rfl
    _ = _ := by
      simp only [localCount _ _ (h _), prod_const, card_univ]

theorem weighted_bound (t : ℝ) (ht : 0 ≤ t) (pick : (ι → Label) → (ι → K))
    (hpick : ∀ w, targets D (pick w)) :
    ∑ w, t ^ misses D (pick w) w ≤ (solutions D).card * (2 + t) ^ Fintype.card ι := by
  calc
    _ ≤ ∑ w : ι → Label, ∑ x ∈ solutions D, t ^ misses D x w := by
      refine sum_le_sum fun w _ => single_le_sum (f := fun x => t ^ misses D x w)
        (fun _ _ => by positivity) ?_
      exact mem_filter.mpr ⟨mem_univ _, hpick w⟩
    _ = _ := by
      rw [sum_comm]
      calc
        _ = ∑ _x ∈ solutions D, (2 + t) ^ Fintype.card ι :=
          sum_congr rfl fun x hx => weighted_sum D t x (mem_filter.mp hx).2
        _ = _ := by simp

end Parity.Labels

open Finset
open scoped BigOperators
noncomputable section
namespace Parity.Fair

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def prob (f : (ι → Bool) → Bool) : ℝ :=
  𝔼 x, if f x then (1 : ℝ) else 0

def influence (f : (ι → Bool) → Bool) (i : ι) : ℝ :=
  𝔼 x, if f x = f (Function.update x i (!(x i))) then (0 : ℝ) else 1

private abbrev Fn (ι : Type) := (ι → Bool) → ℝ

private def toggle (i : ι) (x : ι → Bool) := Function.update x i (!(x i))

omit [Fintype ι] in
@[simp] private lemma twice (i : ι) (x : ι → Bool) : toggle i (toggle i x) = x := by
  simp [toggle]

omit [Fintype ι] in
private lemma commute (i j : ι) (x : ι → Bool) :
    toggle i (toggle j x) = toggle j (toggle i x) := by
  by_cases h : i = j
  · rw [h]
  funext k
  by_cases hi : k = i
  · subst k
    simp [toggle, h]
  by_cases hj : k = j
  · subst k
    simp [toggle, Ne.symm h]
  simp [toggle, hi, hj]

private lemma invariant (i : ι) (g : Fn ι) :
    (𝔼 x, g (toggle i x)) = 𝔼 x, g x :=
  Fintype.expect_bijective _ (Function.Involutive.bijective (twice i)) _ _ (fun _ => rfl)

private def avg (i : ι) (g : Fn ι) : Fn ι := fun x => (g x + g (toggle i x)) / 2
private def diff (i : ι) (g : Fn ι) : Fn ι := fun x => (g x - g (toggle i x)) / 2
private def mass (g : Fn ι) : ℝ := 𝔼 x, (g x)^2
private def cost (s : Finset ι) (g : Fn ι) : ℝ := ∑ i ∈ s, mass (diff i g)
private def size (g : Fn ι) : ℝ := 𝔼 x, |g x|

private lemma mass_nn (g : Fn ι) : 0 ≤ mass g :=
  expect_nonneg fun _ _ => sq_nonneg _

private lemma cost_nn (s : Finset ι) (g : Fn ι) : 0 ≤ cost s g :=
  sum_nonneg fun _ _ => mass_nn _

private lemma average (i : ι) (g : Fn ι) : (𝔼 x, avg i g x) = 𝔼 x, g x := by
  simp only [avg, div_eq_mul_inv, ← expect_mul, expect_add_distrib, invariant i g]
  ring

private lemma split_mass (i : ι) (g : Fn ι) :
    mass g = mass (avg i g) + mass (diff i g) := by
  unfold mass
  rw [← average i (fun x => (g x)^2), ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  unfold avg diff
  ring

private lemma split_cost (i : ι) (s : Finset ι) (hi : i ∉ s) (g : Fn ι) :
    cost (insert i s) g = mass (diff i g) + cost s (avg i g) + cost s (diff i g) := by
  unfold cost
  rw [sum_insert hi, add_assoc, ← sum_add_distrib]
  apply congrArg (fun r : ℝ => mass (diff i g) + r)
  apply sum_congr rfl
  intro j _
  have ha : diff j (avg i g) = avg i (diff j g) := by
    funext x
    unfold diff avg
    rw [commute i j]
    ring
  have hb : diff j (diff i g) = diff i (diff j g) := by
    funext x
    unfold diff
    rw [commute i j]
    ring
  rw [ha, hb, ← split_mass]

omit [Fintype ι] in
private lemma constant_of_toggle [Finite ι] (g : Fn ι)
    (h : ∀ i x, g (toggle i x) = g x) (x y : ι → Bool) : g x = g y := by
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, ∀ z : ι → Bool, (∀ i ∉ s, z i = y i) → g z = g y from
    this univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    rw [show z = y from funext (by simpa using hz)]
  | @insert i s hi ih =>
    intro z hz
    by_cases he : z i = y i
    · apply ih z
      intro j hj
      by_cases hji : j = i
      · rwa [hji]
      exact hz j (by simp [hji, hj])
    rw [← h i z]
    apply ih
    intro j hj
    by_cases hji : j = i
    · subst j
      simp only [toggle, Function.update_self]
      revert he
      cases z i <;> cases y i <;> simp
    simpa [toggle, hji] using hz j (by simp [hji, hj])

private lemma fourth (i : ι) (u v : Fn ι) (hu : ∀ x, u (toggle i x) = u x)
    (hv : ∀ x, v (toggle i x) = -v x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : (𝔼 x, (u x) ^ 4) ≤ A ^ 2) (hb : (𝔼 x, (v x) ^ 4) ≤ B ^ 2) :
    (𝔼 x, (u x + v x / 2)^4) ≤ (A+B)^2 := by
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun x => (u x)^2) (fun x => (v x)^2)
  simp only [← pow_mul, show 2*2 = 4 by decide] at hc
  have hd := hc.trans (mul_le_mul ha hb (expect_nonneg fun _ _ => by positivity) (sq_nonneg _))
  have he : (𝔼 x, (u x)^2 * (v x)^2) ≤ A * B := by
    apply le_of_sq_le_sq _ (mul_nonneg hA hB)
    rwa [mul_pow]
  rw [← average i (fun x => (u x + v x / 2)^4)]
  calc
    _ = 𝔼 x, ((u x)^4 + 3/2 * ((u x)^2 * (v x)^2) + 1/16 * (v x)^4) := by
      apply expect_congr rfl
      intro x _
      simp only [avg, hu, hv]
      ring
    _ ≤ _ := by
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect]
      nlinarith [mul_nonneg hA hB]

/-- An elementary dual form of hypercontractivity. The variable n is a budget
for the number of odd splittings. Each odd split spends one unit of energy. -/
private theorem dual (s : Finset ι) (n : ℕ) (g : Fn ι) (c : ι → ℝ)
    (hc : ∀ j ∉ s, c j ^ 2 = 1)
    (hg : ∀ j ∉ s, ∀ x, g (toggle j x) = c j * g x) :
    ∃ u : Fn ι, (∀ j ∉ s, ∀ x, u (toggle j x) = c j * u x) ∧
      (𝔼 x, (u x)^4) ≤ mass g ^ 2 ∧
      n * mass g ≤ cost s g + (2:ℝ)^n * (𝔼 x, g x * u x) := by
  induction s using Finset.induction_on generalizing n g c with
  | empty =>
    refine ⟨g, hg, ?_, ?_⟩
    · have he : ∀ x, g x ^ 2 = mass g := by
        intro x
        have hh : ∀ i y, g (toggle i y) ^ 2 = g y ^ 2 := by
          intro i y
          rw [hg i (by simp), mul_pow, hc i (by simp), one_mul]
        unfold mass
        exact (Fintype.expect_const (ι := ι → Bool) (g x ^ 2)).symm.trans
          (expect_congr rfl fun y _ => constant_of_toggle (fun z => g z ^ 2) hh x y)
      simp_rw [show ∀ x, g x ^ 4 = mass g ^ 2 by intro x; rw [← he x]; ring]
      exact le_of_eq (Fintype.expect_const _)
    · have hn : (n:ℝ) ≤ 2^n := by
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [Nat.cast_succ, pow_succ]
          linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]
      simp only [cost, sum_empty, zero_add, ← sq]
      exact mul_le_mul_of_nonneg_right hn (mass_nn g)
  | @insert i s hi ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => 0, by simp, ?_, ?_⟩
      · simpa using sq_nonneg (mass g)
      · simpa using cost_nn (insert i s) g
    | succ n =>
      have hsign (a : ℝ) (ha : a^2 = 1) :
          ∀ j ∉ s, Function.update c i a j ^ 2 = 1 := by
        intro j hj
        by_cases hji : j = i
        · simp [hji, ha]
        simpa [hji] using hc j (by simp [hji, hj])
      obtain ⟨u, hu, hu4, hu2⟩ := ih (n+1) (avg i g) (Function.update c i 1)
        (hsign 1 (by norm_num)) (by
          intro j hj x
          by_cases hji : j = i
          · simp [hji, avg, add_comm]
          have h := hg j (by simp [hji, hj])
          unfold avg
          rw [commute i j, h, h, Function.update_of_ne hji]
          ring)
      obtain ⟨v, hv, hv4, hv2⟩ := ih n (diff i g) (Function.update c i (-1))
        (hsign (-1) (by norm_num)) (by
          intro j hj x
          by_cases hji : j = i
          · simp [hji, diff]; ring
          have h := hg j (by simp [hji, hj])
          unfold diff
          rw [commute i j, h, h, Function.update_of_ne hji]
          ring)
      have hui : ∀ x, u (toggle i x) = u x := by simpa using hu i hi
      have hvi : ∀ x, v (toggle i x) = -v x := by simpa using hv i hi
      refine ⟨fun x => u x + v x / 2, ?_, ?_, ?_⟩
      · intro j hj x
        simp only [mem_insert, not_or] at hj
        dsimp only
        rw [hu j hj.2, hv j hj.2, Function.update_of_ne hj.1, Function.update_of_ne hj.1]
        ring
      · rw [split_mass i g]
        exact fourth i u v hui hvi (mass_nn _) (mass_nn _) hu4 hv4
      · have he : (𝔼 x, g x * (u x + v x / 2)) =
            (𝔼 x, avg i g x * u x) + (𝔼 x, diff i g x * v x) * (1/2) := by
          rw [← average i (fun x => g x * (u x + v x / 2)), expect_mul,
            ← expect_add_distrib]
          apply expect_congr rfl
          intro x _
          simp only [avg, diff, hui, hvi]
          ring
        rw [he, split_mass i g, split_cost i s hi, pow_succ]
        rw [pow_succ] at hu2
        push_cast at hu2 ⊢
        linarith only [hu2, hv2]

private lemma pointwise (K a b : ℝ) (ha : |a| ≤ 1) :
    K * (a * b) ≤ |a| + K^4 * b^4 := by
  rw [← mul_pow, show K * (a*b) = a*(K*b) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul]
  rcases le_total |K*b| 1 with h | h
  · exact (mul_le_of_le_one_right (abs_nonneg _) h).trans
      (le_add_of_nonneg_right (by positivity))
  apply (mul_le_of_le_one_left (abs_nonneg _) ha).trans
  apply le_add_of_nonneg_of_le (abs_nonneg _)
  have hsq : |K*b| ≤ (K*b)^2 := by nlinarith [sq_abs (K*b)]
  nlinarith [sq_nonneg ((K*b)^2 - 1)]

private lemma small (s : Finset ι) (n : ℕ) (g : Fn ι) (c : ι → ℝ)
    (hc : ∀ j ∉ s, c j ^ 2 = 1)
    (hg : ∀ j ∉ s, ∀ x, g (toggle j x) = c j * g x)
    (hb : ∀ x, |g x| ≤ 1) (hs : ((2 : ℝ) ^ n) ^ 4 * size g ≤ 1) :
    n * mass g ≤ cost s g + 2 * size g := by
  obtain ⟨u, _, hu, h⟩ := dual s n g c hc hg
  have hm : mass g ≤ size g := by
    apply expect_le_expect
    intro x _
    nlinarith [hb x, abs_nonneg (g x), sq_abs (g x)]
  have he : (2:ℝ)^n * (𝔼 x, g x * u x) ≤ size g + ((2:ℝ)^n)^4 * (𝔼 x, (u x)^4) := by
    unfold size
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun x _ => pointwise _ _ _ (hb x)
  have hu' := hu.trans (pow_le_pow_left₀ (mass_nn g) hm 2)
  have h1 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ ((2:ℝ)^n)^4 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hs ((mass_nn g).trans hm)
  linarith only [h, he, h1, h2]

private lemma avg_size (i j : ι) (g : Fn ι) :
    size (diff j (avg i g)) ≤ size (diff j g) := by
  have he : diff j (avg i g) = avg i (diff j g) := by
    funext x
    unfold diff avg
    rw [commute i j]
    ring
  rw [he]
  unfold size
  conv_rhs => rw [← average i (fun x => |diff j g x|)]
  apply expect_le_expect
  intro x _
  unfold avg
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- At each split the odd part is estimated once. Averaging contracts the
remaining first differences, while the Dirichlet energies split exactly. -/
private theorem variance (s : Finset ι) (n : ℕ) (g : Fn ι)
    (hg : ∀ j ∉ s, ∀ x, g (toggle j x) = g x)
    (hb : ∀ x, |g x| ≤ 1)
    (hs : ∀ j ∈ s, ((2 : ℝ) ^ n) ^ 4 * size (diff j g) ≤ 1) :
    n * (mass g - (𝔼 x, g x)^2) ≤ cost s g + 2 * ∑ j ∈ s, size (diff j g) := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have he : ∀ x, g x = g (fun _ => false) :=
      fun x => constant_of_toggle g (fun j => hg j (by simp)) x _
    have hfun : g = fun _ => g (fun _ => false) := funext he
    rw [hfun]
    simp [mass, cost]
  | @insert i s hi ih =>
    have hrest (j : ι) (hj : j ∉ s) (hji : j ≠ i) := hg j (by simp [hj, hji])
    have hodd := small s n (diff i g) (fun j => if j = i then -1 else 1)
      (by intro j _; split <;> norm_num) (by
        intro j hj x
        by_cases hji : j = i
        · simp [hji, diff]; ring
        unfold diff
        rw [commute i j, hrest j hj hji, hrest j hj hji, ite_eq_right hji, one_mul])
      (by
        intro x
        unfold diff
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        rw [sub_eq_add_neg]
        apply (abs_add_le _ _).trans
        rw [abs_neg]
        linarith [hb x, hb (toggle i x)])
      (hs i (mem_insert_self _ _))
    have heven := ih (avg i g) (by
        intro j hj x
        by_cases hji : j = i
        · simp [hji, avg, add_comm]
        unfold avg
        rw [commute i j, hrest j hj hji, hrest j hj hji])
      (by
        intro x
        unfold avg
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        exact (abs_add_le _ _).trans (by linarith [hb x, hb (toggle i x)]))
      (fun j hj => (mul_le_mul_of_nonneg_left (avg_size i j g) (by positivity)).trans
        (hs j (mem_insert_of_mem hj)))
    rw [average] at heven
    rw [split_mass i g, split_cost i s hi, sum_insert hi]
    have hsum := sum_le_sum (s := s) (fun j _ => avg_size i j g)
    linarith only [heven, hodd, hsum, mass_nn (diff i g)]

theorem kkl (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (f : (ι → Bool) → Bool), (∀ i, influence f i ≤ δ) →
        prob f * (1 - prob f) ≤ ε * ∑ i, influence f i := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn' : 2 < (n:ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  refine ⟨1 / ((2:ℝ)^n)^4, by positivity, ?_⟩
  intro ι _ _ f hf
  let g : Fn ι := fun x => if f x then 1 else 0
  have hm : mass g = prob f := by
    apply expect_congr rfl
    intro x _
    simp only [g]
    split <;> norm_num
  have hd (i : ι) : size (diff i g) = influence f i * (1/2) := by
    unfold size influence
    rw [expect_mul]
    apply expect_congr rfl
    intro x _
    simp only [diff, g, toggle]
    cases f x <;> cases f (Function.update x i (!(x i))) <;> norm_num
  have hd' (i : ι) : mass (diff i g) = influence f i * (1/4) := by
    unfold mass influence
    rw [expect_mul]
    apply expect_congr rfl
    intro x _
    simp only [diff, g, toggle]
    cases f x <;> cases f (Function.update x i (!(x i))) <;> norm_num
  have h := variance univ n g (by simp) (by
    intro x
    unfold g
    split <;> norm_num) (by
    intro i _
    have hi := (le_div_iff₀ (by positivity : 0 < ((2:ℝ)^n)^4)).mp (hf i)
    rw [hd]
    linarith only [hi])
  rw [hm, show (𝔼 x, g x) = prob f by rfl] at h
  simp only [cost, hd, hd', ← sum_mul] at h
  have hsum : 0 ≤ ∑ i, influence f i := by
    apply sum_nonneg
    intro i _
    exact expect_nonneg fun _ _ => by split <;> norm_num
  apply le_of_mul_le_mul_left _ hn0
  linarith only [h, mul_le_mul_of_nonneg_right hn'.le hsum, hsum]

end Parity.Fair
end

noncomputable section
open Finset
open scoped BigOperators
namespace Parity.Grid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def prob (f : (ι → Fin (2 ^ n)) → Bool) : ℝ :=
  𝔼 x, if f x then (1 : ℝ) else 0

def swing (f : (ι → Fin (2 ^ n)) → Bool) (i : ι) : ℝ :=
  𝔼 x, ((if f (Function.update x i ⊤) then (1 : ℝ) else 0) -
    (if f (Function.update x i ⊥) then (1 : ℝ) else 0))

private abbrev Bits (n : ℕ) := Fin n → Bool

private def spanB (g : Fin (2 ^ n) → Bool) : ℝ :=
  (if g ⊤ then 1 else 0) - (if g ⊥ then 1 else 0)

private lemma point (g : Fin (2 ^ n) → Bool) (hg : Monotone g) (x y : Fin (2 ^ n)) :
    (if g x = g y then (0 : ℝ) else 1) ≤ spanB g := by
  have h₁ := hg (show (⊥ : Fin (2^n)) ≤ x from bot_le)
  have h₂ := hg (show (⊥ : Fin (2^n)) ≤ y from bot_le)
  have h₃ := hg (show x ≤ ⊤ from le_top)
  have h₄ := hg (show y ≤ ⊤ from le_top)
  unfold spanB
  revert h₁ h₂ h₃ h₄
  cases g ⊤ <;> cases g ⊥ <;> cases g x <;> cases g y <;> norm_num

private lemma bit_bound (g : Fin (2 ^ n) → Bool) (hg : Monotone g)
    (e : Bits n ≃ Fin (2 ^ n)) (i : Fin n) :
    Fair.influence (g ∘ e) i ≤ spanB g := by
  conv_rhs => rw [← Fintype.expect_const (ι := Bits n) (spanB g)]
  exact expect_le_expect fun _ _ => point g hg _ _

private def half (b : Bool) (x : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨if b then 2^n + x.val else x.val, by rw [pow_succ]; split <;> omega⟩

private lemma half_mono (b : Bool) : Monotone (half (n := n) b) := by
  intro x y h
  change x.val ≤ y.val at h
  cases b <;> simp [half, Fin.le_def, h]

private def halves (n : ℕ) : Bool × Fin (2^n) ≃ Fin (2^(n+1)) :=
  Equiv.ofBijective (fun p => half p.1 p.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro ⟨b, x⟩ ⟨c, y⟩ h
      have hv := congrArg Fin.val h
      cases b <;> cases c <;> simp [half, Fin.ext_iff] at hv ⊢ <;> omega
    · simp [pow_succ, Nat.mul_comm])

private def cons (n : ℕ) : Bool × Bits n ≃ Bits (n+1) :=
  Fin.consEquiv (fun _ => Bool)

private lemma changeVar {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (g : B → ℝ) :
    (𝔼 x, g (e x)) = 𝔼 y, g y := Fintype.expect_equiv e _ _ fun _ => rfl

private lemma tail_bit (f : Bits (n + 1) → Bool) (i : Fin n) :
    Fair.influence f i.succ =
      (Fair.influence (fun x => f (cons n (true, x))) i +
       Fair.influence (fun x => f (cons n (false, x))) i) / 2 := by
  unfold Fair.influence
  rw [← changeVar (cons n), ← univ_product_univ, expect_product,
    expect_eq_sum_div_card, Fintype.sum_bool]
  simp [cons, Fin.consEquiv, ← Fin.cons_update]
  rfl

private lemma ordered_spans (g : Fin (2 ^ (n + 1)) → Bool) (hg : Monotone g) :
    spanB (g ∘ half (n := n) true) + spanB (g ∘ half (n := n) false) ≤ spanB g := by
  let r : Fin (2^(n+1)) → ℝ := fun x => if g x then 1 else 0
  have hr : Monotone r := by
    intro x y h
    have h' := hg h
    unfold r
    revert h'
    cases g x <;> cases g y <;> norm_num
  have hmid : half (n := n) false ⊤ ≤ half (n := n) true ⊥ := by
    simp [half, Fin.le_def]
    omega
  change r (half (n := n) true ⊤) - r (half (n := n) true ⊥) +
    (r (half (n := n) false ⊤) - r (half (n := n) false ⊥)) ≤ r ⊤ - r ⊥
  linarith [hr hmid, hr (show half (n := n) true ⊤ ≤ ⊤ from le_top),
    hr (show ⊥ ≤ half (n := n) false ⊥ from bot_le)]

private lemma encoding (n : ℕ) : ∃ e : Bits n ≃ Fin (2^n),
    ∀ g : Fin (2^n) → Bool, Monotone g →
      (∑ i, Fair.influence (g ∘ e) i) ≤ 2 * spanB g := by
  induction n with
  | zero =>
    refine ⟨Fintype.equivOfCardEq (by simp [Bits]), fun g hg => ?_⟩
    have h := point g hg ⊥ ⊥
    simp at h ⊢
    linarith
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    let d := (cons n).symm.trans ((Equiv.prodCongr (Equiv.refl Bool) e).trans (halves n))
    refine ⟨d, fun g hg => ?_⟩
    have hd (b : Bool) : (fun x => (g ∘ d) (cons n (b, x))) =
        (g ∘ half (n := n) b) ∘ e := by
      funext x
      simp only [Function.comp_apply, d, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    rw [Fin.sum_univ_succ]
    simp only [tail_bit, hd, ← sum_div, sum_add_distrib]
    linarith [bit_bound g hg d 0, ordered_spans g hg,
      he _ (hg.comp (half_mono true)), he _ (hg.comp (half_mono false))]

private lemma resample {A : Type} [Fintype A] [Nonempty A] (i : ι)
    (G : (ι → A) → ℝ) :
    (𝔼 x, G x) = 𝔼 x, 𝔼 a, G (Function.update x i a) := by
  let s : (ι → A) × A → (ι → A) × A := fun p => (Function.update p.1 i p.2, p.1 i)
  have hs : Function.Involutive s := by
    rintro ⟨x,a⟩
    simp [s]
  have he := Fintype.expect_bijective _ hs.bijective
    (fun p => G (s p).1) (fun p => G p.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [s, Fintype.expect_const] using he.symm

private def decode (e : Bits n ≃ Fin (2 ^ n)) :
    (ι × Fin n → Bool) ≃ (ι → Fin (2^n)) :=
  (Equiv.curry ι (Fin n) Bool).trans ((Equiv.refl ι).arrowCongr e)

private def fibre (f : (ι → Fin (2 ^ n)) → Bool) (i : ι) (x : ι → Fin (2 ^ n)) :=
  fun t => f (Function.update x i t)

omit [Fintype ι] in
private lemma fibre_mono (f : (ι → Fin (2 ^ n)) → Bool) (hf : Monotone f)
    (i : ι) (x : ι → Fin (2 ^ n)) : Monotone (fibre f i x) := by
  intro a b hab
  apply hf
  intro j
  by_cases h : j = i <;> simp [h, hab]

private lemma disintegrate (e : Bits n ≃ Fin (2 ^ n)) (f : (ι → Fin (2 ^ n)) → Bool)
    (i : ι) (j : Fin n) :
    Fair.influence (f ∘ decode e) (i,j) =
      𝔼 x, Fair.influence (fibre f i x ∘ e) j := by
  let G : (ι → Bits n) → ℝ := fun x =>
    if f (fun k => e (x k)) =
      f (Function.update (fun k => e (x k)) i (e (Function.update (x i) j (!(x i j)))))
    then 0 else 1
  trans 𝔼 x, G x
  · apply Fintype.expect_equiv (Equiv.curry ι (Fin n) Bool)
    intro x
    have eq : decode e (Function.update x (i,j) (!(x (i,j)))) =
        Function.update (fun k => e (fun l => x (k,l))) i
          (e (Function.update (fun l => x (i,l)) j (!(x (i,j))))) := by
      funext k
      change e (fun l => Function.update x (i,j) (!(x (i,j))) (k,l)) = _
      by_cases h : k = i
      · subst k
        rw [Function.update_self]
        congr 1
        funext l
        simp [Function.update_apply]
      rw [Function.update_of_ne h]
      congr 1
      funext l
      simp [h]
    simp only [Function.comp_apply, eq]
    rfl
  rw [resample i G]
  apply Fintype.expect_equiv ((Equiv.refl ι).arrowCongr e)
  intro x
  change (𝔼 a, G (Function.update x i a)) =
    Fair.influence (fibre f i (fun k => e (x k)) ∘ e) j
  apply expect_congr rfl
  intro a _
  have eq : (fun k => e (Function.update x i a k)) =
      Function.update (fun k => e (x k)) i (e a) := by
    funext k
    by_cases h : k = i <;> simp [h]
  simp only [G, eq, Function.update_self, Function.update_idem, Function.comp_apply, fibre]
  rfl

theorem kkl (fair : ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
      (f : (κ → Bool) → Bool), (∀ i, Fair.influence f i ≤ δ) →
        Fair.prob f * (1 - Fair.prob f) ≤ ε * ∑ i, Fair.influence f i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
      (f : (ι → Fin (2^n)) → Bool), Monotone f → (∀ i, swing f i ≤ δ) →
        prob f * (1 - prob f) ≤ ε * ∑ i, swing f i := by
  obtain ⟨δ,hδ,h⟩ := fair (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro κ _ _ n f hf small
  obtain ⟨e,he⟩ := encoding n
  have hp : Fair.prob (f ∘ decode e) = prob f :=
    Fintype.expect_equiv (decode e) _ _ fun _ => rfl
  have hi : ∀ p, Fair.influence (f ∘ decode e) p ≤ δ := by
    rintro ⟨i,j⟩
    rw [disintegrate]
    exact (expect_le_expect fun x _ => bit_bound _ (fibre_mono f hf i x) e j).trans (small i)
  have ht : (∑ p, Fair.influence (f ∘ decode e) p) ≤ 2 * ∑ i, swing f i := by
    rw [Fintype.sum_prod_type, mul_sum]
    apply sum_le_sum
    intro i _
    simp only [disintegrate, ← expect_sum_comm, swing, mul_expect]
    exact expect_le_expect fun x _ => he _ (fibre_mono f hf i x)
  rw [← hp]
  exact (h _ hi).trans ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ε/2)).trans_eq
    (by ring))

open Filter Topology

def cut (p : ℝ) {n : ℕ} (k : Fin (2 ^ n)) : Prop :=
  k.rev.val < ⌊p * (2:ℝ)^n⌋₊

instance decidableCut (p : ℝ) {n : ℕ} (k : Fin (2 ^ n)) : Decidable (cut p k) := by
  unfold cut
  infer_instance

theorem cut_mono {p q : ℝ} {n : ℕ} {k l : Fin (2 ^ n)} (hp : p ≤ q) (hk : k ≤ l) :
    cut p k → cut q l := fun h =>
  lt_of_le_of_lt (Fin.rev_le_rev.mpr hk : l.rev.val ≤ k.rev.val)
    (lt_of_lt_of_le h (Nat.floor_mono (mul_le_mul_of_nonneg_right hp (by positivity))))

theorem cut_lim (p : ℝ) (h : 0 < p) (h' : p < 1) :
    Tendsto (fun n : ℕ => 𝔼 k : Fin (2^n), if cut p k then (1:ℝ) else 0) atTop (𝓝 p) := by
  refine ((tendsto_nat_floor_mul_div_atTop h.le).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).congr' ?_
  filter_upwards with n
  have hb : ⌊p * (2:ℝ)^n⌋₊ < 2^n := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    exact mul_lt_of_lt_one_left (by positivity) h'
  let m : Fin (2^n) := ⟨_, hb⟩
  rw [← changeVar Fin.revPerm]
  have eq (k : Fin (2^n)) : cut p (Fin.revPerm k) ↔ k < m := by
    change k.rev.rev.val < _ ↔ _
    rw [Fin.rev_rev]
    rfl
  simp only [eq, expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, card_univ, Fintype.card_fin]
  rw [show (univ.filter fun k => k < m) = Iio m by ext; simp, Fin.card_Iio]
  simp [m]

theorem cut_end (p : ℝ) (h : 0 < p) (h' : p < 1) :
    ∀ᶠ n : ℕ in atTop, cut p (⊤ : Fin (2^n)) ∧ ¬cut p (⊥ : Fin (2^n)) := by
  filter_upwards [(cut_lim p h h').eventually (Ioo_mem_nhds h h')] with n hn
  obtain ⟨hl,hu⟩ := hn
  constructor
  · by_contra ht
    have h0 (k : Fin (2^n)) : ¬cut p k := fun hk => ht (cut_mono le_rfl le_top hk)
    simp [h0] at hl
  · intro hb
    have h1 (k : Fin (2^n)) : cut p k := cut_mono le_rfl bot_le hb
    simp [h1] at hu

end Parity.Grid
end

namespace Parity.MonotoneLaw
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fiber (s a : Finset ι) := univ.filter (fun t : Finset ι => t ∩ s = a)

def cond (μ f : Finset ι → ℝ) (s a : Finset ι) : ℝ :=
  (∑ t ∈ fiber s a, μ t * f t) / ∑ t ∈ fiber s a, μ t

private lemma ite_nonneg {p : Prop} [Decidable p] {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ if p then x else y := by split <;> assumption

theorem cond_mono (μ f : Finset ι → ℝ) (hpos : ∀ t, 0 < μ t)
    (hlat : ∀ s t, μ s * μ t ≤ μ (s ∩ t) * μ (s ∪ t)) (hf : Monotone f)
    (hn : ∀ t, 0 ≤ f t) {s a b : Finset ι} (hab : a ⊆ b) (hbs : b ⊆ s) :
    cond μ f s a ≤ cond μ f s b := by
  have hp {d : Finset ι} (hd : d ⊆ s) : 0 < ∑ t ∈ fiber s d, μ t := by
    exact sum_pos (fun t _ => hpos t) ⟨d, mem_filter.mpr ⟨mem_univ _, inter_eq_left.mpr hd⟩⟩
  rw [cond, cond, div_le_div_iff₀ (hp (hab.trans hbs)) (hp hbs),
    mul_comm (∑ t ∈ fiber s b, μ t * f t)]
  unfold fiber
  simp only [sum_filter]
  refine four_functions_theorem_univ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro t
    exact ite_nonneg (mul_nonneg (hpos t).le (hn t)) le_rfl
  · intro t
    exact ite_nonneg (hpos t).le le_rfl
  · intro t
    exact ite_nonneg (hpos t).le le_rfl
  · intro t
    exact ite_nonneg (mul_nonneg (hpos t).le (hn t)) le_rfl
  · intro x y
    change (if x ∩ s = a then μ x * f x else 0) * (if y ∩ s = b then μ y else 0) ≤
      (if (x ∩ y) ∩ s = a then μ (x ∩ y) else 0) *
        (if (x ∪ y) ∩ s = b then μ (x ∪ y) * f (x ∪ y) else 0)
    have hr : 0 ≤ (if (x ∩ y) ∩ s = a then μ (x ∩ y) else 0) *
        (if (x ∪ y) ∩ s = b then μ (x ∪ y) * f (x ∪ y) else 0) :=
      mul_nonneg (ite_nonneg (hpos _).le le_rfl)
        (ite_nonneg (mul_nonneg (hpos _).le (hn _)) le_rfl)
    by_cases hx : x ∩ s = a
    · by_cases hy : y ∩ s = b
      · rw [ite_eq_left hx, ite_eq_left hy, inter_inter_distrib_right, union_inter_distrib_right,
          hx, hy, inter_eq_left.mpr hab, union_eq_right.mpr hab, ite_eq_left rfl, ite_eq_left rfl,
          mul_right_comm, ← mul_assoc]
        exact mul_le_mul (hlat x y) (hf (show x ⊆ x ∪ y from subset_union_left))
          (hn x) (mul_nonneg (hpos _).le (hpos _).le)
      · rwa [ite_eq_right hy, mul_zero]
    · rwa [ite_eq_right hx, zero_mul]

end
end Parity.MonotoneLaw

section
open Finset
open scoped BigOperators
/- Generate the bits one at a time by dyadic thresholds. For each prefix
   we track expectations of conditional means, including after forcing one
   of the random inputs to either endpoint. -/
open Finset Filter Topology
namespace Parity.MonotoneLaw
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (μ : Finset ι → ℝ) (hp : ∀ a, 0 < μ a)
  (hl : ∀ a b, μ a * μ b ≤ μ (a ∩ b) * μ (a ∪ b))
  (hm : ∑ a, μ a = 1)

def P (E : Finset ι → Prop) [DecidablePred E] := ∑ t, if E t then μ t else 0

def inf (E : Finset ι → Prop) [DecidablePred E] (i : ι) :=
  cond μ (fun t => if E t then 1 else 0) {i} {i} -
  cond μ (fun t => if E t then 1 else 0) {i} ∅

private def mass (s a : Finset ι) := ∑ t ∈ fiber s a, μ t

include hp in
private lemma mass_pos {s a : Finset ι} (ha : a ⊆ s) : 0 < mass μ s a :=
  sum_pos (fun t _ => hp t) ⟨a, mem_filter.mpr ⟨mem_univ _, inter_eq_left.mpr ha⟩⟩

private lemma split_sum (f : Finset ι → ℝ) {s a : Finset ι} {i : ι} (hi : i ∉ s)
    (ha : a ⊆ s) :
    ∑ t ∈ fiber s a, f t = ∑ t ∈ fiber (insert i s) (insert i a), f t +
      ∑ t ∈ fiber (insert i s) a, f t := by
  have hu : fiber s a = fiber (insert i s) (insert i a) ∪ fiber (insert i s) a := by
    ext t
    simp only [fiber, mem_filter, mem_univ, true_and, mem_union]
    by_cases h : i ∈ t
    · rw [inter_insert_of_mem h]
      constructor
      · intro h'; exact Or.inl (congrArg (insert i) h')
      · rintro (he|he)
        · have h' := congrArg (fun u : Finset ι => u.erase i) he
          simpa [hi, show i ∉ a from fun h => hi (ha h)] using h'
        · exact False.elim (hi (ha (he ▸ mem_insert_self _ _)))
    · rw [inter_insert_of_notMem h]
      grind
  rw [hu, sum_union]
  apply disjoint_left.mpr
  simp only [fiber, mem_filter, mem_univ, true_and]
  grind

private def bit (i : ι) (t : Finset ι) : ℝ := if i ∈ t then 1 else 0

omit [Fintype ι] in
private lemma bit_mono (i : ι) : Monotone (bit i) := by
  intro a b h
  unfold bit
  split_ifs <;> norm_num
  grind

private lemma bit_eq {s a : Finset ι} {i : ι} (hi : i ∉ s) (ha : a ⊆ s) :
    cond μ (bit i) s a = mass μ (insert i s) (insert i a) / mass μ s a := by
  unfold cond
  rw [split_sum _ hi ha]
  have h₁ : ∑ t ∈ fiber (insert i s) (insert i a), μ t * bit i t =
      mass μ (insert i s) (insert i a) := by
    apply sum_congr rfl
    intro t ht
    simp only [fiber, mem_filter] at ht
    have h : i ∈ t ∩ insert i s := by rw [ht.2]; simp
    rw [bit, ite_eq_left (mem_inter.mp h).1, mul_one]
  have h₀ : ∑ t ∈ fiber (insert i s) a, μ t * bit i t = 0 := by
    apply sum_eq_zero
    intro t ht
    simp only [fiber, mem_filter] at ht
    rw [bit, ite_eq_right (by grind), mul_zero]
  rw [h₁, h₀, add_zero]
  rfl

include hp in
private lemma interior {s a : Finset ι} {i : ι} (hi : i ∉ s) (ha : a ⊆ s) :
    0 < cond μ (bit i) s a ∧ cond μ (bit i) s a < 1 := by
  rw [bit_eq μ hi ha]
  have hd := mass_pos μ hp ha
  refine ⟨div_pos (mass_pos μ hp (insert_subset_insert i ha)) hd, (div_lt_one hd).mpr ?_⟩
  unfold mass
  rw [split_sum μ hi ha]
  exact lt_add_of_pos_right _ (mass_pos μ hp (ha.trans (subset_insert i s)))

include hp in
private lemma tower (f : Finset ι → ℝ) {s a : Finset ι} {i : ι} (hi : i ∉ s)
    (ha : a ⊆ s) :
    cond μ (bit i) s a * cond μ f (insert i s) (insert i a) +
    (1 - cond μ (bit i) s a) * cond μ f (insert i s) a = cond μ f s a := by
  rw [bit_eq μ hi ha]
  have h₁ := (mass_pos μ hp (insert_subset_insert i ha)).ne'
  have h₀ := (mass_pos μ hp (ha.trans (subset_insert i s))).ne'
  have hd := (mass_pos μ hp ha).ne'
  have he : 1 - mass μ (insert i s) (insert i a) / mass μ s a =
      mass μ (insert i s) a / mass μ s a := by
    field_simp
    unfold mass
    rw [split_sum μ hi ha]
    ring
  rw [he]
  unfold cond
  rw [split_sum (fun t => μ t * f t) hi ha]
  unfold mass at *
  field_simp

include hp in
private lemma exchange (f : Finset ι → ℝ) {s r b : Finset ι} (hr : r ⊆ s) :
    cond μ (fun t => cond μ f s (t ∩ s)) r b = cond μ f r b := by
  unfold cond
  congr 1
  let A := (univ : Finset (Finset ι)).filter (fun a => a ⊆ s ∧ a ∩ r = b)
  have partition (g : Finset ι → ℝ) :
      ∑ t ∈ fiber r b, g t = ∑ a ∈ A, ∑ t ∈ fiber s a, g t := by
    simp only [fiber, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_ite_eq]
    simp [A, inter_assoc, inter_eq_right.mpr hr]
  rw [partition, partition (fun t => μ t * f t)]
  apply sum_congr rfl
  intro a ha
  have hd := (mass_pos μ hp (mem_filter.mp ha).2.1).ne'
  let c := cond μ f s a
  calc
    _ = ∑ t ∈ fiber s a, μ t * c := by
      apply sum_congr rfl
      intro t ht
      change μ t * cond μ f s (t ∩ s) = μ t * c
      rw [(mem_filter.mp ht).2]
    _ = _ := by
      rw [← sum_mul]
      exact mul_div_cancel₀ _ hd

private abbrev Cube (ι : Type) (n : ℕ) := ι → Fin (2^n)

private lemma refresh {n : ℕ} (g : Cube ι n → ℝ) (i : ι) :
    𝔼 x, g x = 𝔼 x, 𝔼 k, g (Function.update x i k) := by
  let e : Cube ι n × Fin (2^n) ≃ Cube ι n × Fin (2^n) :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 i p.2, p.1 i))
      (by rintro ⟨x,k⟩; simp)
  have h := Fintype.expect_equiv e (fun p => g (Function.update p.1 i p.2))
    (fun p => g p.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

private lemma perturb (s : Finset ι) (X : ∀ n, Cube ι n → Finset ι)
    (hx : ∀ n x, X n x ⊆ s) (g : ℕ → Finset ι → ℝ) (f : Finset ι → ℝ)
    (hg : ∀ a, a ⊆ s → Tendsto (fun n => g n a) atTop (𝓝 (f a)))
    {l : ℝ} (h : Tendsto (fun n => 𝔼 x, f (X n x)) atTop (𝓝 l)) :
    Tendsto (fun n => 𝔼 x, g n (X n x)) atTop (𝓝 l) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hε := half_pos he
  have hall : ∀ᶠ n in atTop, ∀ a : Finset ι, a ⊆ s → dist (g n a) (f a) < ε / 2 := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : a ⊆ s
    · exact (Metric.tendsto_nhds.mp (hg a ha) _ hε).mono fun _ h' _ => h'
    · simp [ha]
  filter_upwards [hall, Metric.tendsto_nhds.mp h _ hε] with n hn hl'
  rw [Real.dist_eq, abs_lt] at hl' ⊢
  have hlo : (𝔼 x, (f (X n x) - ε / 2)) ≤ 𝔼 x, g n (X n x) := by
    apply expect_le_expect
    intro x _
    have h' := hn _ (hx n x)
    rw [Real.dist_eq, abs_lt] at h'
    linarith
  have hhi : (𝔼 x, g n (X n x)) ≤ 𝔼 x, (f (X n x) + ε / 2) := by
    apply expect_le_expect
    intro x _
    have h' := hn _ (hx n x)
    rw [Real.dist_eq, abs_lt] at h'
    linarith
  rw [expect_sub_distrib, Fintype.expect_const] at hlo
  rw [expect_add_distrib, Fintype.expect_const] at hhi
  constructor <;> linarith

private def step (s : Finset ι) (i : ι) (a : Finset ι) {n : ℕ} (k : Fin (2 ^ n)) :=
  if Grid.cut (cond μ (bit i) s a) k then insert i a else a

include hp in
private lemma advance {s : Finset ι} {i : ι} (hi : i ∉ s)
    (X : ∀ n, Cube ι n → Finset ι) (hx : ∀ n x, X n x ⊆ s)
    (hind : ∀ n x k, X n (Function.update x i k) = X n x)
    (f : Finset ι → ℝ) {l : ℝ}
    (h : Tendsto (fun n => 𝔼 x, cond μ f s (X n x)) atTop (𝓝 l)) :
    Tendsto (fun n => 𝔼 x, cond μ f (insert i s) (step μ s i (X n x) (x i)))
      atTop (𝓝 l) := by
  let g := fun (n : ℕ) a => 𝔼 k : Fin (2^n), cond μ f (insert i s) (step μ s i a k)
  have hg (a : Finset ι) (ha : a ⊆ s) :
      Tendsto (fun n => g n a) atTop (𝓝 (cond μ f s a)) := by
    have hi' := interior μ hp hi ha
    have hc := Grid.cut_lim _ hi'.1 hi'.2
    rw [← tower μ hp f hi ha]
    refine ((hc.mul_const _).add ((tendsto_const_nhds.sub hc).mul_const _)).congr' ?_
    filter_upwards with n
    dsimp [g]
    let p := cond μ (bit i) s a
    have he : 1 - (𝔼 k : Fin (2^n), if Grid.cut p k then (1 : ℝ) else 0) =
        𝔼 k : Fin (2^n), (1 - (if Grid.cut p k then (1 : ℝ) else 0)) := by
      rw [expect_sub_distrib, Fintype.expect_const]
    rw [he, expect_mul, expect_mul, ← expect_add_distrib]
    apply expect_congr rfl
    intro k _
    unfold step
    by_cases hk : Grid.cut (cond μ (bit i) s a) k <;> simp [p, hk]
  refine (perturb s X hx g _ hg h).congr' ?_
  filter_upwards with n
  dsimp [g]
  conv_rhs => rw [refresh _ i]
  simp only [hind, Function.update_self]

private def branch (i : ι) (b : Bool) (a : Finset ι) := if b then insert i a else a
private def side (i : ι) (b : Bool) := branch i b ∅
private def extreme (n : ℕ) (b : Bool) : Fin (2^n) := if b then ⊤ else ⊥

/- For a new coordinate the endpoint fixes the output bit. Conditioning on
   that bit also biases the prefix. Positive association shows that this
   can only increase the gap between the two conditional means. -/
include hp hl in
private lemma bound_branch (f : Finset ι → ℝ) (hf : Monotone f) (hn : ∀ t, 0 ≤ f t)
    {s : Finset ι} {i : ι} (b : Bool) :
    let g := fun t => cond μ f (insert i s) (branch i b (t ∩ s))
    let l := cond μ g ∅ ∅
    if b then l ≤ cond μ f {i} (side i b) else cond μ f {i} (side i b) ≤ l := by
  let g := fun t => cond μ f (insert i s) (branch i b (t ∩ s))
  have hgm : Monotone g := by
    intro a c hac
    apply cond_mono μ f hp hl hf hn
    · unfold branch
      split <;> grind
    · unfold branch
      split <;> grind
  have hgn (t) : 0 ≤ g t := div_nonneg
    (sum_nonneg fun u _ => mul_nonneg (hp u).le (hn u))
    (sum_nonneg fun u _ => (hp u).le)
  have hge : cond μ g {i} (side i b) = cond μ f {i} (side i b) := by
    rw [← exchange μ hp f (show ({i} : Finset ι) ⊆ insert i s by simp)]
    unfold cond
    congr 1
    apply sum_congr rfl
    intro t ht
    have ht' := (mem_filter.mp ht).2
    have he : branch i b (t ∩ s) = t ∩ insert i s := by
      cases b <;> simp [side, branch] at ht' ⊢ <;> grind
    unfold g
    rw [he]
    rfl
  have hgo := cond_mono μ g hp hl hgm hgn (empty_subset {i}) (Subset.refl _)
  have ht := tower μ hp g (s := ∅) (a := ∅) (i := i) (by simp) (by simp)
  have hi' := interior μ hp (s := ∅) (a := ∅) (i := i) (by simp) (by simp)
  change if b then cond μ g ∅ ∅ ≤ _ else _ ≤ cond μ g ∅ ∅
  rw [← hge]
  simp only [insert_empty_eq] at ht
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, side, branch, insert_empty_eq]
  · nlinarith [mul_nonneg hi'.1.le (sub_nonneg.mpr hgo)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi'.2.le) (sub_nonneg.mpr hgo)]

/- A new threshold leaves the limiting expectations at all older forced
   endpoints unchanged by the conditional expectation identity. -/
include hp hl in
private lemma simulate (s : Finset ι) :
    ∃ X : ∀ n, Cube ι n → Finset ι,
    (∀ n, Monotone (X n)) ∧
    (∀ n x, X n x ⊆ s) ∧
    (∀ j, j ∉ s → ∀ n x k, X n (Function.update x j k) = X n x) ∧
    (∀ f : Finset ι → ℝ, Tendsto (fun n => 𝔼 x, cond μ f s (X n x))
      atTop (𝓝 (cond μ f ∅ ∅))) ∧
    (∀ f : Finset ι → ℝ, Monotone f → (∀ t, 0 ≤ f t) → ∀ j ∈ s, ∀ b : Bool,
      ∃ l : ℝ, Tendsto (fun n => 𝔼 x, cond μ f s (X n (Function.update x j (extreme n b))))
        atTop (𝓝 l) ∧
      (if b then l ≤ cond μ f {j} (side j b) else cond μ f {j} (side j b) ≤ l)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => ∅, fun _ => monotone_const, by simp, by simp, ?_, by simp⟩
    intro f
    simp only [Fintype.expect_const]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    obtain ⟨X, hmono, hx, hind, hav, hs⟩ := ih
    let Y := fun (n : ℕ) (x : Cube ι n) => step μ s i (X n x) (x i)
    refine ⟨Y, ?_, ?_, ?_, fun f => advance μ hp hi X hx (hind i hi) f (hav f), ?_⟩
    · intro n x y hxy
      have h : X n x ⊆ X n y := hmono n hxy
      have hc := cond_mono μ (bit i) hp hl (bit_mono i)
        (fun t => by unfold bit; split <;> norm_num) h (hx n y)
      have ht := Grid.cut_mono hc (hxy i)
      unfold Y step
      split_ifs with hx' hy' hy'
      · exact insert_subset_insert i h
      · exact False.elim (hy' (ht hx'))
      · exact h.trans (subset_insert i _)
      · exact h
    · intro n x
      unfold Y step
      split
      · exact insert_subset_insert i (hx n x)
      · exact (hx n x).trans (subset_insert i _)
    · intro j hj n x k
      simp only [mem_insert, not_or] at hj
      simp only [Y, hind j hj.2, Function.update_of_ne (Ne.symm hj.1)]
    · intro f hf hn j hj b
      rcases mem_insert.mp hj with rfl | hj'
      · let g := fun t => cond μ f (insert j s) (branch j b (t ∩ s))
        refine ⟨cond μ g ∅ ∅, ?_, bound_branch μ hp hl f hf hn (s := s) (i := j) b⟩
        have hc : ∀ᶠ n in atTop, ∀ a : Finset ι, a ⊆ s →
            step μ s j a (extreme n b) = branch j b a := by
          refine eventually_all.mpr fun a => ?_
          by_cases ha : a ⊆ s
          · have h := interior μ hp hi ha
            filter_upwards [Grid.cut_end _ h.1 h.2] with n hn'
            cases b <;> simp [step, extreme, branch, hn'.1, hn'.2]
          · simp [ha]
        refine (hav g).congr' ?_
        filter_upwards [hc] with n hn'
        apply expect_congr rfl
        intro x _
        simp only [Y, hind j hi, Function.update_self, hn' _ (hx n x)]
        let a := X n x
        have hga : ∀ t ∈ fiber s a, g t = cond μ f (insert j s) (branch j b a) := by
          intro t ht
          unfold g
          rw [(mem_filter.mp ht).2]
        change cond μ g s a = _
        have hd : (∑ t ∈ fiber s a, μ t) ≠ 0 := (mass_pos μ hp (hx n x)).ne'
        rw [cond, div_eq_iff hd, mul_comm, sum_mul]
        apply sum_congr rfl
        intro t ht
        rw [hga t ht]
      · have hij : i ≠ j := by rintro rfl; contradiction
        obtain ⟨l, hlim, hb⟩ := hs f hf hn j hj' b
        let Z := fun (n : ℕ) (x : Cube ι n) => X n (Function.update x j (extreme n b))
        have hz : ∀ n x k, Z n (Function.update x i k) = Z n x := by
          intro n x k
          unfold Z
          rw [Function.update_comm hij, hind i hi]
        refine ⟨l, ?_, hb⟩
        simpa only [Z, Y, Function.update_of_ne hij] using
          (advance μ hp hi Z (fun n x => hx n _) hz f hlim)

include hp in
private lemma full (f : Finset ι → ℝ) (a : Finset ι) : cond μ f univ a = f a := by
  have he : fiber univ a = {a} := by ext t; simp [fiber]
  simp [cond, he, (hp a).ne']

theorem kkl
    (grid : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [Fintype α] [DecidableEq α]
      {n : ℕ} (g : (α → Fin (2^n)) → Bool), Monotone g → (∀ i, Grid.swing g i ≤ δ) →
      Grid.prob g * (1 - Grid.prob g) ≤ ε * ∑ i, Grid.swing g i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [Fintype α] [DecidableEq α]
      (ν : Finset α → ℝ) (E : Finset α → Prop) [DecidablePred E],
      (∀ S, 0 < ν S) → (∑ S, ν S) = 1 →
      (∀ S T, ν S * ν T ≤ ν (S ∩ T) * ν (S ∪ T)) →
      (∀ {S T}, S ⊆ T → E S → E T) → (∀ i, inf ν E i ≤ δ) →
      P ν E * (1 - P ν E) ≤ ε * ∑ i, inf ν E i := by
  obtain ⟨δ, hδ, hgrid⟩ := grid ε hε
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro α _ _ ν E _ hν hm' hl' he hi
  obtain ⟨X, hmono, _, _, hav, hs⟩ := simulate ν hν hl' univ
  let f := fun t => if E t then (1 : ℝ) else 0
  let g := fun (n : ℕ) (x : Cube α n) => decide (E (X n x))
  have hg (n) : Monotone (g n) := by
    intro a b hab
    by_cases ha : E (X n a)
    · simp [g, ha, he (hmono n hab) ha]
    · simp [g, ha]
  have hf : Monotone f := by
    intro a b hab
    by_cases ha : E a
    · simp [f, ha, he hab ha]
    · simp only [f, ite_eq_right ha]; split <;> norm_num
  have hn : ∀ t, 0 ≤ f t := by intro t; unfold f; split <;> norm_num
  have hP : Tendsto (fun n => Grid.prob (g n)) atTop (𝓝 (P ν E)) := by
    have heq : cond ν f ∅ ∅ = P ν E := by
      simp [cond, fiber, f, P, hm', mul_ite]
    simpa only [Grid.prob, g, decide_eq_true_eq, full ν hν, heq, f] using hav f
  have hb (i : α) : ∃ l, Tendsto (fun n => Grid.swing (g n) i) atTop (𝓝 l) ∧
      l ≤ inf ν E i := by
    obtain ⟨u, hu, hu'⟩ := hs f hf hn i (mem_univ _) true
    obtain ⟨v, hv, hv'⟩ := hs f hf hn i (mem_univ _) false
    refine ⟨u-v, ?_, sub_le_sub (by simpa [side, branch] using hu')
      (by simpa [side, branch] using hv')⟩
    simpa only [Grid.swing, g, decide_eq_true_eq, full ν hν, f, extreme, ite_true,
      Bool.false_eq_true, ite_false, expect_sub_distrib] using hu.sub hv
  choose l ht hle using hb
  have hall : ∀ᶠ n in atTop, ∀ i, Grid.swing (g n) i ≤ δ := by
    exact eventually_all.mpr fun i => (ht i).eventually
      (ge_mem_nhds ((hle i).trans_lt ((hi i).trans_lt (half_lt_self hδ))))
  have ht' := tendsto_finsetSum univ (fun i _ => ht i)
  refine le_trans (le_of_tendsto_of_tendsto (hP.mul (tendsto_const_nhds.sub hP))
    (ht'.const_mul ε) ?_) (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hle i) hε.le)
  filter_upwards [hall] with n hn'
  exact hgrid (g n) (hg n) hn'

end
end Parity.MonotoneLaw

/- An unused coordinate may still be correlated with the event. Resample
   it fairly and independently to remove its influence. -/
namespace Parity.MonotoneLaw
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def swapBit (i : ι) (s : Finset ι) :=
  if i ∈ s then s.erase i else insert i s

omit [Fintype ι] in
private lemma swap_twice (i : ι) : Function.Involutive (swapBit i) := by
  intro s
  by_cases hi : i ∈ s <;> simp [swapBit, hi]

omit [Fintype ι] in
private lemma swap_mem (i : ι) (s : Finset ι) : i ∈ swapBit i s ↔ i ∉ s := by
  by_cases hi : i ∈ s <;> simp [swapBit, hi]

private def resample (ν : Finset ι → ℝ) (i : ι) (s : Finset ι) :=
  (ν s + ν (swapBit i s)) / 2

omit [Fintype ι] in
private lemma resample_fkg [Finite ι] (ν : Finset ι → ℝ) (i : ι)
    (hp : ∀ s, 0 < ν s) (hl : ∀ s t, ν s * ν t ≤ ν (s ∩ t) * ν (s ∪ t))
    (s t : Finset ι) :
    resample ν i s * resample ν i t ≤ resample ν i (s ∩ t) * resample ν i (s ∪ t) := by
  cases nonempty_fintype ι
  let w := fun (s x : Finset ι) => if x.erase i = s.erase i then ν x else 0
  have hw (a x) : 0 ≤ w a x := by unfold w; split <;> [exact (hp x).le; exact le_rfl]
  have he (a) : resample ν i a = (∑ x, w a x) / 2 := by
    have hd : a ≠ swapBit i a := by
      intro h
      have hh := swap_mem i a
      rw [← h] at hh
      by_cases ha : i ∈ a
      · exact (hh.mp ha) ha
      · exact ha (hh.mpr ha)
    have hf : univ.filter (fun x : Finset ι => x.erase i = a.erase i) = {a, swapBit i a} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, swapBit]
      have hmem (h : x.erase i = a.erase i) (k : ι) (hk : k ≠ i) : k ∈ x ↔ k ∈ a := by
        simpa [hk] using (show k ∈ x.erase i ↔ k ∈ a.erase i by rw [h])
      by_cases h : i ∈ a <;> by_cases hx : i ∈ x <;> simp only [h, ite_true, ite_false] <;>
        constructor
      · intro e; left; ext k; by_cases hk : k = i <;> [simp [hk,h,hx]; exact hmem e k hk]
      · rintro (rfl|rfl) <;> simp
      · intro e; right; ext k; by_cases hk : k = i <;> [simp [hk,h,hx]; simp [hk,hmem e k hk]]
      · rintro (rfl|rfl) <;> simp
      · intro e; right; ext k; by_cases hk : k = i <;> [simp [hk,h,hx]; simp [hk,hmem e k hk]]
      · rintro (rfl|rfl) <;> simp
      · intro e; left; ext k; by_cases hk : k = i <;> [simp [hk,h,hx]; exact hmem e k hk]
      · rintro (rfl|rfl) <;> simp
    simp only [w, ← sum_filter, hf, sum_pair hd, resample]
  rw [he, he, he, he, div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine four_functions_theorem_univ _ _ _ _ (hw s) (hw t) (hw _) (hw _) ?_
  intro x y
  have hr := mul_nonneg (hw (s ∩ t) (x ∩ y)) (hw (s ∪ t) (x ∪ y))
  change w s x * w t y ≤ w (s ∩ t) (x ∩ y) * w (s ∪ t) (x ∪ y)
  by_cases hx : x.erase i = s.erase i
  · by_cases hy : y.erase i = t.erase i
    · have h₁ : (x ∩ y).erase i = (s ∩ t).erase i := by
        ext k
        have h1 : k ∈ x.erase i ↔ k ∈ s.erase i := by rw [hx]
        have h2 : k ∈ y.erase i ↔ k ∈ t.erase i := by rw [hy]
        by_cases hk : k = i
        · simp [hk]
        · simp only [mem_erase, hk, ne_eq, not_false_eq_true, true_and, mem_inter] at h1 h2 ⊢
          rw [h1, h2]
      have h₂ : (x ∪ y).erase i = (s ∪ t).erase i := by
        ext k
        have h1 : k ∈ x.erase i ↔ k ∈ s.erase i := by rw [hx]
        have h2 : k ∈ y.erase i ↔ k ∈ t.erase i := by rw [hy]
        by_cases hk : k = i
        · simp [hk]
        · simp only [mem_erase, hk, ne_eq, not_false_eq_true, true_and, mem_union] at h1 h2 ⊢
          rw [h1, h2]
      simpa only [w, ite_eq_left hx, ite_eq_left hy, ite_eq_left h₁, ite_eq_left h₂] using
        (show ν x * ν y ≤ ν (x ∩ y) * ν (x ∪ y) from hl x y)
    · simpa only [w, ite_eq_right hy, mul_zero] using hr
  · simpa only [w, ite_eq_right hx, zero_mul] using hr

private lemma same_sum (ν : Finset ι → ℝ) (i : ι) (f : Finset ι → ℝ)
    (h : ∀ s, f (swapBit i s) = f s) :
    ∑ s, resample ν i s * f s = ∑ s, ν s * f s := by
  have he : ∑ s, ν (swapBit i s) * f s = ∑ s, ν s * f s :=
    Fintype.sum_bijective _ (swap_twice i).bijective _ _ fun s => by rw [h]
  simp only [resample, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib, he]
  ring

private lemma same_cond (ν : Finset ι → ℝ) {i j : ι} (hj : j ≠ i)
    (f : Finset ι → ℝ) (h : ∀ s, f (swapBit i s) = f s) (a : Finset ι) :
    cond (resample ν i) f {j} a = cond ν f {j} a := by
  have he (s : Finset ι) : swapBit i s ∩ {j} = s ∩ {j} := by
    ext k
    unfold swapBit
    split <;> grind
  have hw (g : Finset ι → ℝ) (hg : ∀ s, g (swapBit i s) = g s) :
      ∑ s ∈ fiber {j} a, resample ν i s * g s = ∑ s ∈ fiber {j} a, ν s * g s := by
    simpa only [fiber, sum_filter, mul_ite, mul_zero] using
      same_sum ν i (fun s => if s ∩ {j} = a then g s else 0) (by intro s; rw [he, hg])
  unfold cond
  rw [hw f h]
  congr 1
  simpa only [mul_one] using hw (fun _ => 1) (fun _ => rfl)

private lemma same_sides (ν : Finset ι → ℝ) (i : ι)
    (f : Finset ι → ℝ) (h : ∀ s, f (swapBit i s) = f s) :
    cond (resample ν i) f {i} {i} = cond (resample ν i) f {i} ∅ := by
  have hw (g : Finset ι → ℝ) (hg : ∀ s, g (swapBit i s) = g s) :
      ∑ s ∈ fiber {i} {i}, g s = ∑ s ∈ fiber {i} ∅, g s := by
    simp only [fiber, sum_filter]
    refine Fintype.sum_bijective _ (swap_twice i).bijective _ _ fun s => ?_
    have he : swapBit i s ∩ {i} = ∅ ↔ s ∩ {i} = {i} := by
      by_cases hi : i ∈ s
      · rw [inter_singleton_of_mem hi, inter_singleton_of_notMem (by simpa [swap_mem] using hi)]
        simp
      · rw [inter_singleton_of_notMem hi, inter_singleton_of_mem ((swap_mem i s).mpr hi)]
        simp
    simp only [he, hg]
  have hr (s) : resample ν i (swapBit i s) = resample ν i s := by
    rw [resample, resample, swap_twice i s, add_comm]
  unfold cond
  rw [hw _ hr, hw (fun s => resample ν i s * f s) (by intro s; rw [hr, h])]

theorem kkl_skip
    (hk : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [Fintype α] [DecidableEq α]
      (ν : Finset α → ℝ) (E : Finset α → Prop) [DecidablePred E],
      (∀ S, 0 < ν S) → (∑ S, ν S) = 1 →
      (∀ S T, ν S * ν T ≤ ν (S ∩ T) * ν (S ∪ T)) →
      (∀ {S T}, S ⊆ T → E S → E T) → (∀ i, inf ν E i ≤ δ) →
      P ν E * (1 - P ν E) ≤ ε * ∑ i, inf ν E i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [Fintype α] [DecidableEq α]
      (ν : Finset α → ℝ) (E : Finset α → Prop) [DecidablePred E] (i : α),
      (∀ S, 0 < ν S) → (∑ S, ν S) = 1 →
      (∀ S T, ν S * ν T ≤ ν (S ∩ T) * ν (S ∪ T)) →
      (∀ {S T}, S ⊆ T → E S → E T) → (∀ S, E (insert i S) ↔ E (S.erase i)) →
      (∀ k, k ≠ i → inf ν E k ≤ δ) →
      P ν E * (1 - P ν E) ≤ ε * ∑ k ∈ univ.erase i, inf ν E k := by
  obtain ⟨δ, hd, hk'⟩ := hk ε hε
  refine ⟨δ, hd, ?_⟩
  intro α _ _ ν E _ i hp hm hl he hign hsmall
  let f := fun t => if E t then (1 : ℝ) else 0
  have hf (t) : f (swapBit i t) = f t := by
    have ht : E (swapBit i t) ↔ E t := by
      by_cases h : i ∈ t
      · simpa [swapBit, h] using (hign t).symm
      · simpa [swapBit, h] using hign t
    simp only [f, ht]
  have hP : P (resample ν i) E = P ν E := by
    simpa only [P, f, mul_ite, mul_one, mul_zero] using same_sum ν i f hf
  have h0 : inf (resample ν i) E i = 0 :=
    sub_eq_zero.mpr (same_sides ν i f hf)
  have h1 (j) (hj : j ≠ i) : inf (resample ν i) E j = inf ν E j :=
    congrArg₂ (· - ·) (same_cond ν hj f hf {j}) (same_cond ν hj f hf ∅)
  have hnorm : ∑ s, resample ν i s = 1 := by
    simpa only [mul_one, hm] using same_sum ν i (fun _ => 1) (fun _ => rfl)
  have hpos (s) : 0 < resample ν i s := half_pos (add_pos (hp _) (hp _))
  have hs (j) : inf (resample ν i) E j ≤ δ := by
    by_cases h : j = i
    · rw [h, h0]; exact hd.le
    · rw [h1 j h]; exact hsmall j h
  have ht := hk' _ E hpos hnorm (resample_fkg ν i hp hl) he hs
  rw [hP, ← sum_erase_add _ _ (mem_univ i), h0, add_zero] at ht
  exact ht.trans_eq (congrArg (ε * ·) (sum_congr rfl fun j hj => h1 j (mem_erase.mp hj).1))

end
end Parity.MonotoneLaw
end

noncomputable section
open Finset
namespace Parity.ProductLaw

/-- The qualitative influence bound used below. -/
def KKL : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [Fintype α] [DecidableEq α]
    (ν : Finset α → ℝ) (E : Finset α → Prop) [DecidablePred E],
    (∀ S, 0 < ν S) → (∑ S, ν S) = 1 →
    (∀ S T, ν S * ν T ≤ ν (S ∩ T) * ν (S ∪ T)) →
    (∀ {S T}, S ⊆ T → E S → E T) → (∀ i, MonotoneLaw.inf ν E i ≤ δ) →
    MonotoneLaw.P ν E * (1 - MonotoneLaw.P ν E) ≤ ε * ∑ i, MonotoneLaw.inf ν E i

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def weight (p : ι → ℝ) (s : Finset ι) : ℝ :=
  ∏ i : ι, if i ∈ s then p i else 1 - p i

def prob (p : ι → ℝ) (E : Finset ι → Prop) [DecidablePred E] : ℝ :=
  ∑ s, if E s then weight p s else 0

theorem weight_sum (p : ι → ℝ) : ∑ s, weight p s = 1 := by
  have h (s : Finset ι) : weight p s = (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i) := by
    unfold weight
    rw [prod_ite, show univ.filter (fun i => i ∈ s) = s by ext; simp,
      show univ.filter (fun i => i ∉ s) = sᶜ by ext; simp]
  simp only [h, ← Fintype.prod_add p (fun i => 1 - p i)]
  simp

theorem weight_pos (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1)
    (s : Finset ι) : 0 < weight p s := by
  apply prod_pos
  intro i _
  split
  · exact hp i
  · exact sub_pos.mpr (hp' i)

theorem weight_lattice (p : ι → ℝ) (s t : Finset ι) :
    weight p s * weight p t = weight p (s ∩ t) * weight p (s ∪ t) := by
  unfold weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, mul_comm]

private def rest (p : ι → ℝ) (i : ι) (s : Finset ι) :=
  ∏ j ∈ univ.erase i, if j ∈ s then p j else 1 - p j

private lemma split_weight (p : ι → ℝ) (i : ι) (s : Finset ι) :
    weight p s = (if i ∈ s then p i else 1 - p i) * rest p i s :=
  (mul_prod_erase _ _ (mem_univ i)).symm

private lemma set_weight (p : ι → ℝ) (i : ι) (x : ℝ) (s : Finset ι) :
    weight (Function.update p i x) s = (if i ∈ s then x else 1 - x) * rest p i s := by
  rw [split_weight _ i, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Multiplying by a function and restricting to a single-coordinate fiber
is the same as fixing that coordinate, with the appropriate mass. -/
private lemma restrict_mem (p : ι → ℝ) (i : ι) (f : Finset ι → ℝ) :
    (∑ s : Finset ι, if i ∈ s then weight p s * f s else 0) =
    p i * ∑ s, weight (Function.update p i 1) s * f s := by
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [set_weight, split_weight p i]
  by_cases h : i ∈ s <;> simp [h, mul_assoc]

private lemma restrict_notMem (p : ι → ℝ) (i : ι) (f : Finset ι → ℝ) :
    (∑ s : Finset ι, if i ∈ s then 0 else weight p s * f s) =
    (1 - p i) * ∑ s, weight (Function.update p i 0) s * f s := by
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [set_weight, split_weight p i]
  by_cases h : i ∈ s <;> simp [h, mul_assoc]

theorem prob_mem (p : ι → ℝ) (i : ι) : prob p (fun s => i ∈ s) = p i := by
  simpa only [prob, mul_one, weight_sum] using restrict_mem p i (fun _ => 1)

private def diff (p : ι → ℝ) (f : Finset ι → ℝ) (i : ι) :=
  (∑ s, weight (Function.update p i 1) s * f s) -
    ∑ s, weight (Function.update p i 0) s * f s

private lemma diff_eq (p : ι → ℝ) (f : Finset ι → ℝ) (i : ι) :
    diff p f i = ∑ s ∈ univ.filter (fun s : Finset ι => i ∉ s),
      rest p i s * (f (insert i s) - f s) := by
  simp only [diff, set_weight, mul_sub, sum_sub_distrib]
  congr 1
  · calc
      _ = ∑ s ∈ univ.filter (fun s : Finset ι => i ∈ s), rest p i s * f s := by
        rw [sum_filter]
        apply sum_congr rfl
        intro s _
        by_cases h : i ∈ s <;> simp [h]
      _ = _ := by
        refine sum_bij' (fun s _ => s.erase i) (fun s _ => insert i s)
          (by simp) (by simp) (fun s hs => insert_erase (mem_filter.mp hs).2)
          (fun s hs => erase_insert (mem_filter.mp hs).2) ?_
        intro s hs
        rw [insert_erase (mem_filter.mp hs).2]
        congr 1
        apply prod_congr rfl
        intro j hj
        simp [(mem_erase.mp hj).1]
  · rw [sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases h : i ∈ s <;> simp [h]

private lemma diff_nonneg (p : ι → ℝ) (f : Finset ι → ℝ) (hf : Monotone f)
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1) (i : ι) : 0 ≤ diff p f i := by
  rw [diff_eq]
  apply sum_nonneg
  intro s _
  apply mul_nonneg _ (sub_nonneg.mpr (hf (subset_insert _ _)))
  apply prod_nonneg
  intro j _
  split
  · exact (hp j).le
  · exact sub_nonneg.mpr (hp' j).le

private lemma diff_inf (p : ι → ℝ) (E : Finset ι → Prop) [DecidablePred E]
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1) (i : ι) :
    MonotoneLaw.inf (weight p) E i = diff p (fun s => if E s then 1 else 0) i := by
  have h (s : Finset ι) : s ∩ {i} = {i} ↔ i ∈ s := by
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [inter_singleton_of_notMem hi, hi]
  have h' (s : Finset ι) : s ∩ {i} = ∅ ↔ i ∉ s := by
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [inter_singleton_of_notMem hi, hi]
  have h0 := restrict_notMem p i (fun _ => 1)
  have h1 := restrict_mem p i (fun _ => 1)
  simp only [mul_one, weight_sum] at h0 h1
  unfold MonotoneLaw.inf MonotoneLaw.cond MonotoneLaw.fiber diff
  simp only [sum_filter, h, h', ite_not, h0, h1, restrict_mem, restrict_notMem,
    mul_div_cancel_left₀ _ (hp i).ne', mul_div_cancel_left₀ _ (sub_pos.mpr (hp' i)).ne']

private lemma hasDeriv_weight (p : ℝ → ι → ℝ) (v : ι → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y => p y i) (v i) x) (s : Finset ι) :
    HasDerivAt (fun y => weight (p y) s)
      (∑ i, (weight (Function.update (p x) i 1) s -
        weight (Function.update (p x) i 0) s) * v i) x := by
  let a := fun (i : ι) (y : ℝ) => if i ∈ s then p y i else 1 - p y i
  let b := fun i => if i ∈ s then v i else -v i
  have ha (i : ι) (_ : i ∈ univ) : HasDerivAt (a i) (b i) x := by
    by_cases h : i ∈ s
    · simpa only [a, b, ite_eq_left h] using hd i
    · simpa only [a, b, ite_eq_right h] using (hd i).const_sub 1
  have H := HasDerivAt.fun_finsetProd ha
  have he : (∑ i, (∏ j ∈ univ.erase i, a j x) • b i) =
      ∑ i, (weight (Function.update (p x) i 1) s -
        weight (Function.update (p x) i 0) s) * v i := by
    apply sum_congr rfl
    intro i _
    rw [set_weight, set_weight, smul_eq_mul]
    change rest (p x) i s * b i = _
    by_cases hi : i ∈ s <;> simp [b, hi]
  rw [he] at H
  exact H

/-- Product rule along a path of biases. -/
private lemma hasDeriv_expect (p : ℝ → ι → ℝ) (v : ι → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y => p y i) (v i) x) (f : Finset ι → ℝ) :
    HasDerivAt (fun y => ∑ s, weight (p y) s * f s) (∑ i, diff (p x) f i * v i) x := by
  have h := HasDerivAt.fun_sum (u := univ) (fun s _ =>
    (hasDeriv_weight p v x hd s).mul_const (f s))
  simp only [sum_mul] at h
  rw [sum_comm] at h
  have he : (∑ i, diff (p x) f i * v i) =
      ∑ i, ∑ s, (weight (Function.update (p x) i 1) s -
        weight (Function.update (p x) i 0) s) * v i * f s := by
    apply sum_congr rfl
    intro i _
    simp only [diff, ← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro s _
    ring
  rw [he]
  exact h

theorem expect_mono (p q : ι → ℝ) (f : Finset ι → ℝ) (hf : Monotone f)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, q i < 1) (hpq : ∀ i, p i ≤ q i) :
    (∑ s, weight p s * f s) ≤ ∑ s, weight q s * f s := by
  let v := fun i => q i - p i
  let r := fun (x : ℝ) (i : ι) => p i + x * v i
  have hd (x : ℝ) (i : ι) : HasDerivAt (fun y => r y i) (v i) x := by
    simpa only [r, one_mul] using ((hasDerivAt_id' x).mul_const (v i)).const_add (p i)
  have he (x : ℝ) := hasDeriv_expect r v x (hd x) f
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope
    (fun x => ∑ s, weight (r x) s * f s) (fun x => ∑ i, diff (r x) f i * v i)
    (show (0:ℝ) < 1 by norm_num) (fun x _ => (he x).continuousAt.continuousWithinAt)
    (fun x _ => he x)
  have hv (i : ι) : 0 ≤ v i := sub_nonneg.mpr (hpq i)
  have hl (i : ι) : 0 < r c i := add_pos_of_pos_of_nonneg (hp i) (mul_nonneg hc.1.le (hv i))
  have hu (i : ι) : r c i < 1 := by
    have hm := mul_le_mul_of_nonneg_right hc.2.le (hv i)
    unfold r; unfold v at hm ⊢
    linarith [hq i]
  have hn : 0 ≤ ∑ i, diff (r c) f i * v i :=
    sum_nonneg fun i _ => mul_nonneg (diff_nonneg _ _ hf hl hu i) (hv i)
  rw [hs, show r 0 = p by funext i; simp [r],
    show r 1 = q by funext i; simp [r, v], sub_zero, div_one] at hn
  exact sub_nonneg.mp hn

omit [Fintype ι] [DecidableEq ι] in
private lemma mono_indicator (E : Finset ι → Prop) [DecidablePred E]
    (he : ∀ {s t}, s ⊆ t → E s → E t) :
    Monotone (fun s => if E s then (1:ℝ) else 0) := by
  intro s t h
  by_cases hs : E s
  · simp [hs, he h hs]
  · simp [hs]; split <;> norm_num

theorem prob_mono (p q : ι → ℝ) (E : Finset ι → Prop) [DecidablePred E]
    (he : ∀ {s t}, s ⊆ t → E s → E t) (hp : ∀ i, 0 < p i) (hq : ∀ i, q i < 1)
    (hpq : ∀ i, p i ≤ q i) : prob p E ≤ prob q E := by
  simpa only [prob, mul_ite, mul_one, mul_zero] using
    expect_mono p q _ (mono_indicator E he) hp hq hpq

private lemma diff_equiv (p : ι → ℝ) (f : Finset ι → ℝ) (i : ι) (σ : Equiv.Perm ι)
    (hp : ∀ k, p (σ k) = p k) (hf : ∀ s, f (s.map σ.toEmbedding) = f s) :
    diff p f i = diff p f (σ i) := by
  have h (x : ℝ) : (∑ s, weight (Function.update p i x) s * f s) =
      ∑ s, weight (Function.update p (σ i) x) s * f s := by
    refine Fintype.sum_equiv σ.finsetCongr _ _ ?_
    intro s
    rw [Equiv.finsetCongr_apply, hf]
    congr 1
    unfold weight
    refine Fintype.prod_equiv σ _ _ ?_
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [mem_map_equiv, Equiv.symm_apply_apply, Function.update_of_ne hj,
        Function.update_of_ne (σ.injective.ne hj), hp]
  exact congrArg₂ (· - ·) (h 1) (h 0)

private lemma diff_zero (p : ι → ℝ) (f : Finset ι → ℝ) (i : ι)
    (hi : ∀ s : Finset ι, f (insert i s) = f (s.erase i)) : diff p f i = 0 := by
  rw [diff_eq]
  apply sum_eq_zero
  intro s hs
  rw [hi, erase_eq_of_notMem (mem_filter.mp hs).2, sub_self, mul_zero]

private lemma derivative_small (p : ι → ℝ) (E : Finset ι → Prop) [DecidablePred E]
    {δ : ℝ} (hδ : 0 < δ)
    (hl : 0 ≤ prob p E) (hu : prob (fun i => p i + δ) E ≤ 1) :
    ∃ c ∈ Set.Ioo 0 δ,
      (∑ i, diff (fun j => p j + c) (fun s => if E s then 1 else 0) i) ≤ 1 / δ := by
  let r := fun (x : ℝ) (i : ι) => p i + x
  let f := fun s => if E s then (1:ℝ) else 0
  have hd (x : ℝ) (i : ι) : HasDerivAt (fun y => r y i) 1 x :=
    (hasDerivAt_id' x).const_add (p i)
  have he (x : ℝ) : HasDerivAt (fun y => prob (r y) E) (∑ i, diff (r x) f i) x := by
    simpa only [f, prob, mul_ite, mul_one, mul_zero] using
      hasDeriv_expect r (fun _ => 1) x (hd x) f
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope
    (fun x => prob (r x) E) (fun x => ∑ i, diff (r x) f i)
    hδ (fun x _ => (he x).continuousAt.continuousWithinAt) (fun x _ => he x)
  refine ⟨c, hc, ?_⟩
  change (∑ i, diff (r c) f i) ≤ _
  rw [hs, sub_zero, show r 0 = p by funext i; simp [r]]
  exact div_le_div_of_nonneg_right (sub_le_self _ hl |>.trans hu) hδ.le

private lemma small_influence (p : ι → ℝ) (f : Finset ι → ℝ)
    (hf : Monotone f) (hp : ∀ i, 0 < p i) (hu : ∀ i, p i < 1)
    {N : ℕ} {b t : ℝ} (ht : 0 < t) (hN : b < (N : ℝ) * t)
    (hs : ∑ j, diff p f j ≤ b) (i : ι)
    (ho : (∀ s : Finset ι, f (insert i s) = f (s.erase i)) ∨
      ∃ T : Finset ι, N ≤ T.card ∧ ∀ j ∈ T, ∃ σ : Equiv.Perm ι, σ i = j ∧
        (∀ k, p (σ k) = p k) ∧ (∀ s, f (s.map σ.toEmbedding) = f s)) :
    diff p f i ≤ t := by
  rcases ho with hi | ⟨T,hT,horb⟩
  · rw [diff_zero p f i hi]
    exact ht.le
  by_contra! h
  have hle : (N:ℝ) * t ≤ b := calc
    (N:ℝ) * t ≤ (T.card:ℝ) * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT) ht.le
    _ = ∑ _j ∈ T, t := by simp
    _ ≤ ∑ j ∈ T, diff p f j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨σ, rfl, hσ, hσ'⟩ := horb j hj
      rw [← diff_equiv p f i σ hσ hσ']
      exact h.le
    _ ≤ ∑ j, diff p f j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => diff_nonneg p f hf hp hu j)
    _ ≤ b := hs
  exact hN.not_ge hle

/-- Increasing events with large orbits for every relevant coordinate
have a sharp transition along the diagonal of the bias cube. -/
theorem sharp (kkl : KKL) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
      (E : Finset ι → Prop) [DecidablePred E],
      (∀ {s t}, s ⊆ t → E s → E t) → (∀ i, 0 < p i) → (∀ i, p i + δ < 1) →
      (∀ i, (∀ s : Finset ι, E (insert i s) ↔ E (s.erase i)) ∨
        ∃ T : Finset ι, N ≤ T.card ∧ ∀ j ∈ T, ∃ σ : Equiv.Perm ι, σ i = j ∧
          (∀ k, p (σ k) = p k) ∧ (∀ s, E (s.map σ.toEmbedding) ↔ E s)) →
      ε ≤ prob p E → 1 - ε ≤ prob (fun i => p i + δ) E := by
  let a := ε * ε * δ / 2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨t, ht, hk⟩ := kkl a ha
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / δ) / t)
  refine ⟨N, ?_⟩
  intro α _ _ p E _ he hp hu ho hl
  by_contra! hh
  obtain ⟨c, hc, hs⟩ := derivative_small p E hδ (hε.le.trans hl)
    (hh.le.trans (sub_le_self _ hε.le))
  let r := fun i => p i + c
  let f := fun s => if E s then (1 : ℝ) else 0
  have hr (i : α) : 0 < r i := add_pos (hp i) hc.1
  have hr' (i : α) : r i < 1 := (add_lt_add_right hc.2 (p i)).trans (hu i)
  have hi : MonotoneLaw.inf (weight r) E = diff r f :=
    funext (diff_inf r E hr hr')
  have hb (i : α) : MonotoneLaw.inf (weight r) E i ≤ t := by
    rw [hi]
    refine small_influence r f (mono_indicator E he) hr hr' ht
      ((div_lt_iff₀ ht).mp hN) hs i ?_
    rcases ho i with h | ⟨T,hT,hσ⟩
    · left
      intro s
      simp only [f, h s]
    · right
      refine ⟨T, hT, ?_⟩
      intro j hj
      obtain ⟨σ,hj',hσp,hσE⟩ := hσ j hj
      exact ⟨σ,hj',fun k => by simp only [r,hσp], fun s => by simp only [f,hσE]⟩
  have hv := hk (weight r) E (weight_pos r hr hr') (weight_sum r)
    (fun s t => (weight_lattice r s t).le) he hb
  rw [hi] at hv
  change prob r E * (1 - prob r E) ≤ a * ∑ i, diff r f i at hv
  have hleft : ε ≤ prob r E := hl.trans (prob_mono p r E he hp hr'
    (fun _ => le_add_of_nonneg_right hc.1.le))
  have hright : prob r E < 1 - ε :=
    (prob_mono r (fun i => p i + δ) E he hr hu
      (fun i => add_le_add_right hc.2.le (p i))).trans_lt hh
  have hfinal : ε * ε ≤ ε * ε / 2 := calc
    ε * ε ≤ prob r E * (1 - prob r E) :=
      mul_le_mul hleft (by linarith) hε.le (hε.le.trans hleft)
    _ ≤ a * ∑ i, diff r f i := hv
    _ ≤ a * (1 / δ) := mul_le_mul_of_nonneg_left hs ha.le
    _ = ε * ε / 2 := by unfold a; field_simp
  exact (half_lt_self (mul_pos hε hε)).not_ge hfinal

end Parity.ProductLaw
end

namespace Parity.Symmetry

variable {n : ℕ}

/-- The coordinate permutations act transitively on each layer. -/
theorem transitive (i j : Finset (Fin n)) (h : i.card = j.card) :
    ∃ e : Equiv.Perm (Fin n), i.map e.toEmbedding = j := by
  let e : {x // x ∈ i} ≃ {x // x ∈ j} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, h])⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact e.extendSubtype_mem y hy

/-- Unless j is a union of whole blocks, it splits one block. -/
private theorem split_block (i j : Finset (Fin n)) (hj0 : j ≠ ∅) (hj1 : j ≠ Finset.univ)
    (hji : j ≠ i) (hjc : j ≠ iᶜ) :
    ∃ s : Finset (Fin n), (s = i ∨ s = iᶜ) ∧ (s ∩ j).Nonempty ∧ (s \ j).Nonempty := by
  by_contra h
  have whole (s : Finset (Fin n)) (hs : s = i ∨ s = iᶜ) : s ∩ j = ∅ ∨ s ∩ j = s := by
    by_cases ht : (s ∩ j).Nonempty
    · right
      apply Finset.inter_eq_left.mpr
      apply Finset.sdiff_eq_empty_iff_subset.mp
      exact Finset.not_nonempty_iff_eq_empty.mp (fun hd => h ⟨s, hs, ht, hd⟩)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp ht)
  have he : j = (i ∩ j) ∪ (iᶜ ∩ j) := by
    ext x
    by_cases hx : x ∈ i <;> simp [hx]
  rcases whole i (.inl rfl) with ha | ha <;>
    rcases whole iᶜ (.inr rfl) with hb | hb <;>
    rw [ha, hb] at he <;> simp at he <;> contradiction

/-- In a split block every swap between the two parts gives a different set,
and none gives back j. -/
private theorem swap_images (j s : Finset (Fin n)) :
    let P := (s ∩ j) ×ˢ (s \ j)
    let f := fun p : Fin n × Fin n => j.map (Equiv.swap p.1 p.2).toEmbedding
    Set.InjOn f P ∧ j ∉ P.image f := by
  dsimp only
  constructor
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp hq
    have ha := Finset.ext_iff.mp he a
    have hb := Finset.ext_iff.mp he b
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at ha hb
    simp only [Equiv.swap_apply_def] at ha hb
    grind
  · intro h
    obtain ⟨⟨a,b⟩, hp, he⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp
    have ha := Finset.ext_iff.mp he a
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left] at ha
    exact hp.2.2 (ha.mpr hp.1.2)

/-- A nonexceptional site has at least as many images under the stabilizer
as the size of its smaller coordinate block. -/
theorem orbit_lower_bound (i j : Finset (Fin n)) (hj0 : j ≠ ∅) (hj1 : j ≠ Finset.univ)
    (hji : j ≠ i) (hjc : j ≠ iᶜ) :
    ∃ U : Finset (Finset (Fin n)), min i.card (n - i.card) ≤ U.card ∧
      ∀ t ∈ U, ∃ e : Equiv.Perm (Fin n), i.map e.toEmbedding = i ∧ j.map e.toEmbedding = t := by
  obtain ⟨s, hs, ha, hb⟩ := split_block i j hj0 hj1 hji hjc
  let P := (s ∩ j) ×ˢ (s \ j)
  let f := fun p : Fin n × Fin n => j.map (Equiv.swap p.1 p.2).toEmbedding
  obtain ⟨hinj, hnew⟩ := swap_images j s
  refine ⟨insert j (P.image f), ?_, ?_⟩
  · have hmin : min i.card (n - i.card) ≤ s.card := by
      rcases hs with rfl | rfl
      · exact min_le_left _ _
      · rw [Finset.card_compl, Fintype.card_fin]
        exact min_le_right _ _
    apply hmin.trans
    rw [Finset.card_insert_of_notMem hnew, Finset.card_image_iff.mpr hinj, Finset.card_product]
    have hmul := Nat.mul_le_mul_left ((s ∩ j).card - 1) (Finset.card_pos.mpr hb)
    have hv := Nat.mul_le_mul_right (s \ j).card (Finset.card_pos.mpr ha)
    rw [Nat.one_mul] at hv
    have hsum := Finset.card_inter_add_card_sdiff s j
    rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at hmul
    omega
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Equiv.refl _, by simp, by simp⟩
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    simp only [P, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp
    refine ⟨Equiv.swap a b, ?_, rfl⟩
    have hab : a ∈ i ↔ b ∈ i := by
      rcases hs with h | h
      · rw [h] at hp
        exact iff_of_true hp.1.1 hp.2.1
      · rw [h] at hp
        exact iff_of_false (Finset.mem_compl.mp hp.1.1) (Finset.mem_compl.mp hp.2.1)
    ext x
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs <;> grind

end Parity.Symmetry

namespace Parity.Symmetry

private theorem central_sq (m : ℕ) :
    (m + 1) * (Nat.centralBinom m)^2 ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m + 1)^2 by positivity)
    calc
      _ = (m + 2) * ((m + 1) * Nat.centralBinom (m + 1))^2 := by ring
      _ = ((m + 2) * (2 * (2*m + 1))^2) * (Nat.centralBinom m)^2 := by
        rw [Nat.succ_mul_centralBinom_succ, mul_pow, ← mul_assoc]
      _ ≤ (16 * (m + 1)^3) * (Nat.centralBinom m)^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (m + 1)^2 * 16 * ((m + 1) * (Nat.centralBinom m)^2) := by ring
      _ ≤ (m + 1)^2 * 16 * 16^m := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (16 : ℕ)]; ring

/-- Every individual layer occupies a vanishing proportion of the cube. -/
theorem small_layers (P : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, P * n.choose r ≤ 2^n := by
  filter_upwards [Filter.eventually_ge_atTop (2 * (4 * P)^2)] with n hn
  intro r
  let m := n / 2 + 1
  have hP : (4 * P)^2 ≤ m + 1 := by unfold m; omega
  have hchoose : n.choose r ≤ Nat.centralBinom m :=
    (Nat.choose_le_choose r (show n ≤ 2 * m by unfold m; omega)).trans
      (Nat.choose_le_centralBinom r m)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ = (4 * P) * n.choose r := by rw [mul_assoc]
    _ ≤ 4^m := by
      apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
      rw [mul_pow]
      calc
        _ ≤ (m + 1) * (Nat.centralBinom m)^2 :=
          Nat.mul_le_mul hP (Nat.pow_le_pow_left hchoose _)
        _ ≤ 16^m := central_sq m
        _ = (4^m)^2 := by rw [← pow_mul, mul_comm m, pow_mul]; norm_num
    _ = 2^(2*m) := by rw [pow_mul]; norm_num
    _ ≤ 2^(2+n) := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
    _ = 4 * 2^n := by rw [pow_add]; norm_num

/-- Reflect the decreasing half around the maximum so that the absolute
differences telescope across the entire row. -/
theorem variation (n : ℕ) :
    ∑ r ∈ Finset.range (n+1), |(n.choose r : ℝ) - n.choose (r+1)| ≤
      2 * (n.choose (n/2) : ℝ) := by
  let f := fun r : ℕ => (n.choose r : ℝ)
  let g := fun r : ℕ => if r ≤ n/2 then f r else 2 * f (n/2) - f r
  have step (r : ℕ) : |f r - f (r+1)| = g (r+1) - g r := by
    by_cases h : r < n/2
    · have hu : f r ≤ f (r+1) := by
        unfold f
        exact_mod_cast Nat.choose_le_succ_of_lt_half_left h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
      simp only [g, ite_eq_left (show r+1 ≤ n/2 from h), ite_eq_left h.le]
    · have hd : f (r+1) ≤ f r := by
        unfold f
        suffices n.choose (r+1) ≤ n.choose r by exact_mod_cast this
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
        rw [Nat.choose_succ_right_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hd)]
      simp only [g, ite_eq_right (show ¬ r+1 ≤ n/2 by omega)]
      split
      · have hr : r = n/2 := by omega
        rw [hr]
        ring
      · ring
  change (∑ r ∈ Finset.range (n+1), |f r - f (r+1)|) ≤ 2 * f (n/2)
  simp_rw [step]
  rw [Finset.sum_range_sub]
  simp only [g, ite_eq_right (show ¬ n+1 ≤ n/2 by omega), ite_eq_left (Nat.zero_le _)]
  have h0 : 0 ≤ f 0 := by unfold f; positivity
  have h1 : 0 ≤ f (n+1) := by unfold f; positivity
  linarith

end Parity.Symmetry

namespace Parity.Guard
open Finset
variable {n : ℕ}

def c (G : Finset (Finset (Fin n))) (i : Finset (Fin n)) : ℕ :=
  #{a : Fin n | a ∉ i ∧ insert a i ∈ G}

def W (G : Finset (Finset (Fin n))) (i j : Finset (Fin n)) : ZMod 2 :=
  ∑ u ∈ G with i ⊂ u ∧ u ⊂ j, (1 : ZMod 2)

private lemma mixed (G : Finset (Finset (Fin n))) (i : Finset (Fin n))
    {a b : Fin n} (ha : a ∉ i) (hb : b ∉ i)
    (ga : insert a i ∈ G) (gb : insert b i ∉ G) :
    W G i (insert b (insert a i)) = 1 := by
  have ne : b ≠ a := by rintro rfl; contradiction
  have nb : b ∉ insert a i := by simp [ne,hb]
  unfold W
  rw [sum_eq_single_of_mem (insert a i)
    (mem_filter.mpr ⟨ga,ssubset_insert ha,ssubset_insert nb⟩)]
  intro u hu hne
  obtain ⟨gu,iu,uj⟩ := mem_filter.mp hu
  have hcard := card_lt_card uj
  rw [card_insert_of_notMem nb,card_insert_of_notMem ha] at hcard
  obtain ⟨x,hx,xi⟩ := exists_of_ssubset iu
  have eq : insert x i = u := eq_of_subset_of_card_le (insert_subset hx iu.1)
    (by rw [card_insert_of_notMem xi]; omega)
  have hj := uj.1 hx
  simp only [mem_insert,xi,or_false] at hj
  rcases hj with rfl | rfl
  · exact (gb (eq.symm ▸ gu)).elim
  exact (hne eq.symm).elim

theorem distance (G T : Finset (Finset (Fin n))) (r k : ℕ)
    (up : ∀ i ∈ G, ∀ j, i ⊆ j → j ∈ G)
    (hne : T.Nonempty) (hr : ∀ i ∈ T, i.card = r)
    (hgood : ∀ i ∈ T, (k - 1) * n < c G i * (n - i.card - c G i))
    (hz : ∀ j ∈ G, j.card = r + 2 → ∑ i ∈ T, W G i j = 0) :
    k ≤ T.card := by
  obtain ⟨i,hi⟩ := hne
  let A := univ.filter (fun a : Fin n => a ∉ i ∧ insert a i ∈ G)
  let B := (univ \ i) \ A
  have cb : #B = n - #i - c G i := by
    have sub : A ⊆ univ \ i := fun a h =>
      mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    unfold B
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rfl
  let P := A ×ˢ B
  let J (p : Fin n × Fin n) := insert p.2 (insert p.1 i)
  let E (l : Finset (Fin n)) := P.filter fun p => l ⊆ J p
  have cover : P ⊆ (T.erase i).biUnion E := by
    rintro ⟨a,b⟩ hp
    obtain ⟨aa,bb⟩ := mem_product.mp hp
    obtain ⟨ha,ga⟩ := (mem_filter.mp aa).2
    obtain ⟨bi,ba⟩ := mem_sdiff.mp bb
    have hb := (mem_sdiff.mp bi).2
    have gb : insert b i ∉ G := fun g => ba (mem_filter.mpr ⟨mem_univ _,hb,g⟩)
    have ne : b ≠ a := by rintro rfl; contradiction
    let j := insert b (insert a i)
    have gj : j ∈ G := up _ ga _ (subset_insert ..)
    have cj : #j = r+2 := by
      unfold j
      rw [card_insert_of_notMem (by simp [ne,hb]),card_insert_of_notMem ha,hr i hi]
    by_contra h
    have eq : ∑ l ∈ T, W G l j = W G i j := by
      apply sum_eq_single_of_mem i hi
      intro l hl li
      have ns : ¬l ⊆ j := fun e => h (mem_biUnion.mpr
        ⟨l,mem_erase.mpr ⟨li,hl⟩,mem_filter.mpr ⟨hp,e⟩⟩)
      unfold W
      apply sum_eq_zero
      intro u hu
      obtain ⟨lu,uj⟩ := (mem_filter.mp hu).2
      exact (ns (lu.1.trans uj.1)).elim
    exact one_ne_zero ((mixed G i ha hb ga gb).symm.trans (eq.symm.trans (hz j gj cj)))
  have bound (l : Finset (Fin n)) (hl : l ∈ T.erase i) : #(E l) ≤ n := by
    obtain ⟨ne,lt⟩ := mem_erase.mp hl
    obtain ⟨x,xl,xi⟩ := Finset.not_subset.mp (show ¬l ⊆ i from fun s =>
      ne (eq_of_subset_of_card_le s (by rw [hr l lt,hr i hi])))
    let f (y : Fin n) := if x ∈ A then (x,y) else (y,x)
    have sub : E l ⊆ univ.image f := by
      rintro ⟨a,b⟩ hp
      obtain ⟨p,e⟩ := mem_filter.mp hp
      obtain ⟨aa,bb⟩ := mem_product.mp p
      have hx := e xl
      change x ∈ insert b (insert a i) at hx
      simp only [mem_insert,xi,or_false] at hx
      rcases hx with rfl | rfl
      · exact mem_image.mpr ⟨a,mem_univ _,by simp [f,(mem_sdiff.mp bb).2]⟩
      exact mem_image.mpr ⟨b,mem_univ _,by simp [f,aa]⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have le := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ bound)
  unfold P at le
  rw [card_product,cb,card_erase_of_mem hi] at le
  have lt : (k-1)*n < (#T-1)*n := (hgood i hi).trans_le le
  by_contra! hn
  exact lt.not_ge (Nat.mul_le_mul_right n (by omega))
end Parity.Guard

namespace Parity.Blocks
open Finset Filter
variable {n m h : ℕ}

private def near (B : Fin m → Finset (Fin n)) (i : Finset (Fin n)) :=
  univ.filter fun t => #(B t \ i) = 1

private def low (B : Fin m → Finset (Fin n)) (K : ℕ) :=
  univ.filter fun i => #(near B i) < K

private lemma overwrite (B : Fin m → Finset (Fin n))
    (dis : Pairwise (fun s t => Disjoint (B s) (B t))) (K : ℕ) (t : Fin m) :
    #(low B K) * #(B t) ≤
      #{j : Finset (Fin n) | t ∈ near B j ∧ #(near B j) ≤ K} * 2 ^ #(B t) := by
  let D := univ.filter fun j => t ∈ near B j ∧ #(near B j) ≤ K
  let f (p : Finset (Fin n) × Fin n) := (p.1 \ B t) ∪ ((B t).erase p.2)
  have eq (i : Finset (Fin n)) (x : Fin n) (hx : x ∈ B t) :
      B t \ f (i,x) = {x} := by
    ext a
    simp [f]
    grind
  have keep (i : Finset (Fin n)) (x : Fin n) :
      near B (f (i,x)) ⊆ insert t (near B i) := by
    intro s hs
    by_cases e : s = t
    · simp [e]
    have he : B s \ f (i,x) = B s \ i := by
      ext a
      have hd : a ∈ B s → a ∉ B t := fun ha => Finset.disjoint_left.mp (dis e) ha
      simp [f]
      grind
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,he ▸ (mem_filter.mp hs).2⟩)
  have inj : #((low B K) ×ˢ B t) ≤ #(D ×ˢ (B t).powerset) := by
    apply card_le_card_of_injOn (fun p => (f p,p.1 ∩ B t))
    · rintro ⟨i,x⟩ hp
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      have hlt := (mem_filter.mp hi).2
      have hc := (card_le_card (keep i x)).trans (card_insert_le _ _)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_univ _,by rw [eq i x hx,card_singleton]⟩,hc.trans hlt⟩,
        mem_powerset.mpr (inter_subset_right ..)⟩
    · rintro ⟨i,x⟩ hp ⟨j,y⟩ hq e
      obtain ⟨ef,ei⟩ := Prod.mk.inj e
      have ex := eq i x (mem_product.mp hp).2
      rw [ef,eq j y (mem_product.mp hq).2] at ex
      refine Prod.ext ?_ (singleton_injective ex.symm)
      change i = j
      change i ∩ B t = j ∩ B t at ei
      ext a
      have hu := Finset.ext_iff.mp ef a
      have hv := Finset.ext_iff.mp ei a
      simp [f] at hu hv
      grind
  simpa [D,card_product,card_powerset] using inj

private lemma few (B : Fin m → Finset (Fin n))
    (dis : Pairwise (fun s t => Disjoint (B s) (B t))) (size : ∀ t, #(B t) = h)
    (K Q : ℕ) (pos : 0 < K) (space : Q * K * 2 ^ h ≤ m * h) :
    Q * #(low B K) ≤ 2^n := by
  classical
  let D (j : Finset (Fin n)) (t : Fin m) := t ∈ near B j ∧ #(near B j) ≤ K
  have row (j : Finset (Fin n)) : ∑ t, (if D j t then 1 else 0 : ℕ) ≤ K := by
    by_cases e : #(near B j) ≤ K
    · simp [D,e]
    simp [D,e]
  have le : (m*h) * #(low B K) ≤ (2^n*K) * 2^h := by
    calc
      _ = ∑ _t : Fin m, #(low B K)*h := by simp; ring
      _ ≤ ∑ t : Fin m, (∑ j, (if D j t then 1 else 0 : ℕ)) * 2^h := by
        apply sum_le_sum
        intro t _
        simpa only [size, D, sum_boole, Nat.cast_id] using overwrite B dis K t
      _ = (∑ j, ∑ t, (if D j t then 1 else 0 : ℕ)) * 2^h := by rw [← sum_mul,sum_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [Fintype.card_finset] using
        (sum_le_sum (s := univ) (fun j _ => row j)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K*2^h by positivity)
  calc
    _ = Q*K*2^h * #(low B K) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ space).trans le
    _ = _ := by ring

private def full (B : Fin m → Finset (Fin n)) :=
  univ.biUnion fun t => univ.filter fun i => B t ⊆ i

private lemma mem_full {B : Fin m → Finset (Fin n)} {i : Finset (Fin n)} :
    i ∈ full B ↔ ∃ t, B t ⊆ i := by simp [full]

private lemma sparse (B : Fin m → Finset (Fin n)) (size : ∀ t, #(B t) = h)
    (Q : ℕ) (space : Q * m ≤ 2 ^ h) (hn : h ≤ n) : Q * #(full B) ≤ 2 ^ n := by
  have small (t : Fin m) (_ : t ∈ (univ : Finset (Fin m))) :
      #{i | B t ⊆ i} ≤ 2^(n-h) := by
    have sub : (univ.filter fun i => B t ⊆ i) ⊆
        (univ \ B t).powerset.image (fun j => j ∪ B t) := by
      intro i hi
      refine mem_image.mpr ⟨i \ B t,mem_powerset.mpr ?_,sdiff_union_of_subset (mem_filter.mp hi).2⟩
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have le := (card_le_card sub).trans card_image_le
    simpa [card_powerset,card_sdiff_of_subset (subset_univ _),size] using le
  have le : #(full B) ≤ m * 2^(n-h) := by
    simpa [full] using card_biUnion_le_card_mul univ
      (fun t => univ.filter fun i => B t ⊆ i) (2^(n-h)) small
  calc
    _ ≤ Q * (m * 2^(n-h)) := Nat.mul_le_mul_left Q le
    _ ≤ 2^h * 2^(n-h) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ space
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hn]

def c (G : Finset (Finset (Fin n))) (i : Finset (Fin n)) : ℕ :=
  #{a : Fin n | a ∉ i ∧ insert a i ∈ G}

private lemma bounds (B : Fin m → Finset (Fin n))
    (dis : Pairwise (fun s t => Disjoint (B s) (B t))) (size : ∀ t, #(B t) = h)
    (i : Finset (Fin n)) (hi : i ∉ full B) :
    #(near B i) ≤ c (full B) i ∧ c (full B) i ≤ m*h := by
  constructor
  · have ex (t : Fin m) (ht : t ∈ near B i) : ∃ a, B t \ i = {a} :=
      card_eq_one.mp (mem_filter.mp ht).2
    have pos : ∀ t : ↥(near B i), ∃ a, B t.val \ i = {a} := fun t => ex _ t.property
    choose f hf using pos
    have mem (t : ↥(near B i)) : f t ∈ B t.val ∧ f t ∉ i :=
      mem_sdiff.mp (by rw [hf t]; simp)
    rw [← Fintype.card_coe,← card_univ]
    unfold c
    apply card_le_card_of_injOn f
    · intro t _
      refine mem_filter.mpr ⟨mem_univ _, (mem t).2,mem_full.mpr ⟨t.val,?_⟩⟩
      intro a ha
      by_cases e : a ∈ i
      · exact mem_insert_of_mem e
      have eq : a ∈ B t.val \ i := mem_sdiff.mpr ⟨ha,e⟩
      rw [hf t] at eq
      exact mem_insert.mpr (.inl (mem_singleton.mp eq))
    intro s _ t _ e
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (dis ne) (mem s).1 (e.symm ▸ (mem t).1)
  have sub : (univ.filter fun a => a ∉ i ∧ insert a i ∈ full B) ⊆ univ.biUnion B := by
    intro a ha
    obtain ⟨t,ht⟩ := mem_full.mp (mem_filter.mp ha).2.2
    by_cases h : a ∈ B t
    · exact mem_biUnion.mpr ⟨t,mem_univ _,h⟩
    exact (hi (mem_full.mpr ⟨t,fun x hx =>
      (mem_insert.mp (ht hx)).resolve_left (fun e => h (e ▸ hx))⟩)).elim
  apply (card_le_card sub).trans
  simpa using card_biUnion_le_card_mul univ B h (fun t _ => (size t).le)

private lemma blocks (hn : m * h ≤ n) : ∃ B : Fin m → Finset (Fin n),
    Pairwise (fun s t => Disjoint (B s) (B t)) ∧ ∀ t, #(B t) = h := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m × Fin h) ≤ Fintype.card (Fin n) by simpa using hn)
  refine ⟨fun t => univ.image fun x => f (t,x), ?_, ?_⟩
  · intro s t e
    apply Finset.disjoint_left.mpr
    intro a hs ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,hy⟩ := mem_image.mp ht
    exact e (congrArg Prod.fst (f.injective hy.symm))
  intro t
  rw [card_image_of_injective _ (fun x y e => congrArg Prod.snd (f.injective e))]
  simp

private lemma single (i : Finset (Fin n)) :
    #(near (fun t : Fin n => {t}) i) = n - #i := by
  have eq : near (fun t : Fin n => {t}) i = univ \ i := by
    ext t
    by_cases e : t ∈ i
    · have he : ({t} : Finset (Fin n)) \ i = ∅ := sdiff_eq_empty_iff_subset.mpr (by simp [e])
      simp [near,he,e]
    have he : ({t} : Finset (Fin n)) \ i = {t} := by ext a; simp; grind
    simp [near,he,e]
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

private lemma params (Q K : ℕ) (_hq : 0 < Q) (hk : 0 < K) :
    ∃ m h : ℕ, Q*m ≤ 2^h ∧ Q*K*2^h ≤ m*h := by
  let h := Q*K*2^Q
  let m := 2^(h-Q)
  have hq' : Q ≤ h := by
    unfold h
    exact (Nat.le_mul_of_pos_right Q hk).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have eq : 2^Q*m = 2^h := by unfold m; rw [← pow_add,Nat.add_sub_of_le hq']
  refine ⟨m,h,(Nat.mul_le_mul_right m Q.lt_two_pow_self.le).trans_eq eq,?_⟩
  rw [← eq]
  unfold h
  exact le_of_eq (by ring)

private lemma threshold (Q M k L u v : ℕ)
    (hn : 4 * Q * (M + 1) ≤ n) (hn' : 0 < n)
    (hl : n < 2 * Q * (L + 1)) (hu : L ≤ u) (hv : v ≤ M)
    (hv' : 4 * Q * k + 1 ≤ v) :
    (k-1)*n < v * (u-v) := by
  have h : n ≤ 4*Q*(u-v) := by
    have aux : L ≤ (u-v)+M := by omega
    linarith only [hn,hl,Nat.mul_le_mul_left (2*Q) aux]
  have hp : 0 < u-v := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at h
    omega
  calc
    _ ≤ k*n := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ ≤ k*(4*Q*(u-v)) := Nat.mul_le_mul_left _ h
    _ = 4*Q*k*(u-v) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hv' hp

theorem exists_guard (k P : ℕ) (hP : 0 < P) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Finset (Finset (Fin n)),
      (∀ i ∈ G, ∀ j, i ⊆ j → j ∈ G) ∧
      P * (univ.filter fun i : Finset (Fin n) =>
        i ∈ G ∨ c G i * (n - i.card - c G i) ≤ (k - 1)*n).card ≤ 2^n := by
  let Q := 3*P
  let K := 4*Q*k+1
  have hq : 0 < Q := by unfold Q; positivity
  have hk : 0 < K := Nat.succ_pos _
  obtain ⟨m,h,hm,hspace⟩ := params Q K hq hk
  filter_upwards [eventually_ge_atTop (4*Q*(m*h+1) + m*h + h + 1)] with n hn
  obtain ⟨B,dis,size⟩ := blocks (show m*h ≤ n by omega)
  let L := n/(2*Q)
  let S : Fin n → Finset (Fin n) := fun t => {t}
  have hx : n < 2*Q*(L+1) := Nat.lt_mul_div_succ n (by positivity)
  have hl : 0 < L := by
    apply Nat.div_pos _ (by positivity)
    nlinarith only [hn,Nat.zero_le (Q*(m*h)),Nat.zero_le (m*h),Nat.zero_le h, hq]
  have a := sparse B size Q hm (by omega)
  have b := few B dis size K Q hk hspace
  have d : Q * #(low S L) ≤ 2^n := by
    apply few S (h := 1) (by intro s t e; simp [S,e]) (by simp [S]) L Q hl
    have le : L*(2*Q) ≤ n := Nat.div_mul_le_self n _
    linarith only [le]
  refine ⟨full B,?_,?_⟩
  · intro i hi j hij
    obtain ⟨t,ht⟩ := mem_full.mp hi
    exact mem_full.mpr ⟨t,ht.trans hij⟩
  have sub : (univ.filter fun i : Finset (Fin n) =>
      i ∈ full B ∨ c (full B) i * (n - i.card - c (full B) i) ≤ (k - 1)*n) ⊆
      full B ∪ low B K ∪ low S L := by
    intro i hi
    by_contra he
    simp only [mem_union, low, mem_filter, mem_univ, true_and, not_or, not_lt] at he
    obtain ⟨⟨ng,good⟩,tail⟩ := he
    have hu : L ≤ n - #i := tail.trans_eq (single i)
    obtain ⟨h1,h2⟩ := bounds B dis size i ng
    exact (threshold (n := n) Q (m*h) k L (n - #i) _ (by omega) (by omega) hx hu h2
      (good.trans h1)).not_ge (((mem_filter.mp hi).2).resolve_left ng)
  have le := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  unfold Q at a b d
  linarith only [Nat.mul_le_mul_left P le,a,b,d]
end Parity.Blocks

namespace Parity
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev F := ZMod 2
private lemma bit (x : F) (h : x ≠ 0) : x = 1 := by
  exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) x h

private lemma information (C : Submodule F (ι → F)) (v : ι → F)
    (hm : ∀ c ∈ C, #{i | v i ≠ 0} ≤ #{i | (v+c) i ≠ 0}) :
    ∃ S : Finset ι, (∀ i ∈ S, v i = 0) ∧ Module.finrank F C ≤ #S ∧
      ∃ b : ι → ι → F, (∀ j, b j ∈ C) ∧
        (∀ j ∈ S, ∀ i ∈ S, b j i = if i = j then 1 else 0) ∧
        (∀ c ∈ C, ∀ i, c i = ∑ j ∈ S, c j * b j i) := by
  classical
  let Z := univ.filter (fun i => v i = 0)
  let good (s : Finset ι) := ∀ c ∈ C, (∀ i ∈ s, c i = 0) → c = 0
  have hz : good Z := by
    intro c hc h
    have sub : (univ.filter fun i => (v+c) i ≠ 0) ⊆ (univ.filter fun i => v i ≠ 0) := by
      simp only [Finset.subset_iff, mem_filter, mem_univ, true_and, Pi.add_apply]
      intro i hi e
      exact hi (by rw [e, h i (by simp [Z, e]), add_zero])
    have eq := eq_of_subset_of_card_le sub (hm c hc)
    ext i
    by_contra e
    by_cases hv : v i = 0
    · exact e (h i (by simp [Z, hv]))
    have hi : i ∈ univ.filter (fun i => (v+c) i ≠ 0) := by rw [eq]; simp [hv]
    exact (mem_filter.mp hi).2 (by rw [Pi.add_apply, bit _ hv, bit _ e]; decide)
  obtain ⟨S, hS, hmin⟩ := exists_min_image (Z.powerset.filter good) card
    ⟨Z, by simp [hz]⟩
  obtain ⟨hs, hg⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hs
  refine ⟨S, fun i hi => (mem_filter.mp (sub hi)).2, ?_, ?_⟩
  · let f : C →ₗ[F] (↥S → F) :=
      { toFun := fun c i => c.val i.val
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective f := by
      intro c d e
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact hg _ (C.sub_mem c.property d.property) fun i hi =>
        sub_eq_zero.mpr (congrFun e ⟨i,hi⟩)
    simpa using f.finrank_le_finrank_of_injective inj
  have lift : ∀ j, ∃ b ∈ C, j ∈ S → ∀ i ∈ S, b i = if i = j then 1 else 0 := by
    intro j
    by_cases hj : j ∈ S
    · have bad : ¬ good (S.erase j) := by
        intro h
        exact (card_erase_lt_of_mem hj).not_ge (hmin _ (mem_filter.mpr
          ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩))
      unfold good at bad
      push Not at bad
      obtain ⟨b, hb, he, hn⟩ := bad
      refine ⟨b, hb, fun _ i hi => ?_⟩
      split
      · next e =>
          subst i
          exact bit _ fun h => hn (hg b hb fun l hl => by
            by_cases el : l = j
            · rwa [el]
            exact he l (mem_erase.mpr ⟨el,hl⟩))
      · next e => exact he i (mem_erase.mpr ⟨e,hi⟩)
    exact ⟨0, C.zero_mem, by simp [hj]⟩
  choose b hb he using lift
  refine ⟨b, hb, he, fun c hc i => ?_⟩
  have e : c = ∑ j ∈ S, c j • b j := by
    apply sub_eq_zero.mp
    apply hg _ (C.sub_mem hc (C.sum_mem fun j _ => C.smul_mem _ (hb j)))
    intro l hl
    rw [Pi.sub_apply, sub_eq_zero, Finset.sum_apply, sum_eq_single_of_mem l hl]
    · simp [he l hl l hl]
    intro j hj hn
    simp [he j hj l hl, Ne.symm hn]
  exact (congrFun e i).trans (by simp [Finset.sum_apply])

omit [DecidableEq ι] in
private lemma average (C : Submodule F (ι → F)) (v : ι → F)
    (hm : ∀ c ∈ C, #{i | v i ≠ 0} ≤ #{i | (v+c) i ≠ 0})
    (S P H : Finset ι) (hS : ∀ i ∈ S, v i = 0) (hp : P ⊆ S)
    (hh : ∀ i ∈ H, v i ≠ 0)
    (hit : ∀ i, i ∈ H ∨ i ∈ P → ∃ c ∈ C, c i ≠ 0 ∧ ∀ j ∈ S, j ∉ P → c j = 0) :
    2 * #{i | v i ≠ 0} + 2 * #S + #H ≤ 2 * Fintype.card ι + #P := by
  classical
  let D : Submodule F (ι → F) :=
    { carrier := {c | c ∈ C ∧ ∀ j ∈ S, j ∉ P → c j = 0}
      add_mem' := fun {x y} hx hy => ⟨C.add_mem hx.1 hy.1, fun j hj e => by
        simp [hx.2 j hj e, hy.2 j hj e]⟩
      zero_mem' := ⟨C.zero_mem, by simp⟩
      smul_mem' := fun a x hx => ⟨C.smul_mem _ hx.1, fun j hj e => by simp [hx.2 j hj e]⟩ }
  let w (i : ι) (d : D) : ℕ := if (v+d.val) i ≠ 0 then 1 else 0
  let m := Fintype.card D
  have bal (i : ι) (hi : i ∈ H ∨ i ∈ P) : 2 * ∑ d : D, w i d = m := by
    obtain ⟨c,hc,e,hz⟩ := hit i hi
    let f := Equiv.addRight (⟨c,hc,hz⟩ : D)
    rw [two_mul]
    have h : ∀ d, w i (f d) + w i d = 1 := by
      intro d
      change (if v i + (d.val i + c i) ≠ 0 then 1 else 0) + w i d = 1
      simp only [w, Pi.add_apply, ← add_assoc, bit _ e]
      exact (show ∀ a : F, (if a+1 ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) = (1 : ℕ) by
        decide) _
    have hs := sum_congr (s₁ := univ) rfl (fun d _ => h d)
    simpa [sum_add_distrib, Equiv.sum_comp, m] using hs
  have pt (i : ι) :
      2 * (∑ d : D, w i d) + 2*m*(if i ∈ S then 1 else 0) + m*(if i ∈ H then 1 else 0)
      ≤ 2*m + m*(if i ∈ P then 1 else 0) := by
    by_cases hi : i ∈ H
    · have ns : i ∉ S := fun e => hh i hi (hS i e)
      rw [bal i (.inl hi)]
      simp [hi, ns]; omega
    by_cases pi : i ∈ P
    · rw [bal i (.inr pi)]
      simp [hi, pi, hp pi]; omega
    by_cases si : i ∈ S
    · have z (d : D) : w i d = 0 := by simp [w, hS i si, d.property.2 i si pi]
      simp [z, si, pi, hi]
    have le : ∑ d : D, w i d ≤ m := by
      simpa [m] using sum_le_sum (s := univ) (fun d _ => show w i d ≤ 1 by unfold w; split <;> simp)
    simp [hi, pi, si]; omega
  have lo : m * #{i | v i ≠ 0} ≤ ∑ i, ∑ d : D, w i d := by
    rw [sum_comm]
    simp only [w, sum_boole, Nat.cast_id]
    simpa [m] using sum_le_sum (s := univ) (fun d _ => hm (d : D).val d.property.1)
  have hi := sum_le_sum (s := univ) (fun i _ => pt i)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, smul_eq_mul] at hi
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m from Fintype.card_pos)
  linarith

omit [Fintype ι] in
private lemma greedy (S T : Finset ι) (b : ι → ι → F) :
    ∃ P H : Finset ι, P ⊆ S ∧ H ⊆ T ∧ 2 * #P ≤ #H ∧
      (∀ i ∈ H, ∃ j ∈ P, b j i ≠ 0) ∧
      (∀ i ∈ T \ H, ∀ l ∈ T \ H, ∀ j ∈ S, b j i ≠ 0 → b j l ≠ 0 → i = l) := by
  classical
  let R (P : Finset ι) := T.filter fun i => ∃ j ∈ P, b j i ≠ 0
  obtain ⟨P, hp, hmax⟩ := exists_max_image (S.powerset.filter fun P => 2 * #P ≤ #(R P))
    card ⟨∅, by simp⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hp
  have sub := mem_powerset.mp hs
  refine ⟨P,R P,sub,filter_subset _ _,hc,fun i hi => (mem_filter.mp hi).2,?_⟩
  intro i hi l hl j hj ei el
  obtain ⟨it,ih⟩ := mem_sdiff.mp hi
  obtain ⟨lt,lh⟩ := mem_sdiff.mp hl
  by_contra ne
  have jp : j ∉ P := fun h => ih (mem_filter.mpr ⟨it,j,h,ei⟩)
  have le : insert i (insert l (R P)) ⊆ R (insert j P) := by
    apply insert_subset (mem_filter.mpr ⟨it,j,mem_insert_self ..,ei⟩)
    apply insert_subset (mem_filter.mpr ⟨lt,j,mem_insert_self ..,el⟩)
    intro x hx
    obtain ⟨xt,y,hy,ey⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xt,y,mem_insert_of_mem hy,ey⟩
  have hle := card_le_card le
  rw [card_insert_of_notMem (by simp [ne,ih]),card_insert_of_notMem lh] at hle
  have ha := hmax (insert j P) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hj sub), by rw [card_insert_of_notMem jp]; omega⟩)
  rw [card_insert_of_notMem jp] at ha
  omega

omit [DecidableEq ι] in
theorem covering (C : Submodule (ZMod 2) (ι → ZMod 2)) (a : ι → ZMod 2)
    (k : ℕ) (_hk : 0 < k)
    (hd : ∀ s : Finset ι, s.Nonempty → (∀ c ∈ C, ∑ i ∈ s, c i = 0) → k ≤ s.card) :
    ∃ c ∈ C, 5*k*((Finset.univ.filter fun i => (a+c) i ≠ 0).card) ≤
      4*k*(Fintype.card ι - Module.finrank (ZMod 2) C) + Fintype.card ι := by
  classical
  obtain ⟨c, _, hc⟩ := exists_min_image (univ : Finset C)
    (fun d => #{i | (a+d.val) i ≠ 0}) univ_nonempty
  refine ⟨c.val, c.property, ?_⟩
  let v := a + c.val
  let T := univ.filter fun i => v i ≠ 0
  have hm : ∀ d ∈ C, #T ≤ #{i | (v+d) i ≠ 0} := by
    intro d h
    simpa only [T, v, add_assoc, Submodule.coe_add] using hc (c + ⟨d,h⟩) (mem_univ _)
  obtain ⟨S,hs,hr,b,hb,he,hexp⟩ := information C v hm
  obtain ⟨P,H,hp,ht,hcard,hh,hu⟩ := greedy S T b
  have hav : 2 * #T + 2 * #S + #H ≤ 2 * Fintype.card ι + #P := by
    apply average C v hm S P H hs hp (fun i hi => (mem_filter.mp (ht hi)).2)
    intro i hi
    have hit : ∃ j ∈ P, b j i ≠ 0 := by
      rcases hi with hi | hi
      · exact hh i hi
      exact ⟨i,hi,by simp [he i (hp hi) i (hp hi)]⟩
    obtain ⟨j,hj,e⟩ := hit
    exact ⟨b j,hb j,e,fun l hl hn => by
      simp [he j (hp hj) l hl, show l ≠ j from fun eq => hn (eq.symm ▸ hj)]⟩
  let R := T \ H
  have ns (i : ι) (hi : i ∈ R) : i ∉ S := fun h =>
    (mem_filter.mp (mem_sdiff.mp hi).1).2 (hs i h)
  let A (i : ι) := insert i (S.filter fun j => b j i ≠ 0)
  have large (i : ι) (hi : i ∈ R) : k ≤ #(A i) := by
    apply hd _ (insert_nonempty ..)
    intro d h
    rw [sum_insert (by simp [ns i hi]),sum_filter]
    have eq : (∑ j ∈ S, if b j i ≠ 0 then d j else 0) = d i := by
      refine Eq.trans ?_ (hexp d h i).symm
      apply sum_congr rfl
      intro j _
      by_cases e : b j i = 0
      · simp [e]
      simp [bit _ e]
    rw [eq]
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) (d i)
  have dis : (R : Set ι).PairwiseDisjoint A := by
    intro i hi l hl ne
    apply Finset.disjoint_left.mpr
    intro j hj ej
    simp only [A, mem_insert, mem_filter] at hj ej
    rcases hj with rfl | ⟨sj,ei⟩
    · exact ej.elim ne (fun e => ns _ hi e.1)
    rcases ej with rfl | ⟨_,el⟩
    · exact ns _ hl sj
    exact ne (hu i hi l hl j sj ei el)
  have bound : #R * k ≤ Fintype.card ι := by
    calc
      _ = ∑ _i ∈ R, k := by simp
      _ ≤ ∑ i ∈ R, #(A i) := sum_le_sum large
      _ = #(R.biUnion A) := (card_biUnion dis).symm
      _ ≤ _ := card_le_univ _
  change 5*k * #T ≤ 4*k*(Fintype.card ι - Module.finrank (ZMod 2) C) + Fintype.card ι
  have re : #R + #H = #T := card_sdiff_add_card_eq_card ht
  have aux : 5 * #T ≤ 4 * (Fintype.card ι - #S) + #R := by omega
  have le : Fintype.card ι - #S ≤ Fintype.card ι - Module.finrank (ZMod 2) C :=
    Nat.sub_le_sub_left hr _
  have aux := aux.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 le) _)
  linarith [Nat.mul_le_mul_left k aux]
end Parity

/- One step of the construction. -/
namespace Parity.Layers

open Finset Module
open Labels (Label readout rhs)
variable {n : ℕ}
abbrev Family (n : ℕ) := Finset (Site n)
abbrev Labelling (n : ℕ) := Site n → Label

def B (w : Labelling n) (r : ℕ) : Family n :=
  univ.filter fun i => i.card = r ∧ w i = 1

@[simp] lemma mem_B {w : Labelling n} {r : ℕ} {i : Site n} :
    i ∈ B w r ↔ i.card = r ∧ w i = 1 := by simp [B]

def column (R : Family n) (j : Site n) (i : R) : Bit :=
  if i.val ⊂ j then 1 else 0

noncomputable def boundaryRank (R V : Family n) : ℕ :=
  finrank Bit (Submodule.span Bit (column R '' (V : Set (Site n))))

noncomputable def deficit (w : Labelling n) (r : ℕ) : ℕ :=
  (B w r).card - boundaryRank (B w r) (B w (r+1))

def failed (G : Family n) (w : Labelling n) (x : Word n) (r : ℕ) : Family n :=
  (B w r).filter fun i => i ∉ G ∧ D n x i ≠ 0

def slice (S : Family n) (r : ℕ) := S.filter fun i => i.card = r

def bad (G : Family n) (k : ℕ) : Family n :=
  univ.filter fun i : Site n =>
    i ∈ G ∨ Guard.c G i * (n - i.card - Guard.c G i) ≤ (k-1)*n

def Up (G : Family n) := ∀ i ∈ G, ∀ j, i ⊆ j → j ∈ G

def freeAt (G : Family n) (w : Labelling n) (x : Word n) (r : ℕ) (j : Site n) : Prop :=
  j ∈ B w (r+1) ∧ j ∉ G ∧ D n x j = 0

def freeChange (G : Family n) (w : Labelling n) (x : Word n) (r : ℕ) (u : Word n) : Prop :=
  (∀ i, i ∈ G ∨ r < i.card → D n u i = 0) ∧
  ∀ i, i ∉ G → ¬ freeAt G w x r i → u i = 0

def changes (G : Family n) (w : Labelling n) (x : Word n) (r k : ℕ) :
    Submodule Bit (B w r → Bit) where
  carrier := {v | ∃ u, freeChange G w x r u ∧
    ∀ i : B w r, i.val ∉ bad G k → v i = D n u i}
  zero_mem' := by
    refine ⟨0, ⟨fun _ _ => ?_, fun _ _ _ => rfl⟩, fun _ _ => ?_⟩ <;> simp
  add_mem' := by
    rintro v v' ⟨u, hu, hv⟩ ⟨u', hu', hv'⟩
    refine ⟨u + u', ⟨fun i hi => ?_, fun i hi hf => ?_⟩, fun i hi => ?_⟩
    · simp [hu.1 i hi, hu'.1 i hi]
    · simp [hu.2 i hi hf, hu'.2 i hi hf]
    · simp [hv i hi, hv' i hi]
  smul_mem' := by
    rintro a v ⟨u, hu, hv⟩
    refine ⟨a • u, ⟨fun i hi => ?_, fun i hi hf => ?_⟩, fun i hi => ?_⟩
    · simp [hu.1 i hi]
    · simp [hu.2 i hi hf]
    · simp [hv i hi]

def single (j : Site n) (i : Site n) : Bit := if i = j then 1 else 0

lemma D_single (i j : Site n) : D n (single j) i = if i ⊂ j then 1 else 0 := by
  simp [D_apply, single]

lemma free_column {G : Family n} (up : Up G) {w : Labelling n} {x : Word n} {r : ℕ}
    {j : Site n} (hj : freeAt G w x r j) (k : ℕ) :
    column (B w r) j ∈ changes G w x r k := by
  refine ⟨single j, ⟨fun i hi => ?_, fun i _ hf => ?_⟩, fun i _ => (D_single i.val j).symm⟩
  · rw [D_single, ite_eq_right]
    intro hs
    rcases hi with h | h
    · exact hj.2.1 (up i h j hs.1)
    · have hc := card_lt_card hs
      have he := (mem_B.mp hj.1).1
      omega
  · simp [single, show i ≠ j from fun h => hf (h.symm ▸ hj)]

lemma codim {G : Family n} (up : Up G) (w : Labelling n) (x : Word n) (r k : ℕ) :
    Fintype.card (B w r) - finrank Bit (changes G w x r k) ≤
      deficit w r + (slice G (r+1)).card + (failed G w x (r+1)).card := by
  classical
  let U := slice G (r+1) ∪ failed G w x (r+1)
  let M := changes G w x r k
  let V := (U.image (column (B w r)))
  let L := Submodule.span Bit (V : Set (B w r → Bit))
  have hL : finrank Bit L ≤ (slice G (r+1)).card + (failed G w x (r+1)).card := by
    exact (finrank_span_finset_le_card V).trans
      (card_image_le.trans (card_union_le _ _))
  have hle : Submodule.span Bit (column (B w r) '' (B w (r+1) : Set (Site n))) ≤ M ⊔ L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j ∈ B w (r+1) := hj
    by_cases hf : freeAt G w x r j
    · exact (show M ≤ M ⊔ L from le_sup_left) (free_column up hf k)
    apply (show L ≤ M ⊔ L from le_sup_right)
    apply Submodule.subset_span
    apply mem_image.mpr
    refine ⟨j, mem_union.mpr ?_, rfl⟩
    by_cases hg : j ∈ G
    · exact Or.inl (mem_filter.mpr ⟨hg, (mem_B.mp hj').1⟩)
    · exact Or.inr (mem_filter.mpr ⟨hj', hg, fun h => hf ⟨hj', hg, h⟩⟩)
  have h : boundaryRank (B w r) (B w (r+1)) ≤
      finrank Bit M + finrank Bit L :=
    (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank M L)
  rw [Fintype.card_coe]
  unfold deficit
  change (B w r).card - finrank Bit M ≤ _
  omega

def guardMove (G : Family n) (j : Site n) (i : Site n) : Bit :=
  if i ∈ G ∧ i ⊂ j then 1 else 0

lemma D_guardMove (G : Family n) (j i : Site n) :
    D n (guardMove G j) i = Guard.W G i j := by
  have h : (univ.filter fun u => i ⊂ u).filter (fun u => u ∈ G ∧ u ⊂ j) =
      G.filter (fun u => i ⊂ u ∧ u ⊂ j) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, and_left_comm]
  simp only [D_apply, guardMove, ← sum_filter, h, Guard.W]

lemma guard_zero {G : Family n} (up : Up G) {i : Site n} (hi : i ∈ G) (j : Site n) :
    Guard.W G i j = 0 := by
  have he : (G.filter fun u => i ⊂ u ∧ u ⊂ j) = Ioo i j := by
    ext u
    rw [mem_filter, mem_Ioo]
    exact ⟨fun h => h.2, fun h => ⟨up _ hi _ h.1.le, h⟩⟩
  unfold Guard.W
  rw [he, sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even]
  by_cases hij : i < j
  · rw [card_Ioo_finset hij.le]
    have h := Even.pow_of_ne_zero (by decide : Even (2 : ℕ))
      (Nat.sub_ne_zero_of_lt (card_lt_card hij))
    rw [Nat.even_iff] at h ⊢
    omega
  · rw [Ioo_eq_empty hij, card_empty]
    exact Even.zero

lemma guard_column {G : Family n} (up : Up G) (w : Labelling n) (x : Word n) (r k : ℕ)
    (j : Site n) (hj : j.card = r + 2) :
    (fun i : B w r => Guard.W G i.val j) ∈ changes G w x r k := by
  refine ⟨guardMove G j, ⟨fun i hi => ?_, fun i hi _ => ?_⟩,
    fun i _ => (D_guardMove G j i.val).symm⟩
  · rw [D_guardMove]
    rcases hi with h | h
    · exact guard_zero up h j
    · apply sum_eq_zero
      intro u hu
      have h1 := card_lt_card (mem_filter.mp hu).2.1
      have h2 := card_lt_card (mem_filter.mp hu).2.2
      omega
  · simp [guardMove, hi]

lemma changes_distance {G : Family n} (up : Up G) (w : Labelling n) (x : Word n)
    (r k : ℕ) (s : Finset (B w r)) (hne : s.Nonempty)
    (hz : ∀ v ∈ changes G w x r k, ∑ i ∈ s, v i = 0) : k ≤ s.card := by
  have hgood (i : B w r) (hi : i ∈ s) : i.val ∉ bad G k := by
    intro hbad
    let v : B w r → Bit := fun u => if u = i then 1 else 0
    have hv : v ∈ changes G w x r k := by
      refine ⟨0, ⟨fun _ _ => ?_, fun _ _ _ => rfl⟩, ?_⟩
      · simp
      · intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [v, hn]
    simpa [v, hi] using hz v hv
  let e : B w r ↪ Site n := ⟨Subtype.val, Subtype.val_injective⟩
  have h : k ≤ (s.map e).card := by
    apply Guard.distance G (s.map e) r k up hne.map
    · intro i hi
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact (mem_B.mp j.property).1
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact lt_of_not_ge fun hle => hgood j hj
        (mem_filter.mpr ⟨mem_univ _, Or.inr hle⟩)
    · intro j _ hj
      rw [sum_map]
      exact hz _ (guard_column up w x r k j hj)
  simpa using h

lemma choose_change {G : Family n} (up : Up G) (w : Labelling n) (x : Word n)
    (r k : ℕ) (hk : 0 < k) :
    ∃ u, freeChange G w x r u ∧
      5*k*(failed G w (x+u) r).card ≤
        4*k*(deficit w r + (slice G (r+1)).card + (failed G w x (r+1)).card) +
        (B w r).card + 5*k*(slice (bad G k) r).card := by
  let a : B w r → Bit := fun i => D n x i
  obtain ⟨v, hv, hbound⟩ := covering (changes G w x r k) a k hk
    (changes_distance up w x r k)
  obtain ⟨u, hu, hv⟩ := hv
  refine ⟨u, hu, ?_⟩
  let E := univ.filter fun i : B w r => (a+v) i ≠ 0
  have hsub : failed G w (x+u) r ⊆ E.image Subtype.val ∪ slice (bad G k) r := by
    intro i hi
    obtain ⟨hw, _, hne⟩ := mem_filter.mp hi
    apply mem_union.mpr
    by_cases he : i ∈ bad G k
    · exact Or.inr (mem_filter.mpr ⟨he, (mem_B.mp hw).1⟩)
    left
    refine mem_image.mpr ⟨⟨i, hw⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [Pi.add_apply, hv ⟨i, hw⟩ he]
    rw [map_add, Pi.add_apply] at hne
    exact hne
  have he : (failed G w (x+u) r).card ≤ E.card + (slice (bad G k) r).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  refine (Nat.mul_le_mul_left (5*k) he).trans ?_
  rw [Nat.mul_add]
  refine Nat.add_le_add_right (hbound.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (codim up w x r k)) ?_)) _
  exact le_of_eq (Fintype.card_coe _)

def progress (G : Family n) (w : Labelling n) (r : ℕ) (x : Word n) : Prop :=
  (∀ i ∈ G, D n x i = 0) ∧
  ∀ i, i ∉ G → r ≤ i.card →
    (x i = 0 ∨ D n x i = 0) ∧
      (w i ≠ 1 → readout (x i) (D n x i) (w i) = rhs (w i))

lemma progress_change {G : Family n} {w : Labelling n} {r : ℕ} {x u : Word n}
    (hp : progress G w (r + 1) x) (hu : freeChange G w x r u) :
    progress G w (r+1) (x+u) := by
  constructor
  · intro i hi
    simp [hp.1 i hi, hu.1 i (Or.inl hi)]
  intro i hi hr
  rw [map_add, Pi.add_apply, Pi.add_apply, hu.1 i (Or.inr hr), add_zero]
  by_cases hf : freeAt G w x r i
  · exact ⟨Or.inr hf.2.2, fun h => (h (mem_B.mp hf.1).2).elim⟩
  · rw [hu.2 i hi hf, add_zero]
    exact hp.2 i hi hr

def setLayer (G : Family n) (w : Labelling n) (r : ℕ) (x : Word n) (i : Site n) : Bit :=
  if i ∈ G ∨ i.card ≠ r then x i else if w i = 2 then 1 - D n x i else 0

lemma D_setLayer {G : Family n} (up : Up G) (w : Labelling n) (r : ℕ) (x : Word n)
    (i : Site n) (hi : i ∈ G ∨ r ≤ i.card) :
    D n (setLayer G w r x) i = D n x i := by
  rw [D_apply, D_apply]
  refine sum_congr rfl fun j hj => ?_
  have hs := (mem_filter.mp hj).2
  apply ite_eq_left
  exact hi.imp (fun h => up i h j hs.1)
    (fun h => (h.trans_lt (card_lt_card hs)).ne')

lemma progress_setLayer {G : Family n} (up : Up G) {w : Labelling n} {r : ℕ} {x : Word n}
    (hp : progress G w (r + 1) x) : progress G w r (setLayer G w r x) := by
  constructor
  · intro i hi
    exact (D_setLayer up w r x i (Or.inl hi)).trans (hp.1 i hi)
  intro i hi hr
  rw [D_setLayer up w r x i (Or.inr hr)]
  rcases hr.eq_or_lt with he | h
  · rw [setLayer, ite_eq_right (not_or.mpr ⟨hi, not_not.mpr he.symm⟩)]
    have loc : ∀ (l : Label) (b : Bit),
        ((if l = 2 then 1-b else 0) = 0 ∨ b = 0) ∧
        (l ≠ 1 → readout (if l = 2 then 1-b else 0) b l = rhs l) := by decide
    exact loc _ _
  · rw [setLayer, ite_eq_left (Or.inr h.ne')]
    exact hp.2 i hi h

lemma failed_agree {G : Family n} {w : Labelling n} {s : ℕ} {x x' : Word n}
    (h : ∀ i : Site n, i.card = s → D n x i = D n x' i) :
    failed G w x s = failed G w x' s := by
  apply filter_congr
  intro i hi
  rw [h i (mem_B.mp hi).1]

noncomputable def cost (G : Family n) (w : Labelling n) (k r : ℕ) : ℕ :=
  4*k*(deficit w r + (slice G (r+1)).card) +
  (B w r).card + 5*k*(slice (bad G k) r).card

lemma advance {G : Family n} (up : Up G) {w : Labelling n} {r : ℕ} {x : Word n}
    (hp : progress G w (r + 1) x) (k : ℕ) (hk : 0 < k) :
    ∃ z, progress G w r z ∧
    (∀ s, r < s → failed G w z s = failed G w x s) ∧
    5*k*(failed G w z r).card ≤ cost G w k r + 4*k*(failed G w x (r+1)).card := by
  obtain ⟨u,hu,hbound⟩ := choose_change up w x r k hk
  refine ⟨setLayer G w r (x+u), progress_setLayer up (progress_change hp hu), ?_, ?_⟩
  · intro s hs
    apply failed_agree
    intro i hi
    have hr : r < i.card := by omega
    rw [D_setLayer up w r (x+u) i (Or.inr hr.le), map_add, Pi.add_apply,
      hu.1 i (Or.inr hr), add_zero]
  · have he : failed G w (setLayer G w r (x+u)) r = failed G w (x+u) r :=
      failed_agree fun i hi => D_setLayer up w r (x+u) i (Or.inr hi.ge)
    rw [he]
    unfold cost
    rw [Nat.mul_add _ (deficit w r + _) _] at hbound
    omega

def errorSet (G : Family n) (w : Labelling n) (x : Word n) : Family n :=
  univ.filter fun i => i ∉ G ∧ w i = 1 ∧ D n x i ≠ 0

lemma slice_error (G : Family n) (w : Labelling n) (x : Word n) (r : ℕ) :
    failed G w x r = slice (errorSet G w x) r := by
  ext i
  simp only [failed, mem_filter, mem_B, slice, errorSet, mem_univ, true_and, and_left_comm,
    and_assoc]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩,
    fun h => ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩⟩

lemma slice_card_le (S : Family n) (T : Finset ℕ) :
    ∑ r ∈ T, (slice S r).card ≤ S.card := by
  unfold slice
  rw [sum_card_fiberwise_eq_card_filter S T (fun i => i.card)]
  exact card_filter_le _ _

lemma sum_failed (G : Family n) (w : Labelling n) (x : Word n) :
    ∑ r ∈ range (n+1), (failed G w x r).card = (errorSet G w x).card := by
  simp only [slice_error, slice]
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun i : Site n => i.card)]
  apply congrArg Finset.card
  exact filter_true_of_mem fun i _ => mem_range.mpr (Nat.lt_succ_of_le
    (by simpa using (card_le_univ i)))

lemma cost_sum (G : Family n) (w : Labelling n) (k : ℕ) :
    ∑ r ∈ range (n+1), cost G w k r ≤
    4*k*((∑ r ∈ range (n+1), deficit w r) + G.card) + 2^n +
      5*k*(bad G k).card := by
  have hB : ∑ r ∈ range (n+1), (B w r).card ≤ 2 ^ n := by
    have h := slice_card_le (univ : Family n) (range (n+1))
    rw [card_univ, site_card] at h
    apply le_trans _ h
    apply sum_le_sum
    intro r _
    apply card_le_card
    exact fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_B.mp hi).1⟩
  have hG : ∑ r ∈ range (n+1), (slice G (r+1)).card ≤ G.card := by
    have h := slice_card_le G (range (n+2))
    rw [sum_range_succ' (fun r => (slice G r).card) (n+1)] at h
    omega
  unfold cost
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hG _)) hB)
    (Nat.mul_le_mul_left _ (slice_card_le _ _))

lemma descend {G : Family n} (up : Up G) (w : Labelling n) (k : ℕ) (hk : 0 < k)
    (r : ℕ) (hr : r ≤ n + 1) :
    ∃ x, progress G w r x ∧
      k * (∑ s ∈ Ico r (n+1), (failed G w x s).card) + 4*k*(failed G w x r).card ≤
        ∑ s ∈ Ico r (n+1), cost G w k s := by
  induction hr using Nat.decreasingInduction with
  | self =>
    refine ⟨0, ⟨fun i _ => by simp, fun i _ hi => ?_⟩, ?_⟩
    · have h : i.card ≤ n := by simpa using (card_le_univ i)
      omega
    · simp [failed]
  | of_succ r hr ih =>
    obtain ⟨x,hp,hbound⟩ := ih
    obtain ⟨z,hz,hagree,hstep⟩ := advance up hp k hk
    refine ⟨z,hz,?_⟩
    rw [sum_eq_sum_Ico_succ_bot hr, sum_eq_sum_Ico_succ_bot hr (cost G w k)]
    have he : ∑ s ∈ Ico (r+1) (n+1), (failed G w z s).card =
        ∑ s ∈ Ico (r+1) (n+1), (failed G w x s).card := by
      apply sum_congr rfl
      intro s hs
      rw [hagree s (mem_Ico.mp hs).1]
    rw [he, Nat.mul_add]
    nlinarith only [hstep, hbound]

lemma missed {G : Family n} {w : Labelling n} {x : Word n} (hp : progress G w 0 x) :
    Labels.misses (D n) x w ≤ G.card + (errorSet G w x).card := by
  refine (card_le_card ?_).trans (card_union_le G (errorSet G w x))
  intro i hi
  by_cases h : i ∈ G
  · exact mem_union.mpr (Or.inl h)
  have he := (mem_filter.mp hi).2
  have hb : w i = 1 := by
    by_contra hne
    exact he ((hp.2 i h (Nat.zero_le _)).2 hne)
  refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h, hb, ?_⟩))
  intro hy
  exact he (by simp [hb, readout, rhs, hy])

lemma existsWord {G : Family n} (up : Up G) (w : Labelling n) (k : ℕ) (hk : 0 < k) :
    ∃ x : Word n, good x ∧
      k * Labels.misses (D n) x w ≤
        4*k*(∑ r ∈ range (n+1), deficit w r) + 2^n + 10*k*(bad G k).card := by
  obtain ⟨x,hp,hbound⟩ := descend up w k hk 0 (Nat.zero_le _)
  refine ⟨x, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ G
    · exact Or.inr (hp.1 i h)
    exact (hp.2 i h (Nat.zero_le _)).1
  · rw [Finset.range_eq_Ico]
    have ha := cost_sum G w k
    have hb := sum_failed G w x
    rw [Finset.range_eq_Ico] at ha hb
    rw [hb] at hbound
    have hG : G.card ≤ (bad G k).card := card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _, Or.inl hi⟩
    have hm := Nat.mul_le_mul_left k (missed hp)
    have hg := Nat.mul_le_mul_left k hG
    have hn := Nat.zero_le (4*k*(failed G w x 0).card)
    nlinarith only [hm, hg, hbound, ha, hn]

end Parity.Layers

/- From the expected boundary rank estimate to the lower asymptotic. -/
namespace Parity
open Finset Filter
open OMA.OddUpperCounts
open scoped BigOperators

lemma exp_expect_bound {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    Real.exp (𝔼 i, g i) ≤ 𝔼 i, Real.exp (g i) := by
  let m := 𝔼 i, g i
  have h : (𝔼 i, (g i - m + 1)) ≤ 𝔼 i, Real.exp (g i) / Real.exp m := by
    refine expect_le_expect fun i _ => ?_
    rw [← Real.exp_sub]
    exact Real.add_one_le_exp _
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, Fintype.expect_const,
    show (𝔼 i, g i) = m from rfl, sub_self, zero_add] at h
  have t := h
  simp only [div_eq_mul_inv, ← Finset.expect_mul] at t
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at t
  exact t

lemma log_lower_finite (n : ℕ) (pick : Layers.Labelling n → Word n)
    (hpick : ∀ w, good (pick w)) (β : ℝ) :
    (2:ℝ)^n * Real.log (3/2) ≤ Real.log ((OMA.OddUpperCounts.F n).card : ℝ) +
      β * (𝔼 w, (Labels.misses (D n) (pick w) w : ℝ)) + (2:ℝ)^n * Real.exp (-β)/2 := by
  let g := fun w => (Labels.misses (D n) (pick w) w : ℝ) * (-β)
  have hcard : Fintype.card (Layers.Labelling n) = 3 ^ (2^n : ℕ) := by
    simp [Layers.Labelling, Labels.Label]
  have hcount : (Labels.solutions (D n)).card = (OMA.OddUpperCounts.F n).card := by
    rw [count_words]
    rfl
  have h1 : (3:ℝ)^(2^n : ℕ) * Real.exp (𝔼 w, g w) ≤
      ((OMA.OddUpperCounts.F n).card : ℝ) * (2 + Real.exp (-β))^(2^n : ℕ) := by
    have h := mul_le_mul_of_nonneg_left (exp_expect_bound g)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Layers.Labelling n)))
    rw [Fintype.card_mul_expect, hcard] at h
    push_cast at h
    apply h.trans
    simp only [g, Real.exp_natCast_mul]
    have hw := Labels.weighted_bound (D n) (Real.exp (-β)) (Real.exp_pos _).le pick hpick
    rwa [hcount, site_card] at hw
  have hf : (0:ℝ) < (OMA.OddUpperCounts.F n).card := by exact_mod_cast count_pos n
  have hl := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  unfold g at hl
  rw [← Finset.expect_mul] at hl
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (2 + Real.exp (-β))/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  rw [Real.log_div (by norm_num) (by norm_num)]
  nlinarith only [hl, mul_le_mul_of_nonneg_left hlog (show 0 ≤ (2:ℝ)^n by positivity)]

namespace Layers

noncomputable def meanDeficit (n : ℕ) : ℝ :=
  𝔼 w : Labelling n, ((∑ r ∈ range (n+1), deficit w r : ℕ) : ℝ)

def RankEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, meanDeficit n ≤ ε * (2:ℝ)^n

theorem approximate (hR : RankEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ pick : Labelling n → Word n, (∀ w, good (pick w)) ∧
      (𝔼 w, (Labels.misses (D n) (pick w) w : ℝ)) ≤ ε * (2:ℝ)^n := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((22:ℝ) / ε)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  filter_upwards [Blocks.exists_guard k k hk0, hR (ε/8) (by positivity)] with n hg hdef
  obtain ⟨G, hup, hbad⟩ := hg
  change k * (bad G k).card ≤ 2^n at hbad
  choose pick hp hq using (fun w : Labelling n => existsWord (G := G) hup w k hk0)
  refine ⟨pick, hp, ?_⟩
  let m := fun w => (Labels.misses (D n) (pick w) w : ℝ)
  let d := fun w : Labelling n => ((∑ r ∈ range (n+1), deficit w r : ℕ) : ℝ)
  have hpoint (w : Labelling n) : (k:ℝ) * m w ≤ 4*k*d w + 11*(2:ℝ)^n := by
    have ht : k * Labels.misses (D n) (pick w) w ≤
        4*k*(∑ r ∈ range (n+1), deficit w r) + 11*2^n := by
      have h := hq w
      rw [mul_assoc 10 k] at h
      omega
    unfold m d
    exact_mod_cast ht
  have h := expect_le_expect (s := univ) (fun w _ => hpoint w)
  rw [← Finset.mul_expect, expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at h
  change (𝔼 w, d w) ≤ _ at hdef
  have he := (div_lt_iff₀ hε).mp hk
  change (𝔼 w, m w) ≤ _
  apply le_of_mul_le_mul_left _ hk'
  nlinarith only [h, mul_le_mul_of_nonneg_left hdef hk'.le,
    mul_le_mul_of_nonneg_right he.le (show 0 ≤ (2:ℝ)^n by positivity)]

theorem lower (hR : RankEstimate) (a : ℝ) (ha : a < Real.log (3 / 2)) :
    ∀ᶠ n : ℕ in atTop, a < Real.log ((OMA.OddUpperCounts.F n).card : ℝ) / (2:ℝ)^n := by
  let ε := Real.log (3/2) - a
  have hε : 0 < ε := sub_pos.mpr ha
  obtain ⟨β, hβ, hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε))).exists
  filter_upwards [approximate hR (ε/(2*β)) (by positivity)] with n hp
  obtain ⟨pick, hg, hm⟩ := hp
  have he := log_lower_finite n pick hg β
  have hβ' : β * (ε/(2*β)) = ε/2 := by field_simp
  have h := mul_le_mul_of_nonneg_left hm hβ.le
  rw [← mul_assoc, hβ'] at h
  have hh := mul_lt_mul_of_pos_left hsmall (show 0 < (2:ℝ)^n by positivity)
  rw [lt_div_iff₀ (by positivity)]
  unfold ε at h hh
  linarith only [he,h,hh]

end Layers
end Parity

namespace Parity.Pivot

open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev K := ZMod 2
variable (M : α → α → K)

def row (V : Finset α) (i : α) (j : V) := M i j.val

def space (R V : Finset α) := Submodule.span K (row M V '' (R : Set α))

def rank (R V : Finset α) := finrank K (space M R V)

def active (i : α) (R V : Finset α) : Prop :=
  row M V i ∉ space M (R.erase i) V

noncomputable instance decidableActive (i : α) (R V : Finset α) : Decidable (active M i R V) :=
  Classical.propDecidable _

def pivots (U R V : Finset α) : Finset α := by
  classical
  exact U.filter fun i => active M i R V

omit [Fintype α] in
@[simp] theorem mem_pivots {U R V : Finset α} {i : α} :
    i ∈ pivots M U R V ↔ i ∈ U ∧ active M i R V := by
  classical
  simp [pivots]

omit [Fintype α] [DecidableEq α] in
lemma subspace_mono {R T : Finset α} (h : R ⊆ T) (V : Finset α) :
    space M R V ≤ space M T V :=
  Submodule.span_mono (Set.image_mono (show (R : Set α) ⊆ T from h))

omit [Fintype α] [DecidableEq α] in
lemma rank_mono_left [Finite α] {R T : Finset α} (h : R ⊆ T) (V : Finset α) :
    rank M R V ≤ rank M T V := by
  cases nonempty_fintype α
  exact Submodule.finrank_mono (subspace_mono M h V)

omit [Fintype α] [DecidableEq α] in
lemma range_row (R V : Finset α) :
    Set.range (fun i : R => row M V i.val) = row M V '' (R : Set α) := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val, i.property, rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma rank_transpose [Finite α] (R V : Finset α) :
    rank M R V = rank (fun j i => M i j) V R := by
  cases nonempty_fintype α
  let A : Matrix R V K := Matrix.of (fun i j => M i.val j.val)
  have he : Set.range A.row = row M V '' (R : Set α) := range_row M R V
  have he' : Set.range A.col = row (fun j i => M i j) R '' (V : Set α) :=
    range_row (fun j i => M i j) V R
  have h := A.rank_eq_finrank_span_row.symm.trans A.finrank_span_range_col
  rw [he, he'] at h
  exact h

omit [Fintype α] [DecidableEq α] in
lemma rank_mono [Finite α] {R T V W : Finset α} (hr : R ⊆ T) (hv : V ⊆ W) :
    rank M R V ≤ rank M T W := by
  cases nonempty_fintype α
  apply (rank_mono_left M hr V).trans
  rw [rank_transpose M, rank_transpose M T W]
  exact rank_mono_left _ hv _

omit [Fintype α] [DecidableEq α] in
lemma rank_le (R V : Finset α) : rank M R V ≤ R.card := by
  classical
  have hl := finrank_span_finset_le_card (R.image (row M V)) (R := K)
  rw [coe_image] at hl
  exact hl.trans card_image_le

omit [Fintype α] in
lemma active_mono {R T V W : Finset α} {i : α} (hr : T ⊆ R) (hv : V ⊆ W)
    (ha : active M i R V) : active M i T W := by
  intro hi
  let f : (W → K) →ₗ[K] (V → K) :=
    { toFun := fun u j => u ⟨j.val,hv j.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : space M (T.erase i) W ≤ (space M (R.erase i) V).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have h := mem_erase.mp hj
    exact show row M V j ∈ space M (R.erase i) V from
      Submodule.subset_span ⟨j, mem_erase.mpr ⟨h.1, hr h.2⟩, rfl⟩
  exact ha (hf hi)

omit [Fintype α] in
lemma rank_lower [Finite α] (R V : Finset α) : (pivots M R R V).card ≤ rank M R V := by
  cases nonempty_fintype α
  let P := pivots M R R V
  have sub : P ⊆ R := fun _ hi => ((mem_pivots M).mp hi).1
  have h : LinearIndepOn K (row M V) (P : Set α) := by
    rw [linearIndepOn_iff_notMem_span]
    intro i hi hi'
    apply ((mem_pivots M).mp hi).2
    refine (Submodule.span_mono (Set.image_mono
      (show (P : Set α) \ {i} ⊆ (R.erase i : Finset α) from ?_))) hi'
    intro j hj
    exact mem_erase.mpr ⟨hj.2,sub hj.1⟩
  have he : rank M P V = P.card := by
    unfold rank space
    have hh : LinearIndependent K (fun i : P => row M V i.val) := h
    rw [← range_row, finrank_span_eq_card hh, Fintype.card_coe]
  exact he.ge.trans (rank_mono_left M sub V)

omit [Fintype α] in
lemma rank_upper [Finite α] (U R V : Finset α) :
    rank M U V ≤ R.card + (pivots M U R V).card := by
  classical
  cases nonempty_fintype α
  let P := pivots M U R V
  have hi : space M U V ≤ space M R V ⊔ space M P V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases ha : active M i R V
    · exact (show space M P V ≤ space M R V ⊔ space M P V from le_sup_right)
        (Submodule.subset_span ⟨i,(mem_pivots M).mpr ⟨hi,ha⟩,rfl⟩)
    · unfold active at ha
      exact (show space M R V ≤ space M R V ⊔ space M P V from le_sup_left)
        (subspace_mono M (erase_subset i R) V (not_not.mp ha))
  exact (Submodule.finrank_mono hi).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (rank_le M R V) (rank_le M P V)))

omit [Fintype α] in
lemma active_map (e : Equiv.Perm α) (he : ∀ x y, M (e x) (e y) = M x y)
    (R V : Finset α) (i : α) :
    active M (e i) (R.map e.toEmbedding) (V.map e.toEmbedding) ↔ active M i R V := by
  have h (σ : Equiv.Perm α) (hσ : ∀ x y, M (σ x) (σ y) = M x y)
      (T W : Finset α) (a : α) (ha : active M a T W) :
      active M (σ a) (T.map σ.toEmbedding) (W.map σ.toEmbedding) := by
    intro hdep
    let f : (W.map σ.toEmbedding → K) →ₗ[K] (W → K) :=
      { toFun := fun u j => u ⟨σ j.val,mem_map.mpr ⟨j.val,j.property,rfl⟩⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have heq (i : α) : f (row M (W.map σ.toEmbedding) (σ i)) = row M W i :=
      funext fun j => hσ i j.val
    have hs : space M ((T.map σ.toEmbedding).erase (σ a)) (W.map σ.toEmbedding) ≤
        (space M (T.erase a) W).comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      obtain ⟨hne,ht⟩ := mem_erase.mp hj
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ht
      have hn : b ≠ a := fun hba => hne (congrArg σ hba)
      change f (row M (W.map σ.toEmbedding) (σ b)) ∈ space M (T.erase a) W
      rw [heq]
      exact Submodule.subset_span ⟨b,mem_erase.mpr ⟨hn,hb⟩,rfl⟩
    apply ha
    rw [← heq a]
    exact hs hdep
  refine ⟨fun ha => ?_, h e he R V i⟩
  have hsym (x y : α) : M (e.symm x) (e.symm y) = M x y := by
    simpa using (he (e.symm x) (e.symm y)).symm
  have inv (s : Finset α) : (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
    ext a
    simp
  simpa [inv] using h e.symm hsym _ _ _ ha

end
end Parity.Pivot

/- Independent row pivots, sharp change, and rank. -/
namespace Parity.Pivot
open Finset ProductLaw
open scoped symmDiff
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable (M : α → α → K) (R V W : Finset α)

def bias (W : Finset α) (p q : ℝ) (i : α) : ℝ := if i ∈ W then p else q

def cols (V : Finset α) (frozen : Bool) (S : Finset α) :=
  if frozen then V else V ∩ S

def event (M : α → α → K) (R V : Finset α) (frozen : Bool) (i : α) (S : Finset α) :=
  active M i (R \ S) (cols V frozen S)

noncomputable instance decidableEvent (M : α → α → K) (R V : Finset α) (frozen : Bool) (i : α) :
    DecidablePred (event M R V frozen i) :=
  fun S => inferInstanceAs (Decidable (active M i (R \ S) (cols V frozen S)))

omit [Fintype α] in
lemma event_mono (f : Bool) (i : α) {S T : Finset α} (h : S ⊆ T) :
    event M R V f i S → event M R V f i T := by
  apply active_mono
  · exact Finset.sdiff_subset_sdiff_right R h
  · unfold cols
    split
    · exact Subset.rfl
    · exact inter_subset_inter (Subset.refl _) h

def Preserves (e : Equiv.Perm α) : Prop :=
  (∀ i j, M (e i) (e j) = M i j) ∧ R.map e.toEmbedding = R ∧
    V.map e.toEmbedding = V ∧ W.map e.toEmbedding = W

def Regular (N : ℕ) : Prop :=
  R ⊆ W ∧ Disjoint V W ∧
  (∀ i ∈ R, ∀ j ∈ R, ∃ e : Equiv.Perm α, e i = j ∧ Preserves M R V W e) ∧
  (∀ i ∈ R, ∀ j ∈ R ∪ V, j ≠ i → ∃ T : Finset α, N ≤ T.card ∧
    ∀ k ∈ T, ∃ e : Equiv.Perm α, e i = i ∧ e j = k ∧ Preserves M R V W e)

omit [Fintype α] in
lemma bias_preserved {e : Equiv.Perm α} (h : Preserves M R V W e) (p q : ℝ) (i : α) :
    bias W p q (e i) = bias W p q i := by
  have he : e i ∈ W ↔ i ∈ W := by
    have ht : e i ∈ W.map e.toEmbedding ↔ i ∈ W := mem_map' e.toEmbedding
    rwa [h.2.2.2] at ht
  simp only [bias, he]

omit [Fintype α] in
lemma event_preserved {e : Equiv.Perm α} (h : Preserves M R V W e)
    (f : Bool) (i : α) (S : Finset α) :
    event M R V f (e i) (S.map e.toEmbedding) ↔ event M R V f i S := by
  have hc : (cols V f S).map e.toEmbedding = cols V f (S.map e.toEmbedding) := by
    cases f <;> simp [cols, map_inter, h.2.2.1]
  have ha := active_map M e h.1 (R \ S) (cols V f S) i
  rwa [Finset.map_sdiff, h.2.1, hc] at ha

lemma weight_map (e : Equiv.Perm α) (p : α → ℝ) (hp : ∀ i, p (e i) = p i) (S : Finset α) :
    weight p (S.map e.toEmbedding) = weight p S := by
  unfold weight
  rw [← Equiv.prod_comp e (fun i => if i ∈ S.map e.toEmbedding then p i else 1-p i)]
  refine prod_congr rfl fun i _ => ?_
  have ht : e i ∈ S.map e.toEmbedding ↔ i ∈ S := mem_map' e.toEmbedding
  simp [hp i]

lemma prob_equal {N : ℕ} (reg : Regular M R V W N) (f : Bool) (p q : ℝ)
    {i j : α} (hi : i ∈ R) (hj : j ∈ R) :
    prob (bias W p q) (event M R V f i) = prob (bias W p q) (event M R V f j) := by
  obtain ⟨e,rfl,he⟩ := reg.2.2.1 i hi j hj
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  rw [Equiv.finsetCongr_apply, weight_map e _ (bias_preserved M R V W he p q)]
  simp only [event_preserved M R V W he]

omit [Fintype α] in
lemma event_no_input (f : Bool) (i j : α) (hj : j ∉ R ∪ V ∨ j = i) (hi : i ∈ R)
    (hd : Disjoint V R) (S : Finset α) :
    event M R V f i (insert j S) ↔ event M R V f i (S.erase j) := by
  have hr : j ∉ R ∨ j = i := hj.imp_left fun h hj' => h (mem_union_left _ hj')
  have hv : j ∉ V := by
    rcases hj with h | rfl
    · exact fun h' => h (mem_union_right _ h')
    · exact fun h' => disjoint_left.mp hd h' hi
  have hR : (R \ insert j S).erase i = (R \ S.erase j).erase i := by
    ext a
    by_cases h : a = j
    · subst a
      rcases hr with h | h <;> simp [h]
    · simp [h]
  have hV : V ∩ insert j S = V ∩ S.erase j := by
    ext a
    by_cases h : a = j <;> simp [h, hv]
  unfold event active cols
  rw [hR, hV]

def flip (W : Finset α) : Equiv.Perm (Finset α) where
  toFun S := W ∆ S
  invFun S := W ∆ S
  left_inv S := symmDiff_symmDiff_cancel_left W S
  right_inv S := symmDiff_symmDiff_cancel_left W S

lemma flip_weight (p q : ℝ) (S : Finset α) :
    weight (bias W (1-p) q) (flip W S) = weight (bias W p q) S := by
  unfold weight
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ W <;> by_cases t : i ∈ S <;>
    simp [flip, bias, mem_symmDiff, h, t]

lemma sum_pivots (f : Bool) (p q : ℝ) (hR : R ⊆ W) (hV : Disjoint V W) :
    ∑ S, weight (bias W p q) S * ((pivots M R (R ∩ S) (cols V f S)).card : ℝ) =
      ∑ i ∈ R, prob (bias W (1-p) q) (event M R V f i) := by
  have hc (S : Finset α) :
      ((pivots M R (R ∩ S) (cols V f S)).card : ℝ) =
        ∑ i ∈ R, if active M i (R ∩ S) (cols V f S) then 1 else 0 := by
    rw [sum_boole]
    rfl
  simp_rw [hc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  apply Fintype.sum_equiv (flip W)
  intro S
  have hr : R \ flip W S = R ∩ S := by
    ext a
    by_cases h : a ∈ R
    · simp [flip, mem_symmDiff, h, hR h]
    · simp [h]
  have hv : V ∩ flip W S = V ∩ S := by
    ext a
    by_cases h : a ∈ V
    · simp [flip, mem_symmDiff, h, disjoint_left.mp hV h]
    · simp [h]
  rw [flip_weight]
  simp only [event, hr, cols, hv]
  split_ifs <;> simp_all only [mul_one,mul_zero]

lemma expected_card (p q : ℝ) (hr : R ⊆ W) :
    ∑ S, weight (bias W p q) S * ((R ∩ S).card : ℝ) = p * R.card := by
  have hc (S : Finset α) : ((R ∩ S).card : ℝ) = ∑ i ∈ R, if i ∈ S then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter]
  simp_rw [hc, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ R, p := by
      apply sum_congr rfl
      intro i hi
      exact (prob_mem _ i).trans (ite_eq_left (hr hi))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

omit [Fintype α] in
lemma rank_loss [Finite α] (S : Finset α) (f : Bool) :
    (R ∩ S).card + (pivots M R (R ∩ S) (cols V f S)).card ≤
      R.card + rank M (R ∩ S) (cols V f S) := by
  cases nonempty_fintype α
  let P := pivots M R (R ∩ S) (cols V f S)
  have hu : (R ∩ S) ∪ P ⊆ R := by
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (mem_inter.mp h).1) (fun h => ((mem_pivots M).mp h).1)
  have he : (R ∩ S) ∩ P = pivots M (R ∩ S) (R ∩ S) (cols V f S) := by
    ext i
    simp only [P, mem_inter, mem_pivots, and_left_comm, and_assoc]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hh := card_union_add_card_inter (R ∩ S) P
  rw [he] at hh
  exact hh.ge.trans (Nat.add_le_add (card_le_card hu) (rank_lower M _ _))

def expected (M : α → α → K) (R V : Finset α) (f : Bool) (p : α → ℝ) :=
  ∑ s, weight p s * (rank M (R ∩ s) (cols V f s) : ℝ)

def full (M : α → α → K) (R V : Finset α) (f : Bool) (p : α → ℝ) :=
  ∑ s, weight p s * (rank M R (cols V f s) : ℝ)

omit [Fintype α] in
lemma bias_interior (p q : ℝ) (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (i : α) : 0 < bias W p q i ∧ bias W p q i < 1 := by
  unfold bias
  split <;> exact ⟨by assumption, by assumption⟩

lemma upper_pivots (f : Bool) (p q : ℝ) (hp : 0 < p) (hp' : p < 1) (hq : 0 < q)
    (hq' : q < 1) (hr : R ⊆ W) (hv : Disjoint V W) :
    full M R V f (bias W p q) ≤ p*R.card +
      ∑ i ∈ R, prob (bias W (1-p) q) (event M R V f i) := by
  have h := bias_interior W p q hp hp' hq hq'
  rw [← expected_card R W p q hr, ← sum_pivots M R V W f p q hr hv, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ (fun i => (h i).1) (fun i => (h i).2) _).le
  exact_mod_cast rank_upper M R (R ∩ s) (cols V f s)

lemma lower_pivots (f : Bool) (p q : ℝ) (hp : 0 < p) (hp' : p < 1) (hq : 0 < q)
    (hq' : q < 1) (hr : R ⊆ W) (hv : Disjoint V W) :
    p*R.card + (∑ i ∈ R, prob (bias W (1-p) q) (event M R V f i)) ≤
      R.card + expected M R V f (bias W p q) := by
  have h := bias_interior W p q hp hp' hq hq'
  have hR : (∑ s, weight (bias W p q) s * (R.card : ℝ)) = R.card := by
    rw [← sum_mul, weight_sum, one_mul]
  rw [← expected_card R W p q hr, ← sum_pivots M R V W f p q hr hv, ← sum_add_distrib]
  apply le_trans _ (le_of_eq (congrArg (fun a : ℝ => a + expected M R V f (bias W p q)) hR))
  unfold expected
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ (fun i => (h i).1) (fun i => (h i).2) _).le
  exact_mod_cast rank_loss M R V s f

theorem rank_step (kkl : KKL) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α]
      (M : α → α → K) (R V W : Finset α), Regular M R V W N →
      ∀ (f : Bool) (p q : ℝ), δ < p → p < 1 → 0 < q → q+δ < 1 →
      (p+δ)*R.card ≤ full M R V f (bias W p q) →
      (p-2*δ)*R.card ≤ expected M R V f (bias W (p-δ) (q+δ)) := by
  obtain ⟨N,hN⟩ := sharp kkl δ δ hδ hδ
  refine ⟨N,?_⟩
  intro α _ _ M R V W reg f p q hp hp' hq hq' hfull
  have hlo := upper_pivots M R V W f p q (hδ.trans hp) hp' hq (by linarith)
    reg.1 reg.2.1
  have hhi := lower_pivots M R V W f (p-δ) (q+δ) (by linarith) (by linarith)
    (by linarith) hq' reg.1 reg.2.1
  have hi (i : α) (hi : i ∈ R) :
      1-δ ≤ prob (bias W (1-(p-δ)) (q+δ)) (event M R V f i) := by
    have hsum : (∑ j ∈ R, prob (bias W (1-p) q) (event M R V f j)) =
        R.card * prob (bias W (1-p) q) (event M R V f i) := by
      calc
        _ = ∑ _j ∈ R, prob (bias W (1-p) q) (event M R V f i) :=
          sum_congr rfl fun _ hj => prob_equal M R V W reg f _ _ hj hi
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    rw [hsum] at hlo
    have he : bias W (1-(p-δ)) (q+δ) = fun j => bias W (1-p) q j + δ := by
      funext j
      unfold bias
      split <;> ring
    rw [he]
    apply hN (bias W (1-p) q) (event M R V f i) (fun {_ _} => event_mono M R V f i)
    · intro j
      unfold bias
      split <;> linarith
    · intro j
      unfold bias
      split <;> linarith
    · intro j
      by_cases hj : j ∉ R ∪ V ∨ j = i
      · exact Or.inl (event_no_input M R V f i j hj hi (reg.2.1.mono_right reg.1))
      push Not at hj
      obtain ⟨T,ht,hσ⟩ := reg.2.2.2 i hi j hj.1 hj.2
      refine Or.inr ⟨T,ht,?_⟩
      intro b hb
      obtain ⟨e,ei,ej,he'⟩ := hσ b hb
      refine ⟨e,ej,bias_preserved M R V W he' _ _,fun S => ?_⟩
      simpa only [ei] using event_preserved M R V W he' f i S
    · have hrc : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
      apply le_of_mul_le_mul_left _ hrc
      linarith only [hlo,hfull]
  have hs := sum_le_sum hi
  rw [sum_const, nsmul_eq_mul] at hs
  linarith only [hhi,hs]

end
end Parity.Pivot

/- Successive levels of the Boolean lattice. Requires RankStep, Symmetry. -/
namespace Parity.Incidence
open Finset Pivot
noncomputable section
variable {n : ℕ}

def level (n r : ℕ) : Finset (Finset (Fin n)) :=
  powersetCard r (univ : Finset (Fin n))

@[simp] lemma mem_level {i : Finset (Fin n)} {r : ℕ} :
    i ∈ level n r ↔ i.card = r := by simp [level]

@[simp] lemma level_size (n r : ℕ) : (level n r).card = n.choose r := by
  simp [level]

def inc (i j : Finset (Fin n)) : K := if i ⊂ j then 1 else 0

lemma map_level (e : Equiv.Perm (Fin n)) (r : ℕ) :
    (level n r).map e.finsetCongr.toEmbedding = level n r := by
  ext i
  rw [mem_map_equiv, mem_level, mem_level]
  change (i.map e.symm.toEmbedding).card = r ↔ i.card = r
  rw [card_map]

lemma map_compl_level (e : Equiv.Perm (Fin n)) (r : ℕ) :
    ((level n r)ᶜ).map e.finsetCongr.toEmbedding = (level n r)ᶜ := by
  ext i
  rw [mem_map_equiv, mem_compl, mem_compl, mem_level, mem_level]
  change ¬ (i.map e.symm.toEmbedding).card = r ↔ ¬ i.card = r
  rw [card_map]

lemma inc_map (e : Equiv.Perm (Fin n)) (i j : Finset (Fin n)) :
    inc (e.finsetCongr i) (e.finsetCongr j) = inc i j := by
  simp only [inc, Equiv.finsetCongr_apply, map_ssubset_map]

def Typical (N n r : ℕ) : Prop :=
  N+1 ≤ r ∧ r+N+2 ≤ n ∧ 2*r ≠ n ∧ 2*r+1 ≠ n ∧ 2*r+2 ≠ n

lemma regular_levels (M : Finset (Fin n) → Finset (Fin n) → K)
    (a b N : ℕ) (W : Finset (Finset (Fin n)))
    (hw : level n a ⊆ W) (hd : Disjoint (level n b) W)
    (hp : ∀ e : Equiv.Perm (Fin n), Preserves M (level n a) (level n b) W e.finsetCongr)
    (ha : N+1 ≤ a) (ha' : a+N+1 ≤ n) (hb : 0 < b) (hb' : b < n)
    (hc : a+a ≠ n) (hc' : a+b ≠ n) :
    Regular M (level n a) (level n b) W N := by
  refine ⟨hw, hd, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨e,he⟩ := Symmetry.transitive i j ((mem_level.mp hi).trans (mem_level.mp hj).symm)
    exact ⟨e.finsetCongr,he,hp e⟩
  · intro i hi j hj hne
    have hi' := mem_level.mp hi
    have hj' : j.card = a ∨ j.card = b := by simpa using hj
    have h0 : j ≠ ∅ := by intro h; rw [h,card_empty] at hj'; omega
    have h1 : j ≠ univ := by intro h; rw [h,card_univ,Fintype.card_fin] at hj'; omega
    have h2 : j ≠ iᶜ := by
      intro h
      rw [h,card_compl,Fintype.card_fin,hi'] at hj'
      omega
    obtain ⟨U,hU,hs⟩ := Symmetry.orbit_lower_bound i j h0 h1 hne h2
    refine ⟨U,by omega,?_⟩
    intro t ht
    obtain ⟨e,ei,ej⟩ := hs t ht
    exact ⟨e.finsetCongr,ei,ej,hp e⟩

lemma adjacent_disjoint (n r : ℕ) : Disjoint (level n r) (level n (r+1)) := by
  rw [disjoint_left]
  intro i hi hj
  have he := mem_level.mp hi
  have he' := mem_level.mp hj
  omega

lemma regular_rows {N n r : ℕ} (h : Typical N n r) :
    Regular inc (level n r) (level n (r+1)) (level n r) N := by
  unfold Typical at h
  refine regular_levels _ _ _ _ _ (Subset.refl _) (adjacent_disjoint _ _).symm ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact fun e => ⟨inc_map e, map_level e _, map_level e _, map_level e _⟩

lemma regular_cols {N n r : ℕ} (h : Typical N n r) :
    Regular (fun j i => inc i j) (level n (r+1)) (level n r) (level n r)ᶜ N := by
  unfold Typical at h
  have hs : level n (r+1) ⊆ (level n r)ᶜ := fun i hi =>
    mem_compl.mpr fun hj => disjoint_left.mp (adjacent_disjoint n r) hj hi
  refine regular_levels _ _ _ _ _ hs (disjoint_compl_right) ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact fun e => ⟨fun i j => inc_map e j i, map_level e _, map_level e _, map_compl_level e _⟩

def bottom (r : ℕ) (z : Fin n) := (level n r).filter (fun i => z ∉ i)

lemma bottom_rank (r : ℕ) (z : Fin n) :
    (bottom r z).card ≤ rank inc (level n r) (level n (r+1)) := by
  let R := bottom r z
  let V := level n (r+1)
  have hr : R ⊆ level n r := filter_subset _ _
  have he : R ⊆ pivots inc R R V := by
    intro i hi
    apply (mem_pivots inc).mpr
    refine ⟨hi, ?_⟩
    have hi' := (mem_filter.mp hi).2
    have hic := mem_level.mp (hr hi)
    let j : V := ⟨insert z i,mem_level.mpr (by rw [card_insert_of_notMem hi', hic])⟩
    let ev : (V → K) →ₗ[K] K := LinearMap.proj j
    have hz : space inc (R.erase i) V ≤ LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨hne,ht'⟩ := mem_erase.mp ht
      change inc t (insert z i) = 0
      apply ite_eq_right
      intro hs
      have htz := (mem_filter.mp ht').2
      have hti : t ⊆ i := by
        intro a ha
        rcases mem_insert.mp (hs.1 ha) with haz | hai
        · exact (htz (haz ▸ ha)).elim
        · exact hai
      exact hne (eq_of_subset_of_card_le hti (by rw [mem_level.mp (hr ht'),hic]))
    intro hh
    have hz' : inc i (insert z i) = 0 := hz hh
    have hs : i ⊂ insert z i := ⟨subset_insert _ _, fun h => hi' (h (mem_insert_self _ _))⟩
    simp [inc,hs] at hz'
  exact (card_le_card he).trans ((rank_lower inc R V).trans (rank_mono_left inc hr V))

lemma top_rank (r : ℕ) (z : Fin n) :
    ((level n (r+1)).filter fun j => z ∈ j).card ≤ rank inc (level n r) (level n (r+1)) := by
  refine le_trans (card_le_card_of_injOn (fun j => j.erase z) ?_ ?_) (bottom_rank r z)
  · intro j hj
    obtain ⟨h0,h1⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_level.mpr (by rw [card_erase_of_mem h1,mem_level.mp h0]; omega),
      notMem_erase z j⟩
  · intro i hi j hj he
    simpa [insert_erase (mem_filter.mp hi).2, insert_erase (mem_filter.mp hj).2] using
      congrArg (insert z) he

lemma full_rank (n r : ℕ) :
    min (level n r).card (level n (r+1)).card ≤ 2 * rank inc (level n r) (level n (r+1)) := by
  let R := level n r
  let V := level n (r+1)
  let d := rank inc R V
  by_cases hn : n = 0
  · subst n
    simp [level_size]
  have hb : ∑ z : Fin n, (bottom r z).card = R.card * (n-r) := by
    unfold bottom
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro i hi
    rw [← card_filter]
    have he : (univ.filter fun a => a ∉ i) = iᶜ := by ext; simp
    rw [he,card_compl,Fintype.card_fin,mem_level.mp hi]
  have ht : ∑ z : Fin n, (V.filter fun i => z ∈ i).card = V.card * (r+1) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro i hi
    rw [← card_filter]
    have he : (univ.filter fun a => a ∈ i) = i := by ext; simp
    rw [he,mem_level.mp hi]
  have h1 := sum_le_sum (s := (univ : Finset (Fin n))) (fun z _ => bottom_rank r z)
  have h2 := sum_le_sum (s := (univ : Finset (Fin n))) (fun z _ => top_rank r z)
  rw [hb, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [ht, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  let m := min R.card V.card
  calc
    n*m ≤ ((n-r)+(r+1))*m := Nat.mul_le_mul_right _ (by omega)
    _ = m*(n-r) + m*(r+1) := by ring
    _ ≤ R.card*(n-r)+V.card*(r+1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left _ _))
        (Nat.mul_le_mul_right _ (min_le_right _ _))
    _ ≤ n*d+n*d := Nat.add_le_add h1 h2
    _ = n*(2*d) := by ring

end
end Parity.Incidence

/- From pivot estimates to the sum of deficiencies over all layers. -/
namespace Parity.Incidence
open Finset Filter Pivot ProductLaw Layers
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def mask {ι : Type} [Fintype ι] (w : ι → Fin 3) : Finset ι :=
  univ.filter fun i => w i = 1

lemma count_mask {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    ∑ w : ι → Fin 3, (if mask w = s then (1:ℝ) else 0) =
      3 ^ Fintype.card ι * weight (fun _ => 1/3) s := by
  let ok := fun (i : ι) (l : Fin 3) => if l = 1 ↔ i ∈ s then (1:ℝ) else 0
  have prod_ok (w : ι → Fin 3) :
      (if mask w = s then (1:ℝ) else 0) = ∏ i, ok i (w i) := by
    split
    next h =>
      symm
      apply prod_eq_one
      intro i _
      exact ite_eq_left (by rw [← h]; simp [mask])
    next h =>
      have hbad : ∃ i, ¬ (w i = 1 ↔ i ∈ s) := by
        by_contra! hall
        exact h (by ext; simp [mask,hall])
      obtain ⟨i,hi⟩ := hbad
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  simp_rw [prod_ok]
  rw [← Fintype.prod_sum ok, weight, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> norm_num [ok,h,Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide]

lemma label_law {ι : Type} [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) :
    𝔼 w : ι → Fin 3, f (mask w) = ∑ s, weight (fun _ => 1/3) s * f s := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity), Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, sum_mul]
  calc
    _ = ∑ w : ι → Fin 3, ∑ s, (if mask w = s then (1:ℝ) else 0) * f s := by
      apply sum_congr rfl
      intro w _
      simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← sum_mul, count_mask]
      ring

lemma boundary_rank_eq (R V : Family n) :
    boundaryRank R V = rank inc R V := by
  rw [rank_transpose]
  rfl

def layerErr (n r : ℕ) := 𝔼 w : Labelling n, (deficit w r : ℝ)

lemma layerErr_eq (n r : ℕ) :
    layerErr n r = (level n r).card / (3:ℝ) -
      expected inc (level n r) (level n (r+1)) false (fun _ => 1/3) := by
  let R := level n r
  let V := level n (r+1)
  let g (s : Family n) := ((R ∩ s).card : ℝ) - rank inc (R ∩ s) (V ∩ s)
  have hb (w : Labelling n) (a : ℕ) : B w a = level n a ∩ mask w := by
    ext
    simp [mask]
  have hg (w : Labelling n) : (deficit w r : ℝ) = g (mask w) := by
    unfold deficit
    rw [hb w r, hb w (r+1), boundary_rank_eq, Nat.cast_sub (rank_le _ _ _)]
  unfold layerErr
  simp_rw [hg]
  rw [label_law g]
  have ha := expected_card R R (1/3) (1/3) (Subset.refl R)
  have hq : bias R (1/3) (1/3) = fun _ => 1/3 := by ext; simp [bias]
  rw [hq] at ha
  unfold g
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ha]
  unfold expected
  simp only [cols, Bool.false_eq_true, ite_false, R, V]
  ring

lemma layerErr_le (n r : ℕ) : layerErr n r ≤ n.choose r := by
  apply expect_le univ_nonempty
  intro w _
  have h : B w r ⊆ level n r := fun _ hi => mem_level.mpr (mem_B.mp hi).1
  have hh : deficit w r ≤ n.choose r :=
    (Nat.sub_le _ _).trans ((card_le_card h).trans (level_size n r).le)
  exact_mod_cast hh

lemma expected_le (M : Site n → Site n → K) (R V : Family n) (p q : Site n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, q i < 1) (hpq : ∀ i, p i ≤ q i) :
    expected M R V false p ≤ expected M R V false q := by
  refine expect_mono p q (fun s => (rank M (R ∩ s) (cols V false s) : ℝ)) ?_ hp hq hpq
  intro s t h
  apply Nat.cast_le.mpr
  exact rank_mono _ (inter_subset_inter (Subset.refl _) h) (inter_subset_inter (Subset.refl _) h)

theorem typical_rank (kkl : KKL) (δ : ℝ) (hd : 0 < δ) (hsmall : δ ≤ 1 / 100) :
    ∃ N : ℕ, ∀ n r : ℕ, Typical N n r →
      layerErr n r ≤ 6*δ*(n.choose r) + |(n.choose r : ℝ)-n.choose (r+1)|/δ := by
  obtain ⟨N,hstep⟩ := rank_step kkl δ hd
  refine ⟨N,fun n r hr => ?_⟩
  let R := level n r
  let V := level n (r+1)
  let M : Site n → Site n → K := inc
  let A := (R.card : ℝ)
  let B' := (V.card : ℝ)
  have ha : 0 ≤ A := Nat.cast_nonneg _
  have hb : 0 ≤ B' := Nat.cast_nonneg _
  have hey : A = n.choose r := by simp [A, R]
  have hez : B' = n.choose (r+1) := by simp [B', V]
  rw [← hey, ← hez]
  by_cases hdif : δ*A ≤ |A-B'|
  · apply (layerErr_le n r).trans
    rw [← hey]
    have h : A ≤ |A-B'|/δ := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
    exact le_add_of_nonneg_of_le (by positivity) h
  have hc := abs_lt.mp (lt_of_not_ge hdif)
  let p : ℝ := 1/3-5*δ
  have hf : (1/3+δ)*B' ≤ (rank M R V : ℝ) := by
    have hh : min A B' ≤ 2*(rank M R V : ℝ) := by
      unfold A B'
      exact_mod_cast full_rank n r
    have h1 : 3*B' ≤ 4*A := by nlinarith [mul_le_mul_of_nonneg_right hsmall ha]
    have h2 : 2*((1/3+δ)*B') ≤ min A B' := by
      rw [le_min_iff]
      constructor <;> nlinarith only [h1, hb, mul_le_mul_of_nonneg_right hsmall hb]
    linarith
  have hx : (1/3-2*δ) * B' ≤
      expected (fun j i => M i j) V R true (bias Rᶜ (1/3-δ) (p+δ)) := by
    have hh := hstep (fun j i => M i j) V R Rᶜ (regular_cols hr) true (1/3) p
      (by linarith) (by norm_num) (by unfold p; linarith) (by unfold p; linarith)
    apply hh
    unfold full
    simp only [cols, ite_true, ← sum_mul, weight_sum, one_mul]
    rw [← rank_transpose M]
    exact hf
  have he : bias Rᶜ (1/3-δ) (p+δ) = bias R (p+δ) (1/3-δ) := by
    ext i
    by_cases hi : i ∈ R <;> simp [bias,hi]
  rw [he] at hx
  have hfull : (p+δ+δ)*A ≤ full M R V false (bias R (p+δ) (1/3-δ)) := by
    have hp : (p+δ+δ)*A ≤ (1/3-2*δ)*B' := by
      unfold p
      nlinarith only [mul_le_mul_of_nonneg_left hc.2.le (show 0 ≤ 1/3-2*δ by linarith),
        mul_le_mul_of_nonneg_right hd.le ha, mul_nonneg (sq_nonneg δ) ha]
    refine (hp.trans hx).trans (le_of_eq ?_)
    unfold expected full
    apply sum_congr rfl
    intro s _
    simp only [cols, Bool.false_eq_true, ite_false, ite_true, rank_transpose M R (V ∩ s)]
  have hy := hstep M R V R (regular_rows hr) false (p+δ) (1/3-δ)
    (by unfold p; linarith) (by unfold p; linarith) (by linarith) (by linarith) hfull
  rw [add_sub_cancel_right, sub_add_cancel] at hy
  have hz := expected_le M R V (bias R p (1/3)) (fun _ => 1/3)
    (by intro i; unfold bias p; split <;> linarith) (by intro; norm_num)
    (by intro i; unfold bias p; split <;> linarith)
  have hz' : (p+δ-2*δ)*A ≤ expected M R V false (fun _ => 1/3) := hy.trans hz
  rw [layerErr_eq]
  change A/3 - expected M R V false (fun _ => 1/3) ≤ _
  apply le_add_of_le_of_nonneg _ (div_nonneg (abs_nonneg _) hd.le)
  unfold p at hz'
  linarith

def exceptions (N n : ℕ) : Finset ℕ :=
  range (N+1) ∪ (range (N+2)).image (fun t => n-t) ∪ {n/2, n/2-1}

lemma outside_typical (N n r : ℕ) (hr : r ∈ range (n + 1)) (ht : r ∉ exceptions N n) :
    Typical N n r := by
  have hn := mem_range.mp hr
  simp only [exceptions, mem_union, mem_insert, mem_singleton] at ht
  have h1 : r ∉ range (N+1) := fun h => ht (Or.inl (Or.inl h))
  have h2 : n-r ∉ range (N+2) := fun h =>
    ht (Or.inl (Or.inr (mem_image.mpr ⟨n-r,h,by omega⟩)))
  rw [mem_range] at h1 h2
  unfold Typical
  omega

lemma exception_size (N n : ℕ) : (exceptions N n).card ≤ 2*N+5 := by
  unfold exceptions
  have h := card_union_le (range (N+1)) ((range (N+2)).image (fun t => n-t))
  have h1 := card_image_le (s := range (N+2)) (f := fun t => n-t)
  have h2 := card_insert_le (n/2) {n/2-1}
  simp only [card_range, card_singleton] at h h1 h2
  apply le_trans (card_union_le _ _)
  omega

lemma aggregate (N n : ℕ) (δ : ℝ) (hd : 0 < δ)
    (h : ∀ r : ℕ, Typical N n r →
      layerErr n r ≤ 6*δ*(n.choose r) + |(n.choose r : ℝ)-n.choose (r+1)|/δ) :
    meanDeficit n ≤ 6*δ*2^n + (2/δ + (2*N+5:ℝ)) * (n.choose (n/2) : ℝ) := by
  let C : ℝ := n.choose (n/2)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have he : meanDeficit n = ∑ r ∈ range (n+1), layerErr n r := by
    unfold meanDeficit layerErr
    simp only [Nat.cast_sum]
    rw [expect_sum_comm]
  rw [he]
  have bound (r : ℕ) (hr : r ∈ range (n+1)) :
      layerErr n r ≤ (6*δ*(n.choose r) + |(n.choose r : ℝ)-n.choose (r+1)|/δ) +
         (if r ∈ exceptions N n then C else 0) := by
    split
    next hm =>
      have hh : (n.choose r : ℝ) ≤ C := by unfold C; exact_mod_cast Nat.choose_le_middle r n
      exact (layerErr_le n r).trans (hh.trans (le_add_of_nonneg_left (by positivity)))
    next hm =>
      rw [add_zero]
      exact h r (outside_typical N n r hr hm)
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat, ← sum_filter, sum_const, nsmul_eq_mul]
  have hv := div_le_div_of_nonneg_right (Symmetry.variation n) hd.le
  have hcard : (((range (n+1)).filter fun j => j ∈ exceptions N n).card : ℝ) ≤ (2*N+5:ℝ) := by
    have hh : (range (n+1)).filter (fun j => j ∈ exceptions N n) ⊆ exceptions N n :=
      fun _ hj => (mem_filter.mp hj).2
    exact_mod_cast (card_le_card hh).trans (exception_size N n)
  have ht := mul_le_mul_of_nonneg_right hcard hc
  unfold C at *
  rw [add_mul (2/δ), div_mul_eq_mul_div]
  linarith only [hv,ht]

theorem rank_estimate (kkl : KKL) : RankEstimate := by
  intro ε hε
  let δ := min (ε/12) (1/100)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N,hN⟩ := typical_rank kkl δ hd (min_le_right _ _)
  let A := 2/δ + (2*N+5:ℝ)
  obtain ⟨P,hP⟩ := exists_nat_gt (A/(ε/2))
  have hP' : A ≤ (ε/2)*P := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (half_pos hε)).mp hP).le
  filter_upwards [Symmetry.small_layers P] with n hn
  apply (aggregate N n δ hd (hN n)).trans
  have hh : (P:ℝ)*(n.choose (n/2)) ≤ (2:ℝ)^n := by exact_mod_cast hn (n/2)
  have h1 := mul_le_mul_of_nonneg_right (show 6*δ ≤ ε/2 from by
    linarith only [show δ ≤ ε/12 from min_le_left _ _]) (show 0 ≤ (2:ℝ)^n by positivity)
  have h2 := mul_le_mul_of_nonneg_left hh (half_pos hε).le
  have h3 := mul_le_mul_of_nonneg_right hP' (Nat.cast_nonneg (α := ℝ) (n.choose (n/2)))
  unfold A at h3
  linarith only [h1,h2,h3]

end
end Parity.Incidence

/- Pair neighboring sites along one ground coordinate. -/
namespace Parity
open Finset
variable {n : ℕ}

def flipSite (z : Fin n) : Equiv.Perm (Site n) := by
  let f (i : Site n) := if z ∈ i then i.erase z else insert z i
  have inv (i : Site n) : f (f i) = i := by
    by_cases h : z ∈ i
    · simp [f,h]
    simp [f,h,erase_insert h]
  exact ⟨f,f,inv,inv⟩

theorem flipSite_apply (z : Fin n) (i : Site n) :
    flipSite z i = if z ∈ i then i.erase z else insert z i := rfl

@[simp] theorem flipSite_flip (z : Fin n) (i : Site n) : flipSite z (flipSite z i) = i :=
  (flipSite z).left_inv i

@[simp] theorem mem_flipSite (z : Fin n) (i : Site n) : z ∈ flipSite z i ↔ z ∉ i := by
  by_cases h : z ∈ i <;> simp [flipSite_apply,h]

private def retained (z : Fin n) (d : Site n → ℕ) : Finset (Site n) :=
  univ.filter fun i => d i ≠ 0 ∧ ¬(z ∈ i ∧ d i = 1 ∧ d (flipSite z i) = 1)

private lemma kernel_zero (z : Fin n) (d : Site n → ℕ) (x : Word n)
    (ha : ∀ i, d i = 0 → x i = 0) (hb : ∀ i, d i < 2 → D n x i = 0)
    (hz : ∀ i ∈ retained z d, x i = 0) : x = 0 := by
  have supp (i : Site n) (hi : x i ≠ 0) :
      z ∈ i ∧ d i = 1 ∧ d (flipSite z i) = 1 := by
    by_contra h
    exact hi (hz i (mem_filter.mpr ⟨mem_univ _, fun e => hi (ha i e), h⟩))
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  obtain ⟨i,hi,hmax⟩ := exists_max_image (univ.filter fun i => x i ≠ 0)
    card ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hxi := (mem_filter.mp hi).2
  obtain ⟨zi,_,hd⟩ := supp i hxi
  rw [flipSite_apply,ite_eq_left zi] at hd
  have h := hb (i.erase z) (by omega)
  rw [D_apply,sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,erase_ssubset zi⟩)] at h
  · exact hxi h
  intro l hl ne
  by_contra e
  have zl := (supp l e).1
  have sub : i ⊆ l := by
    rw [← insert_erase zi]
    exact insert_subset zl (mem_filter.mp hl).2.1
  exact ne (eq_of_subset_of_card_le sub
    (hmax l (mem_filter.mpr ⟨mem_univ _,e⟩))).symm

private lemma retained_card (z : Fin n) (d : Site n → ℕ) :
    4 * #(retained z d) ≤ 2 * (∑ i, d i) +
      ∑ i, if d i = d (flipSite z i) then 0 else 1 := by
  let w (i : Site n) : ℕ := if i ∈ retained z d then 1 else 0
  have h (i : Site n) : 2 * (w i + w (flipSite z i)) ≤
      d i + d (flipSite z i) + (if d i = d (flipSite z i) then 0 else 1) := by
    simp only [w,retained,mem_filter,mem_univ,true_and,mem_flipSite,flipSite_flip]
    by_cases e : z ∈ i <;> simp only [e,not_true_eq_false,not_false_eq_true,
      false_and,true_and] <;> split_ifs <;> omega
  have le := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    Equiv.sum_comp (flipSite z) w,Equiv.sum_comp (flipSite z) d] at le
  have eq : (∑ i, w i) = #(retained z d) := by simp [w]
  rw [eq] at le
  omega

theorem pair_bound (z : Fin n) (d : Site n → ℕ) (A : Submodule Bit (Word n))
    (ha : ∀ x ∈ A, ∀ i, d i = 0 → x i = 0)
    (hb : ∀ x ∈ A, ∀ i, d i < 2 → D n x i = 0) :
    2 * Module.finrank Bit A ≤ (∑ i, d i) +
      ∑ i, if d i = d (flipSite z i) then 0 else 1 := by
  let f : A →ₗ[Bit] (↥(retained z d) → Bit) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    have h := A.sub_mem x.property y.property
    exact kernel_zero z d _ (ha _ h) (hb _ h) fun i hi =>
      sub_eq_zero.mpr (congrFun e ⟨i,hi⟩)
  have hr : Module.finrank Bit A ≤ #(retained z d) := by
    simpa using f.finrank_le_finrank_of_injective inj
  have hc := retained_card z d
  omega

end Parity

/- The support spaces of the graph of the strict zeta transformation. -/
namespace Parity.Support
open Finset Module Layers
noncomputable section
variable {n : ℕ}

def short (S : Family n) : Submodule Bit (Word n) where
  carrier := {x | ∀ i, i ∉ S → x i = 0 ∧ D n x i = 0}
  zero_mem' := fun i _ => by simp
  add_mem' := by
    intro x y hx hy i hi
    obtain ⟨h1,h2⟩ := hx i hi
    obtain ⟨h3,h4⟩ := hy i hi
    simp [h1,h2,h3,h4]
  smul_mem' := by
    intro a x hx i hi
    obtain ⟨h1,h2⟩ := hx i hi
    simp [h1,h2]

def r (S : Family n) := finrank Bit (short S)
def jump (i : Site n) (S : Family n) := r (insert i S) - r (S.erase i)

lemma short_mono {S T : Family n} (h : S ⊆ T) : short S ≤ short T :=
  fun _ hx i hi => hx i (fun hs => hi (h hs))

lemma r_mono {S T : Family n} (h : S ⊆ T) : r S ≤ r T :=
  Submodule.finrank_mono (short_mono h)

lemma short_inter (S T : Family n) : short (S ∩ T) = short S ⊓ short T := by
  apply le_antisymm (le_inf (short_mono inter_subset_left) (short_mono inter_subset_right))
  intro x hx i hi
  by_cases h : i ∈ S
  · exact hx.2 i (fun ht => hi (mem_inter.mpr ⟨h,ht⟩))
  · exact hx.1 i h

lemma relative_supermod (A : Submodule Bit (Word n)) (S T : Family n) :
    finrank Bit (A ⊓ short S : Submodule Bit (Word n)) +
      finrank Bit (A ⊓ short T : Submodule Bit (Word n)) ≤
      finrank Bit (A ⊓ short (S ∩ T) : Submodule Bit (Word n)) +
      finrank Bit (A ⊓ short (S ∪ T) : Submodule Bit (Word n)) := by
  have hle : (A ⊓ short S) ⊔ (A ⊓ short T) ≤ A ⊓ short (S ∪ T) :=
    sup_le (inf_le_inf_left _ (short_mono subset_union_left))
      (inf_le_inf_left _ (short_mono subset_union_right))
  have he : (A ⊓ short S) ⊓ (A ⊓ short T) = A ⊓ short (S ∩ T) := by
    rw [short_inter]
    exact inf_inf_distrib_left _ _ _ |>.symm
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, he, add_comm]
  exact Nat.add_le_add_left (Submodule.finrank_mono hle) _

lemma supermod (S T : Family n) : r S + r T ≤ r (S ∩ T) + r (S ∪ T) := by
  have hu (X : Family n) : finrank Bit (⊤ ⊓ short X : Submodule Bit (Word n)) = r X :=
    congrArg (fun A : Submodule Bit (Word n) => finrank Bit A) (top_inf_eq (short X))
  simpa only [hu] using relative_supermod ⊤ S T

lemma add_after_erase (i : Site n) (S : Family n) : insert i (S.erase i) = insert i S := by
  by_cases hi : i ∈ S
  · rw [insert_erase hi,insert_eq_of_mem hi]
  rw [erase_eq_of_notMem hi]

lemma jump_erase (i : Site n) (S : Family n) : jump i (S.erase i) = jump i S := by
  unfold jump
  simp

lemma jump_insert (i : Site n) (S : Family n) : jump i (insert i S) = jump i S := by
  unfold jump
  simp

lemma rank_diff (i : Site n) (S : Family n) :
    r (insert i S) = r (S.erase i) + jump i S := by
  have h := r_mono (show S.erase i ⊆ insert i S from
    (erase_subset _ _).trans (subset_insert _ _))
  unfold jump
  omega

lemma jump_mono (i : Site n) {S T : Family n} (h : S ⊆ T) : jump i S ≤ jump i T := by
  have hm := supermod (insert i S) (T.erase i)
  have hi : insert i S ∩ T.erase i = S.erase i := by
    ext j
    by_cases he : j = i
    · simp [he]
    · simp only [he, mem_inter, mem_insert, mem_erase, ne_eq, not_false_eq_true, true_and,
        false_or]
      exact and_iff_left_of_imp fun hj => h hj
  have hu : insert i S ∪ T.erase i = insert i T := by
    ext j
    by_cases he : j = i
    · simp [he]
    · simp only [he, mem_union, mem_insert, mem_erase, ne_eq, not_false_eq_true, false_or, true_and]
      exact ⟨fun hm => hm.elim (fun hj => h hj) id, Or.inr⟩
  rw [hi,hu,rank_diff i S,rank_diff i T] at hm
  omega

lemma D_square (x : Word n) : D n (D n x) = 0 := by
  have he : x = ∑ j, x j • single j := by
    ext i
    simp [single,Finset.sum_apply]
  rw [he,map_sum,map_sum]
  apply sum_eq_zero
  intro j _
  have hs : D n (single j) = guardMove univ j := by
    ext i
    simp [D_single,guardMove]
  rw [map_smul,hs,map_smul]
  have hg : D n (guardMove univ j) = 0 := by
    ext i
    rw [D_guardMove]
    exact guard_zero (G := univ) (fun _ _ _ _ => mem_univ _) (mem_univ i) j
  rw [hg,smul_zero]

def readPair (i : Site n) (S : Family n) : short (insert i S) →ₗ[Bit] (Bit × Bit) where
  toFun x := (x.val i, D n x.val i)
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma pair_rank (i : Site n) (S : Family n) :
    finrank Bit (LinearMap.range (readPair i S)) = jump i S := by
  let A := short (insert i S)
  have hsub : short (S.erase i) ≤ A :=
    short_mono ((erase_subset i S).trans (subset_insert i S))
  have hk : LinearMap.ker (readPair i S) = (short (S.erase i)).comap A.subtype := by
    ext x
    change (x.val i,D n x.val i) = (0,0) ↔ ∀ j, j ∉ S.erase i → x.val j = 0 ∧ D n x.val j = 0
    constructor
    · intro he j hj
      by_cases h : j = i
      · subst j
        exact Prod.mk.inj he
      · exact x.property j (by simpa [h] using hj)
    · intro h
      exact Prod.ext (h i (notMem_erase _ _)).1 (h i (notMem_erase _ _)).2
  have ha := LinearMap.finrank_range_add_finrank_ker (readPair i S)
  rw [hk, (Submodule.comapSubtypeEquivOfLe hsub).finrank_eq] at ha
  unfold jump r
  omega

lemma jump_le (i : Site n) (S : Family n) : jump i S ≤ 2 := by
  rw [← pair_rank]
  apply le_trans (Submodule.finrank_le _)
  simp only [Module.finrank_prod,Module.finrank_self]
  decide

lemma drop_zero {i : Site n} {S : Family n} {x : Word n} (hx : x ∈ short S)
    (h : jump i S = 0) : x i = 0 := by
  have he : short (S.erase i) = short (insert i S) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact short_mono ((erase_subset i S).trans (subset_insert i S))
    · change r (insert i S) ≤ r (S.erase i)
      rw [rank_diff,h,add_zero]
  have hs : x ∈ short (S.erase i) := he.symm ▸ (short_mono (subset_insert i S) hx)
  exact (hs i (notMem_erase _ _)).1

lemma drop_line {i : Site n} {S : Family n} {x : Word n} (hx : x ∈ short S)
    (h : jump i S < 2) : D n x i = 0 := by
  by_contra hn
  have h1 := (bit_cases (D n x i)).resolve_left hn
  have hy : D n x ∈ short S := fun j hj => ⟨(hx j hj).2, by rw [D_square]; rfl⟩
  let f := readPair i S
  have surj : Function.Surjective f := by
    rintro ⟨a,b⟩
    let u : short (insert i S) := ⟨x,short_mono (subset_insert i S) hx⟩
    let v : short (insert i S) := ⟨D n x,short_mono (subset_insert i S) hy⟩
    have hu : f u = (x i,1) := Prod.ext rfl h1
    have hv : f v = (1,0) := Prod.ext h1 (by change D n (D n x) i = 0; rw [D_square]; rfl)
    refine ⟨b • u + (a - b*x i) • v, ?_⟩
    rw [map_add,map_smul,map_smul,hu,hv]
    ext <;> simp
  have hr := pair_rank i S
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_prod,
    Module.finrank_self] at hr
  omega

lemma augment (A : Submodule Bit (Word n)) (S : Family n) (hS : short S ≤ A)
    (h : ∀ i, short (insert i S) ≤ A) :
    r S + (∑ i ∈ Sᶜ, jump i S) ≤ finrank Bit A := by
  let d := fun T => finrank Bit (A ⊓ short T : Submodule Bit (Word n))
  have bound (U : Family n) (hu : Disjoint U S) : r S + ∑ i ∈ U, jump i S ≤ d (U ∪ S) := by
    induction U using Finset.induction_on with
    | empty =>
      rw [empty_union,sum_empty,add_zero]
      unfold d
      rw [inf_eq_right.mpr hS]
      exact le_rfl
    | @insert i U hi ih =>
      rw [disjoint_insert_left] at hu
      have hb := ih hu.2
      have hm := relative_supermod A (insert i S) (U ∪ S)
      have h1 : insert i S ∩ (U ∪ S) = S := by ext; simp; grind
      have h2 : insert i S ∪ (U ∪ S) = insert i U ∪ S := by ext; simp
      rw [h1,h2,inf_eq_right.mpr (h i),inf_eq_right.mpr hS] at hm
      change r (insert i S) + d (U ∪ S) ≤ r S + d (insert i U ∪ S) at hm
      rw [rank_diff,erase_eq_of_notMem hu.1] at hm
      rw [sum_insert hi]
      omega
  exact (bound Sᶜ disjoint_compl_left).trans (Submodule.finrank_mono inf_le_left)

end
end Parity.Support

/- A dimension bound with an explicit error term for one-site enlargements. -/
namespace Parity.Support
open Finset Module Layers
noncomputable section
variable {n : ℕ}

def envelope (d : Site n → ℕ) : Submodule Bit (Word n) where
  carrier := {x | (∀ i, d i = 0 → x i = 0) ∧ (∀ i, d i < 2 → D n x i = 0)}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    intro x y hx hy
    constructor
    · intro i hi
      simp [hx.1 i hi,hy.1 i hi]
    · intro i hi
      simp [hx.2 i hi,hy.2 i hi]
  smul_mem' := by
    intro a x hx
    constructor
    · intro i hi
      simp [hx.1 i hi]
    · intro i hi
      simp [hx.2 i hi]

def exceeding (d : Site n → ℕ) (S : Family n) :=
  univ.filter fun i => d i < jump i S

lemma exceeding_mono (d : Site n → ℕ) {S T : Family n} (h : S ⊆ T) :
    exceeding d S ⊆ exceeding d T := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (jump_mono i h)⟩

def count (d : Site n → ℕ) (S : Family n) := (exceeding d S).card

def swings (d : Site n → ℕ) (S : Family n) :=
  ∑ i, (count d (insert i S) - count d (S.erase i))

def discrepancy (z : Fin n) (d : Site n → ℕ) :=
  ∑ i, if d i = d (flipSite z i) then 0 else 1

def capacity (S : Family n) := r S + ∑ i ∈ Sᶜ, jump i S

lemma envelope_bound (z : Fin n) (d : Site n → ℕ) (S : Family n) :
    2*capacity S ≤ (∑ i, d i) + discrepancy z d + 4*(count d S + swings d S) := by
  let dif := fun j => exceeding d (insert j S) \ exceeding d (S.erase j)
  let E := exceeding d S ∪ univ.biUnion dif
  let d' := fun i => if i ∈ E then 2 else d i
  let A := envelope d'
  have hE : E.card ≤ count d S + swings d S := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
    refine sum_le_sum fun j _ => ?_
    unfold dif count
    rw [card_sdiff_of_subset (exceeding_mono d ((erase_subset _ _).trans (subset_insert _ _)))]
  have hdeg (i j : Site n) : jump i (insert j S) ≤ d' i := by
    unfold d'
    split
    · exact jump_le _ _
    next hi =>
      by_contra! h
      apply hi
      by_cases hc : i ∈ exceeding d (S.erase j)
      · exact mem_union_left _ (exceeding_mono d (erase_subset j S) hc)
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hc⟩⟩)
  have hsub (j : Site n) : short (insert j S) ≤ A := by
    intro x hx
    constructor
    · intro i hi
      exact drop_zero hx ((hdeg i j).trans_eq hi |>.antisymm (Nat.zero_le _))
    · intro i hi
      exact drop_line hx ((hdeg i j).trans_lt hi)
  have hr := augment A S ((short_mono (subset_insert (∅ : Site n) S)).trans (hsub ∅)) hsub
  have hh := pair_bound z d' A (fun _ hx => hx.1) (fun _ hx => hx.2)
  change 2 * finrank Bit A ≤ (∑ i, d' i) + discrepancy z d' at hh
  have hdc : ∑ i, d' i ≤ (∑ i, d i) + 2*E.card := by
    have he : ∑ i, (if i ∈ E then 2 else 0) = 2*E.card := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_comm]
    rw [← he, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold d'
    split <;> omega
  let badOne (i : Site n) := if i ∈ E then (1:ℕ) else 0
  have hb : ∑ i, badOne i = E.card := by
    rw [show (∑ i, badOne i) = (univ.filter fun i => i ∈ E).card from (card_filter _ _).symm,
      filter_mem_eq_inter,univ_inter]
  have hb' : ∑ i, badOne (flipSite z i) = E.card := (Equiv.sum_comp (flipSite z) badOne).trans hb
  have he : discrepancy z d' ≤ discrepancy z d + 2*E.card := by
    rw [show 2*E.card = (∑ i, badOne i) + ∑ i, badOne (flipSite z i) by
      rw [hb,hb',two_mul], ← sum_add_distrib]
    unfold discrepancy
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    dsimp only [d',badOne]
    split_ifs <;> omega
  unfold capacity
  omega

end
end Parity.Support

/- Positive law on site sets, and differentiation of its finite sums. -/
namespace Parity.Support
open Finset Layers
noncomputable section
variable {n : ℕ}

def weight (h : ℝ) (S : Family n) : ℝ := Real.exp (h * S.card) * 2 ^ r S
def partition (n : ℕ) (h : ℝ) := ∑ S : Family n, weight h S
def law (h : ℝ) (S : Family n) := weight h S / partition n h
def avg (h : ℝ) (f : Family n → ℝ) := ∑ S, law h S * f S
def cov (h : ℝ) (f g : Family n → ℝ) := avg h (fun S => f S * g S) - avg h f * avg h g
def bit (i : Site n) (S : Family n) : ℝ := if i ∈ S then 1 else 0
def m (h : ℝ) (i : Site n) := avg h (bit i)
def K (h : ℝ) (i j : Site n) := cov h (bit i) (bit j)
def total (n : ℕ) (h : ℝ) := ∑ i : Site n, m h i
def rowSum (h : ℝ) (i : Site n) := ∑ j, K h i j
def susceptibility (n : ℕ) (h : ℝ) := ∑ i : Site n, rowSum h i

lemma weight_pos (h : ℝ) (S : Family n) : 0 < weight h S := by unfold weight; positivity
lemma partition_pos (n : ℕ) (h : ℝ) : 0 < partition n h :=
  sum_pos (fun _ _ => weight_pos _ _) univ_nonempty
lemma law_pos (h : ℝ) (S : Family n) : 0 < law h S :=
  div_pos (weight_pos _ _) (partition_pos _ _)
lemma law_sum (n : ℕ) (h : ℝ) : ∑ S : Family n, law h S = 1 := by
  unfold law
  rw [← sum_div]
  exact div_self (partition_pos _ _).ne'

lemma weight_compare (h : ℝ) (S T U V : Family n)
    (hc : S.card + T.card = U.card + V.card) (hr : r S + r T ≤ r U + r V) :
    weight h S * weight h T ≤ weight h U * weight h V := by
  unfold weight
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (Real.exp (h * V.card)) _,
    ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
    ← Nat.cast_add, ← Nat.cast_add, hc, ← pow_add, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) (Real.exp_pos _).le

lemma law_lattice (h : ℝ) (S T : Family n) :
    law h S * law h T ≤ law h (S ∩ T) * law h (S ∪ T) := by
  have hh : S.card + T.card = (S ∩ T).card + (S ∪ T).card := by
    rw [add_comm (S ∩ T).card,card_union_add_card_inter]
  unfold law
  rw [div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (weight_compare h _ _ _ _ hh (supermod S T))
    (mul_self_nonneg _)

lemma avg_eq (h : ℝ) (f : Family n → ℝ) :
    avg h f = (∑ S, weight h S * f S) / partition n h := by
  simp only [avg,law,div_mul_eq_mul_div, sum_div]

lemma avg_mono (h : ℝ) {f g : Family n → ℝ} (hf : ∀ S, f S ≤ g S) :
    avg h f ≤ avg h g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hf S) (law_pos h S).le

lemma avg_nonneg (h : ℝ) {f : Family n → ℝ} (hf : ∀ S, 0 ≤ f S) :
    0 ≤ avg h f :=
  sum_nonneg fun S _ => mul_nonneg (law_pos h S).le (hf S)

@[simp] lemma avg_const (h a : ℝ) : avg (n := n) h (fun _ => a) = a := by
  rw [avg, ← sum_mul, law_sum, one_mul]

lemma avg_add (h : ℝ) (f g : Family n → ℝ) :
    avg h (fun S => f S + g S) = avg h f + avg h g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma avg_sub (h : ℝ) (f g : Family n → ℝ) :
    avg h (fun S => f S - g S) = avg h f - avg h g := by
  simp only [avg,mul_sub,sum_sub_distrib]
lemma avg_mul (h : ℝ) (a : ℝ) (f : Family n → ℝ) :
    avg h (fun S => a * f S) = a * avg h f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma avg_sum {α : Type} (h : ℝ) (T : Finset α) (f : α → Family n → ℝ) :
    avg h (fun S => ∑ i ∈ T, f i S) = ∑ i ∈ T, avg h (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma bit_nonneg (i : Site n) (S) : 0 ≤ bit i S := by unfold bit; split <;> norm_num
lemma bit_mono (i : Site n) : Monotone (bit i) := by
  intro S T h
  unfold bit
  by_cases hi : i ∈ S
  · simp [hi,h hi]
  · have := bit_nonneg i T
    simpa [hi,bit] using this

lemma cov_nonneg (h : ℝ) (f g : Family n → ℝ) (hf : Monotone f) (hg : Monotone g)
    (hf0 : ∀ S, 0 ≤ f S) (hg0 : ∀ S, 0 ≤ g S) : 0 ≤ cov h f g := by
  apply sub_nonneg.mpr
  have hl := fkg f g (law (n := n) h) (fun S => (law_pos _ _).le) hf0 hg0 hf hg (law_lattice h)
  rw [law_sum,one_mul] at hl
  exact hl

lemma K_nonneg (h : ℝ) (i j : Site n) : 0 ≤ K h i j :=
  cov_nonneg h _ _ (bit_mono i) (bit_mono j) (bit_nonneg i) (bit_nonneg j)

lemma K_symm (h : ℝ) (i j : Site n) : K h i j = K h j i := by
  unfold K cov
  simp_rw [mul_comm (bit i _), mul_comm (avg h (bit i))]

lemma K_le (h : ℝ) (i j : Site n) : K h i j ≤ rowSum h i :=
  single_le_sum (f := K h i) (fun j _ => K_nonneg _ _ j) (mem_univ j)

lemma m_bounds (h : ℝ) (i : Site n) : 0 ≤ m h i ∧ m h i ≤ 1 := by
  refine ⟨avg_nonneg h (bit_nonneg i), ?_⟩
  have hl : m h i ≤ avg h (fun _ : Family n => 1) := by
    apply avg_mono
    intro S
    unfold bit
    split <;> norm_num
  simpa using hl

lemma total_bounds (n : ℕ) (h : ℝ) : 0 ≤ total n h ∧ total n h ≤ (2:ℝ)^n := by
  refine ⟨sum_nonneg (fun i _ => (m_bounds h i).1),?_⟩
  have hl := sum_le_sum (s := univ) (fun i _ => (m_bounds h (n := n) i).2)
  simpa [total,site_card] using hl

lemma bit_sum (S : Family n) : ∑ i, bit i S = S.card := by
  simp only [bit, sum_boole, filter_mem_eq_inter, univ_inter]

lemma total_eq (n : ℕ) (h : ℝ) : total n h = avg h (fun S : Family n => (S.card : ℝ)) := by
  unfold total m
  rw [← avg_sum]
  simp only [bit_sum]

lemma deriv_weight (h : ℝ) (S : Family n) :
    HasDerivAt (fun u => weight u S) (weight h S * S.card) h := by
  have ha := ((hasDerivAt_id' h).mul_const (S.card : ℝ)).exp.mul_const ((2:ℝ)^r S)
  convert ha using 1 <;> try rfl
  unfold weight
  ring

lemma deriv_partition (n : ℕ) (h : ℝ) :
    HasDerivAt (partition n) (∑ S : Family n, weight h S * S.card) h :=
  HasDerivAt.fun_sum (fun S _ => deriv_weight h S)

lemma deriv_log (n : ℕ) (h : ℝ) :
    HasDerivAt (fun x => Real.log (partition n x)) (total n h) h := by
  rw [total_eq,avg_eq]
  exact (deriv_partition n h).log (partition_pos n h).ne'

lemma summed_cov (h : ℝ) (f : Family n → ℝ) :
    ∑ j, cov h f (bit j) = avg h (fun S => f S * S.card) - avg h f * total n h := by
  unfold cov total m
  rw [sum_sub_distrib, mul_sum, ← avg_sum]
  simp only [← mul_sum,bit_sum]

lemma deriv_avg (h : ℝ) (f : Family n → ℝ) :
    HasDerivAt (fun t => avg t f) (∑ j, cov h f (bit j)) h := by
  have hh : HasDerivAt (fun t => ∑ S, weight t S * f S)
      (∑ S, weight h S * S.card * f S) h :=
    HasDerivAt.fun_sum fun S _ => (deriv_weight h S).mul_const (f S)
  have he : ∑ S, weight h S * S.card * f S = ∑ S, weight h S * (f S * S.card) :=
    sum_congr rfl fun _ _ => by ring
  rw [summed_cov,total_eq]
  simp only [avg_eq]
  have hv := hh.div (deriv_partition n h) (partition_pos _ _).ne'
  rw [he] at hv
  convert hv using 1
  have hp := partition_pos n h
  field_simp

lemma deriv_total (n : ℕ) (h : ℝ) :
    HasDerivAt (total n) (susceptibility n h) h :=
  HasDerivAt.fun_sum fun i _ => deriv_avg h (bit i)

lemma avg_increasing (f : Family n → ℝ) (hf : Monotone f) (hf0 : ∀ S, 0 ≤ f S) :
    Monotone (fun h => avg h f) := by
  apply monotone_of_deriv_nonneg (fun h => (deriv_avg h f).differentiableAt)
  intro h
  rw [(deriv_avg h f).deriv]
  exact sum_nonneg fun i _ => cov_nonneg h f (bit i) hf (bit_mono _) hf0 (bit_nonneg _)

end
end Parity.Support

/- Conditional probabilities for one site and quantitative positive association. -/
namespace Parity.Support
open Finset Layers
noncomputable section
variable {n : ℕ} {h : ℝ}

def Window (h : ℝ) := -2 * Real.log 2 ≤ h ∧ h ≤ -Real.log 2
def odds (h : ℝ) (j : ℕ) := Real.exp h * (2:ℝ)^j
def q (h : ℝ) (j : ℕ) := odds h j / (1 + odds h j)
def Q (h : ℝ) (i : Site n) (S : Family n) := q h (jump i S)

lemma odds_pos (h : ℝ) (j : ℕ) : 0 < odds h j := by unfold odds; positivity
lemma exp_window (hw : Window h) : 1/4 ≤ Real.exp h ∧ Real.exp h ≤ 1/2 := by
  have h1 := Real.exp_le_exp.mpr hw.1
  have h2 := Real.exp_le_exp.mpr hw.2
  rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)] at h1
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)] at h2
  constructor <;> linarith

lemma odds_bounds (hw : Window h) {j : ℕ} (hj : j ≤ 2) :
    1/4 ≤ odds h j ∧ odds h j ≤ 2 := by
  obtain ⟨ha,hb⟩ := exp_window hw
  unfold odds
  interval_cases j <;> constructor <;> linarith

lemma q_bounds (hw : Window h) {j : ℕ} (hj : j ≤ 2) :
    1/5 ≤ q h j ∧ q h j ≤ 2/3 := by
  obtain ⟨ha,hb⟩ := odds_bounds hw hj
  have hp : 0 < 1 + odds h j := by linarith
  rw [q,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

lemma q_gap (hw : Window h) {j k : ℕ} (hle : j ≤ k) (hk : k ≤ 2) :
    (k:ℝ) - j ≤ 64 * (q h k - q h j) := by
  have hj := hle.trans hk
  obtain ⟨ha,hb⟩ := odds_bounds hw hj
  obtain ⟨hc,hd⟩ := odds_bounds hw hk
  have hdif : (k:ℝ) - j ≤ 4 * (odds h k - odds h j) := by
    have ht := (exp_window hw).1
    unfold odds
    interval_cases k <;> interval_cases j <;> norm_num at * <;> linarith
  have h1 : 0 < 1 + odds h j := by linarith
  have h2 : 0 < 1 + odds h k := by linarith
  have h3 : (1 + odds h k) * (1 + odds h j) ≤ 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hb)]
  have h4 : (j:ℝ) ≤ k := by exact_mod_cast hle
  have hh := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h4)
  unfold q
  rw [div_sub_div _ _ h2.ne' h1.ne', ← mul_div_assoc, le_div_iff₀ (mul_pos h2 h1)]
  linarith

lemma q_time {u v : ℝ} (huv : u ≤ v) (j : ℕ) : q u j ≤ q v j := by
  have ho : odds u j ≤ odds v j :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr huv) (by positivity)
  have hu := odds_pos u j
  have hv := odds_pos v j
  unfold q
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma Q_mono (hw : Window h) (i : Site n) : Monotone (Q h i) := by
  intro S T hs
  have hl := jump_mono i hs
  have hj : (jump i S : ℝ) ≤ jump i T := by exact_mod_cast hl
  unfold Q
  linarith [q_gap hw hl (jump_le i T)]

lemma Q_bounds (hw : Window h) (i : Site n) (S) : 1/5 ≤ Q h i S ∧ Q h i S ≤ 2/3 :=
  q_bounds hw (jump_le i S)

@[simp] lemma Q_insert (h : ℝ) (i : Site n) (S) : Q h i (insert i S) = Q h i S := by
  simp only [Q,jump_insert]
@[simp] lemma Q_erase (h : ℝ) (i : Site n) (S) : Q h i (S.erase i) = Q h i S := by
  simp only [Q,jump_erase]

def toggle (i : Site n) : Equiv.Perm (Family n) := by
  let f (S : Family n) := if i ∈ S then S.erase i else insert i S
  have inv (S : Family n) : f (f S) = S := by
    by_cases h : i ∈ S
    · simp [f,h]
    simp [f,h,erase_insert h]
  exact ⟨f,f,inv,inv⟩

lemma law_ratio (h : ℝ) (i : Site n) (S : Family n) :
    law h (insert i S) = law h (S.erase i) * odds h (jump i S) := by
  have hc : (insert i S).card = (S.erase i).card + 1 := by
    rw [← card_insert_of_notMem (notMem_erase i S), add_after_erase]
  unfold law weight odds
  rw [hc,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,rank_diff,pow_add]
  ring

lemma centered (h : ℝ) (i : Site n) (f : Family n → ℝ)
    (hf : ∀ S, f (insert i S) = f (S.erase i)) :
    avg h (fun S => (bit i S - Q h i S) * f S) = 0 := by
  let A (S : Family n) := law h S * ((bit i S - Q h i S) * f S)
  have hp (S : Family n) : A (insert i S) + A (S.erase i) = 0 := by
    unfold A
    rw [law_ratio,Q_insert,Q_erase,hf]
    simp only [bit,mem_insert_self,ite_true,notMem_erase,ite_false]
    have ho := odds_pos h (jump i S)
    unfold Q q
    field_simp
    ring
  have hz (S : Family n) : A S + A (toggle i S) = 0 := by
    change A S + A (if i ∈ S then S.erase i else insert i S) = 0
    by_cases hi : i ∈ S
    · simpa only [hi,ite_true,insert_eq_of_mem hi] using hp S
    · rw [ite_eq_right hi,add_comm]
      simpa only [erase_eq_of_notMem hi] using hp S
  have hs : (∑ S, A S) + (∑ S, A (toggle i S)) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun S _ => hz S
  rw [Equiv.sum_comp (toggle i) A] at hs
  change ∑ S, A S = 0
  linarith

lemma average_Q (h : ℝ) (i : Site n) : avg h (Q h i) = m h i := by
  have he := centered h i (fun _ => 1) (fun _ => rfl)
  simp only [mul_one,avg_sub] at he
  exact (sub_eq_zero.mp he).symm

lemma m_window (hw : Window h) (i : Site n) : 1/5 ≤ m h i ∧ m h i ≤ 2/3 := by
  rw [← average_Q]
  constructor
  · simpa using avg_mono h (f := fun _ => 1/5) (g := Q h i) (fun S => (Q_bounds hw i S).1)
  · simpa using avg_mono h (f := Q h i) (g := fun _ => 2/3) (fun S => (Q_bounds hw i S).2)

lemma Q_cov (h : ℝ) (i k : Site n) (hne : i ≠ k) :
    cov h (Q h i) (bit k) = K h i k := by
  have he := centered h i (bit k) (fun S => by simp [bit,Ne.symm hne])
  simp only [sub_mul,avg_sub] at he
  rw [K,cov,cov,average_Q,sub_eq_zero.mp he]
  rfl

def changeAt (f : Family n → ℝ) (i : Site n) (S : Family n) :=
  f (insert i S) - f (S.erase i)

lemma resample (h : ℝ) (i : Site n) (f : Family n → ℝ) :
    cov h f (bit i) - cov h f (Q h i) =
      avg h (fun S => Q h i S * (1-Q h i S) * changeAt f i S) := by
  let g := fun S => f (S.erase i) + (1 - Q h i S) * changeAt f i S
  have hg : ∀ S, g (insert i S) = g (S.erase i) := by
    intro S
    simp [g,changeAt]
  have he := centered h i g hg
  have hpt (S : Family n) :
      (bit i S - Q h i S) * g S =
      (f S * bit i S - f S * Q h i S) - Q h i S * (1-Q h i S) * changeAt f i S := by
    unfold g changeAt bit
    by_cases hs : i ∈ S
    · rw [ite_eq_left hs,insert_eq_of_mem hs]
      ring
    · rw [ite_eq_right hs,erase_eq_of_notMem hs]
      ring
  simp only [hpt,avg_sub] at he
  unfold cov
  rw [average_Q]
  unfold m
  linarith

lemma change_le (hw : Window h) (i : Site n) (f : Family n → ℝ)
    (hf : Monotone f) (hf0 : ∀ S, 0 ≤ f S) :
    avg h (changeAt f i) ≤ 16 * cov h f (bit i) := by
  have hc := cov_nonneg h f (Q h i) hf (Q_mono hw i) hf0
    (fun S => by linarith [(Q_bounds hw i S).1])
  have he : avg h (changeAt f i) ≤
      avg h (fun S => 16 * (Q h i S * (1-Q h i S) * changeAt f i S)) := by
    refine avg_mono h fun S => ?_
    obtain ⟨hl,hu⟩ := Q_bounds hw i S
    have hd : 0 ≤ changeAt f i S :=
      sub_nonneg.mpr (hf (show S.erase i ⊆ insert i S from
        (erase_subset _ _).trans (subset_insert _ _)))
    have ht : 1 ≤ 16 * (Q h i S * (1-Q h i S)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    nlinarith [mul_le_mul_of_nonneg_right ht hd]
  rw [avg_mul,← resample] at he
  linarith

end
end Parity.Support

/- Concentration of each local dimension from concentration of its two cuts. -/
namespace Parity.Support
open Finset Layers
noncomputable section
variable {n : ℕ} {h : ℝ}

def above (i : Site n) (a : ℕ) (S : Family n) : Prop := a ≤ jump i S
instance decAbove (i : Site n) (a : ℕ) : DecidablePred (above i a) :=
  fun S => Nat.decLe a (jump i S)
def cut (i : Site n) (a : ℕ) (S : Family n) : ℝ := if above i a S then 1 else 0
def p (h : ℝ) (i : Site n) (a : ℕ) := avg h (cut i a)
def variance (h : ℝ) (i : Site n) (a : ℕ) := p h i a * (1 - p h i a)
def err (h : ℝ) (i : Site n) (d : ℕ) := avg h (fun S => |(jump i S : ℝ) - d|)

lemma cut_eq (i : Site n) (a : ℕ) (S) :
    cut i a S = if a ≤ jump i S then 1 else 0 := by
  by_cases h : a ≤ jump i S <;> simp [cut,above,h]

lemma cut_bounds (i : Site n) (a : ℕ) (S) :
    0 ≤ cut i a S ∧ cut i a S ≤ 1 := by unfold cut; split <;> norm_num

lemma p_bounds (h : ℝ) (i : Site n) (a : ℕ) : 0 ≤ p h i a ∧ p h i a ≤ 1 := by
  refine ⟨avg_nonneg h (fun S => (cut_bounds i a S).1), ?_⟩
  simpa [p] using avg_mono h (f := cut i a) (g := fun _ => 1)
    (fun S => (cut_bounds i a S).2)

lemma p_eq (h : ℝ) (i : Site n) (a : ℕ) :
    p h i a = MonotoneLaw.P (law h) (above i a) := by
  simp only [p,avg,cut,MonotoneLaw.P,mul_ite,mul_one,mul_zero]

lemma cond_bit (h : ℝ) (k : Site n) (f : Family n → ℝ) :
    MonotoneLaw.cond (law h) f {k} {k} = avg h (fun S => f S * bit k S) / m h k ∧
    MonotoneLaw.cond (law h) f {k} ∅ =
      (avg h f - avg h (fun S => f S * bit k S)) / (1 - m h k) := by
  have ha (S : Family n) : S ∩ {k} = {k} ↔ k ∈ S := by
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [inter_singleton_of_notMem hk,hk]
  have hb (S : Family n) : S ∩ {k} = ∅ ↔ k ∉ S := by
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [inter_singleton_of_notMem hk,hk]
  have hc : (∑ S : Family n, if k ∉ S then law h S else 0) = 1 - m h k := by
    rw [← law_sum n h,m,avg,← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by by_cases hk : k ∈ S <;> simp [bit,hk]
  have hd : (∑ S, if k ∉ S then law h S * f S else 0) =
      avg h f - avg h (fun S => f S * bit k S) := by
    rw [avg,avg,← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by by_cases hk : k ∈ S <;> simp [bit,hk]
  unfold MonotoneLaw.cond MonotoneLaw.fiber
  simp only [sum_filter,ha,hb,hd,hc]
  simp only [m,avg,bit,mul_ite,mul_one,mul_zero,and_self]

lemma inf_eq (hw : Window h) (i k : Site n) (a : ℕ) :
    MonotoneLaw.inf (law h) (above i a) k =
      cov h (cut i a) (bit k) / (m h k * (1 - m h k)) := by
  obtain ⟨he,hf⟩ := cond_bit h k (cut i a)
  obtain ⟨hl,hu⟩ := m_window hw k
  have hp : 0 < m h k := by linarith
  have hp' : 0 < 1 - m h k := by linarith
  change MonotoneLaw.cond (law h) (cut i a) {k} {k} -
    MonotoneLaw.cond (law h) (cut i a) {k} ∅ = _
  rw [he,hf,cov,show avg h (bit k) = m h k from rfl]
  field_simp
  ring

lemma cut_cov (hw : Window h) (i k : Site n) (hne : i ≠ k) (a : ℕ) :
    cov h (cut i a) (bit k) ≤ 64 * K h i k := by
  let g (S : Family n) := 64 * Q h i S - cut i a S
  have hg : Monotone g := by
    intro S T hst
    have hl := jump_mono i hst
    have h1 := q_gap hw hl (jump_le i T)
    have h2 : cut i a T - cut i a S ≤ (jump i T:ℝ) - jump i S := by
      have hs : (jump i S:ℝ) ≤ jump i T := by exact_mod_cast hl
      rw [cut_eq,cut_eq]
      split_ifs <;> try linarith
      have hlt : (jump i S:ℝ) + 1 ≤ jump i T := by
        exact_mod_cast (show jump i S + 1 ≤ jump i T by omega)
      linarith
    unfold g Q
    linarith
  have hg0 (S) : 0 ≤ g S := by
    unfold g
    linarith [(Q_bounds hw i S).1,(cut_bounds i a S).2]
  have hu := cov_nonneg h g (bit k) hg (bit_mono k) hg0 (bit_nonneg k)
  rw [← Q_cov h i k hne]
  unfold g cov at hu
  simp only [sub_mul,mul_assoc,avg_sub,avg_mul] at hu
  unfold cov
  linarith

lemma inf_le (hw : Window h) (i k : Site n) (hne : i ≠ k) (a : ℕ) :
    MonotoneLaw.inf (law h) (above i a) k ≤ 1024 * K h i k := by
  obtain ⟨hl,hu⟩ := m_window hw k
  have ht : 1/16 ≤ m h k * (1 - m h k) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rw [inf_eq hw,div_le_iff₀ (by linarith : 0 < m h k * (1 - m h k))]
  linarith [cut_cov hw i k hne a, mul_le_mul_of_nonneg_left ht (K_nonneg h i k)]

lemma round_cut (h : ℝ) (i : Site n) (a : ℕ) :
    ∃ b : ℕ, b ≤ 1 ∧ avg h (fun S => |cut i a S - b|) ≤ 2 * variance h i a := by
  obtain ⟨hl,hu⟩ := p_bounds h i a
  by_cases hle : p h i a ≤ 1/2
  · refine ⟨0,by decide,?_⟩
    simp only [Nat.cast_zero,sub_zero,abs_of_nonneg (cut_bounds i a _).1]
    change p h i a ≤ _
    unfold variance
    nlinarith
  · refine ⟨1,by decide,?_⟩
    have he (S) : |cut i a S - ((1:ℕ):ℝ)| = 1 - cut i a S := by
      rw [Nat.cast_one,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (cut_bounds i a S).2)]
    simp only [he,avg_sub,avg_const]
    change 1 - p h i a ≤ _
    unfold variance
    nlinarith

lemma round_jump (h : ℝ) (i : Site n) :
    ∃ d : ℕ, d ≤ 2 ∧ err h i d ≤ 2 * (variance h i 1 + variance h i 2) := by
  obtain ⟨b,hb,hb'⟩ := round_cut h i 1
  obtain ⟨c,hc,hc'⟩ := round_cut h i 2
  refine ⟨b+c,by omega,?_⟩
  have he (S) : (jump i S : ℝ) = cut i 1 S + cut i 2 S := by
    have hl := jump_le i S
    rw [cut_eq,cut_eq]
    interval_cases jump i S <;> norm_num
  calc
    _ ≤ avg h (fun S => |cut i 1 S - b| + |cut i 2 S - c|) := by
      refine avg_mono h fun S => ?_
      rw [he,Nat.cast_add,add_sub_add_comm]
      exact abs_add_le _ _
    _ ≤ _ := by rw [avg_add]; linarith

end
end Parity.Support

namespace Parity.Support
open Finset Layers Module
noncomputable section
variable {n : ℕ}

private def lowerFace (z : Fin n) : Word n →ₗ[Bit] Word n where
  toFun x i := if z ∈ i then 0 else x (flipSite z i)
  map_add' := by intros; ext i; by_cases hi : z ∈ i <;> simp [hi]
  map_smul' := by intros; ext i; by_cases hi : z ∈ i <;> simp [hi]

private lemma lower_apply (z : Fin n) (x : Word n) (i : Site n) :
    lowerFace z x i = if z ∈ i then 0 else x (flipSite z i) := rfl

private lemma lower_comm (z : Fin n) (x : Word n) :
    D n (lowerFace z x) = lowerFace z (D n x) := by
  ext i
  rw [D_apply, lower_apply]
  by_cases hi : z ∈ i
  · rw [ite_eq_left hi]
    exact sum_eq_zero fun j hj => by
      rw [lower_apply, ite_eq_left ((mem_filter.mp hj).2.1 hi)]
  rw [ite_eq_right hi, D_apply, sum_filter, sum_filter]
  refine Fintype.sum_equiv (flipSite z) _ _ ?_
  intro j
  rw [lower_apply]
  by_cases hj : z ∈ j
  · have h : ¬ flipSite z i ⊂ flipSite z j :=
      fun h => (mem_flipSite z j).mp (h.1 ((mem_flipSite z i).mpr hi)) hj
    simp [h,hj]
  have eq : flipSite z i ⊂ flipSite z j ↔ i ⊂ j := by
    simp only [flipSite_apply, ite_eq_right hi, ite_eq_right hj, Finset.ssubset_def,
      insert_subset_insert_iff hi, insert_subset_insert_iff hj]
  simp [eq,hj]

private def faceU (z : Fin n) (S T : Family n) :=
  S.filter fun i => z ∉ i ∨ flipSite z i ∈ T

private def faceV (z : Fin n) (S T : Family n) :=
  T ∪ univ.filter fun i => z ∉ i ∧ flipSite z i ∈ S

private lemma face_card (z : Fin n) (S T : Family n) :
    S.card + T.card = (faceU z S T).card + (faceV z S T).card := by
  have he : (S \ faceU z S T).card = (faceV z S T \ T).card := by
    apply card_equiv (flipSite z)
    intro i
    by_cases hi : z ∈ i <;> by_cases hs : i ∈ S <;> by_cases ht : flipSite z i ∈ T <;>
      simp [faceU, faceV, hi, hs, ht]
  rw [card_sdiff_of_subset (show faceU z S T ⊆ S from filter_subset _ _),
    card_sdiff_of_subset (show T ⊆ faceV z S T from subset_union_left)] at he
  have h₁ : (faceU z S T).card ≤ S.card := card_le_card (filter_subset _ _)
  have h₂ : T.card ≤ (faceV z S T).card := card_le_card subset_union_left
  omega

private lemma face_rank (z : Fin n) (S T : Family n) :
    r S + r T ≤ r (faceU z S T) + r (faceV z S T) := by
  let f : short S × short T →ₗ[Bit] Word n :=
    { toFun := fun p => lowerFace z p.1.val + p.2.val
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add] }
  have hr : LinearMap.range f ≤ short (faceV z S T) := by
    rintro _ ⟨⟨x,y⟩,rfl⟩ i hi
    change (lowerFace z x.val + y.val) i = 0 ∧ D n (lowerFace z x.val + y.val) i = 0
    simp only [faceV,mem_union,mem_filter,mem_univ,true_and,not_or] at hi
    obtain ⟨hy,dy⟩ := y.property i hi.1
    by_cases hz : z ∈ i
    · simp [lower_comm,lower_apply,hz,hy,dy]
    obtain ⟨hx,dx⟩ := x.property (flipSite z i) (fun h => hi.2 ⟨hz,h⟩)
    simp [lower_comm,lower_apply,hz,hy,dy,hx,dx]
  let g : LinearMap.ker f →ₗ[Bit] Word n :=
    { toFun := fun p => p.val.1.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he (p : LinearMap.ker f) : lowerFace z p.val.1.val + p.val.2.val = 0 := p.property
  have hinj : Function.Injective g := by
    intro p q h
    change p.val.1.val = q.val.1.val at h
    apply Subtype.ext
    refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
    have hp := he p
    rw [h] at hp
    exact add_left_cancel (hp.trans (he q).symm)
  have hg : LinearMap.range g ≤ short (faceU z S T) := by
    rintro _ ⟨p,rfl⟩ i hi
    change p.val.1.val i = 0 ∧ D n p.val.1.val i = 0
    by_cases hs : i ∈ S
    · simp only [faceU, mem_filter, hs, true_and, not_or, Decidable.not_not] at hi
      obtain ⟨hz,ht⟩ := hi
      obtain ⟨hy,dy⟩ := p.val.2.property (flipSite z i) ht
      have ha := congrFun (he p) (flipSite z i)
      have hb := congrFun (congrArg (D n) (he p)) (flipSite z i)
      simp only [Pi.add_apply, lower_apply, mem_flipSite, hz, not_true_eq_false, ↓reduceIte,
        flipSite_flip, hy, add_zero, Pi.zero_apply, map_add, lower_comm, dy, map_zero] at ha hb
      exact ⟨ha,hb⟩
    exact p.val.1.property i hs
  have h₁ := Submodule.finrank_mono hr
  have h₂ := Submodule.finrank_mono hg
  rw [LinearMap.finrank_range_of_inj hinj] at h₂
  have hf := f.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hf
  unfold r
  omega

private def faceE (S : Family n) : Family n × Family n := (S,∅)
private def faceG (z : Fin n) (T : Family n) : Family n × Family n :=
  (univ.filter fun i => z ∉ i ∨ flipSite z i ∈ T, T.filter fun i => z ∈ i)

private lemma faceG_inj (z : Fin n) : Function.Injective (faceG z) := by
  intro S T h
  ext i
  by_cases hi : z ∈ i
  · simpa [faceG,hi] using (show i ∈ (faceG z S).2 ↔ i ∈ (faceG z T).2 by rw [h])
  simpa [faceG,hi] using (show flipSite z i ∈ (faceG z S).1 ↔
    flipSite z i ∈ (faceG z T).1 by rw [h])

private lemma face_meet (z : Fin n) (S T : Family n) :
    faceE S ⊓ faceG z T = faceE (faceU z S T) := by
  apply Prod.ext
  · change S ∩ (faceG z T).1 = faceU z S T
    ext i
    simp [faceG,faceU]
  · change ∅ ∩ (faceG z T).2 = ∅
    simp

private lemma face_join (z : Fin n) (S T : Family n) :
    faceE S ⊔ faceG z T = faceG z (faceV z S T) := by
  apply Prod.ext
  · change S ∪ (faceG z T).1 = (faceG z (faceV z S T)).1
    ext i
    by_cases hi : z ∈ i <;> simp [faceG,faceV,hi,or_comm]
  · change ∅ ∪ (faceG z T).2 = (faceG z (faceV z S T)).2
    ext i
    by_cases hi : z ∈ i <;> simp [faceG,faceV,hi]

private lemma face_four (z : Fin n) (a b c d : Family n → ℝ)
    (ha : ∀ S, 0 ≤ a S) (hb : ∀ S, 0 ≤ b S) (hc : ∀ S, 0 ≤ c S) (hd : ∀ S, 0 ≤ d S)
    (hle : ∀ S T, a S * b T ≤ c (faceU z S T) * d (faceV z S T)) :
    (∑ S, a S) * (∑ T, b T) ≤ (∑ S, c S) * (∑ T, d T) := by
  classical
  let lift (e : Family n → Family n × Family n) (f : Family n → ℝ) (p : Family n × Family n) :=
    ∑ S, if e S = p then f S else 0
  have hs (e) (f) : ∑ p, lift e f p = ∑ S, f S := by
    unfold lift
    rw [sum_comm]
    simp
  have hpos (e : Family n → Family n × Family n) (f : Family n → ℝ) (hf : ∀ S, 0 ≤ f S) (p) :
      0 ≤ lift e f p := by
    apply sum_nonneg
    intro S _
    split
    · apply hf
    · exact le_rfl
  have hev (e : Family n → Family n × Family n) (he : Function.Injective e) (f) (S) :
      lift e f (e S) = f S := by simp [lift,he.eq_iff]
  have hz (e : Family n → Family n × Family n) (f : Family n → ℝ) (p : Family n × Family n)
      (hp : ¬ ∃ S, e S = p) : lift e f p = 0 :=
    sum_eq_zero fun S _ => ite_eq_right (fun h => hp ⟨S,h⟩)
  have hE : Function.Injective (faceE (n := n)) := fun _ _ h => congrArg Prod.fst h
  rw [← hs faceE a,← hs (faceG z) b,← hs faceE c,← hs (faceG z) d]
  refine four_functions_theorem_univ _ _ _ _ (hpos _ _ ha) (hpos _ _ hb)
    (hpos _ _ hc) (hpos _ _ hd) ?_
  intro p q
  have hr := mul_nonneg (hpos faceE c hc (p ⊓ q)) (hpos (faceG z) d hd (p ⊔ q))
  by_cases hp : ∃ S, faceE S = p
  · by_cases hq : ∃ T, faceG z T = q
    · obtain ⟨S,rfl⟩ := hp
      obtain ⟨T,rfl⟩ := hq
      rw [face_meet,face_join,hev _ hE,hev _ (faceG_inj z),hev _ hE,hev _ (faceG_inj z)]
      exact hle S T
    rwa [hz _ _ _ hq,mul_zero]
  rwa [hz _ _ _ hp,zero_mul]

private lemma face_avg (h : ℝ) (z : Fin n) (i : Site n) (hi : z ∈ i)
    (a b : Family n → ℝ) (ha : ∀ S, 0 ≤ a S) (hb : ∀ T, 0 ≤ b T)
    (hu : ∀ S T, a (faceU z S T) = a S) (hv : ∀ S T, b (faceV z S T) = b T) :
    avg h (fun S => bit i S * a S) * avg h b ≤
      avg h a * avg h (fun T => bit (flipSite z i) T * b T) := by
  unfold avg
  refine face_four z _ _ _ _ (fun S => mul_nonneg (law_pos h S).le
    (mul_nonneg (bit_nonneg _ _) (ha S))) (fun T => mul_nonneg (law_pos h T).le (hb T))
    (fun S => mul_nonneg (law_pos h S).le (ha S))
    (fun T => mul_nonneg (law_pos h T).le (mul_nonneg (bit_nonneg _ _) (hb T))) ?_
  intro S T
  have hl : law h S * law h T ≤ law h (faceU z S T) * law h (faceV z S T) := by
    unfold law
    rw [div_mul_div_comm,div_mul_div_comm]
    exact div_le_div_of_nonneg_right (weight_compare h _ _ _ _ (face_card z S T)
      (face_rank z S T)) (mul_self_nonneg _)
  have hx : bit i S ≤ bit (flipSite z i) (faceV z S T) := by
    by_cases hs : i ∈ S
    · simp [bit,hs,faceV,hi]
    rw [bit,ite_eq_right hs]
    exact bit_nonneg _ _
  simp only [hu,hv]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (law h (faceU z S T)), mul_assoc (bit i S),
    mul_left_comm (a S)]
  exact mul_le_mul hl (mul_le_mul_of_nonneg_right hx (mul_nonneg (ha S) (hb T)))
    (mul_nonneg (bit_nonneg _ _) (mul_nonneg (ha S) (hb T)))
    (mul_nonneg (law_pos _ _).le (law_pos _ _).le)

private lemma face_mean (h : ℝ) (z : Fin n) (i : Site n) (hi : z ∈ i) :
    m h i ≤ m h (flipSite z i) := by
  simpa [m] using face_avg h z i hi (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ _ => rfl) (fun _ _ => rfl)

lemma face_bound (h : ℝ) (z : Fin n) (i k : Site n) (hi : z ∈ i) (hk : z ∉ k) :
    K h i k ≤ m h (flipSite z i) - m h i := by
  have hh := face_avg h z i hi (bit k) (fun _ => 1) (bit_nonneg k) (fun _ => zero_le_one)
    (fun S T => by simp [bit,faceU,hk]) (fun _ _ => rfl)
  simp only [avg_const,mul_one] at hh
  have he := mul_le_of_le_one_right (sub_nonneg.mpr (face_mean h z i hi)) (m_bounds h k).2
  unfold K cov m
  unfold m at he
  linarith

lemma face_bound_bottom (h : ℝ) (z : Fin n) (i k : Site n) (hi : z ∉ i) (hk : z ∈ k) :
    K h i k ≤ m h i - m h (flipSite z i) := by
  have hz := (mem_flipSite z i).mpr hi
  have hh := face_avg h z (flipSite z i) hz (fun _ => 1) (fun T => 1 - bit k T)
    (fun _ => zero_le_one) (fun T => by unfold bit; split <;> norm_num)
    (fun _ _ => rfl) (fun S T => by simp [faceV,bit,hk])
  simp only [flipSite_flip,mul_one,avg_const,one_mul,mul_sub,avg_sub] at hh
  have hm := face_mean h z _ hz
  rw [flipSite_flip] at hm
  have he := mul_nonneg (sub_nonneg.mpr hm) (m_bounds h k).1
  unfold K cov m
  unfold m at he
  linarith

end
end Parity.Support

namespace Parity.Support
open Finset Layers
noncomputable section
variable {n : ℕ}

/- Coordinate relabeling commutes with the strict zeta transform. -/
private lemma D_perm (e : Equiv.Perm (Fin n)) (x : Word n) (i : Site n) :
    D n (x ∘ e.finsetCongr) i = D n x (e.finsetCongr i) := by
  rw [D_apply, D_apply, sum_filter, sum_filter]
  refine Fintype.sum_equiv e.finsetCongr _ _ ?_
  intro j
  simp only [Function.comp_apply, Equiv.finsetCongr_apply, Finset.ssubset_def,
    Finset.map_subset_map]

private lemma r_perm_le (e : Equiv.Perm (Fin n)) (S : Family n) :
    r (e.finsetCongr.finsetCongr S) ≤ r S := by
  let L : short (e.finsetCongr.finsetCongr S) →ₗ[Bit] short S :=
    { toFun := fun x => ⟨x.val ∘ e.finsetCongr, by
        intro i hi
        have h : e.finsetCongr i ∉ e.finsetCongr.finsetCongr S :=
          fun h => hi ((Finset.mem_map' e.finsetCongr.toEmbedding).mp h)
        rw [D_perm]
        exact x.property _ h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro x y he
  apply Subtype.ext
  funext i
  obtain ⟨j, rfl⟩ := e.finsetCongr.surjective i
  exact congrFun (congrArg Subtype.val he) j

lemma law_perm (h : ℝ) (e : Equiv.Perm (Fin n)) (S : Family n) :
    law h (e.finsetCongr.finsetCongr S) = law h S := by
  have hr : r (e.finsetCongr.finsetCongr S) = r S := by
    apply le_antisymm (r_perm_le e S)
    have aux := r_perm_le e.symm (e.finsetCongr.finsetCongr S)
    change r (e.finsetCongr.finsetCongr.symm (e.finsetCongr.finsetCongr S)) ≤ _ at aux
    rwa [Equiv.symm_apply_apply] at aux
  unfold law weight
  rw [hr, Equiv.finsetCongr_apply e.finsetCongr, card_map]

lemma m_card (h : ℝ) (i j : Site n) (hij : i.card = j.card) : m h i = m h j := by
  obtain ⟨e, he⟩ := Symmetry.transitive i j hij
  change e.finsetCongr i = j at he
  subst j
  unfold m avg
  refine Fintype.sum_equiv e.finsetCongr.finsetCongr _ _ ?_
  intro S
  rw [law_perm]
  have hm : e.finsetCongr i ∈ e.finsetCongr.finsetCongr S ↔ i ∈ S :=
    Finset.mem_map' e.finsetCongr.toEmbedding
  simp only [bit, hm]

/-- The marginal by layer, padded with 1 below and 0 above. -/
private def profile (n : ℕ) (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => if a : ∃ i : Site n, i.card = k then m h a.choose else 0

private lemma profile_at (h : ℝ) (i : Site n) :
    profile n h (i.card + 1) = m h i := by
  have a : ∃ j : Site n, j.card = i.card := ⟨i, rfl⟩
  rw [profile, dite_eq_left a]
  exact m_card h _ _ a.choose_spec

private lemma profile_bounds (n : ℕ) (h : ℝ) (k : ℕ) :
    0 ≤ profile n h k ∧ profile n h k ≤ 1 := by
  cases k with
  | zero => simp [profile]
  | succ k =>
    rw [profile]
    split
    · exact m_bounds _ _
    · simp

private lemma profile_step (n : ℕ) (h : ℝ) (k : ℕ) :
    profile n h (k+1) ≤ profile n h k := by
  by_cases a : ∃ i : Site n, i.card = k
  · obtain ⟨i, rfl⟩ := a
    rw [profile_at]
    by_cases he : i = ∅
    · subst i
      simpa [profile] using (m_bounds h (∅ : Site n)).2
    obtain ⟨z, hz⟩ := Finset.ne_empty_iff_nonempty.mp he
    have hc : (i.erase z).card + 1 = i.card := card_erase_add_one hz
    have hm := profile_at h (i.erase z)
    rw [hc] at hm
    rw [hm]
    have hb := face_bound h z i (i.erase z) hz (notMem_erase _ _)
    rw [flipSite_apply, ite_eq_left hz] at hb
    exact sub_nonneg.mp ((K_nonneg _ _ _).trans hb)
  · rw [profile, dite_eq_right a]
    exact (profile_bounds n h k).1

def gap (h : ℝ) (i : Site n) : ℝ := profile n h i.card - profile n h (i.card+2)

lemma gap_nonneg (h : ℝ) (i : Site n) : 0 ≤ gap h i :=
  sub_nonneg.mpr ((profile_step n h (i.card+1)).trans (profile_step n h i.card))

lemma flip_gap (h : ℝ) (z : Fin n) (i : Site n) :
    |m h i - m h (flipSite z i)| ≤ gap h i := by
  have hd := profile_step n h i.card
  have hu := profile_step n h (i.card+1)
  rw [← profile_at h i, ← profile_at h (flipSite z i), flipSite_apply, gap]
  by_cases hz : z ∈ i
  · rw [ite_eq_left hz, card_erase_add_one hz, abs_of_nonpos (sub_nonpos.mpr hd)]
    linarith
  · rw [ite_eq_right hz, card_insert_of_notMem hz, abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith

lemma K_gap (h : ℝ) (i j : Site n) (hne : i ≠ j) : K h i j ≤ gap h i := by
  have hn : ¬ ∀ z, z ∈ i ↔ z ∈ j := fun h => hne (Finset.ext h)
  obtain ⟨z, hz⟩ := not_forall.mp hn
  by_cases hi : z ∈ i
  · have hj : z ∉ j := fun hj => hz (iff_of_true hi hj)
    have hf := flip_gap h z i
    rw [abs_sub_comm] at hf
    exact (face_bound h z i j hi hj).trans ((le_abs_self _).trans hf)
  · have hj : z ∈ j := by by_contra h'; exact hz (iff_of_false hi h')
    exact (face_bound_bottom h z i j hi hj).trans ((le_abs_self _).trans (flip_gap h z i))

private lemma profile_sum (n : ℕ) (h : ℝ) :
    ∑ k ∈ range (n+1), (profile n h k - profile n h (k+2)) ≤ 2 := by
  let g := fun k => profile n h k + profile n h (k+1)
  have he (k : ℕ) : profile n h k - profile n h (k+2) = g k - g (k+1) := by
    unfold g
    ring
  simp_rw [he]
  rw [sum_range_sub']
  unfold g
  linarith [(profile_bounds n h 0).2, (profile_bounds n h 1).2,
    (profile_bounds n h (n+1)).1, (profile_bounds n h (n+1+1)).1]

lemma gap_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h : ℝ, (∑ i : Site n, gap h i) ≤ ε * (2:ℝ)^n := by
  obtain ⟨P, hP⟩ := exists_nat_gt (2 / ε)
  have hp : 2 ≤ (P : ℝ) * ε := ((div_lt_iff₀ hε).mp hP).le
  filter_upwards [Symmetry.small_layers P] with n hn
  intro h
  let d := fun k => profile n h k - profile n h (k+2)
  have hd (k : ℕ) : 0 ≤ d k :=
    sub_nonneg.mpr ((profile_step n h (k+1)).trans (profile_step n h k))
  have hc (k : ℕ) : (n.choose k : ℝ) ≤ ε * 2^n / 2 := by
    have ht : (P : ℝ) * n.choose k ≤ 2^n := by exact_mod_cast hn k
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    calc
      _ ≤ (n.choose k : ℝ) * (P * ε) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ε * (P * (n.choose k : ℝ)) := by ring
      _ ≤ ε * 2^n := mul_le_mul_of_nonneg_left ht hε.le
  have hs := Finset.sum_powerset_apply_card d (x := (univ : Site n))
  rw [powerset_univ, card_univ, Fintype.card_fin] at hs
  simp only [nsmul_eq_mul] at hs
  change (∑ i : Site n, d i.card) ≤ _
  rw [hs]
  calc
    _ ≤ ∑ k ∈ range (n+1), ε * 2^n / 2 * d k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc k) (hd k)
    _ = ε * 2^n / 2 * ∑ k ∈ range (n+1), d k := (mul_sum _ _ _).symm
    _ ≤ ε * 2^n / 2 * 2 := mul_le_mul_of_nonneg_left (profile_sum n h) (by positivity)
    _ = ε * 2^n := by ring

end
end Parity.Support

/- Homogeneous counts and the finite variational bound for the support law. -/
namespace Parity.Support
open Finset Layers
noncomputable section
variable {n : ℕ}

private lemma short_count (T : Family n) :
    (univ.filter (fun x : Word n => T ⊆ Labels.zeroSites (D n) x)).card = 2 ^ r Tᶜ := by
  classical
  let := Fintype.ofFinite (short Tᶜ)
  have hc : Fintype.card (short Tᶜ) =
      (univ.filter (fun x : Word n => T ⊆ Labels.zeroSites (D n) x)).card := by
    apply Fintype.card_of_subtype
    intro x
    simp only [mem_filter, mem_univ, true_and]
    change T ⊆ Labels.zeroSites (D n) x ↔ ∀ i, i ∉ Tᶜ → x i = 0 ∧ D n x i = 0
    simp only [Finset.subset_iff, Labels.zeroSites, mem_filter, mem_univ, true_and,
      mem_compl, not_not]
  rw [← hc, Module.card_eq_pow_finrank (K := Bit), show Fintype.card Bit = 2 from ZMod.card 2]
  rfl

private lemma sum_zero_sites (n : ℕ) :
    ∑ x : Word n, 3 ^ (Labels.zeroSites (D n) x).card =
      ∑ T : Family n, (2:ℕ)^T.card * 2 ^ r Tᶜ := by
  have expand (Z : Family n) : (3:ℕ)^Z.card =
      ∑ T : Family n, if T ⊆ Z then 2 ^ T.card else 0 := by
    have hp : univ.filter (fun T : Family n => T ⊆ Z) = Z.powerset := by ext; simp
    rw [← sum_filter, hp]
    simpa using (prod_one_add (f := fun _ => (2 : ℕ)) Z)
  simp only [expand]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, short_count, mul_comm]

lemma count_le_partition (n : ℕ) :
    ((OMA.OddUpperCounts.F n).card : ℝ) ≤ partition n (-Real.log 2) := by
  have hc : (Labels.solutions (D n)).card = (OMA.OddUpperCounts.F n).card := by
    rw [count_words]
    rfl
  have h := Labels.count_le (D n)
  rw [hc, sum_zero_sites] at h
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^Fintype.card (Site n) by positivity)
  calc
    _ ≤ ∑ T : Family n, (2:ℝ)^T.card * 2 ^ r Tᶜ := by exact_mod_cast h
    _ = _ := by
      rw [partition, sum_mul]
      refine Fintype.sum_bijective (fun T : Family n => Tᶜ)
        (Function.Involutive.bijective (fun T => compl_compl T)) _ _ fun T => ?_
      unfold weight
      rw [mul_comm (-Real.log 2), Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num),
        inv_pow, ← card_add_card_compl T, pow_add]
      field_simp

private lemma site_factor (k : ℕ) (hk : k ≤ 2) :
    1 + Real.exp (k * Real.log 2 - Real.log 2) ≤
      Real.exp (Real.log (3/2) + k * Real.log 2 / 2) := by
  have hx : Real.exp (k * Real.log 2 - Real.log 2) = (2:ℝ)^k / 2 := by
    rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hy : Real.exp (Real.log (3/2) + k * Real.log 2 / 2) ^ 2 =
      (3/2 : ℝ)^2 * 2^k := by
    rw [sq, ← Real.exp_add, show Real.log (3/2) + k * Real.log 2 / 2 +
        (Real.log (3/2) + k * Real.log 2 / 2) =
        (Real.log (3/2) + Real.log (3/2)) + k * Real.log 2 by ring,
      Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num), sq]
  rw [hx]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [hy]
  interval_cases k <;> norm_num

private lemma sum_exp_sites (d : Site n → ℕ) (hd : ∀ i, d i ≤ 2) :
    ∑ S : Family n, Real.exp (∑ i ∈ S, ((d i : ℝ) * Real.log 2 - Real.log 2)) ≤
      Real.exp ((2:ℝ)^n * Real.log (3/2) + (∑ i, (d i : ℝ)) * Real.log 2 / 2) := by
  let a (i : Site n) := (d i : ℝ) * Real.log 2 - Real.log 2
  let b (i : Site n) := Real.log (3/2) + (d i : ℝ) * Real.log 2 / 2
  calc
    _ = ∏ i, (Real.exp (a i) + 1) := by
      rw [Fintype.prod_add]
      simp only [a, Real.exp_sum, prod_const_one, mul_one]
    _ ≤ ∏ i, Real.exp (b i) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [add_comm]
      exact site_factor _ (hd i)
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [b, sum_add_distrib, sum_const, card_univ, site_card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, ← sum_div, ← sum_mul]

lemma entropy (h : ℝ) (hh : h ≤ -Real.log 2) (d : Site n → ℕ) (hd : ∀ i, d i ≤ 2) :
    Real.log (partition n h) ≤ (2:ℝ)^n * Real.log (3/2) + Real.log 2 *
      (avg h (fun S => (r S : ℝ) + ∑ i ∈ Sᶜ, (d i : ℝ)) - (∑ i, (d i : ℝ)) / 2) := by
  let L := (2:ℝ)^n * Real.log (3/2)
  let A := ∑ i, (d i : ℝ)
  let g (S : Family n) := (r S : ℝ) + ∑ i ∈ Sᶜ, (d i : ℝ)
  let t (S : Family n) := Real.log (partition n h) - L - Real.log 2 * (g S - A / 2)
  have point (S : Family n) :
      law h S * (t S + 1) ≤ Real.exp (∑ i ∈ S, ((d i : ℝ) * Real.log 2 - Real.log 2)) /
        Real.exp (L + A * Real.log 2 / 2) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (law_pos h S).le)
    have hw : law h S = Real.exp (h * S.card + r S * Real.log 2 - Real.log (partition n h)) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num),
        Real.exp_log (partition_pos _ _)]
      rfl
    rw [hw, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp, sum_sub_distrib,
      sum_const, nsmul_eq_mul, ← sum_mul]
    have hA : (∑ i ∈ S, (d i : ℝ)) + (∑ i ∈ Sᶜ, (d i : ℝ)) = A :=
      sum_add_sum_compl S _
    unfold t g
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) S.card),
      congrArg (fun z => z * Real.log 2) hA]
  have ha : avg h (fun S => t S + 1) ≤ 1 := by
    unfold avg
    refine (sum_le_sum (fun S _ => point S)).trans ?_
    rw [← sum_div, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact sum_exp_sites d hd
  unfold t at ha
  rw [avg_add, avg_const, avg_sub, avg_const, avg_mul, avg_sub, avg_const] at ha
  change Real.log (partition n h) ≤ L + Real.log 2 * (avg h g - A / 2)
  linarith only [ha]

end
end Parity.Support

/- From the influence inequality with one irrelevant bit removed to a
   deterministic list of approximate dimensions. -/
namespace Parity.Support
open Finset Layers Filter
noncomputable section
variable {n : ℕ} {h : ℝ}

def Skip : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [Fintype α] [DecidableEq α]
    (ν : Finset α → ℝ) (E : Finset α → Prop) [DecidablePred E] (i : α),
    (∀ S, 0 < ν S) → (∑ S, ν S) = 1 →
    (∀ S T, ν S * ν T ≤ ν (S ∩ T) * ν (S ∪ T)) →
    (∀ {S T}, S ⊆ T → E S → E T) → (∀ S, E (insert i S) ↔ E (S.erase i)) →
    (∀ k, k ≠ i → MonotoneLaw.inf ν E k ≤ δ) →
    MonotoneLaw.P ν E * (1 - MonotoneLaw.P ν E) ≤
      ε * ∑ k ∈ univ.erase i, MonotoneLaw.inf ν E k

lemma row_nonneg (h : ℝ) (i : Site n) : 0 ≤ rowSum h i :=
  sum_nonneg fun j _ => K_nonneg h i j

lemma variance_control (hk : Skip) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (h : ℝ), Window h → ∀ (i : Site n) (a : ℕ),
      variance h i a ≤ ε * 1024 * rowSum h i + (1024 / δ) * gap h i := by
  obtain ⟨δ,hδ,hs⟩ := hk ε hε
  refine ⟨δ,hδ,?_⟩
  intro n h hw i a
  by_cases hsmall : 1024 * gap h i ≤ δ
  · have ha : ∀ k, k ≠ i → MonotoneLaw.inf (law h) (above i a) k ≤ δ := by
      intro k hne
      exact (inf_le hw i k hne.symm a).trans ((mul_le_mul_of_nonneg_left
        (K_gap h i k hne.symm) (by norm_num : (0:ℝ) ≤ 1024)).trans hsmall)
    have hq := hs (law h) (above i a) i (law_pos h) (law_sum n h) (law_lattice h)
      (fun {_ _} ht hj => le_trans hj (jump_mono i ht))
      (fun S => by simp only [above,jump_insert,jump_erase]) ha
    rw [variance,p_eq]
    apply hq.trans
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by positivity) (gap_nonneg h i)))
    rw [mul_assoc, rowSum]
    apply mul_le_mul_of_nonneg_left _ hε.le
    rw [mul_sum]
    refine (sum_le_sum (fun k hk => inf_le hw i k (mem_erase.mp hk).1.symm a)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun k _ _ => mul_nonneg (by norm_num) (K_nonneg _ _ _))
  · have hg : 1 ≤ 1024 / δ * gap h i := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      linarith
    have hv : variance h i a ≤ 1 := by
      unfold variance
      nlinarith [sq_nonneg (p h i a - 1/2)]
    exact (hv.trans hg).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (row_nonneg h i)))

lemma typical (hk : Skip) (C ε : ℝ) (hc : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, Window h → susceptibility n h ≤ C * (2:ℝ)^n →
      ∃ d : Site n → ℕ, (∀ i, d i ≤ 2) ∧ (∑ i, err h i (d i)) ≤ ε * (2:ℝ)^n := by
  let β := ε / (8192 * C)
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨δ,hδ,hv⟩ := variance_control hk β hb
  filter_upwards [gap_small (ε * δ / 8192) (by positivity)] with n hgap
  intro h hw hs
  have hsum (a : ℕ) : (∑ i : Site n, variance h i a) ≤ ε/4 * (2:ℝ)^n := by
    have ht := sum_le_sum (s := univ) (fun i _ => hv (n := n) h hw i a)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
    apply ht.trans
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ β * 1024 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hgap h) (show 0 ≤ 1024 / δ by positivity)
    apply (add_le_add h1 h2).trans
    unfold β
    apply le_of_eq
    field_simp
    ring
  choose d hd he using (fun i : Site n => round_jump h i)
  refine ⟨d,hd,?_⟩
  have ht := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← mul_sum,sum_add_distrib] at ht
  linarith [hsum 1,hsum 2]

lemma avg_abs (h : ℝ) (f : Family n → ℝ) :
    |avg h f| ≤ avg h (fun S => |f S|) := by
  unfold avg
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun S _ => ?_
  rw [abs_mul,abs_of_pos (law_pos h S)]

lemma m_approx (hw : Window h) (i : Site n) (d : ℕ) (hd : d ≤ 2) :
    |m h i - q h d| ≤ err h i d := by
  have he : m h i - q h d = avg h (fun S => Q h i S - q h d) := by
    rw [avg_sub,avg_const,average_Q]
  rw [he]
  apply (avg_abs h _).trans
  apply avg_mono
  intro S
  by_cases ht : jump i S = d
  · simp [Q,ht]
  have h1 : 1 ≤ |(jump i S : ℝ) - d| := by
    rcases lt_or_gt_of_ne ht with hlt | hlt
    · have hl : (jump i S : ℝ) + 1 ≤ d := by exact_mod_cast hlt
      exact le_trans (by linarith) (neg_le_abs _)
    · have hl : (d:ℝ) + 1 ≤ jump i S := by exact_mod_cast hlt
      exact le_trans (by linarith) (le_abs_self _)
  obtain ⟨ha,hb⟩ := Q_bounds hw i S
  obtain ⟨hc,he'⟩ := q_bounds hw hd
  exact le_trans (abs_le.mpr ⟨by linarith,by linarith⟩) h1

lemma pair_error (hw : Window h) (z : Fin n) (d : Site n → ℕ) (hd : ∀ i, d i ≤ 2) :
    (discrepancy z d : ℝ) ≤ 64 * (2 * (∑ i, err h i (d i)) + ∑ i : Site n, gap h i) := by
  let e := fun i => err h i (d i)
  have hh (i : Site n) : ((if d i = d (flipSite z i) then 0 else 1 : ℕ) : ℝ) ≤
      64 * ((e i + e (flipSite z i)) + gap h i) := by
    let j := flipSite z i
    have h1 : |m h i - q h (d i)| ≤ e i := m_approx hw i _ (hd i)
    have h2 : |m h j - q h (d j)| ≤ e j := m_approx hw j _ (hd j)
    have h3 : |m h i - m h j| ≤ gap h i := flip_gap h z i
    change ((if d i = d j then 0 else 1 : ℕ) : ℝ) ≤ 64 * ((e i + e j) + gap h i)
    rw [abs_le] at h1 h2 h3
    rcases lt_trichotomy (d i) (d j) with hl | he | hl
    · have hn : (d i : ℝ) + 1 ≤ d j := by exact_mod_cast hl
      rw [ite_eq_right hl.ne,Nat.cast_one]
      linarith [q_gap hw hl.le (hd j)]
    · rw [ite_eq_left he,Nat.cast_zero]
      linarith
    · have hn : (d j : ℝ) + 1 ≤ d i := by exact_mod_cast hl
      rw [ite_eq_right hl.ne',Nat.cast_one]
      linarith [q_gap hw hl.le (hd i)]
  have ht := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,Equiv.sum_comp (flipSite z) e,← two_mul] at ht
  unfold discrepancy
  rw [Nat.cast_sum]
  exact ht

end
end Parity.Support

/- Bounds on changing the parameter and the cost of a simultaneous
   enlargement of the shortened space. -/
namespace Parity.Support
open Finset Layers
noncomputable section
variable {n : ℕ} {h : ℝ}

def loss (d : Site n → ℕ) (S : Family n) : ℝ := ∑ i, |(jump i S : ℝ) - d i|
def violations (d : Site n → ℕ) (S : Family n) : ℝ := count d S
def Phi (d : Site n → ℕ) (h : ℝ) := avg h (violations d)
def slopePhi (d : Site n → ℕ) (h : ℝ) := ∑ i, cov h (violations d) (bit i)

lemma loss_eq (h : ℝ) (d : Site n → ℕ) :
    avg h (loss d) = ∑ i, err h i (d i) :=
  avg_sum h univ (fun i S => |(jump i S : ℝ) - d i|)

lemma err_shift {u v : ℝ} (hw : Window v) (huv : u ≤ v) (i : Site n) (d : ℕ) :
    err u i d ≤ err v i d + 64 * (m v i - m u i) := by
  let f := fun S => |(jump i S:ℝ) - d| + 64 * Q v i S
  have hm : Monotone f := by
    intro S T hst
    have hl := jump_mono i hst
    have hh : (jump i S : ℝ) ≤ jump i T := by exact_mod_cast hl
    have ht := abs_sub_le (jump i S : ℝ) (jump i T) (d : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr hh)] at ht
    unfold f Q
    linarith [q_gap hw hl (jump_le i T)]
  have hn (S) : 0 ≤ f S := by
    unfold f
    apply add_nonneg (abs_nonneg _)
    linarith [(Q_bounds hw i S).1]
  have hu := avg_increasing f hm hn huv
  have hq : m u i ≤ avg u (Q v i) := by
    rw [← average_Q]
    exact avg_mono u (fun S => q_time huv (jump i S))
  change avg u f ≤ avg v f at hu
  unfold f at hu
  rw [avg_add,avg_add,avg_mul,avg_mul,average_Q v] at hu
  unfold err
  linarith

lemma loss_shift {u v : ℝ} (hw : Window v) (huv : u ≤ v) (d : Site n → ℕ) :
    avg u (loss d) ≤ avg v (loss d) + 64 * (total n v - total n u) := by
  have ht := sum_le_sum (s := univ) (fun i _ => err_shift hw huv i (d i))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at ht
  rw [loss_eq,loss_eq]
  exact ht

lemma violations_mono (d : Site n → ℕ) : Monotone (violations d) := by
  intro S T hst
  exact Nat.cast_le.mpr (card_le_card (exceeding_mono d hst))

lemma violations_nonneg (d : Site n → ℕ) (S) : 0 ≤ violations d S := Nat.cast_nonneg _

lemma violations_le (d : Site n → ℕ) (S) : violations d S ≤ loss d S := by
  unfold violations count exceeding loss
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split
  next hl =>
    have ht : (d i : ℝ) + 1 ≤ jump i S := by exact_mod_cast hl
    rw [Nat.cast_one]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [Nat.cast_zero]
    exact abs_nonneg _

lemma Phi_mono (d : Site n → ℕ) : Monotone (Phi d) :=
  avg_increasing (violations d) (violations_mono d) (violations_nonneg d)

lemma Phi_bounds (d : Site n → ℕ) (h : ℝ) : 0 ≤ Phi d h ∧ Phi d h ≤ avg h (loss d) :=
  ⟨avg_nonneg h (violations_nonneg d),avg_mono h (violations_le d)⟩

lemma deriv_Phi (d : Site n → ℕ) (h : ℝ) : HasDerivAt (Phi d) (slopePhi d h) h :=
  deriv_avg h (violations d)

lemma swings_eq (d : Site n → ℕ) (S : Family n) :
    (swings d S : ℝ) = ∑ i, changeAt (violations d) i S := by
  rw [swings,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  exact Nat.cast_sub (card_le_card
    (exceeding_mono d ((erase_subset _ _).trans (subset_insert _ _))))

lemma avg_swings (hw : Window h) (d : Site n → ℕ) :
    avg h (fun S => (swings d S : ℝ)) ≤ 16 * slopePhi d h := by
  simp only [swings_eq]
  rw [avg_sum,slopePhi,mul_sum]
  exact sum_le_sum fun i _ =>
    change_le hw i (violations d) (violations_mono d) (violations_nonneg d)

lemma enlarge (z : Fin n) (d : Site n → ℕ) (S : Family n) :
    (r S : ℝ) + ∑ i ∈ Sᶜ, (d i : ℝ) ≤
      (∑ i, (d i : ℝ))/2 + (discrepancy z d : ℝ)/2 +
      2 * (violations d S + (swings d S : ℝ)) + loss d S := by
  have he := envelope_bound z d S
  unfold capacity at he
  have he' : (2:ℝ) * ((r S:ℝ) + ∑ i ∈ Sᶜ, (jump i S:ℝ)) ≤
      (∑ i, (d i:ℝ)) + (discrepancy z d:ℝ) + 4*((count d S:ℝ) + (swings d S:ℝ)) := by
    exact_mod_cast he
  have hd : (∑ i ∈ Sᶜ, (d i:ℝ)) - (∑ i ∈ Sᶜ, (jump i S:ℝ)) ≤ loss d S := by
    rw [← sum_sub_distrib]
    have hl (i : Site n) : (d i:ℝ) - jump i S ≤ |(jump i S:ℝ) - d i| :=
      by rw [← neg_sub (jump i S:ℝ) (d i)]; exact neg_le_abs _
    exact (sum_le_sum (fun i _ => hl i)).trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => abs_nonneg _))
  unfold violations
  linarith only [he',hd]

lemma pressure_bound (hw : Window h) (z : Fin n) (d : Site n → ℕ) (hd : ∀ i, d i ≤ 2) :
    Real.log (partition n h) ≤ (2:ℝ)^n * Real.log (3/2) +
      (discrepancy z d : ℝ)/2 + 2 * (Phi d h + 16 * slopePhi d h) + avg h (loss d) := by
  have he := entropy h hw.2 d hd
  have ht := avg_mono h (fun S => enlarge z d S)
  simp only [avg_add,avg_mul,avg_const] at ht he
  have hs := avg_swings hw d
  have hp := (Phi_bounds d h).1
  have hc := avg_nonneg h (f := fun S => (swings d S : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hl := avg_nonneg h (f := loss d) (fun S => sum_nonneg fun _ _ => abs_nonneg _)
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hf := mul_le_mul_of_nonneg_left ht (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hg : 0 ≤ (discrepancy z d : ℝ) := Nat.cast_nonneg _
  unfold Phi at hp ⊢
  nlinarith only [he,hf,hs,mul_nonneg hg (sub_nonneg.mpr hlog),
    mul_nonneg hp (sub_nonneg.mpr hlog),mul_nonneg hc (sub_nonneg.mpr hlog),
    mul_nonneg hl (sub_nonneg.mpr hlog)]

end
end Parity.Support

/- Two applications of the mean value theorem suffice. The first chooses
   a parameter with bounded susceptibility and little variation over a
   short interval. The second bounds the cost of adjoining all sites. -/
namespace Parity.Support
open Finset Layers
noncomputable section
variable {n : ℕ} {a : ℝ}

lemma total_mono (n : ℕ) : Monotone (total n) := by
  intro x y hxy
  exact sum_le_sum fun i _ => avg_increasing (bit i) (bit_mono i) (bit_nonneg i) hxy

lemma log_diff (n : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ Real.log (partition n y) - Real.log (partition n x) ∧
    Real.log (partition n y) - Real.log (partition n x) ≤ (y - x) * (2:ℝ)^n := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope
    (fun t => Real.log (partition n t)) (total n)
    hlt (fun t _ => (deriv_log n t).continuousAt.continuousWithinAt) (fun t _ => deriv_log n t)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
  rw [← hc,mul_comm]
  exact ⟨mul_nonneg (sub_nonneg.mpr hlt.le) (total_bounds n c).1,
    mul_le_mul_of_nonneg_left (total_bounds n c).2 (sub_nonneg.mpr hlt.le)⟩

def psi (n : ℕ) (a t : ℝ) :=
  total n t + (Real.log (partition n t) - Real.log (partition n (t-a^2))) / a^2

def slopePsi (n : ℕ) (a t : ℝ) :=
  susceptibility n t + (total n t - total n (t-a^2)) / a^2

lemma deriv_psi (n : ℕ) (a t : ℝ) :
    HasDerivAt (psi n a) (slopePsi n a t) t :=
  (deriv_total n t).add (((deriv_log n t).sub
    (HasDerivAt.comp_sub_const t (a^2) (deriv_log n (t-a^2)))).div_const (a^2))

lemma psi_bounds (n : ℕ) (ha : 0 < a) (t : ℝ) : 0 ≤ psi n a t ∧ psi n a t ≤ 2 * (2:ℝ)^n := by
  have h2 : 0 < a^2 := by positivity
  obtain ⟨hl,hu⟩ := log_diff n (show t-a^2 ≤ t from sub_le_self _ h2.le)
  rw [show t - (t-a^2) = a^2 by ring,mul_comm] at hu
  unfold psi
  obtain ⟨ht,ht'⟩ := total_bounds n t
  refine ⟨add_nonneg ht (div_nonneg hl h2.le), ?_⟩
  rw [two_mul]
  exact add_le_add ht' ((div_le_iff₀ h2).mpr hu)

lemma first_point (n : ℕ) (ha : 0 < a) :
    ∃ v : ℝ, -Real.log 2 - a < v ∧ v < -Real.log 2 ∧
      susceptibility n v ≤ (2/a) * (2:ℝ)^n ∧
      total n v - total n (v-a^2) ≤ 2*a * (2:ℝ)^n := by
  let t := -Real.log 2
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (psi n a) (slopePsi n a)
    (show t-a < t from sub_lt_self _ ha)
    (fun x _ => (deriv_psi n a x).continuousAt.continuousWithinAt)
    (fun x _ => deriv_psi n a x)
  have hs : slopePsi n a v ≤ 2/a * (2:ℝ)^n := by
    rw [he,show t-(t-a) = a by ring,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ha.le
    linarith only [(psi_bounds n ha t).2,(psi_bounds n ha (t-a)).1]
  have h2 : 0 < a^2 := by positivity
  have hd := total_mono n (show v-a^2 ≤ v from sub_le_self _ h2.le)
  have hh : 0 ≤ susceptibility n v := sum_nonneg fun i _ => row_nonneg v i
  unfold slopePsi at hs
  refine ⟨v,hv.1,hv.2,(le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr hd) h2.le)).trans hs,?_⟩
  have ht := (div_le_iff₀ h2).mp ((le_add_of_nonneg_left hh).trans hs)
  apply ht.trans
  apply le_of_eq
  field_simp

lemma second_point (ha : 0 < a) (v : ℝ) (d : Site n → ℕ)
    (he : avg v (loss d) ≤ a ^ 3 * (2 : ℝ) ^ n) :
    ∃ u : ℝ, v-a^2 < u ∧ u < v ∧ slopePhi d u ≤ a * (2:ℝ)^n := by
  have h2 : 0 < a^2 := by positivity
  obtain ⟨u,hu,hs⟩ := exists_hasDerivAt_eq_slope (Phi d) (slopePhi d)
    (show v-a^2 < v from sub_lt_self _ h2)
    (fun x _ => (deriv_Phi d x).continuousAt.continuousWithinAt)
    (fun x _ => deriv_Phi d x)
  refine ⟨u,hu.1,hu.2,?_⟩
  rw [hs,show v-(v-a^2) = a^2 by ring,div_le_iff₀ h2]
  linarith only [he,(Phi_bounds d v).2,(Phi_bounds d (v-a^2)).1]

end
end Parity.Support

/- Assembly of the asymptotic bounds. -/
namespace Parity.Support
open Finset Filter Layers OMA.OddUpperCounts
noncomputable section

lemma upper_estimate (hk : Skip) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (ha2 : 2 * a ≤ Real.log 2) :
    ∀ᶠ n : ℕ in atTop, Real.log ((OMA.OddUpperCounts.F n).card : ℝ) / (2:ℝ)^n ≤
      Real.log (3/2) + 300*a := by
  have hsq : a^2 ≤ a := by nlinarith
  have hcub : a^3 ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
  filter_upwards [eventually_gt_atTop 0, typical hk (2/a) (a^3) (by positivity) (by positivity),
    gap_small (a^3) (by positivity)] with n hn ht hg
  let z : Fin n := ⟨0,hn⟩
  have hp : 0 < (2:ℝ)^n := by positivity
  obtain ⟨v,hv,hv',hs,hdiff⟩ := first_point n ha
  have wv : Window v := ⟨by linarith,hv'.le⟩
  obtain ⟨d,hd,he⟩ := ht v wv hs
  rw [← loss_eq] at he
  obtain ⟨u,hu,hu',hsp⟩ := second_point ha v d he
  have wu : Window u := ⟨by linarith,by linarith⟩
  have h1 := pressure_bound wu z d hd
  have h2 := pair_error wv z d hd
  rw [← loss_eq] at h2
  have h3 := loss_shift wv hu'.le d
  have h4 := total_mono n hu.le
  have h5 := (Phi_mono d hu'.le).trans (Phi_bounds d v).2
  have h6 := (log_diff n wu.2).2
  have h7 : Real.log ((OMA.OddUpperCounts.F n).card : ℝ) ≤ Real.log (partition n (-Real.log 2)) :=
    Real.log_le_log (by exact_mod_cast count_pos n) (count_le_partition n)
  have h8 := mul_le_mul_of_nonneg_right hcub hp.le
  have h9 := mul_le_mul_of_nonneg_right
    (show -Real.log 2 - u ≤ 2*a by linarith) hp.le
  rw [div_le_iff₀ hp]
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,hg v,hsp,he,hdiff,mul_pos ha hp]

theorem upper (hk : Skip) (b : ℝ) (hb : Real.log (3 / 2) < b) :
    ∀ᶠ n : ℕ in atTop, Real.log ((OMA.OddUpperCounts.F n).card : ℝ) / (2:ℝ)^n < b := by
  let a := min 1 (min (Real.log 2 / 2) ((b - Real.log (3/2))/600))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := lt_min zero_lt_one (lt_min (by positivity) (by
    exact div_pos (sub_pos.mpr hb) (by norm_num)))
  have haux : a ≤ min (Real.log 2 / 2) ((b - Real.log (3/2))/600) := min_le_right _ _
  obtain ⟨hl,hr⟩ := le_min_iff.mp haux
  filter_upwards [upper_estimate hk a ha (min_le_left _ _) (by linarith)] with n hn
  linarith

end
end Parity.Support

namespace Parity
open OMA.OddUpperCounts Filter

theorem asymptotic (hk : ProductLaw.KKL) (hs : Support.Skip) : exactAsymptotic := by
  have h : Tendsto (fun n : ℕ => Real.log ((OMA.OddUpperCounts.F n).card : ℝ) / (2:ℝ)^n)
      atTop (nhds (Real.log (3/2))) :=
    tendsto_order.mpr ⟨Layers.lower (Incidence.rank_estimate hk),Support.upper hs⟩
  have ht := h.div_const (Real.log 2)
  simpa only [exactAsymptotic,Real.logb,
    show ∀ x y : ℝ, x / y / Real.log 2 = x / Real.log 2 / y from
      fun x y => div_right_comm x y _] using ht

end Parity

public theorem OMA.solution :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 ((OMA.OddUpperCounts.F n).card : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (Real.logb 2 (3 / 2))) := by
  have kkl : Parity.ProductLaw.KKL :=
    Parity.MonotoneLaw.kkl (Parity.Grid.kkl Parity.Fair.kkl)
  exact Parity.asymptotic kkl (Parity.MonotoneLaw.kkl_skip kkl)
