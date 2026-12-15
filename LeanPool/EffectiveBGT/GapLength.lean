/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapCharacter
public import LeanPool.EffectiveBGT.GapAdapted
public import LeanPool.EffectiveBGT.GapIndex
public import LeanPool.EffectiveBGT.GapLattice

/-! Integral upper bounds for the Lipschitz constants of characters on
a finite-index subgroup. The word length is measured in the larger group. -/

@[expose] public noncomputable section
namespace BGT.Gap.Characters
open Finset Module
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {N : Subgroup G} {B F : Finset G}
variable {g : G} {A M r : ℕ}

open Classical in
/-- A bound on the absolute value of a character on every power of a finite generating set. -/
def Lip (B : Finset G) (A : ℕ) (f : Characters N) (n : ℕ) : Prop :=
  ∀ i : ℕ, ∀ x : N, x.val ∈ B ^ i → A * (val f x).natAbs ≤ n * i

open Classical in
theorem lip_finite (cov : Covers N (gen B)) (A : ℕ) (f : Characters N) :
    ∃ n, Lip B A f n := by
  obtain ⟨R, one, reps⟩ := cov.reps
  let U := (R * B * R⁻¹).subtype (· ∈ N)
  let n := ∑ x ∈ U, A * (val f x).natAbs
  have step (x : N) (h : x.val ∈ R * B * R⁻¹) : A * (val f x).natAbs ≤ n :=
    single_le_sum (f := fun z : N => A * (val f z).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_subtype.mpr h)
  have aux (i : ℕ) (x : G) (hx : x ∈ B ^ i) (t : G) (ht : t ∈ R) (atZero : i = 0 → t = 1)
      (inside : x * t⁻¹ ∈ N) : A * (val f ⟨x * t⁻¹, inside⟩).natAbs ≤ n * i := by
    induction i generalizing x t with
    | zero =>
      rw [pow_zero, mem_one] at hx
      have e : (⟨x * t⁻¹, inside⟩ : N) = 1 := Subtype.ext (by simp [hx, atZero rfl])
      simp [e]
    | succ i ih =>
      rw [pow_succ] at hx
      obtain ⟨y, hy, b, hb, rfl⟩ := mem_mul.mp hx
      have choose : ∃ w ∈ R, (i = 0 → w = 1) ∧ y * w⁻¹ ∈ N := by
        by_cases z : i = 0
        · rw [z, pow_zero, mem_one] at hy
          exact ⟨1, one, fun _ => rfl, by simp [hy]⟩
        obtain ⟨w, hw, u⟩ := reps y (word hy)
        exact ⟨w, hw, fun e => (z e).elim, u⟩
      obtain ⟨w, hw, w0, u⟩ := choose
      let p : N := ⟨y * w⁻¹, u⟩
      let q : N := ⟨y * b * t⁻¹, inside⟩
      have e : (p⁻¹ * q).val = w * b * t⁻¹ := by
        change (y * w⁻¹)⁻¹ * (y * b * t⁻¹) = _
        group
      have l := step (p⁻¹ * q) (by rw [e]; exact mul_mem_mul (mul_mem_mul hw hb) (inv_mem_inv ht))
      change A * (val f q).natAbs ≤ _
      have sum : val f q = val f p + val f (p⁻¹ * q) := by simp
      rw [sum, Nat.mul_succ]
      apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)).trans
      rw [Nat.mul_add]
      exact Nat.add_le_add (ih _ hy _ hw w0 u) l
  refine ⟨n,?_⟩
  intro i x hx
  have e : x.val * (1 : G)⁻¹ ∈ N := by simp
  have d : (⟨x.val * 1⁻¹, e⟩ : N) = x := Subtype.ext (by simp)
  have t := aux i _ hx _ one (fun _ => rfl) e
  rwa [d] at t

open Classical in
theorem lip_slow (norm : g ∈ Subgroup.normalizer N) (slow : Slow B g M) {f : Characters N}
    {n : ℕ} (a : Lip B A f n) (i : ℕ) (hi : i ≤ M) :
    Lip B A ((action (turn norm) ^ i) f) (3 * n) := by
  intro j x hx
  rw [action_pow, mul_assoc, mul_left_comm]
  exact a (3 * j) _ (by rw [turn_pow]; exact slow.words hi hx)

open Classical in
theorem lip_divide (n : ℕ) (big : 2 ≤ n) (f h k : Characters N)
    (a : Lip B A f (3 * n)) (b : Lip B A h (3 * n)) (eq : f - h = (16 : ℤ) • k) :
    Lip B A k (n - 1) := by
  intro i x hx
  have t := Nat.mul_le_mul_left A (Int.natAbs_sub_le (val f x) (val h x))
  rw [← sub, eq, smul, Int.natAbs_mul, Nat.mul_add] at t
  change A * (16 * (val k x).natAbs) ≤ _ at t
  have lo : 3 * n + 3 * n ≤ 16 * (n - 1) := by omega
  have p := t.trans (Nat.add_le_add (a i x hx) (b i x hx))
  rw [← add_mul] at p
  have q := p.trans (Nat.mul_le_mul_right i lo)
  rw [mul_left_comm A, mul_assoc 16] at q
  exact Nat.le_of_mul_le_mul_left q (by decide)

open Classical in
theorem detecting_scale (alpha : Alphabet B) (sub : N ≤ gen B) (inc : ∀ x ∈ F, x ∈ N)
    (inj : Function.Injective (eval inc)) :
    ∃ A : ℕ, ∀ f : Characters N, f ≠ 0 → ∀ n, Lip B A f n → 2 ≤ n := by
  have radii (x : ↥F) : ∃ m : ℕ, x.val ∈ B ^ m := alpha.to_word (sub (inc _ x.property))
  choose m hm using radii
  let R := ∑ x : ↥F, m x
  refine ⟨R + 1,?_⟩
  intro f nz n b
  by_contra! small
  apply nz
  apply inj
  funext x
  let t : N := ⟨x.val, inc _ x.property⟩
  change val f t = 0
  by_contra ne
  have t1 : R + 1 ≤ (R + 1) * (val f t).natAbs :=
    Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)
  have r : m x ≤ R := single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have c := (t1.trans (b _ t (hm x))).trans (Nat.mul_le_mul (by omega : n ≤ 1) r)
  omega

open Classical in
theorem unipotent (alpha : Alphabet B) (norm : g ∈ Subgroup.normalizer N) (sub : N ≤ gen B)
    (cov : Covers N (gen B)) (rank : PowerRank (gen B) r) (slow : Slow B g (16 ^ r)) :
    ∃ k : ℕ, (action (turn norm) ^ (16 ^ r).factorial - 1) ^ k = 0 := by
  obtain ⟨F, inc, sz, p, hp, test⟩ := rank.detecting sub cov
  have inj := eval_inj inc hp test
  obtain ⟨A, low⟩ := detecting_scale alpha sub inc inj
  exact lattice_unipotent (eval inc) inj (by rwa [Fintype.card_coe] : Fintype.card ↥F ≤ r)
    (action_injective _) ⟨Lip B A, lip_finite cov A, low,
      fun _ _ b => lip_slow norm slow b, lip_divide⟩

end BGT.Gap.Characters
