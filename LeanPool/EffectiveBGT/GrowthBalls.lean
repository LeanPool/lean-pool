/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

/-! # Growth balls in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Balls
open scoped Pointwise
open Finset
variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}

open Classical in
theorem symmetric (sym : ∀ x ∈ S, x⁻¹ ∈ S) (n : ℕ) :
    ∀ x ∈ S ^ n, x⁻¹ ∈ S ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
    rw [mul_inv_rev, pow_succ']
    exact mul_mem_mul (sym z hz) (ih y hy)

variable (one : (1 : G) ∈ S) (sym : ∀ x ∈ S, x⁻¹ ∈ S)
  (gen : Subgroup.closure (S : Set G) = ⊤)
include one sym gen

open Classical in
/-- If a word ball stops meeting new left cosets, it meets every coset. -/
theorem stabilize (H : Subgroup G) (n : ℕ)
    (stable : (S ^ (n + 1)).image (QuotientGroup.mk (s := H)) ⊆
      (S ^ n).image (QuotientGroup.mk (s := H))) : H.FiniteIndex := by
  let q := QuotientGroup.mk (s := H)
  let T := (S ^ n).image q
  let acts := fun x : G => ∀ y, q y ∈ T → q (x * y) ∈ T
  have act (x : G) (hx : x ∈ S) : acts x := by
    intro y hy
    obtain ⟨z, hz, e⟩ := mem_image.mp hy
    have d : q (x * z) = q (x * y) := by
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using (QuotientGroup.eq.mp e : z⁻¹ * y ∈ H)
    apply stable
    rw [pow_succ']
    exact mem_image.mpr ⟨_, mul_mem_mul hx hz, d⟩
  have mul {x y : G} (hx : acts x) (hy : acts y) : acts (x * y) := by
    intro z hz
    rw [mul_assoc]
    exact hx _ (hy z hz)
  have both (x : G) : acts x ∧ acts x⁻¹ := by
    have hx : x ∈ Subgroup.closure (S : Set G) := by rw [gen]; trivial
    refine Subgroup.closure_induction (p := fun g _ => acts g ∧ acts g⁻¹) ?_ ?_ ?_ ?_ hx
    · exact fun g hg => ⟨act g hg, act _ (sym g hg)⟩
    · simp [acts]
    · intro a b _ _ ha hb
      rw [mul_inv_rev]
      exact ⟨mul ha.1 hb.1, mul hb.2 ha.2⟩
    · intro a _ ha
      rw [inv_inv]
      exact ha.symm
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun t : ↥T => t.val)
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  have b := (both x).1 1 (mem_image_of_mem q (one_mem_pow one))
  rw [mul_one] at b
  exact ⟨⟨q x, b⟩, rfl⟩

open Classical in
theorem coset_growth (H : Subgroup G) (inf : ¬ H.FiniteIndex) (n : ℕ) :
    n + 1 ≤ ((S ^ n).image (QuotientGroup.mk (s := H))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt ih
    apply card_lt_card
    exact ⟨Finset.image_mono _ (pow_subset_pow_right one (Nat.le_succ n)),
      fun h => inf (stabilize one sym gen H n h)⟩

open Classical in
theorem outside (inf : Infinite G) (n : ℕ) : ∃ x ∈ S ^ (n + 1), x ∉ S ^ n := by
  by_contra! h
  have fi := stabilize one sym gen (⊥ : Subgroup G) n (Finset.image_mono _ h)
  exact inf.not_finite ((Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr
    ⟨inferInstance, fi⟩)

open Classical in
/-- At spacing three, a translate of S in the new shell misses the old ball. -/
theorem shell (inf : Infinite G) (n : ℕ) : (S ^ n).card + S.card ≤ (S ^ (n + 3)).card := by
  obtain ⟨x, hx, out⟩ := outside one sym gen inf (n + 1)
  let T := S.image (fun y => x * y)
  have dis : Disjoint (S ^ n) T := by
    rw [Finset.disjoint_left]
    intro z hz ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    apply out
    rw [pow_succ]
    simpa using mul_mem_mul hz (sym y hy)
  have sub : T ⊆ S ^ (n + 3) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    rw [pow_succ]
    exact mul_mem_mul hx hy
  have c := card_le_card (Finset.union_subset (pow_subset_pow_right one
    (by omega : n ≤ n + 3)) sub)
  rw [card_union_of_disjoint dis] at c
  have eq : T.card = S.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  rwa [eq] at c

open Classical in
theorem spaced (inf : Infinite G) (n : ℕ) :
    (n + 1) * S.card ≤ (S ^ (3 * n + 1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) + 1 = 3 * n + 1 + 3 by omega, add_mul, one_mul]
    exact (Nat.add_le_add_right ih _).trans (shell one sym gen inf _)

open Classical in
theorem small_growth {R : ℕ} (big : 16 ≤ R) {d : ℝ} (low : d ≤ 1 / 2)
    (bound : ((S ^ R).card : ℝ) ≤ (R : ℝ) ^ d * S.card) : Finite G := by
  by_contra h
  let n := (R - 1) / 3
  have e : 3 * n + 1 ≤ R := by unfold n; omega
  have t := (spaced one sym gen ⟨h⟩ n).trans (card_le_card (pow_subset_pow_right one e))
  have p : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, one⟩)
  have b : ((n + 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ d := by
    apply le_of_mul_le_mul_right _ p
    exact (by exact_mod_cast t : ((n + 1 : ℕ) : ℝ) * S.card ≤ (↑(S ^ R).card : ℝ)).trans bound
  have u := b.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ R by exact_mod_cast (show 1 ≤ R by omega)) low)
  rw [← Real.sqrt_eq_rpow] at u
  have c : R ≤ 3 * (n + 1) := by unfold n; omega
  have l : 3 < n + 1 := by unfold n; omega
  have v := c.trans_lt (Nat.mul_lt_mul_of_pos_right l (show 0 < n + 1 by omega))
  apply not_lt_of_ge u
  rw [Real.sqrt_lt (by positivity) (by positivity), sq]
  exact_mod_cast v

end BGT.Balls
