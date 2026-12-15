/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Growth
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

/-! Growth from symmetric centres. At the frontier of X^i A, neither
the identity nor the inverse of the incoming centre creates a new point. -/
@[expose] public noncomputable section
namespace BGT.Local
open Finset

open Classical in
/-- The reduced covering budget obtained by lowering the integral rate. -/
def reduced (x : ℝ) : Budget := ⟨x, max 1 (param x - 2)⟩

open Classical in
theorem reduced_rate (x : ℝ) : branch (reduced x) = max 1 (param x - 2) := by
  have p := param_two x
  change max 1 (min (max 1 (param x - 2)) (param x)) = _
  omega

open Classical in
/-- The number of vertices in a rooted branching cover up to level `i`. -/
def pathsBound (k b i : ℕ) := 1 + (k - 1) * ∑ j ∈ range i, b ^ j

open Classical in
theorem pathsBound_le {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (len : i ≤ 57) :
    let b := max 1 (k - 2)
    pathsBound k b i ≤ multiplier k b i := by
  let b := max 1 (k - 2)
  change pathsBound k b i ≤ multiplier k b i
  by_cases z : i = 0
  · subst i; simp [pathsBound, multiplier]
  by_cases o : i = 1
  · subst i; simp [pathsBound, multiplier]; omega
  by_cases sm : k ≤ 3
  · have eq : b = 1 := by unfold b; omega
    rw [eq]
    have cases : k = 2 ∨ k = 3 := by omega
    rcases cases with rfl|rfl <;> simp [pathsBound, multiplier, z, o, len] <;> split_ifs <;> omega
  have bp : 2 ≤ b := by unfold b; omega
  have bk : b ≤ k := by unfold b; omega
  have bk' : k = b + 2 := by unfold b; omega
  have big (n : ℕ) : (b - 1) * pathsBound k b n + 2 = (b + 1) * b ^ n := by
    induction n with
    | zero => simp [pathsBound]; omega
    | succ n ih =>
      have e : pathsBound k b (n + 1) = b * pathsBound k b n + 2 := by
        unfold pathsBound
        rw [sum_range_succ']
        simp only [pow_succ', ← mul_sum, pow_zero]
        have h : k - 1 = b + 1 := by omega
        rw [h]; ring
      rw [e, pow_succ']
      nlinarith only [congrArg (fun t => b * t) ih, show b - 1 + 1=b by omega]
  have bp' : 0 < b := by omega
  have ratio : (b + 1) * b ^ 3 ≤ (b - 1) * k ^ 3 := by
    rw [bk']
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le bp
    rw [e, show 2 + d - 1=d + 1 by omega]
    ring_nf
    omega
  have aux (a j : ℕ) (p : 3 ≤ a) (q : i ≤ a + j) :
      pathsBound k b i ≤ k ^ a * b ^ j := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (b - 1) * b ^ 3 by
      have : 0 < b - 1 := by omega
      positivity)
    calc
      _ = ((b - 1) * pathsBound k b i) * b ^ 3 := by ring
      _ ≤ ((b + 1) * b ^ i) * b ^ 3 := Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans_eq
          (big i))
      _ ≤ ((b + 1) * b ^ (a + j)) * b ^ 3 := by gcongr
      _ = (b + 1) * b ^ 3 * b ^ (a - 3) * (b ^ 3 * b ^ j) := by
        rw [pow_add, ← mul_assoc, ← mul_assoc, mul_assoc ((b + 1) * b ^ 3),
          ← pow_add, Nat.sub_add_cancel p]
        ring
      _ ≤ (b - 1) * k ^ 3 * k ^ (a - 3) * (b ^ 3 * b ^ j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul ratio (Nat.pow_le_pow_left bk _))
      _ = _ := by
        rw [mul_assoc (b - 1), ← pow_add, Nat.add_sub_of_le p]
        ring
  unfold multiplier
  split_ifs <;> first | omega | apply aux <;> omega

variable {G : Type} {L : Local G} {X A : Finset G} {K : ℝ}

open Classical in
/-- The finite layer obtained by successively multiplying on the left by letters of `X`. -/
def layer (L : Local G) (X A : Finset G) : ℕ → Finset G
  | 0 => A
  | n + 1 => (X ×ˢ layer L X A n).image (fun p => L.total p.1 p.2)

open Classical in
theorem layer_step {x : G} {i : ℕ} :
    x ∈ layer L X A (i + 1) ↔ ∃ z ∈ X, ∃ y ∈ layer L X A i, L.total z y = x := by
  simp only [layer, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨u, v⟩, q⟩ => ⟨a, u, b, v, q⟩,
    fun ⟨a, u, b, v, q⟩ => ⟨a, b, ⟨u, v⟩, q⟩⟩

open Classical in
theorem layer_inc (one : L.e ∈ X) (i : ℕ) :
    layer L X A i ⊆ layer L X A (i + 1) := fun x hx =>
  layer_step.mpr ⟨_, one, x, hx, L.total_eq (L.left _)⟩

variable (h : L.Covered K A) (cube : (X : Set G) ⊆ L.power A 3)
include h cube

open Classical in
theorem layer_inside {i : ℕ} (hi : i ≤ 57) {y : G} (hy : y ∈ layer L X A i) :
    y ∈ L.power A (3 * i + 1) := by
  induction i generalizing y with
  | zero => exact letter hy h
  | succ i ih =>
    obtain ⟨z, hz, a, ha, rfl⟩ := layer_step.mp hy
    obtain ⟨w, hw, q⟩ := join h (cube hz) (ih (by omega) ha) (by omega)
    rw [L.total_eq q, show 3 * (i + 1) + 1=3 + (3 * i + 1) by omega]
    exact hw

open Classical in
theorem layer_covers (cov : L.pair A A ⊆ L.pair X A) {i : ℕ} (hi : i ≤ 57) :
    L.power A (i + 1) ⊆ (layer L X A i : Set G) := by
  induction i with
  | zero =>
    rintro x ⟨w, ⟨l, m⟩, p⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp l
    rw [p.single L]; exact m a (by simp)
  | succ i ih =>
    intro x hx
    obtain ⟨z, hz, y, hy, q⟩ := cover_step h cube cov (n := i) (by omega) hx
    exact layer_step.mpr ⟨_, hz, _, ih (by omega) hy, L.total_eq q⟩

variable (sym : L.Symmetric X) (c : X.card ≤ param K)
include sym c

open Classical in
theorem frontier {i : ℕ} (hi : i ≤ 57) :
    (layer L X A (i + 1) \ layer L X A i).card ≤
      (param K - 1) * (max 1 (param K - 2)) ^ i * A.card := by
  induction i with
  | zero =>
    have u := card_sdiff_add_card_eq_card (layer_inc (A := A) sym.1 0)
    have m : (layer L X A 1).card ≤ param K * A.card := by
      rw [layer]
      apply card_image_le.trans
      rw [card_product, layer]
      exact Nat.mul_le_mul_right _ c
    rw [pow_zero, mul_one, Nat.sub_mul, one_mul]
    change _ + A.card = (layer L X A 1).card at u
    omega
  | succ i ih =>
    let B := layer L X A (i + 1)
    let C := layer L X A i
    let D := layer L X A (i + 2)
    let F (y : G) := (X.filter (fun x => L.total x y ∉ B)).image (fun x => L.total x y)
    have sub : D \ B ⊆ (B \ C).biUnion F := by
      intro z hz
      obtain ⟨mem, out⟩ := mem_sdiff.mp hz
      obtain ⟨x, hx, y, hy, rfl⟩ := layer_step.mp mem
      have ny : y ∉ C := fun a => out (layer_step.mpr ⟨_, hx, _, a, rfl⟩)
      exact mem_biUnion.mpr ⟨_, mem_sdiff.mpr ⟨hy, ny⟩,
        mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, out⟩, rfl⟩⟩
    have bd (y : G) (hy : y ∈ B \ C) : (F y).card ≤ max 1 (param K - 2) := by
      obtain ⟨ub, nc⟩ := mem_sdiff.mp hy
      obtain ⟨x, hx, z, hz, t⟩ := layer_step.mp ub
      have xz := layer_inside h cube (by omega) hz
      obtain ⟨w, hw, m⟩ := join h (cube hx) xz (by omega)
      rw [L.total_eq m] at t
      subst y
      have step : L.total (L.inv x) w = z := by
        obtain ⟨v, _, r⟩ := join h (cube (sym.2 x hx)) hw (by omega)
        exact (L.total_eq r).trans (L.assoc (L.leftInv x) m (L.left _) r).symm
      have ne : L.inv x ≠ L.e := by
        intro e
        rw [e, L.total_eq (L.left _)] at step
        exact nc (step.symm ▸ hz)
      apply card_image_le.trans
      apply le_trans (card_le_card (t := (X.erase L.e).erase (L.inv x)) ?_)
      · rw [card_erase_of_mem (mem_erase.mpr ⟨ne, sym.2 x hx⟩), card_erase_of_mem sym.1]
        omega
      intro a ha
      obtain ⟨u, v⟩ := mem_filter.mp ha
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, u⟩⟩
      · rintro rfl
        exact v (step.symm ▸ layer_inc sym.1 i hz)
      · rintro rfl
        rw [L.total_eq (L.left _)] at v
        exact v ub
    apply (card_le_card sub).trans
    apply (card_biUnion_le_card_mul _ F _ bd).trans
    apply (Nat.mul_le_mul_right _ (ih (by omega))).trans_eq
    rw [pow_succ]; ring

open Classical in
theorem layer_bound {i : ℕ} (hi : i ≤ 57) :
    (layer L X A i).card ≤ pathsBound (param K) (max 1 (param K - 2)) i * A.card := by
  induction i with
  | zero => simp [layer, pathsBound]
  | succ i ih =>
    rw [← card_sdiff_add_card_eq_card (layer_inc sym.1 i)]
    apply (Nat.add_le_add (frontier h cube sym c (by omega)) (ih (by omega))).trans_eq
    rw [pathsBound, pathsBound, sum_range_succ]
    ring

open Classical in
omit h cube sym c in
theorem Approximate.controlled {K : ℝ} (a : L.Approximate K A) : L.Covered (reduced K) A := by
  obtain ⟨X, sym, cube, c, cov⟩ := a.2.2
  have x : X.card ≤ param K :=
    Nat.cast_le (α := ℝ) |>.mp (c.trans ((Nat.le_ceil K).trans (Nat.cast_le.mpr (le_max_right _
        _))))
  refine ⟨a.1, a.2.1,.inr ?_⟩
  intro i hi
  rw [reduced_rate]
  by_cases le : i ≤ 57
  · refine ⟨_, layer_covers a.covered cube cov le,?_⟩
    exact_mod_cast (layer_bound a.covered cube sym x le).trans
      (Nat.mul_le_mul_right A.card (pathsBound_le (param_two K) i le))
  obtain ⟨B, sub, bd⟩ := cover_growth a.covered cube cov i hi
  refine ⟨B, sub, bd.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  have e : multiplier (param (reduced K)) (max 1 (param K - 2)) i = param K ^ i := by
    unfold multiplier
    split_ifs <;> first | omega | rfl
  rw [e]
  exact_mod_cast Nat.pow_le_pow_left x i

end BGT.Local
