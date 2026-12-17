/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Exact
public import LeanPool.SlotTrees.Shift

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Theorem 5 for arbitrary real lists and fractional matchings

Only the coordinates are discretized. All admissible triples, including
ties, are preserved; the real weights on the given rows are not rounded.
-/

@[expose] public section

namespace SlotTree
open Bins Finset Filter
noncomputable section

variable {k q : ℕ}

open scoped Classical in
/-- A common translation and a sufficiently fine grid suffice. Each
strictly forbidden sum has positive excess; flooring loses less than two
grid units on the left. Equal sums stay legal since ⌊a⌋ + ⌊b⌋ ≤ ⌊a+b⌋. -/
theorem discretize_lists (s l e : Fin k → ℝ) :
    ∃ P : ThreeLists k, ∀ i j u,
      s i + l j ≤ e u ↔ P.start i + P.duration j ≤ P.finish u := by
  let R (n : ℝ) : ThreeLists k :=
    ⟨fun i => ⌊n * (s i + n)⌋₊, fun j => ⌊n * (l j + n)⌋₊,
     fun u => ⌊n * (e u + 2 * n)⌋₊⟩
  suffices ev : ∀ᶠ n : ℝ in atTop, ∀ i j u,
      s i + l j ≤ e u ↔ (R n).start i + (R n).duration j ≤ (R n).finish u by
    obtain ⟨n, h⟩ := ev.exists
    exact ⟨R n, h⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun u => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (-s i),
      eventually_ge_atTop (-l j), eventually_ge_atTop (-e u),
      eventually_gt_atTop (2 / (s i + l j - e u))] with n hn hs hl he hgap
  change _ ↔ ⌊n * (s i + n)⌋₊ + ⌊n * (l j + n)⌋₊ ≤ ⌊n * (e u + 2 * n)⌋₊
  constructor
  · intro h
    apply Nat.le_floor
    rw [Nat.cast_add]
    refine (add_le_add (Nat.floor_le (mul_nonneg hn.le (by linarith : 0 ≤ s i + n)))
      (Nat.floor_le (mul_nonneg hn.le (by linarith : 0 ≤ l j + n)))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hn.le
  · intro h
    by_contra! hbad
    have hg := (div_lt_iff₀ (by linarith : 0 < s i + l j - e u)).mp hgap
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_add] at hh
    have hf := Nat.floor_le (mul_nonneg hn.le (by linarith : 0 ≤ e u + 2 * n))
    linarith only [hg, hh, hf, Nat.lt_floor_add_one (n * (s i + n)),
      Nat.lt_floor_add_one (n * (l j + n))]

open scoped Classical in
/-- A row of the matching as a BP column on the three physical copies of Fin k. -/
def xyz (i j u : Fin k) : Items k 0 → ℕ :=
  Sum.elim (Sum.elim (fun a => if i = a then 1 else 0)
    (Sum.elim (fun a => if j = a then 1 else 0) (fun a => if u = a then 1 else 0)))
    Fin.elim0

open scoped Classical in
private theorem xyz_allowed {P : ThreeLists k} {G : ℕ} (h : Strong P G) (i j u : Fin k) :
    Allowed .BP (144 * G) (weights P G 0) (xyz i j u) ↔
      P.start i + P.duration j ≤ P.finish u := by
  have indicator_le (b a : Fin k) : (if b = a then 1 else 0) ≤ (1 : ℕ) := by
    split <;> decide
  have one : ∀ a, xyz i j u a ≤ 1 := by
    rintro ((a | a | a) | a)
    · exact indicator_le i a
    · exact indicator_le j a
    · exact indicator_le u a
    · exact Fin.elim0 a
  have size : (∑ a, xyz i j u a * weights P G 0 a) =
      (52 * G + P.start i) + (54 * G + P.duration j) + (38 * G - P.finish u) := by
    simp [Fintype.sum_sum_type, xyz, weights, ite_mul, add_assoc]
  simp only [Allowed, size, one_each h, one, implies_true, and_true]

open scoped Classical in
/-- Every label on this side is covered to weight one. -/
def Marginal {B : Type} [Fintype B] (x : B → ℝ) (X : B → Fin k) :=
  ∀ i, ∑ a, (if X a = i then x a else 0) = 1

variable {B : Type} [Fintype B] {x : B → ℝ} {X Y Z : B → Fin k}

open scoped Classical in
theorem Marginal.mass (h : Marginal x X) : ∑ a, x a = (k : ℝ) := by
  have H := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [sum_comm] at H
  simpa using H

open scoped Classical in
theorem xyz_cover (hx : Marginal x X) (hy : Marginal x Y) (hz : Marginal x Z) :
    ∀ i, ∑ a, x a * (xyz (X a) (Y a) (Z a) i : ℝ) = 1 := by
  rintro ((i|i|i)|i)
  · simpa [xyz, mul_ite] using hx i
  · simpa [xyz, mul_ite] using hy i
  · simpa [xyz, mul_ite] using hz i
  · exact Fin.elim0 i

open scoped Classical in
/-- An upper bound on the size of *every* matching and a matching attaining it. -/
def ExactDeficiency (s l e : Fin k → ℝ) (q : ℕ) : Prop :=
  (∀ r (f g h : Fin r ↪ Fin k), (∀ a, s (f a) + l (g a) ≤ e (h a)) → r + q ≤ k) ∧
  ∃ f g h : Fin (k - q) ↪ Fin k, ∀ a, s (f a) + l (g a) ≤ e (h a)

open scoped Classical in
/-- The matching may use arbitrary nonnegative real weights. The same
columns and weights attain both LP optima, with unrestricted integer packing. -/
theorem weighted_transfer {P : ThreeLists k}
    (loss : P.deficit q) (attained : Nonempty (P.Matching (k - q)))
    (legal : ∀ a, P.start (X a) + P.duration (Y a) ≤ P.finish (Z a))
    (pos : ∀ a, 0 ≤ x a) (hx : Marginal x X) (hy : Marginal x Y) (hz : Marginal x Z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℕ) (w : Items k 0 → ℕ), 0 < C ∧ TwoThree C w ∧
      (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧
      (∀ i j u, Allowed .BP C w (xyz i j u) ↔ P.start i + P.duration j ≤ P.finish u) ∧
      IsLeast {d | Packs C w d} (k + (q + 7) / 8) ∧
      ∀ M : Model, IsLeast (Costs M C w) (k : ℝ) := by
  obtain ⟨G, hG⟩ := scale P
  obtain ⟨A⟩ := attained
  have hq := loss _ A
  have opt : IsLeast {d | Packs (144 * G) (weights P G 0) d} (k + (q + 7) / 8) := by
    refine ⟨Fill.upper hG (by omega) A, ?_⟩
    intro d hd
    have := integral_lower (r := 0) hG loss (b := d) hd
    omega
  have range := size_range (r := 0) hG
  have card : Fintype.card (Items k 0) = 3 * k := by simp [Items]; omega
  have eq : (Fintype.card (Items k 0) : ℝ) / 3 = k := by rw [card]; push_cast; ring
  have full : Full (144 * G) (weights P G 0) := by
    rw [Full, eq]
    exact ⟨B, inferInstance, fun a => xyz (X a) (Y a) (Z a), x,
      fun a => (xyz_allowed hG _ _ _).mpr (legal a), pos, xyz_cover hx hy hz, hx.mass⟩
  have hG0 := hG.1
  obtain ⟨D, rng, close⟩ := shift_close (by omega) range he
  refine ⟨144 * G + 3 * D, fun i => weights P G 0 i + D, by omega, rng, close, ?_, ?_, ?_⟩
  · intro i j u
    simpa only [Allowed, shift range D] using xyz_allowed hG i j u
  · simpa only [shift_packs range] using opt
  · intro M
    rw [shift_costs range, ← eq]
    exact full.optimal range M

open scoped Classical in
/-- Theorem 5. Real input lists, a finite fractional matching (list
its supported rows), and exact integral deficiency q. The output sizes
may be taken rational even when the input coordinates are real. -/
theorem exact_transfer_real {s l e : Fin k → ℝ}
    (deficiency : ExactDeficiency s l e q)
    (legal : ∀ a, s (X a) + l (Y a) ≤ e (Z a))
    (pos : ∀ a, 0 ≤ x a) (hx : Marginal x X) (hy : Marginal x Y) (hz : Marginal x Z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℕ) (w : Items k 0 → ℕ), Fintype.card (Items k 0) = 3 * k ∧
      0 < C ∧ TwoThree C w ∧ (∀ i, |(w i : ℝ) / C - 1 / 3| < ε) ∧
      (∀ i j u, Allowed .BP C w (xyz i j u) ↔ s i + l j ≤ e u) ∧
      IsLeast {d | Packs C w d} (k + (q + 7) / 8) ∧
      ∀ M : Model, IsLeast (Costs M C w) (k : ℝ) := by
  obtain ⟨P, hP⟩ := discretize_lists s l e
  obtain ⟨loss, f, g, h, fits⟩ := deficiency
  have lower : P.deficit q :=
    fun r M => loss r M.x M.y M.z (fun a => (hP _ _ _).mpr (M.fits a))
  have upper : Nonempty (P.Matching (k - q)) :=
    ⟨⟨f, g, h, fun a => (hP _ _ _).mp (fits a)⟩⟩
  obtain ⟨C, w, hC, hw, close, iff, opt, lp⟩ := weighted_transfer lower upper
    (fun a => (hP _ _ _).mp (legal a)) pos hx hy hz he
  exact ⟨C, w, by simp [Items]; omega, hC, hw, close,
    fun i j u => (iff i j u).trans (hP i j u).symm, opt, lp⟩

end
end SlotTree
