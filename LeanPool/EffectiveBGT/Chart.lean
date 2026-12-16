/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import LeanPool.EffectiveBGT.Subgroup

/-! # Chart in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G}

open Classical in
/-- The total cost of a word obtained by adding the costs of its letters. -/
def weightSum (d : G → ℝ) (w : List G) := (w.map d).sum

@[simp] theorem weightSum_nil (d : G → ℝ) : weightSum d [] = 0 := rfl
@[simp] theorem weightSum_cons (d : G → ℝ) (x : G) (w : List G) :
    weightSum d (x::w) = d x + weightSum d w := by simp [weightSum]
@[simp] theorem weightSum_append (d : G → ℝ) (u w : List G) :
    weightSum d (u++w) = weightSum d u + weightSum d w := by simp [weightSum]
@[simp] theorem weightSum_replicate (d : G → ℝ) (x : G) (n : ℕ) :
    weightSum d (List.replicate n x) = n * d x := by simp [weightSum, nsmul_eq_mul]

open Classical in
theorem weightSum_nn {d : G → ℝ} (pos : ∀ x, 0 ≤ d x) (w : List G) :
    0 ≤ weightSum d w := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact pos y

open Classical in
theorem weightSum_mem {d : G → ℝ} (pos : ∀ x, 0 ≤ d x) {w : List G} {x : G}
    (hx : x ∈ w) : d x ≤ weightSum d w := by
  apply List.single_le_sum _ _ (List.mem_map_of_mem hx)
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact pos y

open Classical in
theorem weightSum_abs {v d : G → ℝ} (bd : ∀ x, |v x| ≤ d x) (w : List G) :
    |weightSum v w| ≤ weightSum d w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [weightSum_cons, weightSum_cons]
    exact (abs_add_le _ _).trans (add_le_add (bd _) ih)

open Classical in
theorem weightSum_map_le {H : Type} {d : G → ℝ} {e : H → ℝ} {f : G → H} {c : ℝ}
    {w : List G} (b : ∀ x ∈ w, e (f x) ≤ c * d x) :
    weightSum e (w.map f) ≤ c * weightSum d w := by
  rw [weightSum, List.map_map, weightSum, ← List.sum_map_mul_left]
  exact List.sum_le_sum b

open Classical in
/-- A finite vector chart. Values of length above one are allowed to
give room for binary products. All word bounds use the total cost. -/
structure Chart (L : Local G) where
  finite : Finite G
  cancel : L.Cancellative Set.univ
  /-- The index type of the chart's vector coordinates. -/
  I : Type
  /-- The chart vector associated to a local group element. -/
  v : G → I → ℝ
  /-- The displacement cost assigned to a local group element. -/
  d : G → ℝ
  nn : ∀ x, 0 ≤ d x
  zero : ∀ x, d x = 0 ↔ x = L.e
  inv : ∀ x, d (L.inv x) = d x
  coord : ∀ x i, |v x i| ≤ d x
  sup : ∀ x c, 0 ≤ c → (∀ i, |v x i| ≤ c) → d x ≤ c
  binary : ∀ {x y}, d x + d y ≤ 5 → L.mul x y (L.total x y)
  estimate : ∀ w : List G, weightSum d w ≤ 1 → ∀ i,
    |v (L.val w) i - weightSum (fun x => v x i) w| ≤ (weightSum d w) ^ 2 / 1000
  bracket : ∀ x y, d x + d y ≤ 1 / 10 →
    ∃ z, L.mul (L.total y x) z (L.total x y) ∧ d z ≤ d x * d y

namespace Chart
variable (C : Chart L)

open Classical in
theorem unit : C.d L.e = 0 := (C.zero _).mpr rfl

open Classical in
theorem zero_v (i : C.I) : C.v L.e i = 0 :=
  abs_nonpos_iff.mp ((C.coord _ _).trans_eq C.unit)

open Classical in
theorem cost_bound (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ weightSum C.d w + (weightSum C.d w) ^ 2 / 1000 := by
  have p := weightSum_nn C.nn w
  apply C.sup _ _ (by positivity)
  intro i
  have a := C.estimate w le i
  have b := weightSum_abs (fun x => C.coord x i) w
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp a).1, (abs_le.mp b).1],
    by linarith [(abs_le.mp a).2, (abs_le.mp b).2]⟩)

open Classical in
theorem short (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ 2 * weightSum C.d w :=
  (C.cost_bound w le).trans (by nlinarith [weightSum_nn C.nn w])

open Classical in
theorem split (x y : List G) (le : weightSum C.d x + weightSum C.d y ≤ 1) :
    L.mul (L.val x) (L.val y) (L.val (x++y)) := by
  induction x with
  | nil => exact L.left _
  | cons a x ih =>
    rw [weightSum_cons] at le
    have ax := weightSum_nn C.nn x
    have ay := weightSum_nn C.nn y
    have na := C.nn a
    have b := C.short x (by linarith)
    have c := C.short y (by linarith)
    have f := C.short (a::x) (by rw [weightSum_cons]; linarith)
    have g := C.short (x++y) (by rw [weightSum_append]; linarith)
    rw [weightSum_cons] at f
    rw [weightSum_append] at g
    have m := C.binary (x := a) (y := L.val x) (by linarith)
    have n := C.binary (x := L.val (a::x)) (y := L.val y) (by linarith)
    have p := C.binary (x := a) (y := L.val (x++y)) (by linarith)
    rw [L.assoc m (ih (by linarith)) n p] at n
    exact n

open Classical in
theorem product (w : List G) (le : weightSum C.d w ≤ 1) : L.Product w (L.val w) := by
  refine ⟨L.val, rfl, fun x => L.total_eq (L.right _), rfl,?_⟩
  intro a b c d eq
  subst w
  simp only [weightSum_append] at le
  exact C.split b c (by linarith [weightSum_nn C.nn a, weightSum_nn C.nn d])

open Classical in
theorem total_le {x y : G} (le : C.d x + C.d y ≤ 1) :
    C.d (L.total x y) ≤ 2 * (C.d x + C.d y) := by
  simpa [val, L.total_eq (L.right y)] using C.short [x, y] (by simpa)

open Classical in
theorem assoc {x y z : G} (le : C.d x + C.d y + C.d z ≤ 1) :
    L.total (L.total x y) z = L.total x (L.total y z) := by
  have p := C.nn x
  have q := C.nn y
  have r := C.nn z
  exact L.assoc (C.binary (by linarith)) (C.binary (by linarith))
    (C.binary (by linarith [C.total_le (x := x) (y := y) (by linarith)]))
    (C.binary (by linarith [C.total_le (x := y) (y := z) (by linarith)]))

open Classical in
theorem power_lower (x : G) (n : ℕ) (le : (n : ℝ) * C.d x ≤ 1) :
    (99 : ℝ) / 100 * n * C.d x ≤ C.d (L.val (List.replicate n x)) := by
  let z := L.val (List.replicate n x)
  have nx := C.nn x
  have nz := C.nn z
  by_cases hn : n = 0
  · subst n; simpa [z] using nz
  have p : 0 < (n : ℝ) := by positivity
  have b : C.d x ≤ (C.d z + (n * C.d x) ^ 2 / 1000) / n := by
    apply C.sup _ _ (by positivity)
    intro i
    have a := C.estimate (List.replicate n x) (by rwa [weightSum_replicate]) i
    rw [weightSum_replicate, weightSum_replicate] at a
    have c := C.coord z i
    rw [le_div_iff₀ p, mul_comm, ← abs_of_pos p, ← abs_mul, abs_of_pos p, abs_le]
    change |C.v z i - _| ≤ _ at a
    constructor <;> linarith [(abs_le.mp a).1, (abs_le.mp a).2, (abs_le.mp c).1, (abs_le.mp c).2]
  rw [le_div_iff₀ p] at b
  change _ ≤ C.d z
  nlinarith [mul_nonneg p.le nx]

end Chart
end BGT.Local
