/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FirstChart

/-! # Packing in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G}

namespace Chart
variable (C : Chart L)
open Classical in
/-- The cost of the local difference between two elements. -/
def dist (x y : G) := C.d (L.total (L.inv x) y)

open Classical in
/-- A finite family in a chart ball with pairwise separation at least `s`. -/
def Packed (a s : ℝ) {α : Type} (f : α → G) : Prop :=
  (∀ i, C.d (f i) ≤ a) ∧ ∀ i j, C.dist (f i) (f j) < s → i = j

open Classical in
/-- A uniform bound on the cardinality of half-radius-separated families. -/
def HalfPacking (P : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 / 10 → ∀ {α : Type} [Fintype α] (f : α → G),
    C.Packed a (a / 2) f → Fintype.card α ≤ P

open Classical in
theorem pair_error {x y : G} (le : C.d x + C.d y ≤ 1) (i : C.I) :
    |C.v (L.total x y) i - C.v x i - C.v y i| ≤ (C.d x + C.d y) ^ 2 / 1000 := by
  rw [sub_sub]
  simpa [val, L.total_eq (L.right y)] using C.estimate [x, y] (by simpa) i

open Classical in
theorem inv_error (x : G) (le : 2 * C.d x ≤ 1) (i : C.I) :
    |C.v (L.inv x) i + C.v x i| ≤ (2 * C.d x) ^ 2 / 1000 := by
  have b := C.pair_error (x := L.inv x) (y := x) (by rw [C.inv]; linarith) i
  rw [L.total_eq (L.leftInv _), C.zero_v, sub_sub, zero_sub, abs_neg, C.inv, ← two_mul] at b
  exact b

open Classical in
theorem dist_small {a : ℝ} (pos : 0 < a) (le : a ≤ 1 / 10) {x y : G}
    (hx : C.d x ≤ a) (hy : C.d y ≤ a)
    (close : ∀ i, |C.v x i - C.v y i| ≤ a / 4) : C.dist x y < a / 2 := by
  refine lt_of_le_of_lt (C.sup _ (a / 3) (by positivity) ?_) (by linarith)
  intro i
  have b := C.pair_error (x := L.inv x) (y := y) (by rw [C.inv]; linarith) i
  rw [C.inv] at b
  have nx := C.nn x
  have ny := C.nn y
  have e := pow_le_pow_left₀ (add_nonneg nx ny) (add_le_add hx hy) 2
  obtain ⟨p, q⟩ := abs_le.mp b
  obtain ⟨r, s⟩ := abs_le.mp (C.inv_error x (by linarith) i)
  obtain ⟨u, v⟩ := abs_le.mp (close i)
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left le pos.le]

open Classical in
theorem amplify {a : ℝ} (pos : 0 < a) (le : a ≤ 1 / 10) {x y : G}
    (hx : C.d x ≤ a) (hy : C.d y ≤ a)
    {k : ℕ} (low : 1 / 20 ≤ (k : ℝ) * a) (high : (k : ℝ) * a ≤ 1 / 10)
    (close : ∀ i, |C.v (L.val (List.replicate k x)) i -
      C.v (L.val (List.replicate k y)) i| ≤ 1 / 200) :
    C.dist x y < a / 2 := by
  apply C.dist_small pos le hx hy
  intro i
  have p (z : G) (hz : C.d z ≤ a) :
      |C.v (L.val (List.replicate k z)) i - k * C.v z i| ≤ 1 / 100000 := by
    have d := (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)).trans high
    have b := C.estimate (List.replicate k z) (by rw [weightSum_replicate]; linarith) i
    rw [weightSum_replicate, weightSum_replicate] at b
    exact b.trans (by nlinarith [pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (C.nn z)) d 2])
  have kp : 0 < (k : ℝ) := pos_of_mul_pos_left (by linarith : 0 < (k : ℝ) * a) pos.le
  apply le_of_mul_le_mul_left _ kp
  rw [← abs_of_pos kp, ← abs_mul, abs_of_pos kp, abs_le]
  obtain ⟨b, c⟩ := abs_le.mp (p x hx)
  obtain ⟨d, e⟩ := abs_le.mp (p y hy)
  obtain ⟨s, t⟩ := abs_le.mp (close i)
  constructor <;> linarith

open Classical in
theorem amplify_family {a : ℝ} (pos : 0 < a) (le : a ≤ 1 / 10)
    {α : Type} {f : α → G} (p : C.Packed a (a / 2) f) :
    ∃ g : α → G, (∀ i, C.d (g i) ≤ 1 / 5) ∧
      ∀ i j, (∀ k, |C.v (g i) k - C.v (g j) k| ≤ 1 / 200) → i = j := by
  let k := ⌊(1 / 10 : ℝ) / a⌋₊
  have b : 1 ≤ (1 / 10 : ℝ) / a := (one_le_div pos).mpr le
  have hi : (k : ℝ) * a ≤ 1 / 10 := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have hk : 1 ≤ k := Nat.le_floor (by simpa using b)
  have l : 1 / 10 < ((k : ℝ) + 1) * a := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have u := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ k by exact_mod_cast hk) pos.le
  have lo : 1 / 20 ≤ (k : ℝ) * a := by linarith
  refine ⟨fun i => L.val (List.replicate k (f i)),?_, fun i j e =>
    p.2 i j (C.amplify pos le (p.1 i) (p.1 j) lo hi e)⟩
  intro i
  have d := (mul_le_mul_of_nonneg_left (p.1 i) (Nat.cast_nonneg k)).trans hi
  refine (C.short _ ?_).trans ?_ <;> rw [weightSum_replicate] <;> linarith

end Chart

namespace Paths
open Spectral
variable {A : Finset G} {K : Budget}

open Classical in
/-- The integral test scale for a target separation `a`. -/
def densityScale (K : Budget) (a : ℝ) := ⌈10 * stretch K * scale K / a⌉₊ + 1
open Classical in
/-- The cardinality bound on the density cover at the target separation. -/
def densityCount (K : Budget) (a : ℝ) := coverCount K (densityScale K a)
open Classical in
/-- The uniform packing bound obtained by multiplying the density count by the spectral budget. -/
def packingCount (K : Budget) := H K * densityCount K (1 / 1000)

namespace Regular
variable (h : L.Covered K A) (R : Regular L A K)
include h

open Classical in
theorem small_density {a : ℝ} (ha : 0 < a) {B : Finset G}
    (sub : R.inner (a / 10) ⊆ B) : A.card ≤ densityCount K a * B.card := by
  let n := densityScale K a
  have hn : 0 < n := Nat.succ_pos _
  have s := (stretch_spec K).1
  have p := scale_pos K
  have b : 10 * stretch K * scale K / a ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Nat.le_succ _))
  apply R.toTests.ball_size h hn
  intro x hx
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one
  have q := R.toTests.ball_mono le hx
  apply sub
  refine ⟨q, (R.upper (pad h q.1 (by decide) (by decide))).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans ?_
  rw [div_le_iff₀ ha] at b
  field_simp
  linarith

open Classical in
theorem packing_shift {x y : R.Class} (hx : R.size x ≤ 1 / 5) (hy : R.size y ≤ 1 / 5)
    {a b : G} (ha : a ∈ R.inner (1 / 1000 / 10)) (hb : b ∈ R.inner (1 / 1000 / 10))
    (eq : L.total (R.rep x) a = L.total (R.rep y) b) (i : R.I) :
    |10 * x.val i - 10 * y.val i| ≤ 1 / 200 := by
  have est (z : R.Class) (hz : R.size z ≤ 1 / 5) (c : G) (hc : c ∈ R.inner (1 / 1000 / 10)) :
      |R.v (L.total (R.rep z) c) i - z.val i| ≤ 1 / 5000 := by
    have m := total_mul h (R.rep_mem z).1.1 hc.1.1 (by decide)
    have t := R.error (R.four (R.rep_mem z)) (R.four hc) m i
    rw [R.rep_vec] at t
    have u := (R.coord (R.near h hc) i).trans hc.2
    have d := mul_le_mul (by unfold size at hz; linarith : R.t (R.rep z) ≤ 1 / 50)
      hc.2 (R.nn (R.near h hc)) (by norm_num)
    rw [abs_le] at u t ⊢
    constructor <;> linarith only [d, t.1, t.2, u.1, u.2]
  have p := est x hx a ha
  have q := est y hy b hb
  rw [eq] at p
  rw [abs_le] at p q ⊢
  constructor <;> linarith only [p.1, p.2, q.1, q.2]

open Classical in
theorem packing (_hK : 1 ≤ K.base) : (R.chart h).HalfPacking (packingCount K) := by
  intro a pos le α inst f hf
  obtain ⟨g, bound, sep⟩ := (R.chart h).amplify_family pos le hf
  let B := (R.inner_finite h (1 / 1000 / 10)).toFinset
  have sub : (B : Set G) = R.inner (1 / 1000 / 10) := Set.Finite.coe_toFinset _
  have size := R.small_density h (a := 1 / 1000) (by norm_num) (B := B) sub.ge
  obtain ⟨W, large, limit⟩ := growth h 23 (by decide)
  have mem (x : ↥B) : x.val ∈ R.inner (1 / 1000 / 10) := sub ▸ x.property
  have into (x : α × ↥B) : L.total (R.rep (g x.1)) x.2.val ∈ W := by
    have p := (R.rep_mem (g x.1)).1.1
    have q := (mem x.2).1.1
    exact large (pad h (joined h p q (by decide) (total_mul h p q (by decide)))
      (by decide) (by decide))
  let F : α × ↥B → ↥W := fun x => ⟨_, into x⟩
  have inj : Function.Injective F := by
    rintro ⟨i, u⟩ ⟨j, v⟩ eq
    have e : L.total (R.rep (g i)) u.val = L.total (R.rep (g j)) v.val := congrArg Subtype.val eq
    have ij := sep i j (R.packing_shift h (bound i) (bound j) (mem u) (mem v) e)
    subst j
    have p := (R.rep_mem (g i)).1.1
    have m := total_mul h p (mem u).1.1 (by decide)
    have n := total_mul h p (mem v).1.1 (by decide)
    rw [e] at m
    have r := pad h (joined h p (mem v).1.1 (by decide) n) (n := 72) (by decide) (by decide)
    have s := pad h p (n := 12) (by decide) (by decide)
    exact Prod.ext rfl (Subtype.ext (L.unique (cancel_shift h s r m) (cancel_shift h s r n)))
  have count := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at count
  have w : W.card ≤ H K * A.card := by
    exact_mod_cast limit
  have p : 0 < A.card := Finset.card_pos.mpr ⟨_, h.1.1⟩
  apply Nat.le_of_mul_le_mul_right _ p
  exact (Nat.mul_le_mul_left _ size).trans (by
    unfold packingCount
    rw [← mul_assoc, mul_right_comm, mul_right_comm (H K)]
    exact Nat.mul_le_mul_right _ (count.trans w))

end Regular
end Paths
end BGT.Local
