/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Boxes

/-! Control ordered coordinates by the signed counts of the original word. -/
@[expose] public noncomputable section
namespace BGT.Local.Chart
open Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ} {δ : ℝ}

open Classical in
/-- The weighted sum of the absolute values of the coordinates. -/
def linearCost (m b : Fin r → ℝ) := ∑ i, |b i| * m i

open Classical in
theorem abs_vector_le (C : Chart L) (x : G) {b t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, |b * C.v x i| ≤ t) : |b| * C.d x ≤ t := by
  by_cases z : b = 0
  · simpa [z] using ht
  have p := abs_pos.mpr z
  rw [mul_comm, ← le_div_iff₀ p]
  apply C.sup _ _ (by positivity)
  intro i
  rw [le_div_iff₀ p, mul_comm, ← abs_mul]
  exact h i

namespace Tower
variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
/-- At each removal the raw projection annihilates the last generator.
The second sign of the new chart contributes only a quadratic error. -/
theorem linear_bound (T : Tower δ C g m S) (pd : 0 ≤ δ)
    (b : Fin r → ℝ) {η : ℝ} (nn : 0 ≤ η)
    (bd : ∀ i, |∑ j, b j * C.v (g j) i| ≤ η) :
    linearCost m b ≤ growth r * (η + δ * linearCost m b) := by
  induction T generalizing η with
  | stop => simpa [linearCost, growth] using nn
  | @step G L C U small r g m S prev ih =>
    let a := initVec b
    let B := linearCost m a
    let c := b (Fin.last r)
    have cost : linearCost (snoc m (C.d U.u)) b = B + |c| * C.d U.u := by
      unfold linearCost
      rw [Fin.sum_univ_castSucc]
      simp [B, linearCost, snoc, a, c, initVec]
    have nb : 0 ≤ B := sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (prev.pos j).le
    have split (i : C.I) : |(∑ j, a j * C.v (U.rep (g j)) i) + c * C.v U.u i| ≤ η := by
      have e := bd i
      rw [Fin.sum_univ_castSucc] at e
      simpa only [U.lift_cast, U.lift_last] using e
    have last : |c| * C.d U.u ≤ η + B := by
      apply C.abs_vector_le _ (by positivity)
      intro i
      have e : |∑ j, a j * C.v (U.rep (g j)) i| ≤ B := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((C.coord _ _).trans
          ((U.lift_length g j).trans (prev.gen j))) (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (split i), abs_le.mp e]
    have raw (i : C.I) : |∑ j, a j * U.raw i (g j)| ≤ 3 * η := by
      have e : (∑ j, a j * U.raw i (g j)) =
          ((∑ j, a j * C.v (U.rep (g j)) i) + c * C.v U.u i) -
          U.ratio i * ((∑ j, a j * C.v (U.rep (g j)) U.pivot) + c * C.v U.u U.pivot) := by
        simp only [Direction.raw, Direction.proj, mul_sub, sum_sub_distrib, mul_add, mul_sum]
        simp_rw [mul_left_comm (a _) (U.ratio i)]
        have z : U.ratio i * C.v U.u U.pivot = C.v U.u i :=
          div_mul_cancel₀ _ (abs_pos.mp U.pivot_pos)
        linarith only [congrArg (fun t : ℝ => c * t) z]
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [split i, mul_le_mul (U.ratio_le i) (split U.pivot) (abs_nonneg _) (by
          norm_num)]
    have err (i : C.I) :
        |(∑ j, a j * U.opposite i (g j)) + ∑ j, a j * U.raw i (g j)| ≤ 12 * δ * B := by
      rw [← sum_add_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      unfold B linearCost
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [← mul_add, abs_mul]
      have h := (U.lift_length g j).trans (prev.gen j)
      have sq := mul_le_mul (h.trans (prev.le j)) h (C.nn _) pd
      have sq_bound : C.d (U.rep (g j)) ^ 2 ≤ δ * m j := by
        rw [pow_two]
        exact sq
      have e := (U.signed_error (g j) i).trans
        (mul_le_mul_of_nonneg_left sq_bound (by norm_num))
      exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans_eq (by ring)
    have next (i : U.nextChart.I) :
        |∑ j, a j * U.nextChart.v (g j) i| ≤ 100000000 * (3 * η + 12 * δ * B) := by
      change |∑ j, a j * U.vector (g j) i| ≤ _
      simp only [Direction.vector, mul_left_comm (a _) (100000000 : ℝ), ← mul_sum, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 100000000)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rcases i with ⟨s, i⟩
      cases s
      · simp only [Bool.false_eq_true, ite_false]
        rw [abs_le]
        constructor <;> linarith only [abs_le.mp (raw i), abs_le.mp (err i)]
      simpa only [ite_true] using (raw i).trans
        (le_add_of_nonneg_right (show 0 ≤ 12 * δ * B by positivity))
    have recur := ih a (by positivity) next
    rw [cost, growth_succ]
    have ng := growth_one r
    have q := C.nn U.u
    change B ≤ growth r * (100000000 * (3 * η + 12 * δ * B) + δ * B) at recur
    have gp := growth_pos r
    linarith only [last, recur, le_mul_of_one_le_left nn ng,
      mul_nonneg gp.le nn, mul_nonneg gp.le (mul_nonneg pd nb),
      mul_nonneg gp.le (mul_nonneg pd (mul_nonneg (abs_nonneg c) q))]

end Tower
variable {D : ℕ}

open Classical in
/-- The real sign associated with a signed generator index. -/
def signed (a : Letter r) : ℝ := if a.2 then 1 else - 1
open Classical in
/-- The sum of signed occurrences of a specified letter in the word. -/
def balance (w : Word r) (i : Fin r) :=
  weightSum (fun a : Letter r => if a.1 = i then signed a else 0) w

open Classical in
theorem balance_le (w : Word r) (i : Fin r) :
    |balance w i| ≤ ((w.filter fun a => a.1 == i).length : ℝ) := by
  induction w with
  | nil => simp [balance]
  | cons a w ih =>
    unfold balance at *
    rw [weightSum_cons]
    apply (abs_add_le _ _).trans
    rw [List.filter_cons]
    by_cases h : a.1 = i
    · have z : |signed a| = 1 := by unfold signed; split <;> simp
      simp [h, z]
      linarith
    simp [h, ih]

open Classical in
theorem balance_ordered (n : Fin r → ℤ) (i : Fin r) : balance (ordered n) i = (n i : ℝ) := by
  let f (a : Letter r) := if a.1 = i then signed a else (0 : ℝ)
  let block (j : Fin r) := List.replicate (n j).natAbs (j, decide (0 ≤ n j))
  have e (v : List (Fin r)) :
      weightSum f (v.flatMap block) = weightSum (fun j => if j = i then (n i : ℝ) else 0) v := by
    induction v with
    | nil => simp
    | cons j v ih =>
      rw [List.flatMap_cons, weightSum_append, ih, weightSum_cons]
      congr 1
      unfold block
      rw [weightSum_replicate]
      by_cases h : j = i
      · subst j
        by_cases z : 0 ≤ n i
        · simp [f, signed, z, abs_of_nonneg (show 0 ≤ (n i : ℝ) by exact_mod_cast z)]
        simp [f, signed, z, abs_of_neg (show (n i : ℝ) < 0 by exact_mod_cast lt_of_not_ge z)]
      simp [f, h]
  apply (e (List.finRange r)).trans
  rw [weightSum, ← List.sum_toFinset _ (List.nodup_finRange r), List.toFinset_finRange]
  simp

open Classical in
/-- Linearization of a signed word. The error for inverses is charged
once for each occurrence, with its own generator length. -/
theorem signed_sum (C : Chart L) (g : Fin r → G) (sm : ∀ j, C.d (g j) ≤ δ)
    (tiny : δ ≤ 1 / 1000000) (w : Word r) (i : C.I) :
    |weightSum (fun x => C.v x i) (w.map (L.readLetter g)) -
      ∑ j, balance w j * C.v (g j) i| ≤ 4 * δ * weightSum C.d (w.map (L.readLetter g)) := by
  induction w with
  | nil => simp [balance]
  | cons a w ih =>
    have update (j : Fin r) :
        balance (a::w) j = (if a.1 = j then signed a else 0) + balance w j := weightSum_cons _ _ _
    simp only [List.map_cons, weightSum_cons, update, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, C.read_cost]
    rw [add_sub_add_comm, mul_add]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ih
    have d := C.nn (g a.1)
    have h := sm a.1
    unfold readLetter signed
    split
    · simp only [one_mul, sub_self, abs_zero, ge_iff_le]
      exact mul_nonneg (by linarith) d
    rw [neg_one_mul, sub_neg_eq_add]
    apply (C.inv_error _ (by linarith) i).trans
    nlinarith [mul_le_mul_of_nonneg_right h d]

open Classical in
theorem linearize (C : Chart L) (g : Fin r → G) (sm : ∀ j, C.d (g j) ≤ δ)
    (tiny : δ ≤ 1 / 1000000) (w : Word r) {B : ℝ}
    (small : weightSum C.d (w.map (L.readLetter g)) ≤ 1)
    (cost : weightSum C.d (w.map (L.readLetter g)) ≤ B) (pd : 0 ≤ δ) (i : C.I) :
    |C.v (L.val (w.map (L.readLetter g))) i - ∑ j, balance w j * C.v (g j) i| ≤
      B ^ 2 + 4 * δ * B := by
  have t := C.estimate _ small i
  have e := C.signed_sum g sm tiny w i
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add t e).trans
  exact add_le_add (by nlinarith [pow_le_pow_left₀ (weightSum_nn C.nn _) cost 2])
    (mul_le_mul_of_nonneg_left cost (by positivity))

namespace Tower
variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
theorem close_cost (b : Budget r D δ) {η t : ℝ}
    (ht : 0 ≤ t) (h : t ≤ growth r * (η + δ * t))
    (le : η ≤ 2 * ((2 * growth r * ((r : ℝ) + 1) * δ) ^ 2 + 4 * δ * (2 * growth r * ((r : ℝ) + 1)
        * δ))) :
    t ≤ δ := by
  have g := growth_pos r
  have p := b.pos
  have u := mul_le_mul_of_nonneg_right (growth_one r) (by positivity : 0 ≤ (r : ℝ) + 1)
  have a : 1 ≤ growth r * ((r : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have z := mul_le_mul_of_nonneg_left a
    (by positivity : 0 ≤ (growth r) ^ 2 * ((r : ℝ) + 1) * δ ^ 2)
  linarith only [h, mul_le_mul_of_nonneg_left le g.le,
    mul_le_mul_of_nonneg_right b.tiny ht, mul_le_mul_of_nonneg_right b.slack p.le, z, p]

open Classical in
theorem ordered_bound (T : Tower δ C g m S) (b : Budget r D δ)
    {w : Word r} (fit : Fits (sides δ m) w) {n : Fin r → ℤ}
    (en : expCost m n ≤ growth r * (2 * (r * δ)))
    (eq : L.val (L.sequence g n) = L.val (w.map (L.readLetter g))) (i : Fin r) :
    |(n i : ℝ)| ≤ 2 * sides δ m i := by
  let a := fun j => balance (ordered n) j - balance w j
  let B := 2 * growth r * ((r : ℝ) + 1) * δ
  have pd := b.pos
  have gp := growth_pos r
  have sm (j) := (T.gen j).trans (T.le j)
  have v := C.fits_cost fit T.side_cost
  have u := (C.sequence_cost T.gen n).trans en
  have dn : weightSum C.d (L.sequence g n) ≤ B := by unfold B; linarith only [u, mul_pos gp pd]
  have dw : weightSum C.d (w.map (L.readLetter g)) ≤ B := by
    apply v.trans
    unfold B
    linarith only [mul_le_mul_of_nonneg_right (growth_one r)
      (by positivity : 0 ≤ (r : ℝ) * δ), mul_pos gp pd, mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
          pd.le]
  have bd (j : C.I) : |∑ k, a k * C.v (g k) j| ≤ 2 * (B ^ 2 + 4 * δ * B) := by
    have x := C.linearize g sm b.small (ordered n) (by
      change weightSum C.d (L.sequence g n) ≤ _
      linarith only [u, b.boxes]) dn pd.le j
    have y := C.linearize g sm b.small w (v.trans (b.cost.trans (by norm_num))) dw pd.le j
    unfold sequence at eq
    rw [eq] at x
    simp only [a, sub_mul, sum_sub_distrib]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp x, abs_le.mp y]
  have q := T.linear_bound pd.le a (by positivity) bd
  have le : linearCost m a ≤ δ := close_cost b
    (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (T.pos j).le) q le_rfl
  have ei : |a i| * m i ≤ δ := (single_le_sum (f := fun j => |a j| * m j)
    (fun j _ => mul_nonneg (abs_nonneg _) (T.pos j).le) (mem_univ i)).trans le
  have ea : |a i| ≤ sides δ m i := (le_div_iff₀ (T.pos i)).mpr ei
  unfold a at ea
  rw [balance_ordered] at ea
  have e := abs_sub_le (n i : ℝ) (balance w i) 0
  simp only [sub_zero] at e
  linarith only [e, ea, (balance_le w i).trans (fit i)]

end Tower
end BGT.Local.Chart
