/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Witness.Mixed

/-! # Iteration of the coprime-direction replacement -/

@[expose] public section
noncomputable section

/-! ## Duplicating the label and removing the common origin -/

section

open scoped BigOperators NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A punctured face after the first step has been fixed. -/
def leaf (A : List (Dir G)) (f : G → ℂ) (h x : G) : ℂ :=
  𝔼 r ∈ draws A, star (f (x + h)) * puncture (multiplicativeDerivative f h) (steps r) x

theorem box_origin (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f =
      (𝔼 x, f x * (𝔼 a ∈ pairs Q, leaf A f (step a) x)).re := by
  rw [box_cons]
  simp only [leaf, Finset.mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs Q) (draws A)]
  apply Finset.expect_congr rfl
  intro a _
  unfold box
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro x _
  rw [cube_puncture, multiplicativeDerivative, mul_assoc]

/-- The two families after the original common vertex is removed. -/
def corner (A B : List (Dir G)) (f : G → ℂ) (h k : G) : ℝ :=
  mixed A B (fun x => star (f (x + h)) * f (x + k))
    (multiplicativeDerivative f h) (fun x => star (multiplicativeDerivative f k x))

theorem leaf_cross (A B : List (Dir G)) (f : G → ℂ) (h k : G) :
    (𝔼 x, (leaf A f h x * star (leaf B f k x)).re) = corner A B f h k := by
  simp only [leaf, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (draws A) (draws B)]
  unfold corner mixed
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  simp only [puncture_star, star_mul, star_star]
  congr 1
  ring

theorem corner_bound (A B : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h k : G) :
    corner A B f h k ^ (2 ^ (A.length + B.length)) ≤
      box (A ++ B) (multiplicativeDerivative f (k - h)) := by
  rw [← box_cross]
  exact mixed_bound A B _ _ _ (multiplicativeDerivative_norm_le_one f hf h)
    (fun x => by rw [norm_star]; exact multiplicativeDerivative_norm_le_one f hf k x)

variable {I : Type*}

/-- Cauchy–Schwarz at the original common vertex. The label and all
    its sampled directions are independently duplicated. -/
theorem drop_origin (S : Finset I) (Q : I → Dir G) (A : I → List (Dir G))
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (Q i :: A i) f) ^ 2 ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        corner (A i) (A j) f (step a) (step b) := by
  let V := fun (i : I) (x : G) => 𝔼 a ∈ pairs (Q i), leaf (A i) f (step a) x
  have he : (𝔼 i ∈ S, box (Q i :: A i) f) =
      (𝔼 x, f x * (𝔼 i ∈ S, V i x)).re := by
    rw [re_avg]
    simp_rw [Finset.mul_expect S, re_avg S]
    rw [Finset.expect_comm Finset.univ S]
    apply Finset.expect_congr rfl
    intro i _
    rw [box_origin, re_avg]
  have hcs := norm_expect_mul_star_sq_le f (fun x => star (𝔼 i ∈ S, V i x))
  simp only [star_star, norm_star] at hcs
  have hmax : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
  rw [he]
  refine (sq_re_le_sq_norm _).trans (hcs.trans ?_)
  refine (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) hmax).trans_eq ?_
  simp only [avg_norm_sq]
  rw [avg_cycle Finset.univ S S]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  simp only [V, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs (Q i)) (pairs (Q j))]
  simp only [leaf_cross]

/-- Before invoking coprimality, the new direction is the difference
    of an independent step from each of the two labels. -/
theorem merge_difference (S : Finset I) (hS : S.Nonempty) (Q : I → Dir G)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 * 2 ^ (t + t)) ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a)) := by
  let A : I → List (Dir G) := fun i => List.replicate t (Q i)
  simp only [List.replicate_succ (n := t)]
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (drop_origin S Q A hf) _).trans ?_
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro i _
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro j _
  refine (avg_pow _ (pairs_ne (Q i)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro a _
  refine (avg_pow _ (pairs_ne (Q j)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro b _
  simpa only [A, List.length_replicate] using
    corner_bound (A i) (A j) hf (step a) (step b)

end Chowla.Witness

end

/-! ## One replacement with a uniform direction -/

section

open scoped BigOperators NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable {I : Type*}

/-- The only mixing property needed of a family of directions. -/
def Mixing (S : Finset I) (Q : I → Dir G) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ F : G → ℝ, (∀ x, |F x| ≤ 1) →
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j), F (step b - step a)) ≤
      (𝔼 t, F t) + ε

theorem abs_box_le (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    |box A f| ≤ 1 := by
  unfold box
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le (draws_ne A) ?_)
  intro r _
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  exact (Complex.abs_re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

variable {S : Finset I} {Q : I → Dir G} {ε : ℝ}

open scoped Classical in
/-- Replace the difference of two sampled directions at distinct labels
    by a uniform direction. On the diagonal the whole cost is at most one. -/
theorem Mixing.one (hm : Mixing S Q ε) (hε : 0 ≤ ε)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (A : List (Dir G)) {f : G → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
      box A (multiplicativeDerivative f (step b - step a))) ≤
      box (full G :: A) f + (ε + if j = i then 1 else 0) := by
  by_cases he : j = i
  · rw [ite_eq_left he]
    have h0 := box_nonneg (A := full G :: A) (by simp) f
    refine le_trans (b := 1) ?_ (by linarith)
    apply Finset.expect_le (pairs_ne _)
    intro a _
    apply Finset.expect_le (pairs_ne _)
    intro b _
    exact box_le_one A (multiplicativeDerivative_norm_le_one f hf _)
  · rw [ite_eq_right he, add_zero, box_full]
    exact hm i hi j hj (Ne.symm he) (fun t => box A (multiplicativeDerivative f t))
      (fun t => abs_box_le A (multiplicativeDerivative_norm_le_one f hf t))

/-- One replacement, with the powers and diagonal cost explicit. -/
theorem Mixing.merge (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
  classical
  rw [pow_succ' (2 : ℕ)]
  refine (merge_difference S hS Q t hf).trans ?_
  have hdiag (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, (ε + if j = i then (1 : ℝ) else 0)) = ε + 1 / S.card := by
    rw [Finset.expect_add_distrib, Finset.expect_const hS]
    simp [Finset.expect_eq_sum_div_card, hi]
  have hstep (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a))) ≤
      (𝔼 j ∈ S, box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
    rw [← hdiag i hi, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun j hj => hm.one hε hi hj _ hf
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const hS]

theorem box_suffix (R A : List (Dir G)) (f : G → ℂ) :
    box (A ++ R) f = 𝔼 r ∈ draws R, box A (cubeProduct f (steps r)) := by
  rw [box_perm (List.perm_append_comm (l₁ := A) (l₂ := R)), box_append]

theorem box_splice (R A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ (B ++ (full G :: R))) f =
      𝔼 r ∈ draws R, box (full G :: (A ++ B)) (cubeProduct f (steps r)) := by
  rw [← List.append_assoc, box_perm List.perm_middle]
  rw [← List.cons_append, box_suffix R]

/-- Retain all additional directions and average them back after Jensen. -/
theorem Mixing.merge_suffix (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i) ++ R) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (List.replicate t (Q i) ++ (List.replicate t (Q j) ++ (full G :: R))) f) +
      (ε + 1 / S.card) := by
  simp only [box_splice R, box_suffix R]
  rw [Finset.expect_comm S (draws R), ← avg_cycle (draws R) S S]
  refine (avg_pow _ (draws_ne R) _ _).trans ?_
  have hstep (r : List (G × G)) (_ : r ∈ draws R) :=
    hm.merge hε hS t (cubeProduct_norm_le_one f hf (steps r))
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const (draws_ne R)]

end Chowla.Witness

end

open scoped BigOperators NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

section Powers

/-- Powers on the unit interval amplify an additive comparison error
    by at most the exponent. -/
theorem pow_le_error {x y δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hδ : 0 ≤ δ) (h : x ≤ y + δ) (n : ℕ) :
    x ^ n ≤ y ^ n + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ ≤ (y ^ n + n * δ) * x := mul_le_mul_of_nonneg_right ih hx
      _ = y ^ n * x + n * δ * x := add_mul _ _ _
      _ ≤ y ^ n * (y + δ) + n * δ :=
        add_le_add (mul_le_mul_of_nonneg_left h (pow_nonneg hy _))
          (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hδ) hx')
      _ ≤ _ := by
        have hh := mul_le_of_le_one_left hδ (show y ^ n ≤ 1 from pow_le_one₀ hy hy')
        linarith only [hh]

/-- Number of squarings needed to replace one block of t steps. -/
def depth : ℕ → ℕ
  | 0 => 0
  | t + 1 => t + t + 1 + depth t + depth t

/-- Accumulated cost of the iterated witness construction. -/
def cost : ℕ → ℝ
  | 0 => 0
  | t + 1 => cost t + (2 : ℝ) ^ depth t * (cost t + 2 ^ depth t)

theorem cost_nonneg (t : ℕ) : 0 ≤ cost t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost]
    positivity

theorem three_powers (t : ℕ) {x y z w δ : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hδ : 0 ≤ δ) (h₁ : x ^ (2 ^ (t + t + 1)) ≤ y + δ)
    (h₂ : y ^ (2 ^ depth t) ≤ z + cost t * δ)
    (h₃ : z ^ (2 ^ depth t) ≤ w + cost t * δ) :
    x ^ (2 ^ depth (t + 1)) ≤ w + cost (t + 1) * δ := by
  have he := pow_le_error (pow_nonneg hx _) (pow_le_one₀ hx hx') hy hy' hδ h₁ (2 ^ depth t)
  have h₄ : (x ^ (2 ^ (t + t + 1))) ^ (2 ^ depth t) ≤
      z + (cost t + 2 ^ depth t) * δ := by
    push_cast at he
    linarith only [he, h₂]
  have hh := cost_nonneg t
  have h₅ := pow_le_error (pow_nonneg (pow_nonneg hx _) _)
    (pow_le_one₀ (pow_nonneg hx _) (pow_le_one₀ hx hx'))
    hz hz' (by positivity) h₄ (2 ^ depth t)
  push_cast at h₅
  rw [depth, pow_add (2 : ℕ) (_ + _) (depth t), pow_add (2 : ℕ) _ (depth t),
    pow_mul, pow_mul, cost]
  linarith only [h₅, h₃]

end Powers

/-- A block of uniform directions, of the final order for t steps. -/
def block (G : Type*) [Fintype G] [Nonempty G] (t : ℕ) : List (Dir G) :=
  List.replicate (2 ^ t - 1) (full G)

theorem block_succ (t : ℕ) (R : List (Dir G)) :
    block G (t + 1) ++ R = block G t ++ (block G t ++ (full G :: R)) := by
  have h : 2 ^ (t + 1) - 1 = (2 ^ t - 1) + ((2 ^ t - 1) + 1) := by
    have hp : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    rw [pow_succ]
    omega
  unfold block
  rw [h, List.replicate_add, List.replicate_add]
  simp only [List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]

variable {I : Type*} {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replacing a family of t repeated directions by 2^t − 1 independent
    uniform directions. R records all external directions held in reserve. -/
theorem Mixing.iterate (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i) ++ R) f) ^ (2 ^ depth t) ≤
      box (block G t ++ R) f + cost t * (ε + 1 / S.card) := by
  induction t generalizing R with
  | zero => simp [block, depth, cost, Finset.expect_const hS]
  | succ t ih =>
    let A := fun i => List.replicate t (Q i)
    let U := block G t
    let T := full G :: R
    let δ := ε + 1 / S.card
    let Y := 𝔼 i ∈ S, 𝔼 j ∈ S, box (A i ++ (A j ++ T)) f
    let Z := 𝔼 j ∈ S, box (A j ++ (U ++ T)) f
    have hsecond : Y ^ (2 ^ depth t) ≤ Z + cost t * δ := by
      unfold Y Z
      rw [Finset.expect_comm]
      refine (avg_pow S hS (depth t) _).trans ?_
      have hpt (j : I) (_ : j ∈ S) :
          (𝔼 i ∈ S, box (A i ++ (A j ++ T)) f) ^ (2 ^ depth t) ≤
          box (A j ++ (U ++ T)) f + cost t * δ := by
        rw [box_perm (List.perm_append_comm_assoc (A j) U T)]
        exact ih (A j ++ T)
      refine (Finset.expect_le_expect hpt).trans_eq ?_
      rw [Finset.expect_add_distrib, Finset.expect_const hS]
    rw [block_succ]
    refine three_powers t ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hm.merge_suffix hε hS t R hf)
      hsecond (ih (U ++ T))
    · apply Finset.expect_nonneg
      intro i _
      exact box_nonneg (by simp [List.replicate_succ]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro i _
      apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp) f
    · exact Finset.expect_le hS fun _ _ => Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp [T]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · exact add_nonneg hε (by positivity)

/-- The final uniform box is exactly the ambient Gowers power. -/
theorem Mixing.concat (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    {t : ℕ} (ht : 0 < t) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i)) f) ^ (2 ^ depth t) ≤
      gowersNorm (2 ^ t - 1) f ^ (2 ^ (2 ^ t - 1)) + cost t * (ε + 1 / S.card) := by
  have hpow : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by decide) ht.ne'
  have he := hm.iterate hε hS t [] hf
  simpa only [List.append_nil, block, box_uniform_pow _ (Nat.sub_pos_of_lt hpow)] using he

end Chowla.Witness
