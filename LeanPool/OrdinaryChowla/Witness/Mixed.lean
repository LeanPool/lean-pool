/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.BooleanCubeProduct

/-! # One distinguished vertex in a pair of boxes -/

@[expose] public section
noncomputable section

/-! ## Independent directions and one Cauchy–Schwarz step

Each direction is the difference of two independent uniform samples
from a nonempty finite set. Keeping the pairs, even when differences
coincide, retains the exact multiplicities.
-/

section

open scoped BigOperators NNRat
open OAI.Erdos3

namespace Chowla.Witness

section Means

variable {X Y Z : Type*}

theorem re_avg (A : Finset X) (F : X → ℂ) :
    (𝔼 x ∈ A, F x).re = 𝔼 x ∈ A, (F x).re := by
  simp [Finset.expect_eq_sum_div_card]

theorem star_avg (A : Finset X) (F : X → ℂ) :
    star (𝔼 x ∈ A, F x) = 𝔼 x ∈ A, star (F x) := by
  simp [Finset.expect_eq_sum_div_card]

theorem avg_norm_sq (A : Finset X) (F : X → ℂ) :
    ‖𝔼 x ∈ A, F x‖ ^ 2 = 𝔼 x ∈ A, 𝔼 y ∈ A, (F x * star (F y)).re := by
  rw [← mul_star_re_eq_norm_sq, star_avg, Finset.expect_mul_expect]
  simp only [re_avg]

theorem avg_sq (A : Finset X) (ha : A.Nonempty) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ 2 ≤ 𝔼 x ∈ A, f x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq A f (fun _ => (1 : ℝ))
  simpa [Finset.expect_const ha] using h

/-- Signed Jensen for exponents 1, 2, 4, ... -/
theorem avg_pow (A : Finset X) (ha : A.Nonempty) (n : ℕ) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ (2 ^ n) ≤ 𝔼 x ∈ A, f x ^ (2 ^ n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_sq A ha f) _).trans (ih fun x => f x ^ 2)

theorem avg_cycle {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (A : Finset X) (B : Finset Y) (C : Finset Z) (F : X → Y → Z → M) :
    (𝔼 x ∈ A, 𝔼 y ∈ B, 𝔼 z ∈ C, F x y z) =
      𝔼 y ∈ B, 𝔼 z ∈ C, 𝔼 x ∈ A, F x y z := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  exact Finset.expect_comm _ _ _

theorem sq_re_le_sq_norm (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end Means

/-- Sample a direction from a nonempty finite set. -/
abbrev Dir (G : Type*) := {Q : Finset G // Q.Nonempty}

variable {G : Type*}

/-- Ordered pairs of samples from the direction set. -/
def pairs (Q : Dir G) : Finset (G × G) := Q.val ×ˢ Q.val

theorem pairs_ne (Q : Dir G) : (pairs Q).Nonempty :=
  Q.property.product Q.property

open scoped Classical in
/-- Lists of ordered pairs with one pair drawn from each successive direction set. -/
def draws : List (Dir G) → Finset (List (G × G))
  | [] => {[]}
  | Q :: A => (pairs Q ×ˢ draws A).image (fun p => p.1 :: p.2)

theorem draws_ne (A : List (Dir G)) : (draws A).Nonempty := by
  classical
  induction A with
  | nil => exact ⟨[], by simp [draws]⟩
  | cons Q A ih =>
    rw [draws]
    exact ((pairs_ne Q).product ih).image _

variable [AddCommGroup G]

/-- Increment obtained by subtracting the first point from the second. -/
def step (p : G × G) : G := p.2 - p.1

/-- List of increments determined by a list of ordered pairs. -/
def steps (ps : List (G × G)) : List G := ps.map step

theorem avg_draws_cons {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (Q : Dir G) (A : List (Dir G)) (F : List G → M) :
    (𝔼 d ∈ draws (Q :: A), F (steps d)) =
      𝔼 p ∈ pairs Q, 𝔼 d ∈ draws A, F (step p :: steps d) := by
  classical
  have hin : Function.Injective (fun p : (G × G) × List (G × G) => p.1 :: p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  rw [draws, Finset.expect_image hin.injOn, Finset.expect_product]
  rfl

variable [Fintype G]

/-- The law of a sampled difference can be represented by two independent
    translates of a common uniform origin. -/
theorem re_shift (Q : Dir G) (A B : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) =
      (𝔼 x, (𝔼 a ∈ Q.val, A (x + a)) * star (𝔼 b ∈ Q.val, B (x + b))).re := by
  simp only [star_avg, Finset.expect_mul_expect, re_avg]
  rw [pairs, Finset.expect_product, avg_cycle Finset.univ Q.val Q.val]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  symm
  apply Fintype.expect_equiv (Equiv.addRight a)
  intro x
  simp only [Equiv.coe_addRight, step]
  rw [show x + a + (b - a) = x + b by abel]

theorem re_square (Q : Dir G) (A : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re) =
      𝔼 x, ‖𝔼 a ∈ Q.val, A (x + a)‖ ^ 2 := by
  unfold multiplicativeDerivative
  rw [re_shift Q A A]
  simp only [re_avg, mul_star_re_eq_norm_sq]

/-- Remove the bounded side of one direction. -/
theorem drop_side (Q : Dir G) (A B : G → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) ^ 2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re := by
  rw [re_shift, re_square]
  refine (sq_re_le_sq_norm _).trans ?_
  refine (norm_expect_mul_star_sq_le _ _).trans ?_
  apply mul_le_of_le_one_right (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  apply pow_le_one₀ (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Q.property fun _ _ => hB _)

end Chowla.Witness

end

/-! ## Alternating box averages and uniform directions -/

section

open scoped BigOperators NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating cube average with independent difference directions.
    The empty cube has value the real part of the ordinary mean. -/
def box (A : List (Dir G)) (f : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 x, (cubeProduct f (steps r) x).re

@[simp] theorem box_nil (f : G → ℂ) : box [] f = 𝔼 x, (f x).re := by
  simp [box, draws, steps]

theorem box_cons (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f = 𝔼 p ∈ pairs Q, box A (multiplicativeDerivative f (step p)) := by
  unfold box
  rw [avg_draws_cons Q A (fun hs => 𝔼 x, (cubeProduct f hs x).re)]
  simp only [cubeProduct_cons_eq_derivative]

theorem box_append (A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ B) f = 𝔼 r ∈ draws A, box B (cubeProduct f (steps r)) := by
  induction A generalizing f with
  | nil =>
    have he : cubeProduct f [] = f := funext (cubeProduct_nil f)
    simp [draws, steps, he]
  | cons Q A ih =>
    rw [List.cons_append, box_cons,
      avg_draws_cons Q A (fun hs => box B (cubeProduct f hs))]
    apply Finset.expect_congr rfl
    intro p _
    rw [ih]
    apply Finset.expect_congr rfl
    intro r _
    exact congrArg (box B) (funext (cubeProduct_cons_eq_derivative f _ _)).symm

theorem box_perm {A B : List (Dir G)} (h : A.Perm B) (f : G → ℂ) :
    box A f = box B f := by
  induction h generalizing f with
  | nil => rfl
  | cons Q _ ih => simp only [box_cons, ih]
  | swap Q R A =>
    simp only [box_cons]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro b _
    rw [multiplicativeDerivative_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem box_singleton (Q : Dir G) (f : G → ℂ) :
    box [Q] f = 𝔼 x, ‖𝔼 a ∈ Q.val, f (x + a)‖ ^ 2 := by
  simp only [box_cons, box_nil]
  exact re_square Q f

theorem box_nonneg {A : List (Dir G)} (hA : A ≠ []) (f : G → ℂ) :
    0 ≤ box A f := by
  cases A with
  | nil => exact absurd rfl hA
  | cons Q A =>
    have he : (Q :: A).Perm (A ++ [Q]) := List.perm_append_comm (l₁ := [Q])
    rw [box_perm he, box_append]
    apply Finset.expect_nonneg
    intro r _
    rw [box_singleton]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem box_le_one (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    box A f ≤ 1 := by
  apply Finset.expect_le (draws_ne A)
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Complex.re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

theorem box_star (A : List (Dir G)) (f : G → ℂ) :
    box A (fun x => star (f x)) = box A f := by
  simp only [box, cubeProduct_star]
  simp only [Complex.star_def, Complex.conj_re]

omit [Fintype G] in
theorem cube_translate (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    cubeProduct (fun y => f (y + t)) hs x = cubeProduct f hs (x + t) := by
  induction hs generalizing x with
  | nil => simp
  | cons h hs ih =>
    simp only [cubeProduct_cons, ih]
    rw [add_right_comm x h t]

theorem box_translate (A : List (Dir G)) (f : G → ℂ) (t : G) :
    box A (fun x => f (x + t)) = box A f := by
  simp only [box, cube_translate]
  apply Finset.expect_congr rfl
  intro r _
  exact Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem box_cross (A : List (Dir G)) (f : G → ℂ) (h k : G) :
    box A (fun x => star (f (x + h)) * f (x + k)) =
      box A (multiplicativeDerivative f (k - h)) := by
  have he : (fun x => star (f (x + h)) * f (x + k)) =
      (fun x => star (multiplicativeDerivative f (k - h) (x + h))) := by
    funext x
    simp only [multiplicativeDerivative, star_mul, star_star]
    rw [show x + h + (k - h) = x + k by abel, mul_comm]
  rw [he, box_star, box_translate]

/-- A uniform direction. -/
def full (G : Type*) [Fintype G] [Nonempty G] : Dir G := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem box_full (A : List (Dir G)) (f : G → ℂ) :
    box (full G :: A) f = 𝔼 t, box A (multiplicativeDerivative f t) := by
  rw [box_cons, pairs, Finset.expect_product, Finset.expect_comm]
  change (𝔼 a, 𝔼 b, box A (multiplicativeDerivative f (a - b))) = _
  exact expect_pair_sub_real (fun t => box A (multiplicativeDerivative f t))

theorem box_uniform (n : ℕ) (f : G → ℂ) :
    box (List.replicate n (full G)) f = (gowersMoment n f).re := by
  induction n generalizing f with
  | zero => simp [gowersMoment]
  | succ n ih =>
    rw [List.replicate_succ, box_full, gowersMoment, expect_re]
    simp only [ih]

theorem box_uniform_pow (n : ℕ) (hn : 0 < n) (f : G → ℂ) :
    box (List.replicate n (full G)) f = gowersNorm n f ^ (2 ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [box_uniform, gowersNorm_pow]

end Chowla.Witness

end

open scoped BigOperators NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating product over all vertices except the origin. -/
def puncture (f : G → ℂ) : List G → G → ℂ
  | [], _ => 1
  | h :: hs, x => puncture f hs x * star (cubeProduct f hs (x + h))

omit [Fintype G] in
theorem cube_puncture (f : G → ℂ) (hs : List G) (x : G) :
    cubeProduct f hs x = f x * puncture f hs x := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih => rw [cubeProduct_cons, ih, puncture, mul_assoc]

omit [Fintype G] in
theorem puncture_derivative (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture (multiplicativeDerivative f t) hs x =
      puncture f hs x * star (puncture f hs (x + t)) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_derivative, puncture, puncture, add_right_comm x t h]
    simp only [star_mul, star_star]
    ring

omit [Fintype G] in
theorem puncture_star (f : G → ℂ) (hs : List G) (x : G) :
    puncture (fun y => star (f y)) hs x = star (puncture f hs x) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_star, puncture, star_mul, mul_comm]

omit [Fintype G] in
theorem puncture_cons (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture f (t :: hs) x =
      star (f (x + t)) * puncture (multiplicativeDerivative f t) hs x := by
  rw [puncture, puncture_derivative, cube_puncture, star_mul]
  ring

/-- The two independent families of directions share exactly one vertex.
    Its function is z, and off that vertex the families carry f and g. -/
def mixed (A B : List (Dir G)) (z f g : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 s ∈ draws B,
    𝔼 x, (z x * puncture f (steps r) x * puncture g (steps s) x).re

theorem mixed_swap (A B : List (Dir G)) (z f g : G → ℂ) :
    mixed A B z f g = mixed B A z g f := by
  unfold mixed
  rw [Finset.expect_comm]
  simp only [mul_right_comm (z _) (puncture f _ _) (puncture g _ _)]

theorem mixed_step_fixed (Q : Dir G) (u v : List G) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (z x * puncture f (step p :: u) x * puncture g v x).re) ^ 2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x,
        (multiplicativeDerivative z (step p) x *
          puncture (multiplicativeDerivative f (step p)) u x *
          puncture (multiplicativeDerivative g (step p)) v x).re := by
  let A := fun x => z x * puncture f u x * puncture g v x
  have he (p : G × G) (x : G) : z x * puncture f (step p :: u) x * puncture g v x =
      A x * star (cubeProduct f u (x + step p)) := by
    rw [puncture]
    unfold A
    ring
  simp only [he]
  refine (drop_side Q A (cubeProduct f u) (cubeProduct_norm_le_one f hf u)).trans_eq ?_
  apply Finset.expect_congr rfl
  intro p _
  apply Finset.expect_congr rfl
  intro x _
  rw [puncture_derivative, puncture_derivative]
  congr 1
  simp only [multiplicativeDerivative, A, star_mul]
  ring

/-- Remove one bounded face, with all other directions held fixed. -/
theorem mixed_step (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    mixed (Q :: A) B z f g ^ 2 ≤
      𝔼 p ∈ pairs Q, mixed A B (multiplicativeDerivative z (step p))
        (multiplicativeDerivative f (step p)) (multiplicativeDerivative g (step p)) := by
  unfold mixed
  rw [avg_draws_cons Q A (fun hs =>
    𝔼 s ∈ draws B, 𝔼 x, (z x * puncture f hs x * puncture g (steps s) x).re)]
  rw [avg_cycle (pairs Q) (draws A) (draws B), avg_cycle (pairs Q) (draws A) (draws B)]
  refine (avg_sq _ (draws_ne A) _).trans ?_
  apply Finset.expect_le_expect
  intro r _
  refine (avg_sq _ (draws_ne B) _).trans ?_
  exact Finset.expect_le_expect fun s _ => mixed_step_fixed Q (steps r) (steps s) z f g hf

theorem mixed_cons (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (ih : ∀ t : G, (mixed A B (multiplicativeDerivative z t)
        (multiplicativeDerivative f t) (multiplicativeDerivative g t)) ^
          (2 ^ (A.length + B.length)) ≤ box (A ++ B) (multiplicativeDerivative z t)) :
    mixed (Q :: A) B z f g ^ (2 ^ ((Q :: A).length + B.length)) ≤ box ((Q :: A) ++ B) z := by
  rw [List.length_cons, Nat.add_right_comm A.length 1 B.length,
    pow_succ', pow_mul, List.cons_append, box_cons]
  refine (pow_le_pow_left₀ (sq_nonneg _) (mixed_step Q A B z f g hf) _).trans ?_
  refine (avg_pow _ (pairs_ne Q) _ _).trans ?_
  exact Finset.expect_le_expect fun p _ => ih (step p)

/-- One-vertex Gowers–Cauchy–Schwarz for the two independent families.
    The result includes the empty family case, where both sides are signed. -/
theorem mixed_bound (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    mixed A B z f g ^ (2 ^ (A.length + B.length)) ≤ box (A ++ B) z := by
  induction A generalizing z f g with
  | nil =>
    induction B generalizing z f g with
    | nil => simp [mixed, draws, steps, puncture]
    | cons Q B ih =>
      rw [mixed_swap, Nat.add_comm ([] : List (Dir G)).length, List.nil_append]
      have hstep (t : G) := ih (multiplicativeDerivative z t) (multiplicativeDerivative f t)
        (multiplicativeDerivative g t) (multiplicativeDerivative_norm_le_one f hf t)
        (multiplicativeDerivative_norm_le_one g hg t)
      have hswap (t : G) : mixed B [] (multiplicativeDerivative z t)
          (multiplicativeDerivative g t) (multiplicativeDerivative f t) ^
          (2 ^ (B.length + ([] : List (Dir G)).length)) ≤
          box (B ++ []) (multiplicativeDerivative z t) := by
        rw [mixed_swap]
        simpa only [List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
          using hstep t
      simpa only [List.append_nil] using mixed_cons Q B [] z g f hg hswap
  | cons Q A ih =>
    apply mixed_cons Q A B z f g hf
    intro t
    exact ih _ _ _ (multiplicativeDerivative_norm_le_one f hf t)
      (multiplicativeDerivative_norm_le_one g hg t)

end Chowla.Witness
