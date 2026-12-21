/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Bound
public import LeanPool.OrdinaryChowla.PrimeTwist.ClearEval
import Mathlib.Data.Fintype.BigOperators

/-! # Fixed horizontal and central coordinates -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

lemma eval_add (d : ℕ) (A B : Coeff) (t : ℝ) :
    rightEval d (A + B) t = rightEval d A t + rightEval d B t := by
  simp [rightEval, coeffEval, add_mul, sum_add_distrib]

lemma eval_neg (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (-A) t = -rightEval d A t := by
  simp [rightEval, coeffEval]

lemma eval_shift (d a : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) t = rightEval d A (a * t) := by
  simp only [rightEval, coeffEval, shift, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Coordinates before the central corrections. The parameter H in the
auxiliary frame is unused. The physical window has radius h. -/
structure Charts (α ι : Type*) [Fintype ι] where
  /-- Underlying frame of positions and prime labels. -/
  pos : Frame α
  /-- Scale converting a frame position to a chart center. -/
  h : ℝ
  hpos : 0 < h
  /-- Bilinear bracket determining the central correction. -/
  B : Bracket ι
  /-- Uniform entrywise bound on the bracket matrix. -/
  D : ℝ
  hB : B.Bounded D
  /-- Horizontal polynomial coefficients at each vertex. -/
  v : α → ℕ → ι → ℝ
  /-- Central polynomial coefficients at each vertex. -/
  z : α → ℕ → ℝ

namespace Charts
variable (G : Charts α ι)

/-- Degree bound supplied by the frame. -/
abbrev d := G.pos.d
/-- Exponent used to control growth away from a chart center. -/
abbrev n := G.d + 1
/-- Position of each undilated chart. -/
abbrev X := G.pos.X
/-- Prime scale in the underlying frame. -/
abbrev Q := G.pos.Q
/-- Primes available for chart comparisons. -/
abbrev P := G.pos.P
/-- Sup norm bound for the bracket in these coordinates. -/
abbrev K := cost ι G.D

lemma kpos : 0 ≤ G.K := cost_nonneg G.hB.nonneg

/-- Growth factor at distance `|t/h - X x|` from the chart center. -/
def weight (x : α) (t : ℝ) := (1 + |t / G.h - G.X x|) ^ G.n

lemma weight_ge (x : α) (t : ℝ) : 1 ≤ G.weight x t :=
  one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

lemma weight_center (x : α) : G.weight x (G.h * G.X x) = 1 := by
  simp [weight, mul_div_cancel_left₀ _ G.hpos.ne']

/-- Radius allowance for one composition of chart comparisons. -/
def jump (C : ℝ) := bump G.K (max 1 C)
/-- Radius available after two comparison steps. -/
def radius (C : ℝ) := G.jump (G.jump C)
/-- Enlarged radius used to descend from two branches. -/
def grow (C : ℝ) := 2 * G.radius C

lemma jump_ge (C : ℝ) : max 1 C ≤ G.jump C := bump_ge G.kpos (le_max_left _ _)
lemma jump_large (C : ℝ) : C ≤ G.jump C := (le_max_right _ _).trans (G.jump_ge C)
lemma jump_mono : Monotone G.jump := fun _ _ h =>
  bump_mono G.kpos (zero_le_one.trans (le_max_left _ _)) (max_le_max_left _ h)
lemma radius_ge (C : ℝ) : 1 ≤ G.radius C := (le_max_left _ _).trans (G.jump_ge _)
lemma radius_large (C : ℝ) : C ≤ G.radius C := (G.jump_large C).trans (G.jump_large _)
lemma radius_mono : Monotone G.radius := G.jump_mono.comp G.jump_mono
lemma grow_ge (C : ℝ) : G.radius C ≤ G.grow C := by unfold grow; linarith [G.radius_ge C]
lemma grow_mono : Monotone G.grow := fun _ _ h =>
  mul_le_mul_of_nonneg_left (G.radius_mono h) (by norm_num)

/-- A composed right polynomial may have acquired an integral constant
through the alternating product of two horizontal right translations. -/
def Compare (C : ℝ) (x y : α) (a b : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x (a * t)) (G.weight y (b * t))
    (vectorEval G.d (G.v x) (a * t)) (vectorEval G.d (G.v y) (b * t))
    (coeffEval G.d (G.z x) (a * t)) (coeffEval G.d (G.z y) (b * t))
    c (rightEval G.d A t + k)

namespace Compare
variable {G} {C M : ℝ} {x y z : α} {a b r : ℕ} {c e : Hor ι} {A L : Coeff}

lemma mono (h : G.Compare C x y a b c A) (hle : C ≤ M) : G.Compare M x y a b c A := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun t => (hk t).mono hle⟩

lemma reverse (h : G.Compare C x y a b c A) : G.Compare C y x b a (-c) (-A) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, fun t => ?_⟩
  simpa only [eval_neg, Int.cast_neg, neg_add] using (hk t).reverse

lemma dilate (h : G.Compare C x y a b c A) (r : ℕ) :
    G.Compare C x y (a * r) (b * r) c (shift r A) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun t => ?_⟩
  simpa only [eval_shift, Nat.cast_mul, mul_assoc] using hk (r * t)

lemma chain (h : G.Compare C x y a b c A) (k : G.Compare C y z b r e L) :
    G.Compare (G.jump C) x z a r (c + e) (A + L) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  refine ⟨i + j + lattice G.B e c, fun t => ?_⟩
  have h' := Controlled.chain G.hB ((hi t).mono (le_max_right 1 C))
    ((hj t).mono (le_max_right 1 C))
  rw [eval_add, Int.cast_add, Int.cast_add,
    show rightEval G.d A t + rightEval G.d L t +
        (i + (j : ℝ) + lattice G.B e c) =
      rightEval G.d A t + i + (rightEval G.d L t + j) + lattice G.B e c by ring]
  exact h'

end Compare
end Charts

/-- Integral margin around a rounded horizontal coordinate. -/
def digits (C : ℝ) := ⌈C + 1⌉₊
/-- Number of candidate horizontal vectors in a coordinate box. -/
def paletteSize (ι : Type*) [Fintype ι] (C : ℝ) := (2 * digits C + 1) ^ Fintype.card ι

/-- Integer vectors within the given margin of each coordinate floor. -/
def box (C : ℝ) (v : ι → ℝ) : Finset (Hor ι) := by
  classical
  exact Fintype.piFinset fun i => Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)

lemma box_card (C : ℝ) (v : ι → ℝ) : (box C v).card = paletteSize ι C := by
  classical
  have hi (i : ι) :
      (Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)).card = 2 * digits C + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [box, Fintype.card_piFinset, hi, prod_const, card_univ, paletteSize]

lemma palette_mono {C R : ℝ} (h : C ≤ R) : paletteSize ι C ≤ paletteSize ι R := by
  unfold paletteSize
  have hd : digits C ≤ digits R := Nat.ceil_mono (by linarith)
  gcongr

lemma mem_box {C : ℝ} {v : ι → ℝ} {c : Hor ι} (h : ∀ i, |v i - c i| ≤ C) : c ∈ box C v := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := abs_le.mp (h i)
  have hs : C + 1 ≤ (digits C : ℝ) := Nat.le_ceil _
  have hi := Int.floor_le (v i)
  have hj := Int.lt_floor_add_one (v i)
  apply mem_Icc.mpr
  constructor
  · exact_mod_cast (show (⌊v i⌋:ℝ) - digits C ≤ c i by linarith)
  exact_mod_cast (show (c i : ℝ) ≤ (⌊v i⌋:ℝ) + digits C by linarith)

namespace Charts
variable (G : Charts α ι)

/-- A comparison of two nearby prime dilates with a degree-bounded central correction. -/
def Comp (C : ℝ) (u v : Pt α) (c : Hor ι) (A : Coeff) : Prop :=
  |G.pos.loc u - G.pos.loc v| ≤ C * G.Q ∧ Degree G.d A ∧
    G.Compare C u.1 v.1 v.2 u.2 c A

/-- Comparison after multiplication of both prime labels by a common prime. -/
def Branch (C : ℝ) (u v : Pt α) (a : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  u.2 ∈ G.P ∧ v.2 ∈ G.P ∧ a ∈ G.P ∧ Degree G.d A ∧
    G.Compare (G.radius C) u.1 v.1 (v.2 * a) (u.2 * a) c A

/-- Difference of the horizontal polynomials at corresponding chart positions. -/
def offset (u v : Pt α) :=
  vectorEval G.d (G.v u.1) (G.h * G.X u.1) -
    vectorEval G.d (G.v v.1) (u.2 * (G.h * G.X u.1 / v.2))

variable {G} {u v : Pt α} {C : ℝ} {a : ℕ} {c : Hor ι} {A : Coeff}

lemma Branch.test (h : G.Branch C u v a c A) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B (G.radius C)
      (G.weight u.1 (v.2 * t)) (G.weight v.1 (u.2 * t))
      (vectorEval G.d (G.v u.1) (v.2 * t)) (vectorEval G.d (G.v v.1) (u.2 * t))
      (coeffEval G.d (G.z u.1) (v.2 * t)) (coeffEval G.d (G.z v.1) (u.2 * t))
      c (rightEval G.d A (t / a) + k) := by
  obtain ⟨_, _, ha, _, k, hk⟩ := h
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ ha).ne_zero
  refine ⟨k, fun t => ?_⟩
  simpa only [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ ha'] using hk (t / a)

lemma Branch.color (h : G.Branch C u v a c A) : c ∈ box (G.radius C) (G.offset u v) := by
  have hp : (v.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ h.2.1).ne_zero
  obtain ⟨k, hk⟩ := h.test
  have hw := hk (G.h * G.X u.1 / v.2)
  rw [mul_div_cancel₀ _ hp, G.weight_center] at hw
  obtain ⟨e, g, he, hb, _⟩ := hw.rep
  apply mem_box
  intro i
  have hh := congrFun he.horiz i
  unfold offset
  simp only [Pi.add_apply, Pi.sub_apply, vec] at hh ⊢
  rw [hh, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  simpa using hb.horiz i

end Charts

section
variable {A B : Coeff} {d : ℕ}

lemma Degree.shifted (h : Degree d A) (a : ℕ) : Degree d (shift a A) := by
  intro i hi
  simp [shift, h i hi]

lemma Degree.neg (h : Degree d A) : Degree d (-A) := by
  intro i hi
  simp [h i hi]

lemma Degree.add (h : Degree d A) (k : Degree d B) : Degree d (A + B) := by
  intro i hi
  simp [h i hi, k i hi]

lemma Degree.sub (h : Degree d A) (k : Degree d B) : Degree d (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

namespace Charts.Comp
variable {G : Charts α ι}
    {u v w : Pt α} {C M : ℝ} {c e f : Hor ι}

lemma mono (h : G.Comp C u v c A) (hle : C ≤ M) : G.Comp M u v c A :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle G.pos.Qpos.le), h.2.1, h.2.2.mono hle⟩

lemma reverse (h : G.Comp C u v c A) : G.Comp C v u (-c) (-A) :=
  ⟨(abs_sub_comm _ _).le.trans h.1, h.2.1.neg, h.2.2.reverse⟩

lemma two (hu : u.2 ∈ G.P) (hv : v.2 ∈ G.P) (hw : w.2 ∈ G.P)
    (h : G.Comp C u w c A) (k : G.Comp C v w e B) :
    G.Branch C u v w.2 (c - e) (shift v.2 A - shift u.2 B) := by
  refine ⟨hu, hv, hw, (h.2.1.shifted _).sub (k.2.1.shifted _), ?_⟩
  have h₁ := h.2.2.dilate v.2
  have h₂ := (k.2.2.dilate u.2).reverse
  rw [Nat.mul_comm w.2 v.2] at h₁
  rw [Nat.mul_comm v.2 u.2, Nat.mul_comm w.2 u.2] at h₂
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (h₁.chain h₂).mono (G.jump_large _)

lemma three {x x' y y' : α} {p q r s : ℕ} {D : Coeff}
    (hp : p ∈ G.P) (_hq : q ∈ G.P) (hr : r ∈ G.P) (hs : s ∈ G.P)
    (h : G.Comp C (x, p) (y, q) c D) (k : G.Comp C (x', p) (y', q) e B)
    (l : G.Comp C (x, r) (x', s) f A) :
    G.Branch C (y, r) (y', s) p (f - c + e) (shift q A - shift s D + shift r B) := by
  refine ⟨hr, hs, hp, ((l.2.1.shifted _).sub (h.2.1.shifted _)).add (k.2.1.shifted _), ?_⟩
  have h₁ := (h.2.2.dilate s).reverse
  have h₂ := l.2.2.dilate q
  have h₃ := k.2.2.dilate r
  dsimp only at h₁ h₂ h₃
  rw [Nat.mul_comm p s, Nat.mul_comm q s] at h₁
  rw [Nat.mul_comm q r, Nat.mul_comm p r] at h₃
  rw [sub_eq_neg_add, sub_eq_neg_add]
  exact (h₁.chain h₂).chain (h₃.mono (G.jump_large _))

end Charts.Comp
end
end Chowla.CentralLift
