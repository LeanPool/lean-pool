/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Rigidity

/-! # Descent from two equally coloured branches -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {u v : Pt α} {C L : ℝ} {a b : ℕ} {c : Hor ι} {A B : Coeff}

/-- The natural local interpolation test needs h large compared with Q³. -/
def Wide (G : Charts α ι) (L : ℝ) :=
  (2 * G.Q) ^ 2 * max 1 (Poly.interpolation G.d * (2 * G.radius L * (2 ^ G.n) ^ 2)) < G.h /
    (2 * G.Q)

lemma Wide.for_labels (h : G.Wide L) {q : ℕ} (ha : a ∈ G.P) (hb : b ∈ G.P) (hq : q ∈ G.P) :
    ((a : ℝ) * b) * max 1 (Poly.interpolation G.d * (2 * G.radius L * (2 ^ G.n) ^ 2)) <
      G.h / q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (G.pos.prime _ hq).pos
  have hle : (a : ℝ) * b ≤ (2 * G.Q) ^ 2 := by
    rw [sq]
    exact mul_le_mul (G.pos.band _ ha).2 (G.pos.band _ hb).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (le_max_left _ _)))
    (h.trans_le (div_le_div_of_nonneg_left G.hpos.le hq' (G.pos.band _ hq).2))

lemma Branch.descend (hw : G.Wide L) (hle : C ≤ L) (hne : a ≠ b)
    (h : G.Branch C u v a c A) (k : G.Branch C u v b c B) :
    ∃ D, G.Comp (G.grow C) u v c D ∧
      ∀ i : ℕ, 0 < i → i ≤ G.d → A i = (a : ℤ) ^ i * D i ∧ B i = (b : ℤ) ^ i * D i := by
  have ha := G.pos.prime _ h.2.2.1
  have hb := G.pos.prime _ k.2.2.1
  have hq := G.pos.prime _ h.2.1
  obtain ⟨i, hi⟩ := h.test
  obtain ⟨j, hj⟩ := k.test
  have he : ∀ t, |t - G.h * G.X u.1 / v.2| ≤ G.h / v.2 →
      |(rightEval G.d A (t / a) + i) - (rightEval G.d B (t / b) + j)| ≤
        2 * G.radius L * (2 ^ G.n) ^ 2 := by
    intro t ht
    have hl := G.weight_small hq.pos ht
    have hh := G.radius_mono hle
    have hn := zero_le_one.trans (G.radius_ge L)
    exact ((hi t).same (hj t)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hh (by norm_num))
      (pow_le_pow_left₀ (zero_le_one.trans (G.weight_ge _ _)) hl 2)
      (sq_nonneg _) (by positivity))
  have hm := compare_scaled ha.pos hb.pos he (hw.for_labels h.2.2.1 k.2.2.1 h.2.1)
  obtain ⟨D, hD, hA, heq⟩ := descend_pair ((Nat.coprime_primes ha hb).mpr hne)
    h.2.2.2.1 k.2.2.2.1 hm
  have hd : G.Compare (G.radius C) u.1 v.1 v.2 u.2 c D := by
    refine ⟨i, fun t => ?_⟩
    simpa only [hA, eval_unshift ha.pos] using hi t
  exact ⟨D, ⟨hd.location h.2.1, hD, hd.mono (G.grow_ge C)⟩, heq⟩

/-- A concrete comparison geometry, with a finite palette chosen by
looking at the first endpoint of each ordered pair. -/
def geometry (G : Charts α ι) (C L : ℝ) (hC : 1 / 10 ≤ C) (hw : G.Wide L) :
    Geometry α ι where
  pos := G.pos
  base := C
  limit := L
  grow := G.grow
  base_ge := hC
  grows := fun {_} _ => (G.radius_large _).trans (G.grow_ge _)
  monotone := G.grow_mono
  Comp := G.Comp
  degree := fun {_ _ _ _ _} h => h.2.1
  location := fun {_ _ _ _ _} h => h.1
  extend := fun {_ _ _ _ _ _} h le => h.mono le
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := G.Branch
  palette := fun R u v => box (G.radius R) (G.offset u v)
  J := paletteSize ι (G.radius L)
  J₀ := paletteSize ι (G.radius C)
  colors := fun {_ _ _ _ _ _} _ h => h.color
  color_cap := fun {_} h u v => (box_card _ _).le.trans (palette_mono (G.radius_mono h))
  initial_cap := fun _ _ => (box_card _ _).le
  two := fun {_ _ _ _ _ _ _ _} _ hu hv ha h k => Comp.two hu hv ha h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hp hq hr hs h k l =>
    Comp.three hp hq hr hs h k l
  descend := by
    intro R u v a b c A B hr ha hb hne h k
    obtain ⟨D, hD, he⟩ := Branch.descend hw hr hne h k
    exact ⟨c, D, hD, he⟩

end Chowla.CentralLift.Charts

namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

/-- Twice the bracket matrix applied to an integer horizontal vector. -/
def form (B : Bracket ι) (c : Hor ι) : Hor ι := fun i => 2 * ∑ j, B.M i j * c j

/-- Real linear form with a specified integer coefficient vector. -/
def linear (a : Hor ι) (x : ι → ℝ) := ∑ i, (a i : ℝ) * x i

lemma linear_form (B : Bracket ι) (c : Hor ι) (x : ι → ℝ) :
    linear (form B c) x = 2 * B.apply x (vec c) := by
  simp only [linear, form, Bracket.apply, vec, Int.cast_mul, Int.cast_sum, Int.cast_ofNat,
    mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

@[simp] lemma linear_zero (x : ι → ℝ) : linear 0 x = 0 := by simp [linear]

lemma form_bound {B : Bracket ι} {D R : ℝ} {c : Hor ι} (hB : B.Bounded D)
    (hc : ∀ i, |vec c i| ≤ R) : ∀ i, |(form B c i : ℝ)| ≤ 2 * (Fintype.card ι : ℝ) * (D * R) := by
  intro i
  have hh : |∑ j, (B.M i j : ℝ) * (c j : ℝ)| ≤ (Fintype.card ι : ℝ) * (D * R) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := univ) fun j _ => show |(B.M i j : ℝ) * (c j : ℝ)| ≤ D * R by
      rw [abs_mul]
      exact mul_le_mul (hB i j) (hc j) (abs_nonneg _) hB.nonneg
    simpa using h
  simp only [form, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, abs_mul, abs_of_pos
    (show (0 : ℝ)<2 by norm_num)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

namespace Charts
variable (G : Charts α ι)

/-- Radius after one further jump beyond the two-branch comparison. -/
def ceiling (L : ℝ) := G.jump (G.radius L)
/-- Height bound for the integral linear form arising in descent. -/
def height (L : ℝ) := 2 * (Fintype.card ι : ℝ) * (G.D * (2 * G.ceiling L * 2 ^ G.n))
/-- Allowed error in the central polynomial approximation after descent. -/
def accuracy (L : ℝ) := blend G.K (G.ceiling L) * (2 ^ G.n) ^ 2

/-- Horizontal linear form evaluated along the polynomial chart at a vertex. -/
def test (x : α) (a : Hor ι) (t : ℝ) := linear a (vectorEval G.d (G.v x) t)

/-- The numerical requirement for pairs of products of at most two labels. -/
def Long (L : ℝ) := (2 * G.Q) ^ 4 * max 1 (Poly.interpolation G.d * (2 * G.accuracy L)) < G.h

lemma acc_nonneg (L : ℝ) : 0 ≤ G.accuracy L := by
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have hk := G.kpos
  unfold accuracy blend
  positivity

lemma long_pair {L : ℝ} (h : G.Long L) {p q : ℕ} (hp : p ∈ G.P) (hq : q ∈ G.P) :
    ((p * q : ℕ) : ℝ) * (p * q : ℕ) * max 1 (Poly.interpolation G.d * G.accuracy L) < G.h := by
  have h₁ : ((p * q : ℕ) : ℝ) ≤ (2 * G.Q) ^ 2 := by
    rw [Nat.cast_mul, sq]
    exact mul_le_mul (G.pos.band _ hp).2 (G.pos.band _ hq).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  apply lt_of_le_of_lt _ h
  rw [← sq, show (2 * G.Q) ^ 4 = ((2 * G.Q) ^ 2) ^ 2 by ring]
  have ha := G.acc_nonneg L
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (sq_nonneg _)

end Charts
end Chowla.CentralLift
