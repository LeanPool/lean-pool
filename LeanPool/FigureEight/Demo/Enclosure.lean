/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.DemoChecker
public import LeanPool.FigureEight.DemoCurve
public import LeanPool.FigureEight.Soundness.Pair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Soundness of the demo-curve enclosures

Soundness of the demo-curve enclosures.
-/

@[expose] public section

open Figure8

namespace Fig8C

/-- `x` encloses `(cos a, sin a)` -/
def CS.mem (a : ℝ) (x : CS) : Prop := IV.mem (Real.cos a) x.c ∧ IV.mem (Real.sin a) x.s

lemma CS.rot_mem {a b : ℝ} {x y : CS} (hx : CS.mem a x) (hy : CS.mem b y) : CS.mem (a + b) (x.rot y)
    := by
  constructor
  · rw [Real.cos_add]; exact IV.sub_mem (IV.mul_mem hx.1 hy.1) (IV.mul_mem hx.2 hy.2)
  · rw [Real.sin_add]
    have := IV.add_mem (IV.mul_mem hx.2 hy.1) (IV.mul_mem hx.1 hy.2)
    exact this

lemma CS.cj_mem {a : ℝ} {x : CS} (hx : CS.mem a x) : CS.mem (-a) x.cj := by
  refine ⟨by rw [Real.cos_neg]; exact hx.1, ?_⟩
  rw [Real.sin_neg]; exact IV.neg_mem hx.2

lemma rotN_mem {α a : ℝ} {b x : CS} (hb : CS.mem α b) :
    ∀ n : ℕ, CS.mem a x → CS.mem (a + n * α) (rotN b n x) := by
  intro n
  induction n generalizing a x with
  | zero => intro hx; simpa [rotN] using hx
  | succ n ih =>
    intro hx
    have := ih (CS.rot_mem hx hb)
    change CS.mem _ (rotN b n (x.rot b))
    have e : a + ((n + 1 : ℕ) : ℝ) * α = a + α + n * α := by push_cast; ring
    rw [e]; exact this

lemma oneCS_mem : CS.mem 0 oneCS := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [oneCS, toR, S]

/-- the base angle `π/4800` -/
noncomputable def αD : ℝ := Real.pi / 4800

lemma baseA_mem : CS.mem αD baseA := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  set x := αD with hx
  have x1 : 3.14159265358979323846 / 4800 < x := by rw [hx, αD]; linarith
  have x2 : x < 3.14159265358979323847 / 4800 := by rw [hx, αD]; linarith
  have x0 : 0 < x := by linarith
  have hx1 : |x| ≤ 1 := by rw [abs_of_pos x0]; linarith
  have hs := Real.sin_bound hx1
  have hc := Real.cos_bound hx1
  rw [abs_of_pos x0] at hs hc
  rw [abs_le] at hs hc
  have c3 : x ^ 3 ≤ (3.14159265358979323847 / 4800) ^ 3 := pow_le_pow_left₀ x0.le x2.le 3
  have c4 : x ^ 4 ≤ (3.14159265358979323847 / 4800) ^ 4 := pow_le_pow_left₀ x0.le x2.le 4
  have c5 : x ^ 5 ≤ (3.14159265358979323847 / 4800) ^ 5 := pow_le_pow_left₀ x0.le x2.le 5
  have c2 : x ^ 2 ≤ (3.14159265358979323847 / 4800) ^ 2 := pow_le_pow_left₀ x0.le x2.le 2
  have c2' : (3.14159265358979323846 / 4800) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) x1.le 2
  have c3' : (3.14159265358979323846 / 4800) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) x1.le 3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [baseA, toR]
  · have : (1208925560681800731519540 : ℝ) / 2 ^ 80 ≤
        1 - (3.14159265358979323847 / 4800) ^ 2 / 2 - (3.14159265358979323847 / 4800) ^ 4 * (5 / 96)
            := by
      norm_num
    push_cast; linarith
  · have : 1 - (3.14159265358979323846 / 4800) ^ 2 / 2 + (3.14159265358979323847 / 4800) ^ 4 * (5 /
      96) ≤
        (1208925560682042516683464 : ℝ) / 2 ^ 80 := by norm_num
    push_cast; linarith
  · have : (791240042062990217476 : ℝ) / 2 ^ 80 ≤ 3.14159265358979323846 / 4800 -
        (3.14159265358979323847 / 4800) ^ 3 / 6 - (3.14159265358979323847 / 4800) ^ 5 / 100 := by
      norm_num
    push_cast; linarith
  · have : 3.14159265358979323847 / 4800 - (3.14159265358979323846 / 4800) ^ 3 / 6 +
        (3.14159265358979323847 / 4800) ^ 5 / 100 ≤ (791240042304775381400 : ℝ) / 2 ^ 80 := by
      norm_num
    push_cast; linarith

lemma base2_mem : CS.mem (2 * αD) base2 := by
  have := CS.rot_mem baseA_mem baseA_mem; rwa [← two_mul] at this

/-- Chebyshev recurrence -/
lemma chebP_mem {a : ℝ} {x : CS} (hx : CS.mem a x) :
    ∀ m : ℕ, IV.mem (Real.sin (m * a)) (chebP x m).1 ∧ IV.mem (Real.sin ((m + 1) * a)) (chebP x m).2
        := by
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [chebP, CharP.cast_eq_zero, zero_mul, Real.sin_zero]; constructor <;> simp [toR]
    · simp only [chebP, CharP.cast_eq_zero, zero_add, one_mul]; exact hx.2
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · simp only [chebP]; push_cast; exact ih.2
    · simp only [chebP]
      have h := IV.sub_mem (IV.add_mem (IV.mul_mem hx.1 ih.2) (IV.mul_mem hx.1 ih.2)) ih.1
      convert h using 1
      have e1 : ((↑(m + 1) : ℝ) + 1) * a = ((m : ℝ) + 1) * a + a := by push_cast; ring
      have e2 : (m : ℝ) * a = ((m : ℝ) + 1) * a - a := by ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      ring

lemma sinN_mem {a : ℝ} {x : CS} (hx : CS.mem a x) (m : ℕ) : IV.mem (Real.sin (m * a)) (sinN x m) :=
  (chebP_mem hx m).1

lemma cmem (c : ℝ) (I : IV) (h1 : toR I.lo ≤ c) (h2 : c ≤ toR I.hi) : IV.mem c I := ⟨h1, h2⟩

lemma DXI_mem {a : ℝ} {x : CS} (hx : CS.mem a x) : IV.mem (demoX a) (DXI x) := by
  have k1 : IV.mem 1.095877906 cX1 := cmem _ _ (by norm_num [cX1, toR]) (by norm_num [cX1, toR])
  have k5 : IV.mem (-0.02527732956) cX5 := cmem _ _ (by norm_num [cX5, toR])
      (by norm_num [cX5, toR])
  have k7 : IV.mem (-0.005849442954) cX7 := cmem _ _ (by norm_num [cX7, toR])
      (by norm_num [cX7, toR])
  have k11 : IV.mem 0.000420998914 cX11 := cmem _ _ (by norm_num [cX11, toR])
      (by norm_num [cX11, toR])
  have k13 : IV.mem 0.0001222406676 cX13 := cmem _ _ (by norm_num [cX13, toR])
      (by norm_num [cX13, toR])
  have h := IV.add_mem (IV.add_mem (IV.add_mem (IV.add_mem (IV.mul_mem k1 (sinN_mem hx 1))
    (IV.mul_mem k5 (sinN_mem hx 5))) (IV.mul_mem k7 (sinN_mem hx 7))) (IV.mul_mem k11 (sinN_mem hx
        11)))
    (IV.mul_mem k13 (sinN_mem hx 13))
  convert h using 1 <;> first | rfl | (simp only [demoX]; push_cast; ring_nf)

lemma DYI_mem {a : ℝ} {x : CS} (hx : CS.mem a x) : IV.mem (demoY a) (DYI x) := by
  have k2 : IV.mem 0.3372830118 cY2 := cmem _ _ (by norm_num [cY2, toR]) (by norm_num [cY2, toR])
  have k4 : IV.mem 0.05571189024 cY4 := cmem _ _ (by norm_num [cY4, toR]) (by norm_num [cY4, toR])
  have k8 : IV.mem (-0.002990961071) cY8 := cmem _ _ (by norm_num [cY8, toR])
      (by norm_num [cY8, toR])
  have k10 : IV.mem (-0.0008024248082) cY10 := cmem _ _ (by norm_num [cY10, toR])
      (by norm_num [cY10, toR])
  have k14 : IV.mem 0.00006775455765 cY14 := cmem _ _ (by norm_num [cY14, toR])
      (by norm_num [cY14, toR])
  have k16 : IV.mem 0.00002070102699 cY16 := cmem _ _ (by norm_num [cY16, toR])
      (by norm_num [cY16, toR])
  have h := IV.add_mem (IV.add_mem (IV.add_mem (IV.add_mem (IV.add_mem (IV.mul_mem k2 (sinN_mem hx
      2))
    (IV.mul_mem k4 (sinN_mem hx 4))) (IV.mul_mem k8 (sinN_mem hx 8))) (IV.mul_mem k10 (sinN_mem hx
        10)))
    (IV.mul_mem k14 (sinN_mem hx 14))) (IV.mul_mem k16 (sinN_mem hx 16))
  convert h using 1 <;> first | rfl | (simp only [demoY]; push_cast; ring_nf)

lemma sin_lip (n : ℝ) (θ a : ℝ) : |Real.sin (n * θ) - Real.sin (n * a)| ≤ |n| * |θ - a| := by
  have := Real.abs_sin_sub_sin_le (n * θ) (n * a)
  rwa [← mul_sub, abs_mul] at this

lemma demoX_lip {θ a : ℝ} (h : |θ - a| ≤ αD) : |demoX θ - demoX a| ≤ toR slX := by
  have hp := Real.pi_lt_d20
  have hα : αD ≤ 3.14159265358979323847 / 4800 := by unfold αD; linarith
  have l1 := sin_lip 1 θ a
  have l5 := (sin_lip 5 θ a).trans_eq (by norm_num : |(5 : ℝ)| * |θ - a| = 5 * |θ - a|)
  have l7 := (sin_lip 7 θ a).trans_eq (by norm_num : |(7 : ℝ)| * |θ - a| = 7 * |θ - a|)
  have l11 := (sin_lip 11 θ a).trans_eq (by norm_num : |(11 : ℝ)| * |θ - a| = 11 * |θ - a|)
  have l13 := (sin_lip 13 θ a).trans_eq (by norm_num : |(13 : ℝ)| * |θ - a| = 13 * |θ - a|)
  simp only [one_mul, abs_one] at l1
  have e : demoX θ - demoX a = 1.095877906 * (Real.sin θ - Real.sin a) -
      0.02527732956 * (Real.sin (5 * θ) - Real.sin (5 * a)) - 0.005849442954 * (Real.sin (7 * θ) -
          Real.sin (7 * a)) +
      0.000420998914 * (Real.sin (11 * θ) - Real.sin (11 * a)) +
      0.0001222406676 * (Real.sin (13 * θ) - Real.sin (13 * a)) := by simp only [demoX]; ring
  rw [e]
  have hd := abs_nonneg (θ - a)
  have bound : |θ - a| * 1.2694307712108 ≤ toR slX := by
    have : (3.14159265358979323847 / 4800) * 1.2694307712108 ≤ toR slX := by norm_num [slX, toR]
    nlinarith
  have t1 := abs_le.mp l1
  have t5 := abs_le.mp l5
  have t7 := abs_le.mp l7
  have t11 := abs_le.mp l11
  have t13 := abs_le.mp l13
  rw [abs_le]
  norm_num at bound ⊢
  constructor <;> linarith [t1.1, t1.2, t5.1, t5.2, t7.1, t7.2, t11.1, t11.2, t13.1, t13.2]

lemma demoY_lip {θ a : ℝ} (h : |θ - a| ≤ αD) : |demoY θ - demoY a| ≤ toR slY := by
  have hp := Real.pi_lt_d20
  have hα : αD ≤ 3.14159265358979323847 / 4800 := by unfold αD; linarith
  have l2 := (sin_lip 2 θ a).trans_eq (by norm_num : |(2 : ℝ)| * |θ - a| = 2 * |θ - a|)
  have l4 := (sin_lip 4 θ a).trans_eq (by norm_num : |(4 : ℝ)| * |θ - a| = 4 * |θ - a|)
  have l8 := (sin_lip 8 θ a).trans_eq (by norm_num : |(8 : ℝ)| * |θ - a| = 8 * |θ - a|)
  have l10 := (sin_lip 10 θ a).trans_eq (by norm_num : |(10 : ℝ)| * |θ - a| = 10 * |θ - a|)
  have l14 := (sin_lip 14 θ a).trans_eq (by norm_num : |(14 : ℝ)| * |θ - a| = 14 * |θ - a|)
  have l16 := (sin_lip 16 θ a).trans_eq (by norm_num : |(16 : ℝ)| * |θ - a| = 16 * |θ - a|)
  have e : demoY θ - demoY a = 0.3372830118 * (Real.sin (2 * θ) - Real.sin (2 * a)) +
      0.05571189024 * (Real.sin (4 * θ) - Real.sin (4 * a)) -
      0.002990961071 * (Real.sin (8 * θ) - Real.sin (8 * a)) -
      0.0008024248082 * (Real.sin (10 * θ) - Real.sin (10 * a)) +
      0.00006775455765 * (Real.sin (14 * θ) - Real.sin (14 * a)) +
      0.00002070102699 * (Real.sin (16 * θ) - Real.sin (16 * a)) := by simp only [demoY]; ring
  rw [e]
  have hd := abs_nonneg (θ - a)
  have bound : |θ - a| * 0.93064530144894 ≤ toR slY := by
    have : (3.14159265358979323847 / 4800) * 0.93064530144894 ≤ toR slY := by norm_num [slY, toR]
    nlinarith
  have t2 := abs_le.mp l2
  have t4 := abs_le.mp l4
  have t8 := abs_le.mp l8
  have t10 := abs_le.mp l10
  have t14 := abs_le.mp l14
  have t16 := abs_le.mp l16
  rw [abs_le]
  norm_num at bound ⊢
  constructor <;> linarith [t2.1, t2.2, t4.1, t4.2, t8.1, t8.2, t10.1, t10.2, t14.1, t14.2, t16.1,
      t16.2]

lemma IV.infl_abs {u w : ℝ} {I : IV} {e : Int} (hu : IV.mem u I) (h : |w - u| ≤ toR e) :
    IV.mem w (I.infl e) := by
  unfold IV.infl IV.mem at *
  simp only [toR_sub, toR_add]
  rw [abs_le] at h
  constructor <;> linarith [hu.1, hu.2, h.1, h.2]

/-- soundness of the point check -/
lemma chkPt_sound {P : P2} {x : CS} {a θ : ℝ} {p : ℂ} (hc : chkPt P x = true) (hx : CS.mem a x)
    (hp : P2.mem p P) (hθ : |θ - a| ≤ αD) : ‖p - demoCurve θ‖ ≤ 1 / 100 := by
  unfold chkPt at hc
  have hlt := of_decide_eq_true hc
  have dx : IV.mem (p.re - demoX θ) ((P.x.sub (DXI x)).infl slX) :=
    IV.infl_abs (IV.sub_mem hp.1 (DXI_mem hx)) (by
      have := demoX_lip hθ
      rw [show p.re - demoX θ - (p.re - demoX a) = -(demoX θ - demoX a) by ring,
          abs_neg]; exact this)
  have dy : IV.mem (p.im - demoY θ) ((P.y.sub (DYI x)).infl slY) :=
    IV.infl_abs (IV.sub_mem hp.2 (DYI_mem hx)) (by
      have := demoY_lip hθ
      rw [show p.im - demoY θ - (p.im - demoY a) = -(demoY θ - demoY a) by ring,
          abs_neg]; exact this)
  have hd := IV.add_mem (IV.sq_mem dx) (IV.sq_mem dy)
  have h1 : (p.re - demoX θ) ^ 2 + (p.im - demoY θ) ^ 2 < 1 / 10000 := by
    have := hd.2
    have h2 := toR_lt hlt
    have h3 : toR bnd ≤ 1 / 10000 := by norm_num [bnd, toR]
    unfold dist2 at h2
    linarith
  have hn : ‖p - demoCurve θ‖ ^ 2 = (p.re - demoX θ) ^ 2 + (p.im - demoY θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [demoCurve, Complex.sub_re, Complex.sub_im]; ring
  have hnn := norm_nonneg (p - demoCurve θ)
  nlinarith

end Fig8C
