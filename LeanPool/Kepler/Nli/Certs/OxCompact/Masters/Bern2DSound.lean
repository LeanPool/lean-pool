/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Bern2DCore
public import LeanPool.Kepler.Nli.Engines.OxCompact.CoreSound

/-!
# Bern2DSound

Kepler.Nli.OxCompact.Masters.Bern2DSound — Soundness of Exact Rational 2D Degree-3 Bernstein
Checker.

Bridges the zero-Mathlib `Bern2DCore` (`RatQ`, `RPoly2D`, `checkRPoly2DBern`, `checkSlice7Corners`)
to real-valued `evalPoly2D` + `bump` + linear terms on `[a1, b1] x [a4, b4]` (covering both 2D boxes
and 1D pinned slices `a4 = b4`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact


/-! ## 1. Real semantics of `RatQ` -/

/-- Interpret the encoded numerator and positive denominator as a real quotient. -/
noncomputable def RatQ.toR (q : RatQ) : ℝ :=
  (q.n : ℝ) / ((q.d : ℝ) + 1)

theorem qrVal_eq_div (q : OxI.QR) :
    (qrVal q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by
  simp only [qrVal]
  push_cast
  ring

theorem RatQ.norm_toR (n : Int) (den : Nat) (hden : 0 < den) :
    (RatQ.norm n den).toR = (n : ℝ) / (den : ℝ) := by
  unfold RatQ.norm
  have hden0 : (den == 0) = false := by
    cases den with
    | zero => omega
    | succ k => rfl
  rw [hden0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set g := Nat.gcd n.natAbs den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hden
  split_ifs with hg1
  · unfold RatQ.toR
    have h1 : ((den - 1 : Nat) : ℝ) + 1 = (den : ℝ) := by
      have : den - 1 + 1 = den := by omega
      exact_mod_cast this
    rw [h1]
  · unfold RatQ.toR
    have hgd_dvd : g ∣ den := Nat.gcd_dvd_right n.natAbs den
    have hgn_nat : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs den
    have hgn_int : (g : Int) ∣ n := Int.natCast_dvd.mpr hgn_nat
    have hq_pos : 0 < den / g := Nat.div_pos (Nat.le_of_dvd hden hgd_dvd) hg_pos
    have hden_eq : ((den / g - 1 : Nat) : ℝ) + 1 = ((den / g : Nat) : ℝ) := by
      have : den / g - 1 + 1 = den / g := by omega
      exact_mod_cast this
    rw [hden_eq]
    have hmul_den : ((den / g : Nat) : ℝ) * (g : ℝ) = (den : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hgd_dvd
    have hmul_num : ((n / (g : Int) : Int) : ℝ) * (g : ℝ) = (n : ℝ) := by
      have hi : n / (g : Int) * (g : Int) = n := Int.ediv_mul_cancel hgn_int
      exact_mod_cast hi
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
    have hdg_ne : ((den / g : Nat) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
    have hd_ne : (den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hden)
    rw [div_eq_div_iff hdg_ne hd_ne]
    calc ((n / (g : Int) : Int) : ℝ) * (den : ℝ)
        = ((n / (g : Int) : Int) : ℝ) * (((den / g : Nat) : ℝ) * (g : ℝ)) := by rw [hmul_den]
      _ = (((n / (g : Int) : Int) : ℝ) * (g : ℝ)) * ((den / g : Nat) : ℝ) := by ring
      _ = (n : ℝ) * ((den / g : Nat) : ℝ) := by rw [hmul_num]

@[simp] theorem RatQ.ofQR_toR (q : OxI.QR) : (RatQ.ofQR q).toR = (qrVal q : ℝ) := by
  rw [RatQ.ofQR, RatQ.norm_toR q.n (q.d + 1) (Nat.succ_pos _), qrVal_eq_div]
  push_cast; rfl

@[simp] theorem RatQ.zero_toR : RatQ.zero.toR = 0 := by unfold RatQ.zero RatQ.toR; norm_num
@[simp] theorem RatQ.one_toR : RatQ.one.toR = 1 := by unfold RatQ.one RatQ.toR; norm_num
@[simp] theorem RatQ.neg_toR (a : RatQ) : a.neg.toR = -a.toR := by
  unfold RatQ.neg RatQ.toR; push_cast; ring

@[simp] theorem RatQ.add_toR (a b : RatQ) : (a.add b).toR = a.toR + b.toR := by
  unfold RatQ.add
  rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

@[simp] theorem RatQ.sub_toR (a b : RatQ) : (a.sub b).toR = a.toR - b.toR := by
  unfold RatQ.sub
  rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

@[simp] theorem RatQ.mul_toR (a b : RatQ) : (a.mul b).toR = a.toR * b.toR := by
  unfold RatQ.mul
  rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

theorem RatQ.div_toR (a b : RatQ) (hb : b.toR ≠ 0) : (a.div b).toR = a.toR / b.toR := by
  have hbn : b.n ≠ 0 := by
    intro h0; apply hb; unfold RatQ.toR; simp [h0]
  unfold RatQ.div
  rw [ite_eq_right hbn]
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hbd : (b.d : ℝ) + 1 ≠ 0 := by positivity
  have hna_pos : 0 < b.n.natAbs := Int.natAbs_pos.mpr hbn
  split_ifs with hlt
  · rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) hna_pos)]
    have hi : (b.n.natAbs : Int) = -b.n := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
    have habs : (b.n.natAbs : ℝ) = -(b.n : ℝ) := by
      have h' : ((b.n.natAbs : Int) : ℝ) = ((-b.n : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) hi
      simpa using h'
    unfold RatQ.toR
    have hbnR : (b.n : ℝ) ≠ 0 := by exact_mod_cast hbn
    push_cast
    rw [habs]
    field_simp [ha, hbd, hbnR]
  · rw [RatQ.norm_toR _ _ (Nat.mul_pos (Nat.succ_pos _) hna_pos)]
    have hi : (b.n.natAbs : Int) = b.n := Int.natAbs_of_nonneg (not_lt.mp hlt)
    have habs : (b.n.natAbs : ℝ) = (b.n : ℝ) := by
      have h' : ((b.n.natAbs : Int) : ℝ) = (b.n : ℝ) := congrArg (Int.cast (R := ℝ)) hi
      simpa using h'
    unfold RatQ.toR
    have hbnR : (b.n : ℝ) ≠ 0 := by exact_mod_cast hbn
    push_cast
    rw [habs]
    field_simp [ha, hbd, hbnR]

theorem RatQ.posB_sound {a : RatQ} (h : a.posB = true) : 0 < a.toR := by
  simp only [RatQ.posB, decide_eq_true_eq] at h
  unfold RatQ.toR
  have hnum : (0 : ℝ) < (a.n : ℝ) := by exact_mod_cast h
  have hden : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  exact div_pos hnum hden

theorem RatQ.leB_sound {a b : RatQ} (h : a.leB b = true) : a.toR ≤ b.toR := by
  simp only [RatQ.leB, decide_eq_true_eq] at h
  unfold RatQ.toR
  have ha : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast h

theorem RatQ.eqB_sound {a b : RatQ} (h : a.eqB b = true) : a.toR = b.toR := by
  simp only [RatQ.eqB, decide_eq_true_eq] at h
  unfold RatQ.toR
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff ha hb]
  exact_mod_cast h

theorem RatQ.ne_of_eqB_false {a b : RatQ} (h : a.eqB b = false) : a.toR ≠ b.toR := by
  intro heq
  have ha : (a.d : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b.d : ℝ) + 1 ≠ 0 := by positivity
  unfold RatQ.toR at heq
  rw [div_eq_div_iff ha hb] at heq
  have hi : a.n * ((b.d : Int) + 1) = b.n * ((a.d : Int) + 1) := by exact_mod_cast heq
  have ht : a.eqB b = true := by simp [RatQ.eqB, hi]
  rw [ht] at h; cases h

/-! ## 2. Real semantics of `Poly2D` and `RPoly2D` -/

/-- Evaluate a centered two-variable polynomial with encoded rational coefficients. -/
noncomputable def evalPoly2D (p : Poly2D) (y1 y4 : ℝ) : ℝ :=
  let u1 := y1 - (qrVal p.m1 : ℝ)
  let u4 := y4 - (qrVal p.m4 : ℝ)
  (qrVal p.c00 : ℝ)
    + (qrVal p.c10 : ℝ) * u1 + (qrVal p.c01 : ℝ) * u4
    + (qrVal p.c20 : ℝ) * u1 ^ 2 + (qrVal p.c11 : ℝ) * (u1 * u4) + (qrVal p.c02 : ℝ) * u4 ^ 2
    + (qrVal p.c30 : ℝ) * u1 ^ 3 + (qrVal p.c21 : ℝ) * (u1 ^ 2 * u4)
    + (qrVal p.c12 : ℝ) * (u1 * u4 ^ 2) + (qrVal p.c03 : ℝ) * u4 ^ 3
    + (qrVal p.c40 : ℝ) * u1 ^ 4 + (qrVal p.c31 : ℝ) * (u1 ^ 3 * u4)
    + (qrVal p.c22 : ℝ) * (u1 ^ 2 * u4 ^ 2) + (qrVal p.c13 : ℝ) * (u1 * u4 ^ 3) + (qrVal p.c04 : ℝ)
      * u4 ^ 4
    + (qrVal p.c50 : ℝ) * u1 ^ 5 + (qrVal p.c41 : ℝ) * (u1 ^ 4 * u4)
    + (qrVal p.c32 : ℝ) * (u1 ^ 3 * u4 ^ 2) + (qrVal p.c23 : ℝ) * (u1 ^ 2 * u4 ^ 3)
    + (qrVal p.c14 : ℝ) * (u1 * u4 ^ 4) + (qrVal p.c05 : ℝ) * u4 ^ 5

/-- Evaluate a centered two-variable polynomial after interpreting its coefficients as reals. -/
noncomputable def evalRPoly2D (p : RPoly2D) (y1 y4 : ℝ) : ℝ :=
  let u1 := y1 - p.m1.toR
  let u4 := y4 - p.m4.toR
  p.c00.toR
    + p.c10.toR * u1 + p.c01.toR * u4
    + p.c20.toR * u1 ^ 2 + p.c11.toR * (u1 * u4) + p.c02.toR * u4 ^ 2
    + p.c30.toR * u1 ^ 3 + p.c21.toR * (u1 ^ 2 * u4)
    + p.c12.toR * (u1 * u4 ^ 2) + p.c03.toR * u4 ^ 3
    + p.c40.toR * u1 ^ 4 + p.c31.toR * (u1 ^ 3 * u4)
    + p.c22.toR * (u1 ^ 2 * u4 ^ 2) + p.c13.toR * (u1 * u4 ^ 3) + p.c04.toR * u4 ^ 4
    + p.c50.toR * u1 ^ 5 + p.c41.toR * (u1 ^ 4 * u4)
    + p.c32.toR * (u1 ^ 3 * u4 ^ 2) + p.c23.toR * (u1 ^ 2 * u4 ^ 3)
    + p.c14.toR * (u1 * u4 ^ 4) + p.c05.toR * u4 ^ 5

theorem evalRPoly2D_ofPoly2D (p : Poly2D) (y1 y4 : ℝ) :
    evalRPoly2D (RPoly2D.ofPoly2D p) y1 y4 = evalPoly2D p y1 y4 := by
  simp [evalRPoly2D, evalPoly2D, RPoly2D.ofPoly2D]

theorem evalRPoly2D_comb (t : RatQ) (pLo pHi : RPoly2D)
    (hm1 : pLo.m1.toR = pHi.m1.toR) (hm4 : pLo.m4.toR = pHi.m4.toR) (y1 y4 : ℝ) :
    evalRPoly2D (RPoly2D.comb t pLo pHi) y1 y4 =
      (1 - t.toR) * evalRPoly2D pLo y1 y4 + t.toR * evalRPoly2D pHi y1 y4 := by
  simp only [evalRPoly2D, RPoly2D.comb, RatQ.add_toR, RatQ.sub_toR, RatQ.mul_toR, RatQ.one_toR]
  rw [← hm1, ← hm4]
  ring

theorem evalRPoly2D_addSliceTerms (p : RPoly2D) (hasBump : Bool) (cA cBb wsum cC : RatQ) (y1 y4 : ℝ)
  :
    evalRPoly2D (p.addSliceTerms hasBump cA cBb wsum cC) y1 y4 =
      evalRPoly2D p y1 y4
      + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
      + cA.toR * y1 + cBb.toR * wsum.toR + cC.toR := by
  cases hasBump
  · simp only [RPoly2D.addSliceTerms, Bool.not_false, ↓reduceIte, evalRPoly2D,
      RatQ.add_toR, RatQ.mul_toR, Bool.false_eq_true]
    ring
  · simp only [RPoly2D.addSliceTerms, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalRPoly2D,
      RatQ.add_toR, RatQ.sub_toR, RatQ.mul_toR, RatQ.neg_toR]
    have hhalf : (⟨1, 1⟩ : RatQ).toR = (1 : ℝ) / 2 := by unfold RatQ.toR; norm_num
    have hh0 : (⟨63, 49⟩ : RatQ).toR = (63 : ℝ) / 50 := by unfold RatQ.toR; norm_num
    have hkb : (⟨125000, 106928⟩ : RatQ).toR = (125000 : ℝ) / 106929 := by unfold RatQ.toR; norm_num
    have hqtr : (⟨1, 3⟩ : RatQ).toR = (1 : ℝ) / 4 := by unfold RatQ.toR; norm_num
    rw [hhalf, hh0, hkb, hqtr]
    unfold bump h0 hplus
    ring

/-! ## 3. Exact 1D & 2D degree-3 Bernstein positivity -/

private noncomputable def evalBern3R (b0 b1 b2 b3 t : ℝ) : ℝ :=
  b0 * (1 - t) ^ 3 + b1 * (3 * t * (1 - t) ^ 2) + b2 * (3 * t ^ 2 * (1 - t)) + b3 * t ^ 3

private theorem p2b3_eval (c0 c1 c2 c3 : RatQ) (t : ℝ) :
    let b := p2b3 c0 c1 c2 c3
    c0.toR + c1.toR * t + c2.toR * t ^ 2 + c3.toR * t ^ 3 =
      evalBern3R b.1.toR b.2.1.toR b.2.2.1.toR b.2.2.2.toR t := by
  simp only [p2b3, evalBern3R, RatQ.add_toR, RatQ.mul_toR]
  have h13 : (⟨1, 2⟩ : RatQ).toR = (1 : ℝ) / 3 := by unfold RatQ.toR; norm_num
  have h23 : (⟨2, 2⟩ : RatQ).toR = (2 : ℝ) / 3 := by unfold RatQ.toR; norm_num
  rw [h13, h23]
  ring

private theorem evalBern3R_pos {b0 b1 b2 b3 t : ℝ}
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalBern3R b0 b1 b2 b3 t := by
  set m := min (min b0 b1) (min b2 b3)
  have hm : 0 < m := lt_min (lt_min h0 h1) (lt_min h2 h3)
  have hm0 : m ≤ b0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm1 : m ≤ b1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm2 : m ≤ b2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m ≤ b3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1t : 0 ≤ 1 - t := by linarith
  have hw0 : 0 ≤ (1 - t) ^ 3 := by positivity
  have hw1 : 0 ≤ 3 * t * (1 - t) ^ 2 := by positivity
  have hw2 : 0 ≤ 3 * t ^ 2 * (1 - t) := by positivity
  have hw3 : 0 ≤ t ^ 3 := by positivity
  have hsum : (1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3 = 1 := by ring
  have hge : m * ((1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3) ≤
      evalBern3R b0 b1 b2 b3 t := by
    unfold evalBern3R
    linarith [mul_le_mul_of_nonneg_right hm0 hw0, mul_le_mul_of_nonneg_right hm1 hw1,
              mul_le_mul_of_nonneg_right hm2 hw2, mul_le_mul_of_nonneg_right hm3 hw3]
  rw [hsum, mul_one] at hge
  linarith

private theorem allPos4_sound {q : RatQ × RatQ × RatQ × RatQ} (h : allPos4 q = true) :
    0 < q.1.toR ∧ 0 < q.2.1.toR ∧ 0 < q.2.2.1.toR ∧ 0 < q.2.2.2.toR := by
  simp only [allPos4, Bool.and_eq_true] at h
  exact ⟨RatQ.posB_sound h.1.1.1, RatQ.posB_sound h.1.1.2,
         RatQ.posB_sound h.1.2, RatQ.posB_sound h.2⟩

private theorem unit_param_exists {a b y : ℝ} (hy1 : a ≤ y) (hy2 : y ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = a + (b - a) * t := by
  rcases eq_or_lt_of_le (le_trans hy1 hy2) with hab | hab
  · refine ⟨0, le_rfl, by norm_num, ?_⟩; linarith
  · refine ⟨(y - a) / (b - a), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    have hne : b - a ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne]; ring

private theorem checkGrid2D_pos
    (c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33 : RatQ)
    (h :
      let (d00, d01, d02, d03) := p2b3 c00 c01 c02 c03
      let (d10, d11, d12, d13) := p2b3 c10 c11 c12 c13
      let (d20, d21, d22, d23) := p2b3 c20 c21 c22 c23
      let (d30, d31, d32, d33) := p2b3 c30 c31 c32 c33
      (allPos4 (p2b3 d00 d10 d20 d30) &&
       allPos4 (p2b3 d01 d11 d21 d31) &&
       allPos4 (p2b3 d02 d12 d22 d32) &&
       allPos4 (p2b3 d03 d13 d23 d33)) = true)
    {t1 t4 : ℝ} (ht1_0 : 0 ≤ t1) (ht1_1 : t1 ≤ 1) (ht4_0 : 0 ≤ t4) (ht4_1 : t4 ≤ 1) :
    0 < (c00.toR + c01.toR * t4 + c02.toR * t4 ^ 2 + c03.toR * t4 ^ 3)
      + (c10.toR + c11.toR * t4 + c12.toR * t4 ^ 2 + c13.toR * t4 ^ 3) * t1
      + (c20.toR + c21.toR * t4 + c22.toR * t4 ^ 2 + c23.toR * t4 ^ 3) * t1 ^ 2
      + (c30.toR + c31.toR * t4 + c32.toR * t4 ^ 2 + c33.toR * t4 ^ 3) * t1 ^ 3 := by
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩ := h
  obtain ⟨hp00, hp10, hp20, hp30⟩ := allPos4_sound hq0
  obtain ⟨hp01, hp11, hp21, hp31⟩ := allPos4_sound hq1
  obtain ⟨hp02, hp12, hp22, hp32⟩ := allPos4_sound hq2
  obtain ⟨hp03, hp13, hp23, hp33⟩ := allPos4_sound hq3
  have hv0 := evalBern3R_pos hp00 hp10 hp20 hp30 ht1_0 ht1_1
  have hv1 := evalBern3R_pos hp01 hp11 hp21 hp31 ht1_0 ht1_1
  have hv2 := evalBern3R_pos hp02 hp12 hp22 hp32 ht1_0 ht1_1
  have hv3 := evalBern3R_pos hp03 hp13 hp23 hp33 ht1_0 ht1_1
  have hpos := evalBern3R_pos hv0 hv1 hv2 hv3 ht4_0 ht4_1
  rw [← p2b3_eval _ _ _ _ t1, ← p2b3_eval _ _ _ _ t1,
      ← p2b3_eval _ _ _ _ t1, ← p2b3_eval _ _ _ _ t1] at hpos
  have hswap : ∀ (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33 : ℝ),
      evalBern3R
        (x00 + x10 * t1 + x20 * t1 ^ 2 + x30 * t1 ^ 3)
        (x01 + x11 * t1 + x21 * t1 ^ 2 + x31 * t1 ^ 3)
        (x02 + x12 * t1 + x22 * t1 ^ 2 + x32 * t1 ^ 3)
        (x03 + x13 * t1 + x23 * t1 ^ 2 + x33 * t1 ^ 3) t4 =
      evalBern3R x00 x01 x02 x03 t4
      + evalBern3R x10 x11 x12 x13 t4 * t1
      + evalBern3R x20 x21 x22 x23 t4 * t1 ^ 2
      + evalBern3R x30 x31 x32 x33 t4 * t1 ^ 3 := by
    intros; unfold evalBern3R; ring
  rw [hswap, ← p2b3_eval c00 c01 c02 c03 t4, ← p2b3_eval c10 c11 c12 c13 t4,
      ← p2b3_eval c20 c21 c22 c23 t4, ← p2b3_eval c30 c31 c32 c33 t4] at hpos
  exact hpos

private theorem checkRPoly2DBern3_sound {p : RPoly2D} {a1 b1 a4 b4 : RatQ}
    (hd3 : p.isDeg3 = true)
    (h : checkRPoly2DBern3 p a1 b1 a4 b4 = true)
    {y1 y4 : ℝ} (h1l : a1.toR ≤ y1) (h1h : y1 ≤ b1.toR)
    (h4l : a4.toR ≤ y4) (h4h : y4 ≤ b4.toR) :
    0 < evalRPoly2D p y1 y4 := by
  have hz : ∀ q : RatQ, (q.n == 0) = true → q.toR = 0 := fun q hq => by
    have hqn : q.n = 0 := by simpa using hq
    unfold RatQ.toR; simp [hqn]
  simp only [RPoly2D.isDeg3, Bool.and_eq_true] at hd3
  have hc40 := hz _ hd3.1.1.1.1.1.1.1.1.1.1
  have hc31 := hz _ hd3.1.1.1.1.1.1.1.1.1.2
  have hc22 := hz _ hd3.1.1.1.1.1.1.1.1.2
  have hc13 := hz _ hd3.1.1.1.1.1.1.1.2
  have hc04 := hz _ hd3.1.1.1.1.1.1.2
  have hc50 := hz _ hd3.1.1.1.1.1.2
  have hc41 := hz _ hd3.1.1.1.1.2
  have hc32 := hz _ hd3.1.1.1.2
  have hc23 := hz _ hd3.1.1.2
  have hc14 := hz _ hd3.1.2
  have hc05 := hz _ hd3.2
  obtain ⟨t1, ht1_0, ht1_1, hy1⟩ := unit_param_exists h1l h1h
  obtain ⟨t4, ht4_0, ht4_1, hy4⟩ := unit_param_exists h4l h4h
  unfold checkRPoly2DBern3 at h
  have hpos := checkGrid2D_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ht1_0 ht1_1 ht4_0 ht4_1
  have heq : evalRPoly2D p y1 y4 =
      ((p.c00.add ((p.c10.mul (a1.sub p.m1)).add
          ((p.c20.mul ((a1.sub p.m1).mul (a1.sub p.m1))).add
            (p.c30.mul (((a1.sub p.m1).mul (a1.sub p.m1)).mul (a1.sub p.m1)))))).add
        (((p.c01.add ((p.c11.mul (a1.sub p.m1)).add (p.c21.mul ((a1.sub p.m1).mul (a1.sub
          p.m1))))).mul (a4.sub p.m4)).add
          (((p.c02.add (p.c12.mul (a1.sub p.m1))).mul ((a4.sub p.m4).mul (a4.sub p.m4))).add
            (p.c03.mul (((a4.sub p.m4).mul (a4.sub p.m4)).mul (a4.sub p.m4)))))).toR
      + (((p.c01.add ((p.c11.mul (a1.sub p.m1)).add (p.c21.mul ((a1.sub p.m1).mul (a1.sub
        p.m1))))).mul (b4.sub a4)).add
        (((((⟨2, 0⟩ : RatQ).mul (a4.sub p.m4)).mul ((p.c02.add (p.c12.mul (a1.sub p.m1))).mul
          (b4.sub a4))).add
          (((⟨3, 0⟩ : RatQ).mul ((a4.sub p.m4).mul (a4.sub p.m4))).mul (p.c03.mul (b4.sub
            a4)))))).toR * t4
      + (((p.c02.add (p.c12.mul (a1.sub p.m1))).mul ((b4.sub a4).mul (b4.sub a4))).add
        (((⟨3, 0⟩ : RatQ).mul (a4.sub p.m4)).mul (p.c03.mul ((b4.sub a4).mul (b4.sub a4))))).toR *
          t4 ^ 2
      + (p.c03.mul (((b4.sub a4).mul (b4.sub a4)).mul (b4.sub a4))).toR * t4 ^ 3
      + ((((p.c10.mul (b1.sub a1)).add
          ((((⟨2, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c20.mul (b1.sub a1))).add
            (((⟨3, 0⟩ : RatQ).mul ((a1.sub p.m1).mul (a1.sub p.m1))).mul (p.c30.mul (b1.sub
              a1))))).add
          ((((p.c11.mul (b1.sub a1)).add (((⟨2, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c21.mul (b1.sub
            a1)))).mul (a4.sub p.m4)).add
            ((p.c12.mul (b1.sub a1)).mul ((a4.sub p.m4).mul (a4.sub p.m4))))).toR
        + ((((p.c11.mul (b1.sub a1)).add (((⟨2, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c21.mul (b1.sub
          a1)))).mul (b4.sub a4)).add
          (((⟨2, 0⟩ : RatQ).mul (a4.sub p.m4)).mul ((p.c12.mul (b1.sub a1)).mul (b4.sub a4)))).toR *
            t4
        + ((p.c12.mul (b1.sub a1)).mul ((b4.sub a4).mul (b4.sub a4))).toR * t4 ^ 2
        + RatQ.zero.toR * t4 ^ 3) * t1
      + ((((p.c20.mul ((b1.sub a1).mul (b1.sub a1))).add
            (((⟨3, 0⟩ : RatQ).mul (a1.sub p.m1)).mul (p.c30.mul ((b1.sub a1).mul (b1.sub a1))))).add
            ((p.c21.mul ((b1.sub a1).mul (b1.sub a1))).mul (a4.sub p.m4))).toR
        + ((p.c21.mul ((b1.sub a1).mul (b1.sub a1))).mul (b4.sub a4)).toR * t4
        + RatQ.zero.toR * t4 ^ 2
        + RatQ.zero.toR * t4 ^ 3) * t1 ^ 2
      + ((p.c30.mul (((b1.sub a1).mul (b1.sub a1)).mul (b1.sub a1))).toR
        + RatQ.zero.toR * t4 + RatQ.zero.toR * t4 ^ 2 + RatQ.zero.toR * t4 ^ 3) * t1 ^ 3 := by
    simp only [evalRPoly2D, hc40, hc31, hc22, hc13, hc04, hc50, hc41, hc32, hc23, hc14, hc05,
      hy1, hy4, RatQ.add_toR, RatQ.sub_toR, RatQ.mul_toR, RatQ.zero_toR]
    have h2 : (⟨2, 0⟩ : RatQ).toR = 2 := by unfold RatQ.toR; norm_num
    have h3 : (⟨3, 0⟩ : RatQ).toR = 3 := by unfold RatQ.toR; norm_num
    rw [h2, h3]
    ring
  rw [heq]; exact hpos

/-! ## 3b. Exact 1D & 2D degree-5 Bernstein positivity -/

private noncomputable def evalBern5R (b0 b1 b2 b3 b4 b5 t : ℝ) : ℝ :=
  b0 * (1 - t) ^ 5 + b1 * (5 * t * (1 - t) ^ 4) + b2 * (10 * t ^ 2 * (1 - t) ^ 3) +
  b3 * (10 * t ^ 3 * (1 - t) ^ 2) + b4 * (5 * t ^ 4 * (1 - t)) + b5 * t ^ 5

private theorem shiftPoly5_eval (a0 a1 a2 a3 a4 a5 r0 r1 : RatQ) (t : ℝ) :
    let q := shiftPoly5 a0 a1 a2 a3 a4 a5 r0 r1
    let u := r0.toR + r1.toR * t
    a0.toR + a1.toR * u + a2.toR * u ^ 2 + a3.toR * u ^ 3 + a4.toR * u ^ 4 + a5.toR * u ^ 5 =
      q.1.toR + q.2.1.toR * t + q.2.2.1.toR * t ^ 2 + q.2.2.2.1.toR * t ^ 3 +
      q.2.2.2.2.1.toR * t ^ 4 + q.2.2.2.2.2.toR * t ^ 5 := by
  simp only [shiftPoly5, RatQ.add_toR, RatQ.mul_toR]
  have h2 : (⟨2, 0⟩ : RatQ).toR = 2 := by unfold RatQ.toR; norm_num
  have h3 : (⟨3, 0⟩ : RatQ).toR = 3 := by unfold RatQ.toR; norm_num
  have h4 : (⟨4, 0⟩ : RatQ).toR = 4 := by unfold RatQ.toR; norm_num
  have h5 : (⟨5, 0⟩ : RatQ).toR = 5 := by unfold RatQ.toR; norm_num
  have h6 : (⟨6, 0⟩ : RatQ).toR = 6 := by unfold RatQ.toR; norm_num
  have h10 : (⟨10, 0⟩ : RatQ).toR = 10 := by unfold RatQ.toR; norm_num
  rw [h2, h3, h4, h5, h6, h10]
  ring

private theorem p2b5_eval (c0 c1 c2 c3 c4 c5 : RatQ) (t : ℝ) :
    let b := p2b5 c0 c1 c2 c3 c4 c5
    c0.toR + c1.toR * t + c2.toR * t ^ 2 + c3.toR * t ^ 3 + c4.toR * t ^ 4 + c5.toR * t ^ 5 =
      evalBern5R b.1.toR b.2.1.toR b.2.2.1.toR b.2.2.2.1.toR b.2.2.2.2.1.toR b.2.2.2.2.2.toR t := by
  simp only [p2b5, evalBern5R, RatQ.add_toR, RatQ.mul_toR]
  have h15 : (⟨1, 4⟩ : RatQ).toR = (1 : ℝ) / 5 := by unfold RatQ.toR; norm_num
  have h25 : (⟨2, 4⟩ : RatQ).toR = (2 : ℝ) / 5 := by unfold RatQ.toR; norm_num
  have h35 : (⟨3, 4⟩ : RatQ).toR = (3 : ℝ) / 5 := by unfold RatQ.toR; norm_num
  have h45 : (⟨4, 4⟩ : RatQ).toR = (4 : ℝ) / 5 := by unfold RatQ.toR; norm_num
  have h110 : (⟨1, 9⟩ : RatQ).toR = (1 : ℝ) / 10 := by unfold RatQ.toR; norm_num
  have h310 : (⟨3, 9⟩ : RatQ).toR = (3 : ℝ) / 10 := by unfold RatQ.toR; norm_num
  rw [h15, h25, h35, h45, h110, h310]
  ring

private theorem evalBern5R_pos {b0 b1 b2 b3 b4 b5 t : ℝ}
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) (h4 : 0 < b4) (h5 : 0 < b5)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalBern5R b0 b1 b2 b3 b4 b5 t := by
  set m := min (min (min b0 b1) (min b2 b3)) (min b4 b5)
  have hm : 0 < m := lt_min (lt_min (lt_min h0 h1) (lt_min h2 h3)) (lt_min h4 h5)
  have hm0 : m ≤ b0 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hm1 : m ≤ b1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hm2 : m ≤ b2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm3 : m ≤ b3 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm4 : m ≤ b4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm5 : m ≤ b5 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1t : 0 ≤ 1 - t := by linarith
  have hw0 : 0 ≤ (1 - t) ^ 5 := by positivity
  have hw1 : 0 ≤ 5 * t * (1 - t) ^ 4 := by positivity
  have hw2 : 0 ≤ 10 * t ^ 2 * (1 - t) ^ 3 := by positivity
  have hw3 : 0 ≤ 10 * t ^ 3 * (1 - t) ^ 2 := by positivity
  have hw4 : 0 ≤ 5 * t ^ 4 * (1 - t) := by positivity
  have hw5 : 0 ≤ t ^ 5 := by positivity
  have hsum : (1 - t) ^ 5 + 5 * t * (1 - t) ^ 4 + 10 * t ^ 2 * (1 - t) ^ 3 +
      10 * t ^ 3 * (1 - t) ^ 2 + 5 * t ^ 4 * (1 - t) + t ^ 5 = 1 := by ring
  have hge : m * ((1 - t) ^ 5 + 5 * t * (1 - t) ^ 4 + 10 * t ^ 2 * (1 - t) ^ 3 +
      10 * t ^ 3 * (1 - t) ^ 2 + 5 * t ^ 4 * (1 - t) + t ^ 5) ≤
      evalBern5R b0 b1 b2 b3 b4 b5 t := by
    unfold evalBern5R
    linarith [mul_le_mul_of_nonneg_right hm0 hw0, mul_le_mul_of_nonneg_right hm1 hw1,
              mul_le_mul_of_nonneg_right hm2 hw2, mul_le_mul_of_nonneg_right hm3 hw3,
              mul_le_mul_of_nonneg_right hm4 hw4, mul_le_mul_of_nonneg_right hm5 hw5]
  rw [hsum, mul_one] at hge
  linarith

private theorem allPos6_sound {q : RatQ × RatQ × RatQ × RatQ × RatQ × RatQ} (h : allPos6 q = true) :
    0 < q.1.toR ∧ 0 < q.2.1.toR ∧ 0 < q.2.2.1.toR ∧ 0 < q.2.2.2.1.toR ∧ 0 < q.2.2.2.2.1.toR ∧ 0 <
      q.2.2.2.2.2.toR := by
  simp only [allPos6, Bool.and_eq_true] at h
  exact ⟨RatQ.posB_sound h.1.1.1.1.1, RatQ.posB_sound h.1.1.1.1.2,
         RatQ.posB_sound h.1.1.1.2, RatQ.posB_sound h.1.1.2,
         RatQ.posB_sound h.1.2, RatQ.posB_sound h.2⟩

private theorem checkGrid2D5_pos
    (c00 c01 c02 c03 c04 c05 c10 c11 c12 c13 c14 c15
     c20 c21 c22 c23 c24 c25 c30 c31 c32 c33 c34 c35
     c40 c41 c42 c43 c44 c45 c50 c51 c52 c53 c54 c55 : RatQ)
    (h :
      let (d00, d01, d02, d03, d04, d05) := p2b5 c00 c01 c02 c03 c04 c05
      let (d10, d11, d12, d13, d14, d15) := p2b5 c10 c11 c12 c13 c14 c15
      let (d20, d21, d22, d23, d24, d25) := p2b5 c20 c21 c22 c23 c24 c25
      let (d30, d31, d32, d33, d34, d35) := p2b5 c30 c31 c32 c33 c34 c35
      let (d40, d41, d42, d43, d44, d45) := p2b5 c40 c41 c42 c43 c44 c45
      let (d50, d51, d52, d53, d54, d55) := p2b5 c50 c51 c52 c53 c54 c55
      (allPos6 (p2b5 d00 d10 d20 d30 d40 d50) &&
       allPos6 (p2b5 d01 d11 d21 d31 d41 d51) &&
       allPos6 (p2b5 d02 d12 d22 d32 d42 d52) &&
       allPos6 (p2b5 d03 d13 d23 d33 d43 d53) &&
       allPos6 (p2b5 d04 d14 d24 d34 d44 d54) &&
       allPos6 (p2b5 d05 d15 d25 d35 d45 d55)) = true)
    {t1 t4 : ℝ} (ht1_0 : 0 ≤ t1) (ht1_1 : t1 ≤ 1) (ht4_0 : 0 ≤ t4) (ht4_1 : t4 ≤ 1) :
    0 < (c00.toR + c01.toR * t4 + c02.toR * t4 ^ 2 + c03.toR * t4 ^ 3 + c04.toR * t4 ^ 4 + c05.toR *
      t4 ^ 5)
      + (c10.toR + c11.toR * t4 + c12.toR * t4 ^ 2 + c13.toR * t4 ^ 3 + c14.toR * t4 ^ 4 + c15.toR *
        t4 ^ 5) * t1
      + (c20.toR + c21.toR * t4 + c22.toR * t4 ^ 2 + c23.toR * t4 ^ 3 + c24.toR * t4 ^ 4 + c25.toR *
        t4 ^ 5) * t1 ^ 2
      + (c30.toR + c31.toR * t4 + c32.toR * t4 ^ 2 + c33.toR * t4 ^ 3 + c34.toR * t4 ^ 4 + c35.toR *
        t4 ^ 5) * t1 ^ 3
      + (c40.toR + c41.toR * t4 + c42.toR * t4 ^ 2 + c43.toR * t4 ^ 3 + c44.toR * t4 ^ 4 + c45.toR *
        t4 ^ 5) * t1 ^ 4
      + (c50.toR + c51.toR * t4 + c52.toR * t4 ^ 2 + c53.toR * t4 ^ 3 + c54.toR * t4 ^ 4 + c55.toR *
        t4 ^ 5) * t1 ^ 5 := by
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hq0, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩ := h
  obtain ⟨hp00, hp10, hp20, hp30, hp40, hp50⟩ := allPos6_sound hq0
  obtain ⟨hp01, hp11, hp21, hp31, hp41, hp51⟩ := allPos6_sound hq1
  obtain ⟨hp02, hp12, hp22, hp32, hp42, hp52⟩ := allPos6_sound hq2
  obtain ⟨hp03, hp13, hp23, hp33, hp43, hp53⟩ := allPos6_sound hq3
  obtain ⟨hp04, hp14, hp24, hp34, hp44, hp54⟩ := allPos6_sound hq4
  obtain ⟨hp05, hp15, hp25, hp35, hp45, hp55⟩ := allPos6_sound hq5
  have hv0 := evalBern5R_pos hp00 hp10 hp20 hp30 hp40 hp50 ht1_0 ht1_1
  have hv1 := evalBern5R_pos hp01 hp11 hp21 hp31 hp41 hp51 ht1_0 ht1_1
  have hv2 := evalBern5R_pos hp02 hp12 hp22 hp32 hp42 hp52 ht1_0 ht1_1
  have hv3 := evalBern5R_pos hp03 hp13 hp23 hp33 hp43 hp53 ht1_0 ht1_1
  have hv4 := evalBern5R_pos hp04 hp14 hp24 hp34 hp44 hp54 ht1_0 ht1_1
  have hv5 := evalBern5R_pos hp05 hp15 hp25 hp35 hp45 hp55 ht1_0 ht1_1
  have hpos := evalBern5R_pos hv0 hv1 hv2 hv3 hv4 hv5 ht4_0 ht4_1
  rw [← p2b5_eval _ _ _ _ _ _ t1, ← p2b5_eval _ _ _ _ _ _ t1,
      ← p2b5_eval _ _ _ _ _ _ t1, ← p2b5_eval _ _ _ _ _ _ t1,
      ← p2b5_eval _ _ _ _ _ _ t1, ← p2b5_eval _ _ _ _ _ _ t1] at hpos
  have hswap : ∀ (x00 x01 x02 x03 x04 x05 x10 x11 x12 x13 x14 x15
                  x20 x21 x22 x23 x24 x25 x30 x31 x32 x33 x34 x35
                  x40 x41 x42 x43 x44 x45 x50 x51 x52 x53 x54 x55 : ℝ),
      evalBern5R
        (x00 + x10 * t1 + x20 * t1 ^ 2 + x30 * t1 ^ 3 + x40 * t1 ^ 4 + x50 * t1 ^ 5)
        (x01 + x11 * t1 + x21 * t1 ^ 2 + x31 * t1 ^ 3 + x41 * t1 ^ 4 + x51 * t1 ^ 5)
        (x02 + x12 * t1 + x22 * t1 ^ 2 + x32 * t1 ^ 3 + x42 * t1 ^ 4 + x52 * t1 ^ 5)
        (x03 + x13 * t1 + x23 * t1 ^ 2 + x33 * t1 ^ 3 + x43 * t1 ^ 4 + x53 * t1 ^ 5)
        (x04 + x14 * t1 + x24 * t1 ^ 2 + x34 * t1 ^ 3 + x44 * t1 ^ 4 + x54 * t1 ^ 5)
        (x05 + x15 * t1 + x25 * t1 ^ 2 + x35 * t1 ^ 3 + x45 * t1 ^ 4 + x55 * t1 ^ 5) t4 =
      evalBern5R x00 x01 x02 x03 x04 x05 t4
      + evalBern5R x10 x11 x12 x13 x14 x15 t4 * t1
      + evalBern5R x20 x21 x22 x23 x24 x25 t4 * t1 ^ 2
      + evalBern5R x30 x31 x32 x33 x34 x35 t4 * t1 ^ 3
      + evalBern5R x40 x41 x42 x43 x44 x45 t4 * t1 ^ 4
      + evalBern5R x50 x51 x52 x53 x54 x55 t4 * t1 ^ 5 := by
    intros; unfold evalBern5R; ring
  rw [hswap, ← p2b5_eval c00 c01 c02 c03 c04 c05 t4, ← p2b5_eval c10 c11 c12 c13 c14 c15 t4,
      ← p2b5_eval c20 c21 c22 c23 c24 c25 t4, ← p2b5_eval c30 c31 c32 c33 c34 c35 t4,
      ← p2b5_eval c40 c41 c42 c43 c44 c45 t4, ← p2b5_eval c50 c51 c52 c53 c54 c55 t4] at hpos
  exact hpos

private theorem checkRPoly2DBern5_sound {p : RPoly2D} {a1 b1 a4 b4 : RatQ}
    (h : checkRPoly2DBern5 p a1 b1 a4 b4 = true)
    {y1 y4 : ℝ} (h1l : a1.toR ≤ y1) (h1h : y1 ≤ b1.toR)
    (h4l : a4.toR ≤ y4) (h4h : y4 ≤ b4.toR) :
    0 < evalRPoly2D p y1 y4 := by
  obtain ⟨t1, ht1_0, ht1_1, hy1⟩ := unit_param_exists h1l h1h
  obtain ⟨t4, ht4_0, ht4_1, hy4⟩ := unit_param_exists h4l h4h
  set s0 := a1.sub p.m1; set s1 := b1.sub a1
  set r0 := a4.sub p.m4; set r1 := b4.sub a4
  unfold checkRPoly2DBern5 at h
  dsimp only at h
  rcases hq0def : shiftPoly5 p.c00 p.c10 p.c20 p.c30 p.c40 p.c50 s0 s1 with ⟨a00, a10, a20, a30,
    a40, a50⟩
  rcases hq1def : shiftPoly5 p.c01 p.c11 p.c21 p.c31 p.c41 RatQ.zero s0 s1 with ⟨a01, a11, a21, a31,
    a41, a51⟩
  rcases hq2def : shiftPoly5 p.c02 p.c12 p.c22 p.c32 RatQ.zero RatQ.zero s0 s1 with ⟨a02, a12, a22,
    a32, a42, a52⟩
  rcases hq3def : shiftPoly5 p.c03 p.c13 p.c23 RatQ.zero RatQ.zero RatQ.zero s0 s1 with ⟨a03, a13,
    a23, a33, a43, a53⟩
  rcases hq4def : shiftPoly5 p.c04 p.c14 RatQ.zero RatQ.zero RatQ.zero RatQ.zero s0 s1 with ⟨a04,
    a14, a24, a34, a44, a54⟩
  rw [hq0def, hq1def, hq2def, hq3def, hq4def] at h
  dsimp only at h
  rcases hr0def : shiftPoly5 a00 a01 a02 a03 a04 p.c05 r0 r1 with ⟨c00, c01, c02, c03, c04, c05⟩
  rcases hr1def : shiftPoly5 a10 a11 a12 a13 a14 RatQ.zero r0 r1 with ⟨c10, c11, c12, c13, c14, c15⟩
  rcases hr2def : shiftPoly5 a20 a21 a22 a23 RatQ.zero RatQ.zero r0 r1 with ⟨c20, c21, c22, c23,
    c24, c25⟩
  rcases hr3def : shiftPoly5 a30 a31 a32 RatQ.zero RatQ.zero RatQ.zero r0 r1 with ⟨c30, c31, c32,
    c33, c34, c35⟩
  rcases hr4def : shiftPoly5 a40 a41 RatQ.zero RatQ.zero RatQ.zero RatQ.zero r0 r1 with ⟨c40, c41,
    c42, c43, c44, c45⟩
  rw [hr0def, hr1def, hr2def, hr3def, hr4def] at h
  dsimp only at h
  have hpos := checkGrid2D5_pos
    c00 c01 c02 c03 c04 c05
    c10 c11 c12 c13 c14 c15
    c20 c21 c22 c23 c24 c25
    c30 c31 c32 c33 c34 c35
    c40 c41 c42 c43 c44 c45
    a50 RatQ.zero RatQ.zero RatQ.zero RatQ.zero RatQ.zero h ht1_0 ht1_1 ht4_0 ht4_1
  have hr0 := shiftPoly5_eval a00 a01 a02 a03 a04 p.c05 r0 r1 t4
  have hr1 := shiftPoly5_eval a10 a11 a12 a13 a14 RatQ.zero r0 r1 t4
  have hr2 := shiftPoly5_eval a20 a21 a22 a23 RatQ.zero RatQ.zero r0 r1 t4
  have hr3 := shiftPoly5_eval a30 a31 a32 RatQ.zero RatQ.zero RatQ.zero r0 r1 t4
  have hr4 := shiftPoly5_eval a40 a41 RatQ.zero RatQ.zero RatQ.zero RatQ.zero r0 r1 t4
  rw [hr0def] at hr0; rw [hr1def] at hr1; rw [hr2def] at hr2; rw [hr3def] at hr3; rw [hr4def] at hr4
  dsimp only at hr0 hr1 hr2 hr3 hr4
  rw [← hr0, ← hr1, ← hr2, ← hr3, ← hr4] at hpos
  have hq0 := shiftPoly5_eval p.c00 p.c10 p.c20 p.c30 p.c40 p.c50 s0 s1 t1
  have hq1 := shiftPoly5_eval p.c01 p.c11 p.c21 p.c31 p.c41 RatQ.zero s0 s1 t1
  have hq2 := shiftPoly5_eval p.c02 p.c12 p.c22 p.c32 RatQ.zero RatQ.zero s0 s1 t1
  have hq3 := shiftPoly5_eval p.c03 p.c13 p.c23 RatQ.zero RatQ.zero RatQ.zero s0 s1 t1
  have hq4 := shiftPoly5_eval p.c04 p.c14 RatQ.zero RatQ.zero RatQ.zero RatQ.zero s0 s1 t1
  rw [hq0def] at hq0; rw [hq1def] at hq1; rw [hq2def] at hq2; rw [hq3def] at hq3; rw [hq4def] at hq4
  dsimp only at hq0 hq1 hq2 hq3 hq4
  have hu1 : y1 - p.m1.toR = s0.toR + s1.toR * t1 := by simp only [s0, s1, RatQ.sub_toR, hy1]; ring
  have hu4 : y4 - p.m4.toR = r0.toR + r1.toR * t4 := by simp only [r0, r1, RatQ.sub_toR, hy4]; ring
  have heq : evalRPoly2D p y1 y4 =
      (a00.toR + a01.toR * (r0.toR + r1.toR * t4) + a02.toR * (r0.toR + r1.toR * t4) ^ 2 +
        a03.toR * (r0.toR + r1.toR * t4) ^ 3 + a04.toR * (r0.toR + r1.toR * t4) ^ 4 + p.c05.toR *
          (r0.toR + r1.toR * t4) ^ 5)
      + (a10.toR + a11.toR * (r0.toR + r1.toR * t4) + a12.toR * (r0.toR + r1.toR * t4) ^ 2 +
        a13.toR * (r0.toR + r1.toR * t4) ^ 3 + a14.toR * (r0.toR + r1.toR * t4) ^ 4 + RatQ.zero.toR
          * (r0.toR + r1.toR * t4) ^ 5) * t1
      + (a20.toR + a21.toR * (r0.toR + r1.toR * t4) + a22.toR * (r0.toR + r1.toR * t4) ^ 2 +
        a23.toR * (r0.toR + r1.toR * t4) ^ 3 + RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 4 +
          RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 5) * t1 ^ 2
      + (a30.toR + a31.toR * (r0.toR + r1.toR * t4) + a32.toR * (r0.toR + r1.toR * t4) ^ 2 +
        RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 3 + RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 4 +
          RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 5) * t1 ^ 3
      + (a40.toR + a41.toR * (r0.toR + r1.toR * t4) + RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 2 +
        RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 3 + RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 4 +
          RatQ.zero.toR * (r0.toR + r1.toR * t4) ^ 5) * t1 ^ 4
      + (a50.toR + RatQ.zero.toR * t4 + RatQ.zero.toR * t4 ^ 2 + RatQ.zero.toR * t4 ^ 3 +
        RatQ.zero.toR * t4 ^ 4 + RatQ.zero.toR * t4 ^ 5) * t1 ^ 5 := by
    have hq1_5 : a51.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.2.2.toR) hq1def; simpa
      [shiftPoly5] using h'.symm
    have hq2_4 : a42.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.2.1.toR) hq2def; simpa
      [shiftPoly5] using h'.symm
    have hq2_5 : a52.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.2.2.toR) hq2def; simpa
      [shiftPoly5] using h'.symm
    have hq3_3 : a33.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.1.toR) hq3def; simpa
      [shiftPoly5] using h'.symm
    have hq3_4 : a43.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.2.1.toR) hq3def; simpa
      [shiftPoly5] using h'.symm
    have hq3_5 : a53.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.2.2.toR) hq3def; simpa
      [shiftPoly5] using h'.symm
    have hq4_2 : a24.toR = 0 := by have h' := congrArg (fun t => t.2.2.1.toR) hq4def; simpa
      [shiftPoly5] using h'.symm
    have hq4_3 : a34.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.1.toR) hq4def; simpa
      [shiftPoly5] using h'.symm
    have hq4_4 : a44.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.2.1.toR) hq4def; simpa
      [shiftPoly5] using h'.symm
    have hq4_5 : a54.toR = 0 := by have h' := congrArg (fun t => t.2.2.2.2.2.toR) hq4def; simpa
      [shiftPoly5] using h'.symm
    dsimp only [evalRPoly2D]
    rw [hu1, hu4]
    set U4 := r0.toR + r1.toR * t4
    have hcomb :
        p.c00.toR + p.c10.toR * (s0.toR + s1.toR * t1) + p.c01.toR * U4
          + p.c20.toR * (s0.toR + s1.toR * t1) ^ 2 + p.c11.toR * ((s0.toR + s1.toR * t1) * U4) +
            p.c02.toR * U4 ^ 2
          + p.c30.toR * (s0.toR + s1.toR * t1) ^ 3 + p.c21.toR * ((s0.toR + s1.toR * t1) ^ 2 * U4)
          + p.c12.toR * ((s0.toR + s1.toR * t1) * U4 ^ 2) + p.c03.toR * U4 ^ 3
          + p.c40.toR * (s0.toR + s1.toR * t1) ^ 4 + p.c31.toR * ((s0.toR + s1.toR * t1) ^ 3 * U4)
          + p.c22.toR * ((s0.toR + s1.toR * t1) ^ 2 * U4 ^ 2) + p.c13.toR * ((s0.toR + s1.toR * t1)
            * U4 ^ 3) + p.c04.toR * U4 ^ 4
          + p.c50.toR * (s0.toR + s1.toR * t1) ^ 5 + p.c41.toR * ((s0.toR + s1.toR * t1) ^ 4 * U4)
          + p.c32.toR * ((s0.toR + s1.toR * t1) ^ 3 * U4 ^ 2) + p.c23.toR * ((s0.toR + s1.toR * t1)
            ^ 2 * U4 ^ 3)
          + p.c14.toR * ((s0.toR + s1.toR * t1) * U4 ^ 4) + p.c05.toR * U4 ^ 5 =
        (p.c00.toR + p.c10.toR * (s0.toR + s1.toR * t1) + p.c20.toR * (s0.toR + s1.toR * t1) ^ 2 +
          p.c30.toR * (s0.toR + s1.toR * t1) ^ 3 + p.c40.toR * (s0.toR + s1.toR * t1) ^ 4 +
            p.c50.toR * (s0.toR + s1.toR * t1) ^ 5)
        + (p.c01.toR + p.c11.toR * (s0.toR + s1.toR * t1) + p.c21.toR * (s0.toR + s1.toR * t1) ^ 2 +
          p.c31.toR * (s0.toR + s1.toR * t1) ^ 3 + p.c41.toR * (s0.toR + s1.toR * t1) ^ 4 +
            RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 5) * U4
        + (p.c02.toR + p.c12.toR * (s0.toR + s1.toR * t1) + p.c22.toR * (s0.toR + s1.toR * t1) ^ 2 +
          p.c32.toR * (s0.toR + s1.toR * t1) ^ 3 + RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 4 +
            RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 5) * U4 ^ 2
        + (p.c03.toR + p.c13.toR * (s0.toR + s1.toR * t1) + p.c23.toR * (s0.toR + s1.toR * t1) ^ 2 +
          RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 3 + RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 4 +
            RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 5) * U4 ^ 3
        + (p.c04.toR + p.c14.toR * (s0.toR + s1.toR * t1) + RatQ.zero.toR * (s0.toR + s1.toR * t1) ^
          2 +
          RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 3 + RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 4 +
            RatQ.zero.toR * (s0.toR + s1.toR * t1) ^ 5) * U4 ^ 4
        + p.c05.toR * U4 ^ 5 := by simp only [RatQ.zero_toR]; ring
    rw [hcomb]
    rw [hq0, hq1, hq2, hq3, hq4, hq1_5, hq2_4, hq2_5, hq3_3, hq3_4, hq3_5, hq4_2, hq4_3, hq4_4,
      hq4_5]
    simp only [RatQ.zero_toR]
    ring
  rw [heq]; exact hpos

theorem checkRPoly2DBern_sound {p : RPoly2D} {a1 b1 a4 b4 : RatQ}
    (h : checkRPoly2DBern p a1 b1 a4 b4 = true)
    {y1 y4 : ℝ} (h1l : a1.toR ≤ y1) (h1h : y1 ≤ b1.toR)
    (h4l : a4.toR ≤ y4) (h4h : y4 ≤ b4.toR) :
    0 < evalRPoly2D p y1 y4 := by
  unfold checkRPoly2DBern at h
  cases hd3 : p.isDeg3
  · rw [hd3] at h; exact checkRPoly2DBern5_sound h h1l h1h h4l h4h
  · rw [hd3] at h; exact checkRPoly2DBern3_sound hd3 h h1l h1h h4l h4h

/-! ## 4. Full 7-corner slice soundness theorem -/

/-- Wing 4-tuple for canonical corner `k : Fin 7`. -/
def cornerWingsQR (k : Fin 7) : QR × QR × QR × QR :=
  match k with
  | ⟨0, _⟩ => (wLoQR, wLoQR, wLoQR, wLoQR)
  | ⟨1, _⟩ => (wHiQR, wLoQR, wLoQR, wLoQR)
  | ⟨2, _⟩ => (wHiQR, wLoQR, wLoQR, wHiQR)
  | ⟨3, _⟩ => (wHiQR, wHiQR, wLoQR, wLoQR)
  | ⟨4, _⟩ => (wHiQR, wLoQR, wHiQR, wLoQR)
  | ⟨5, _⟩ => (wHiQR, wHiQR, wHiQR, wLoQR)
  | ⟨6, _⟩ => (wHiQR, wHiQR, wHiQR, wHiQR)

theorem cornerWSum_toR (k : Fin 7) :
    (cornerWSum k).toR =
      let w := cornerWingsQR k
      (qrVal w.1 : ℝ) + (qrVal w.2.1 : ℝ) + (qrVal w.2.2.1 : ℝ) + (qrVal w.2.2.2 : ℝ) := by
  fin_cases k <;>
    (simp only [cornerWSum, cornerWingsQR, RatQ.add_toR, RatQ.ofQR_toR]; ring)

/-! ## 5. Pure-`Nat` kernel twin soundness (`SZ`, `NRat`, `checkCornerK`, `checkSlice7CornersK`) -/

private noncomputable def szToR : SZ → ℝ
  | .zero => 0
  | .pos n => (n : ℝ)
  | .neg n => -(n : ℝ)

private theorem szToR_ofNat (n : Nat) : szToR (SZ.ofNat n) = (n : ℝ) := by
  cases n <;> simp [SZ.ofNat, szToR]

private theorem szToR_negOfNat (n : Nat) : szToR (SZ.negOfNat n) = -(n : ℝ) := by
  cases n <;> simp [SZ.negOfNat, szToR]

private theorem szToR_flip (s : SZ) : szToR s.flip = -szToR s := by
  cases s <;> simp [SZ.flip, szToR]

private theorem szToR_add (a b : SZ) : szToR (a.add b) = szToR a + szToR b := by
  cases a <;> cases b <;> simp only [SZ.add, szToR, zero_add, add_zero]
  · rename_i x y
    exact Nat.cast_add x y
  · rename_i x y
    cases h : Nat.ble x y <;> dsimp only
    · have hlt : y ≤ x := Nat.le_of_not_lt fun hc => by
        have hb : Nat.ble x y = true := Nat.ble_eq.mpr hc.le
        rw [hb] at h; cases h
      simp [Nat.cast_sub hlt]; ring
    · have hle : x ≤ y := Nat.ble_eq.mp h
      change szToR (SZ.negOfNat (y - x)) = ↑x + -↑y
      rw [szToR_negOfNat, Nat.cast_sub hle]; ring
  · rename_i x y
    cases h : Nat.ble y x <;> dsimp only
    · have hlt : x ≤ y := Nat.le_of_not_lt fun hc => by
        have hb : Nat.ble y x = true := Nat.ble_eq.mpr hc.le
        rw [hb] at h; cases h
      change szToR (SZ.pos (y - x)) = -↑x + ↑y
      simp [szToR, Nat.cast_sub hlt]; ring
    · have hle : y ≤ x := Nat.ble_eq.mp h
      change szToR (SZ.negOfNat (x - y)) = -↑x + ↑y
      rw [szToR_negOfNat, Nat.cast_sub hle]; ring
  · rename_i x y
    change -((x + y : ℕ) : ℝ) = -(x : ℝ) + -(y : ℝ)
    rw [Nat.cast_add, neg_add]

private theorem szToR_sub (a b : SZ) : szToR (a.sub b) = szToR a - szToR b := by
  simp [SZ.sub, szToR_add, szToR_flip, sub_eq_add_neg]

private theorem szToR_mul (a b : SZ) : szToR (a.mul b) = szToR a * szToR b := by
  cases a <;> cases b <;> simp [SZ.mul, szToR]

private theorem szToR_mulPosNat (k : Nat) (a : SZ) : szToR (a.mulPosNat k) = (k : ℝ) * szToR a := by
  cases a <;> simp [SZ.mulPosNat, szToR]

private theorem sz_posB_sound {s : SZ} (h : s.posB = true) : 0 < szToR s := by
  cases s with
  | zero => simp [SZ.posB] at h
  | pos n =>
    have hn : 1 ≤ n := Nat.ble_eq.mp (by exact h)
    unfold szToR; exact Nat.cast_pos.mpr (by omega)
  | neg _ => simp [SZ.posB] at h

private def nratWf : NRat → Prop
  | .zero => True
  | .pos n d => 0 < n ∧ 0 < d
  | .neg n d => 0 < n ∧ 0 < d

private noncomputable def nratToR : NRat → ℝ
  | .zero => 0
  | .pos n d => (n : ℝ) / (d : ℝ)
  | .neg n d => -(n : ℝ) / (d : ℝ)

private theorem nratDen_pos {a : NRat} (hw : nratWf a) : 0 < a.den := by
  cases a with
  | zero => simp [NRat.den]
  | pos _ _ | neg _ _ => exact hw.2

private theorem nratNumSZ_div {a : NRat} (hw : nratWf a) :
    szToR a.numSZ / (a.den : ℝ) = nratToR a := by
  cases a <;> simp [NRat.numSZ, NRat.den, szToR, nratToR]

private theorem nratWf_normPos {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    nratWf (NRat.normPos n d) := by
  unfold NRat.normPos
  dsimp only
  cases Nat.ble (Nat.gcd n d) 1
  · have hg : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left d hn
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n d)) hg,
      Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right n d)) hg⟩
  · exact ⟨hn, hd⟩

private theorem nratWf_normNeg {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    nratWf (NRat.normNeg n d) := by
  unfold NRat.normNeg
  dsimp only
  cases Nat.ble (Nat.gcd n d) 1
  · have hg : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left d hn
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n d)) hg,
      Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right n d)) hg⟩
  · exact ⟨hn, hd⟩

private theorem nratDivGcd_eq {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    (Nat.div n (Nat.gcd n d) : ℝ) / (Nat.div d (Nat.gcd n d) : ℝ) = (n : ℝ) / (d : ℝ) := by
  have hg : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left d hn
  have hd' : (Nat.div d (Nat.gcd n d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right n d)) hg))
  have hdn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hd' hdn]
  have hnat : Nat.div n (Nat.gcd n d) * d = n * Nat.div d (Nat.gcd n d) := by
    have h1 : Nat.div n (Nat.gcd n d) * Nat.gcd n d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
    have h2 : Nat.div d (Nat.gcd n d) * Nat.gcd n d = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n
      d)
    calc Nat.div n (Nat.gcd n d) * d
        = Nat.div n (Nat.gcd n d) * (Nat.div d (Nat.gcd n d) * Nat.gcd n d) := by rw [h2]
      _ = (Nat.div n (Nat.gcd n d) * Nat.gcd n d) * Nat.div d (Nat.gcd n d) := by ac_rfl
      _ = n * Nat.div d (Nat.gcd n d) := by rw [h1]
  exact_mod_cast hnat

private theorem nratToR_normPos {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    nratToR (NRat.normPos n d) = (n : ℝ) / (d : ℝ) := by
  unfold NRat.normPos
  dsimp only
  cases Nat.ble (Nat.gcd n d) 1
  · exact nratDivGcd_eq hn hd
  · rfl

private theorem nratToR_normNeg {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    nratToR (NRat.normNeg n d) = -((n : ℝ) / (d : ℝ)) := by
  unfold NRat.normNeg
  dsimp only
  cases Nat.ble (Nat.gcd n d) 1
  · simp only [nratToR, neg_div]
    rw [nratDivGcd_eq hn hd]
  · simp [nratToR, neg_div]

private theorem nratWf_ofQR (q : QR) : nratWf (NRat.ofQR q) := by
  unfold NRat.ofQR
  cases q.n with
  | ofNat k =>
    cases k with
    | zero => trivial
    | succ m => exact nratWf_normPos (Nat.succ_pos m) (Nat.succ_pos q.d)
  | negSucc m => exact nratWf_normNeg (Nat.succ_pos m) (Nat.succ_pos q.d)

private theorem nratToR_ofQR (q : QR) : nratToR (NRat.ofQR q) = (qrVal q : ℝ) := by
  rw [qrVal_eq_div]
  unfold NRat.ofQR
  cases hq : q.n with
  | ofNat k =>
    cases k with
    | zero => simp [nratToR]
    | succ m =>
      dsimp only
      rw [nratToR_normPos (Nat.succ_pos m) (Nat.succ_pos q.d)]
      simp [Int.ofNat_eq_natCast]
  | negSucc m =>
    dsimp only
    rw [nratToR_normNeg (Nat.succ_pos m) (Nat.succ_pos q.d)]
    simp [Int.negSucc_eq]; ring

private theorem nratWf_flip {a : NRat} (hw : nratWf a) : nratWf a.flip := by
  cases a <;> exact hw

private theorem nratToR_flip (a : NRat) : nratToR a.flip = -nratToR a := by
  cases a <;> simp [NRat.flip, nratToR, neg_div]

private theorem nratWf_add {a b : NRat} (ha : nratWf a) (hb : nratWf b) :
    nratWf (a.add b) := by
  cases a with
  | zero => simpa [NRat.add] using hb
  | pos na da =>
    cases b with
    | zero => simpa [NRat.add] using ha
    | pos nb db =>
      dsimp only [NRat.add]
      cases Nat.beq da db
      · exact ⟨Nat.add_pos_left (Nat.mul_pos ha.1 hb.2) _, Nat.mul_pos ha.2 hb.2⟩
      · exact ⟨Nat.add_pos_left ha.1 _, ha.2⟩
    | neg nb db =>
      dsimp only [NRat.add]
      cases Nat.beq da db
      · cases h : Nat.ble (na.mul db) (nb.mul da)
        · dsimp only
          have hlt : nb * da < na * db :=
            Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble (na * db) (nb * da) = true := Nat.ble_eq.mpr hc
              change (na * db).ble (nb * da) = false at h
              rw [hb] at h
              cases h)
          exact ⟨Nat.sub_pos_of_lt hlt, Nat.mul_pos ha.2 hb.2⟩
        · dsimp only
          cases hsub : (nb.mul da).sub (na.mul db) with
          | zero => trivial
          | succ m => exact ⟨Nat.succ_pos m, Nat.mul_pos ha.2 hb.2⟩
      · cases h : Nat.ble na nb
        · dsimp only
          have hlt : nb < na :=
            Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble na nb = true := Nat.ble_eq.mpr hc
              rw [hb] at h
              cases h)
          exact ⟨Nat.sub_pos_of_lt hlt, ha.2⟩
        · dsimp only
          cases hsub : nb.sub na with
          | zero => trivial
          | succ m => exact ⟨Nat.succ_pos m, ha.2⟩
  | neg na da =>
    cases b with
    | zero => simpa [NRat.add] using ha
    | neg nb db =>
      dsimp only [NRat.add]
      cases Nat.beq da db
      · exact ⟨Nat.add_pos_left (Nat.mul_pos ha.1 hb.2) _, Nat.mul_pos ha.2 hb.2⟩
      · exact ⟨Nat.add_pos_left ha.1 _, ha.2⟩
    | pos nb db =>
      dsimp only [NRat.add]
      cases Nat.beq da db
      · cases h : Nat.ble (nb.mul da) (na.mul db)
        · dsimp only
          have hlt : na * db < nb * da :=
            Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble (nb * da) (na * db) = true := Nat.ble_eq.mpr hc
              change (nb * da).ble (na * db) = false at h
              rw [hb] at h
              cases h)
          exact ⟨Nat.sub_pos_of_lt hlt, Nat.mul_pos ha.2 hb.2⟩
        · dsimp only
          cases hsub : (na.mul db).sub (nb.mul da) with
          | zero => trivial
          | succ m => exact ⟨Nat.succ_pos m, Nat.mul_pos ha.2 hb.2⟩
      · cases h : Nat.ble nb na
        · dsimp only
          have hlt : na < nb :=
            Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble nb na = true := Nat.ble_eq.mpr hc
              rw [hb] at h
              cases h)
          exact ⟨Nat.sub_pos_of_lt hlt, ha.2⟩
        · dsimp only
          cases hsub : na.sub nb with
          | zero => trivial
          | succ m => exact ⟨Nat.succ_pos m, ha.2⟩

private theorem nratToR_add {a b : NRat} (ha : nratWf a) (hb : nratWf b) :
    nratToR (a.add b) = nratToR a + nratToR b := by
  cases a with
  | zero => simp [NRat.add, nratToR]
  | pos na da =>
    have hda : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha.2)
    cases b with
    | zero => simp [NRat.add, nratToR]
    | pos nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      dsimp only [NRat.add]
      cases heq : Nat.beq da db
      · simp [nratToR]; field_simp [hda, hdb]
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd; simp [nratToR]; ring
    | neg nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      have hmul : ∀ u v : Nat, u.mul v = u * v := fun _ _ => rfl
      have hsub_eq : ∀ u v : Nat, u.sub v = u - v := fun _ _ => rfl
      dsimp only [NRat.add]
      cases heq : Nat.beq da db
      · cases h : Nat.ble (na.mul db) (nb.mul da)
        · dsimp only
          have hlt : nb * da ≤ na * db :=
            (Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble (na * db) (nb * da) = true := Nat.ble_eq.mpr hc
              change (na * db).ble (nb * da) = false at h
              rw [hb] at h
              cases h)).le
          have hsub : ((na * db - nb * da : Nat) : ℝ) = (na : ℝ) * (db : ℝ) - (nb : ℝ) * (da : ℝ) :=
            by
            rw [Nat.cast_sub hlt]; push_cast; ring
          simp only [nratToR, hmul, hsub_eq]; rw [hsub]; push_cast; field_simp [hda, hdb]; ring
        · have hle : na * db ≤ nb * da := Nat.ble_eq.mp h
          cases hsub : (nb.mul da).sub (na.mul db) with
          | zero =>
            dsimp only
            have hpeq : na * db = nb * da := by change nb * da - na * db = 0 at hsub; omega
            have hpeqR : (na : ℝ) * (db : ℝ) = (nb : ℝ) * (da : ℝ) := by exact_mod_cast hpeq
            simp only [nratToR]; field_simp [hda, hdb]; linarith
          | succ m =>
            dsimp only
            have hsubR : ((m + 1 : Nat) : ℝ) = (nb : ℝ) * (da : ℝ) - (na : ℝ) * (db : ℝ) := by
              have hsub' : nb * da - na * db = m + 1 := hsub
              rw [← hsub', Nat.cast_sub hle]; push_cast; ring
            simp only [nratToR, hmul]; rw [hsubR]; push_cast; field_simp [hda, hdb]; ring
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd
        cases h : Nat.ble na nb
        · dsimp only
          have hlt : nb ≤ na :=
            (Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble na nb = true := Nat.ble_eq.mpr hc
              rw [hb] at h
              cases h)).le
          simp only [nratToR, hsub_eq]; rw [Nat.cast_sub hlt]; ring
        · have hle : na ≤ nb := Nat.ble_eq.mp h
          cases hsub : nb.sub na with
          | zero =>
            dsimp only
            have hpeq : na = nb := by change nb - na = 0 at hsub; omega
            subst hpeq; simp [nratToR]; ring
          | succ m =>
            dsimp only
            have hsubR : ((m + 1 : Nat) : ℝ) = (nb : ℝ) - (na : ℝ) := by
              have hsub' : nb - na = m + 1 := hsub
              rw [← hsub', Nat.cast_sub hle]
            simp only [nratToR]; rw [hsubR]; ring
  | neg na da =>
    have hda : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha.2)
    cases b with
    | zero => simp [NRat.add, nratToR]
    | neg nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      dsimp only [NRat.add]
      cases heq : Nat.beq da db
      · simp [nratToR]; field_simp [hda, hdb]; ring
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd; simp [nratToR]; ring
    | pos nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      have hmul : ∀ u v : Nat, u.mul v = u * v := fun _ _ => rfl
      have hsub_eq : ∀ u v : Nat, u.sub v = u - v := fun _ _ => rfl
      dsimp only [NRat.add]
      cases heq : Nat.beq da db
      · cases h : Nat.ble (nb.mul da) (na.mul db)
        · dsimp only
          have hlt : na * db ≤ nb * da :=
            (Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble (nb * da) (na * db) = true := Nat.ble_eq.mpr hc
              change (nb * da).ble (na * db) = false at h
              rw [hb] at h
              cases h)).le
          have hsub : ((nb * da - na * db : Nat) : ℝ) = (nb : ℝ) * (da : ℝ) - (na : ℝ) * (db : ℝ) :=
            by
            rw [Nat.cast_sub hlt]; push_cast; ring
          simp only [nratToR, hmul, hsub_eq]; rw [hsub]; push_cast; field_simp [hda, hdb]; ring
        · have hle : nb * da ≤ na * db := Nat.ble_eq.mp h
          cases hsub : (na.mul db).sub (nb.mul da) with
          | zero =>
            dsimp only
            have hpeq : na * db = nb * da := by change na * db - nb * da = 0 at hsub; omega
            have hpeqR : (na : ℝ) * (db : ℝ) = (nb : ℝ) * (da : ℝ) := by exact_mod_cast hpeq
            simp only [nratToR]; field_simp [hda, hdb]; linarith
          | succ m =>
            dsimp only
            have hsubR : ((m + 1 : Nat) : ℝ) = (na : ℝ) * (db : ℝ) - (nb : ℝ) * (da : ℝ) := by
              have hsub' : na * db - nb * da = m + 1 := hsub
              rw [← hsub', Nat.cast_sub hle]; push_cast; ring
            simp only [nratToR, hmul]; rw [hsubR]; push_cast; field_simp [hda, hdb]; ring
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd
        cases h : Nat.ble nb na
        · dsimp only
          have hlt : na ≤ nb :=
            (Nat.lt_of_not_le (fun hc => by
              have hb : Nat.ble nb na = true := Nat.ble_eq.mpr hc
              rw [hb] at h
              cases h)).le
          simp only [nratToR, hsub_eq]; rw [Nat.cast_sub hlt]; ring
        · have hle : nb ≤ na := Nat.ble_eq.mp h
          cases hsub : na.sub nb with
          | zero =>
            dsimp only
            have hpeq : na = nb := by change na - nb = 0 at hsub; omega
            subst hpeq; simp [nratToR]; ring
          | succ m =>
            dsimp only
            have hsubR : ((m + 1 : Nat) : ℝ) = (na : ℝ) - (nb : ℝ) := by
              have hsub' : na - nb = m + 1 := hsub
              rw [← hsub', Nat.cast_sub hle]
            simp only [nratToR]; rw [hsubR]; ring

private theorem nratWf_sub {a b : NRat} (ha : nratWf a) (hb : nratWf b) :
    nratWf (a.sub b) :=
  nratWf_add ha (nratWf_flip hb)

private theorem nratToR_sub {a b : NRat} (ha : nratWf a) (hb : nratWf b) :
    nratToR (a.sub b) = nratToR a - nratToR b := by
  rw [NRat.sub, nratToR_add ha (nratWf_flip hb), nratToR_flip, sub_eq_add_neg]

private theorem nratWf_mul {a b : NRat} (ha : nratWf a) (hb : nratWf b) :
    nratWf (a.mul b) := by
  cases a <;> cases b <;> first | trivial | exact ⟨Nat.mul_pos ha.1 hb.1, Nat.mul_pos ha.2 hb.2⟩

private theorem nratToR_mul (a b : NRat) : nratToR (a.mul b) = nratToR a * nratToR b := by
  cases a <;> cases b <;> simp [NRat.mul, nratToR] <;> ring

private theorem nratWf_div {a b : NRat} (ha : nratWf a) (hb : nratWf b) :
    nratWf (a.div b) := by
  cases a <;> cases b <;> first | trivial | exact ⟨Nat.mul_pos ha.1 hb.2, Nat.mul_pos ha.2 hb.1⟩

private theorem nratToR_div {a b : NRat} (ha : nratWf a) (hb : nratWf b) (hbne : nratToR b ≠ 0) :
    nratToR (a.div b) = nratToR a / nratToR b := by
  cases b with
  | zero => exact False.elim (hbne (by simp [nratToR]))
  | pos nb db | neg nb db =>
    have hnb : (nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.1)
    have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
    cases a with
    | zero => simp [NRat.div, nratToR]
    | pos na da | neg na da =>
      have hda : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha.2)
      simp [NRat.div, nratToR]; field_simp [hda, hnb, hdb]

private theorem nratLeB_sound {a b : NRat} (ha : nratWf a) (hb : nratWf b)
    (h : a.leB b = true) : nratToR a ≤ nratToR b := by
  cases a with
  | zero =>
    cases b with
    | zero => simp [nratToR]
    | pos nb db =>
      simp only [nratToR]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    | neg _ _ => simp [NRat.leB] at h
  | pos na da =>
    cases b with
    | zero => simp [NRat.leB] at h
    | neg _ _ => simp [NRat.leB] at h
    | pos nb db =>
      have hda : (0 : ℝ) < da := Nat.cast_pos.mpr ha.2
      have hdb : (0 : ℝ) < db := Nat.cast_pos.mpr hb.2
      have hle : na * db ≤ nb * da := Nat.ble_eq.mp (by simpa [NRat.leB] using h)
      have hleR : (na : ℝ) * (db : ℝ) ≤ (nb : ℝ) * (da : ℝ) := by exact_mod_cast hle
      simp only [nratToR]
      exact (div_le_div_iff₀ hda hdb).mpr hleR
  | neg na da =>
    cases b with
    | zero =>
      simp only [nratToR]; rw [neg_div]; exact neg_nonpos.mpr (by positivity)
    | pos nb db =>
      have h1 : nratToR (.neg na da) ≤ 0 := by
        simp only [nratToR]; rw [neg_div]; exact neg_nonpos.mpr (by positivity)
      have h2 : 0 ≤ nratToR (.pos nb db) := by
        simp only [nratToR]; positivity
      exact le_trans h1 h2
    | neg nb db =>
      have hda : (0 : ℝ) < da := Nat.cast_pos.mpr ha.2
      have hdb : (0 : ℝ) < db := Nat.cast_pos.mpr hb.2
      have hle : nb * da ≤ na * db := Nat.ble_eq.mp (by simpa [NRat.leB] using h)
      have hleR : (nb : ℝ) * (da : ℝ) ≤ (na : ℝ) * (db : ℝ) := by exact_mod_cast hle
      simp only [nratToR]
      rw [div_le_div_iff₀ hda hdb]; linarith

private theorem nratEqB_sound {a b : NRat} (ha : nratWf a) (hb : nratWf b)
    (h : a.eqB b = true) : nratToR a = nratToR b := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | pos _ _ | neg _ _ => simp [NRat.eqB, NRat.isZero] at h
  | pos na da =>
    cases b with
    | zero | neg _ _ => simp [NRat.eqB] at h
    | pos nb db =>
      have hda : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha.2)
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      have heq : na * db = nb * da := Nat.eq_of_beq_eq_true (by simpa [NRat.eqB] using h)
      have heqR : (na : ℝ) * (db : ℝ) = (nb : ℝ) * (da : ℝ) := by exact_mod_cast heq
      simp only [nratToR]; rw [div_eq_div_iff hda hdb]; exact heqR
  | neg na da =>
    cases b with
    | zero | pos _ _ => simp [NRat.eqB] at h
    | neg nb db =>
      have hda : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha.2)
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      have heq : na * db = nb * da := Nat.eq_of_beq_eq_true (by simpa [NRat.eqB] using h)
      have heqR : (na : ℝ) * (db : ℝ) = (nb : ℝ) * (da : ℝ) := by exact_mod_cast heq
      simp only [nratToR]; rw [div_eq_div_iff hda hdb]; linarith

private theorem nratNe_of_eqB_false {a b : NRat} (ha : nratWf a) (hb : nratWf b)
    (h : a.eqB b = false) : nratToR a ≠ nratToR b := by
  cases a with
  | zero =>
    cases b with
    | zero => simp [NRat.eqB, NRat.isZero] at h
    | pos nb db =>
      have hnb : (0 : ℝ) < nb := Nat.cast_pos.mpr hb.1
      have hdb : (0 : ℝ) < db := Nat.cast_pos.mpr hb.2
      simp only [nratToR]; exact ne_of_lt (div_pos hnb hdb)
    | neg nb db =>
      have hnb : (0 : ℝ) < nb := Nat.cast_pos.mpr hb.1
      have hdb : (0 : ℝ) < db := Nat.cast_pos.mpr hb.2
      have hpos : 0 < (nb : ℝ) / (db : ℝ) := div_pos hnb hdb
      simp only [nratToR]; rw [neg_div]; linarith
  | pos na da =>
    have hna : (0 : ℝ) < na := Nat.cast_pos.mpr ha.1
    have hda : (0 : ℝ) < da := Nat.cast_pos.mpr ha.2
    cases b with
    | zero => simp only [nratToR]; exact ne_of_gt (div_pos hna hda)
    | neg nb db =>
      have hnb : (0 : ℝ) < nb := Nat.cast_pos.mpr hb.1
      have hdb : (0 : ℝ) < db := Nat.cast_pos.mpr hb.2
      have hpos : 0 < (na : ℝ) / (da : ℝ) := div_pos hna hda
      have hpos2 : 0 < (nb : ℝ) / (db : ℝ) := div_pos hnb hdb
      simp only [nratToR]; rw [neg_div]; linarith
    | pos nb db =>
      have hne : na * db ≠ nb * da := Nat.ne_of_beq_eq_false (by simpa [NRat.eqB] using h)
      have hneR : (na : ℝ) * (db : ℝ) ≠ (nb : ℝ) * (da : ℝ) := by exact_mod_cast hne
      simp only [nratToR]; rw [ne_eq, div_eq_div_iff (ne_of_gt hda) (Nat.cast_ne_zero.mpr (ne_of_gt
        hb.2))]; exact hneR
  | neg na da =>
    have hna : (0 : ℝ) < na := Nat.cast_pos.mpr ha.1
    have hda : (0 : ℝ) < da := Nat.cast_pos.mpr ha.2
    cases b with
    | zero =>
      have hpos : 0 < (na : ℝ) / (da : ℝ) := div_pos hna hda
      simp only [nratToR]; rw [neg_div]; linarith
    | pos nb db =>
      have hnb : (0 : ℝ) < nb := Nat.cast_pos.mpr hb.1
      have hdb : (0 : ℝ) < db := Nat.cast_pos.mpr hb.2
      have hpos1 : 0 < (na : ℝ) / (da : ℝ) := div_pos hna hda
      have hpos2 : 0 < (nb : ℝ) / (db : ℝ) := div_pos hnb hdb
      simp only [nratToR]; rw [neg_div]; linarith
    | neg nb db =>
      have hne : na * db ≠ nb * da := Nat.ne_of_beq_eq_false (by simpa [NRat.eqB] using h)
      have hneR : (na : ℝ) * (db : ℝ) ≠ (nb : ℝ) * (da : ℝ) := by exact_mod_cast hne
      simp only [nratToR]; rw [ne_eq, div_eq_div_iff (ne_of_gt hda) (Nat.cast_ne_zero.mpr (ne_of_gt
        hb.2))]
      intro heq; apply hneR; linarith

private theorem nratIsZero_sound {a : NRat} (h : a.isZero = true) : nratToR a = 0 := by
  cases a <;> simp [NRat.isZero, nratToR] at h ⊢

private theorem nratMixK_wf {s t : NRat} (hs : nratWf s) (ht : nratWf t) (a b : QR) :
    nratWf (mixK s t a b) :=
  nratWf_add (nratWf_mul hs (nratWf_ofQR a)) (nratWf_mul ht (nratWf_ofQR b))

private theorem nratMixK_toR {s t : NRat} (hs : nratWf s) (ht : nratWf t) (a b : QR) :
    nratToR (mixK s t a b) = nratToR s * (qrVal a : ℝ) + nratToR t * (qrVal b : ℝ) := by
  rw [mixK, nratToR_add (nratWf_mul hs (nratWf_ofQR a)) (nratWf_mul ht (nratWf_ofQR b)),
      nratToR_mul, nratToR_mul, nratToR_ofQR, nratToR_ofQR]

private theorem common2Z_sound {a b : NRat} (ha : nratWf a) (hb : nratWf b) :
    let (s0, s1, d) := common2Z a b
    0 < d ∧ szToR s0 / (d : ℝ) = nratToR a ∧ szToR s1 / (d : ℝ) = nratToR b := by
  cases a with
  | zero =>
    simp only [common2Z, szToR, zero_div]
    exact ⟨nratDen_pos hb, rfl, nratNumSZ_div hb⟩
  | pos na da =>
    have hda : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha.2)
    cases b with
    | zero => simp [common2Z, ha.2, szToR, nratToR]
    | pos nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      dsimp only [common2Z]
      cases heq : Nat.beq da db
      · refine ⟨Nat.mul_pos ha.2 hb.2, ?_, ?_⟩ <;> (simp [szToR, nratToR]; field_simp [hda, hdb])
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd; exact ⟨ha.2, by simp [szToR, nratToR], by simp [szToR, nratToR]⟩
    | neg nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      dsimp only [common2Z]
      cases heq : Nat.beq da db
      · refine ⟨Nat.mul_pos ha.2 hb.2, ?_, ?_⟩ <;> (simp [szToR, nratToR]; field_simp [hda, hdb])
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd; exact ⟨ha.2, by simp [szToR, nratToR], by simp [szToR, nratToR]⟩
  | neg na da =>
    have hda : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha.2)
    cases b with
    | zero => simp [common2Z, ha.2, szToR, nratToR]
    | pos nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      dsimp only [common2Z]
      cases heq : Nat.beq da db
      · refine ⟨Nat.mul_pos ha.2 hb.2, ?_, ?_⟩ <;> (simp [szToR, nratToR]; field_simp [hda, hdb])
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd; exact ⟨ha.2, by simp [szToR, nratToR], by simp [szToR, nratToR]⟩
    | neg nb db =>
      have hdb : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb.2)
      dsimp only [common2Z]
      cases heq : Nat.beq da db
      · refine ⟨Nat.mul_pos ha.2 hb.2, ?_, ?_⟩ <;> (simp [szToR, nratToR]; field_simp [hda, hdb])
      · have hdd : da = db := Nat.eq_of_beq_eq_true heq
        subst hdd; exact ⟨ha.2, by simp [szToR, nratToR], by simp [szToR, nratToR]⟩

private theorem common4Z_sound {a0 a1 a2 a3 : NRat}
    (h0 : nratWf a0) (h1 : nratWf a1) (h2 : nratWf a2) (h3 : nratWf a3) :
    let (s0, s1, s2, s3, d) := common4Z a0 a1 a2 a3
    0 < d ∧ szToR s0 / (d : ℝ) = nratToR a0 ∧ szToR s1 / (d : ℝ) = nratToR a1 ∧
      szToR s2 / (d : ℝ) = nratToR a2 ∧ szToR s3 / (d : ℝ) = nratToR a3 := by
  have hs01 := common2Z_sound h0 h1
  have hs23 := common2Z_sound h2 h3
  dsimp only [common4Z]
  rcases h01 : common2Z a0 a1 with ⟨x0, x1, d01⟩
  rcases h23 : common2Z a2 a3 with ⟨x2, x3, d23⟩
  rw [h01] at hs01; rw [h23] at hs23
  dsimp only at hs01 hs23
  obtain ⟨hd01, ha0, ha1⟩ := hs01
  obtain ⟨hd23, ha2, ha3⟩ := hs23
  have hd01R : (d01 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd01)
  have hd23R : (d23 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd23)
  have hmul : ∀ a b : Nat, ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b => Nat.cast_mul
    a b
  cases heq : Nat.beq d01 d23
  · refine ⟨Nat.mul_pos hd01 hd23, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [szToR_mulPosNat, hmul];
       first | rw [← ha0] | rw [← ha1] | rw [← ha2] | rw [← ha3];
       field_simp [hd01R, hd23R])
  · have hdd : d01 = d23 := Nat.eq_of_beq_eq_true heq
    subst hdd; exact ⟨hd01, ha0, ha1, ha2, ha3⟩

private theorem common6Z_sound {a0 a1 a2 a3 a4 a5 : NRat}
    (h0 : nratWf a0) (h1 : nratWf a1) (h2 : nratWf a2)
    (h3 : nratWf a3) (h4 : nratWf a4) (h5 : nratWf a5) :
    let (s0, s1, s2, s3, s4, s5, d) := common6Z a0 a1 a2 a3 a4 a5
    0 < d ∧ szToR s0 / (d : ℝ) = nratToR a0 ∧ szToR s1 / (d : ℝ) = nratToR a1 ∧
      szToR s2 / (d : ℝ) = nratToR a2 ∧ szToR s3 / (d : ℝ) = nratToR a3 ∧
      szToR s4 / (d : ℝ) = nratToR a4 ∧ szToR s5 / (d : ℝ) = nratToR a5 := by
  have hs01 := common2Z_sound h0 h1
  have hs23 := common2Z_sound h2 h3
  have hs45 := common2Z_sound h4 h5
  dsimp only [common6Z]
  rcases h01 : common2Z a0 a1 with ⟨x0, x1, d01⟩
  rcases h23 : common2Z a2 a3 with ⟨x2, x3, d23⟩
  rcases h45 : common2Z a4 a5 with ⟨x4, x5, d45⟩
  rw [h01] at hs01; rw [h23] at hs23; rw [h45] at hs45
  dsimp only at hs01 hs23 hs45
  obtain ⟨hd01, ha0, ha1⟩ := hs01
  obtain ⟨hd23, ha2, ha3⟩ := hs23
  obtain ⟨hd45, ha4, ha5⟩ := hs45
  have hd01R : (d01 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd01)
  have hd23R : (d23 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd23)
  have hd45R : (d45 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd45)
  have hmul : ∀ a b : Nat, ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b => Nat.cast_mul
    a b
  cases heq1 : Nat.beq d01 d23
  · dsimp only
    have hd03 : 0 < d01 * d23 := Nat.mul_pos hd01 hd23
    have hd03R : ((d01 * d23 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd03)
    cases heq2 : Nat.beq (Nat.mul d01 d23) d45
    · dsimp only
      refine ⟨Nat.mul_pos hd03 hd45, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [szToR_mulPosNat, hmul];
         first | rw [← ha0] | rw [← ha1] | rw [← ha2] | rw [← ha3] | rw [← ha4] | rw [← ha5];
         field_simp [hd01R, hd23R, hd45R])
    · dsimp only
      have hdd : d01 * d23 = d45 := Nat.eq_of_beq_eq_true heq2
      subst hdd
      refine ⟨hd03, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [szToR_mulPosNat, hmul];
         first | rw [← ha0] | rw [← ha1] | rw [← ha2] | rw [← ha3] | rw [← ha4] | rw [← ha5];
         push_cast; field_simp [hd01R, hd23R])
  · dsimp only
    have hdd1 : d01 = d23 := Nat.eq_of_beq_eq_true heq1
    subst hdd1
    cases heq2 : Nat.beq d01 d45
    · dsimp only
      refine ⟨Nat.mul_pos hd01 hd45, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [szToR_mulPosNat, hmul];
         first | rw [← ha0] | rw [← ha1] | rw [← ha2] | rw [← ha3] | rw [← ha4] | rw [← ha5];
         field_simp [hd01R, hd45R])
    · dsimp only
      have hdd2 : d01 = d45 := Nat.eq_of_beq_eq_true heq2
      subst hdd2
      exact ⟨hd01, ha0, ha1, ha2, ha3, ha4, ha5⟩

private theorem shiftPoly3Z_eval (a0 a1 a2 a3 r0 r1 : SZ) (Dr : Nat) (t : ℝ) :
    let q := shiftPoly3Z a0 a1 a2 a3 r0 r1 Dr
    let u := szToR r0 + szToR r1 * t
    szToR a0 * (Dr : ℝ) ^ 3 + szToR a1 * (Dr : ℝ) ^ 2 * u +
      szToR a2 * (Dr : ℝ) * u ^ 2 + szToR a3 * u ^ 3 =
      szToR q.1 + szToR q.2.1 * t + szToR q.2.2.1 * t ^ 2 + szToR q.2.2.2 * t ^ 3 := by
  have hmul : ∀ a b : Nat, ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b => Nat.cast_mul
    a b
  simp only [shiftPoly3Z, szToR_add, szToR_mul, szToR_mulPosNat, hmul]
  push_cast; ring

private theorem shiftPoly5Z_eval (a0 a1 a2 a3 a4 a5 r0 r1 : SZ) (Dr : Nat) (t : ℝ) :
    let q := shiftPoly5Z a0 a1 a2 a3 a4 a5 r0 r1 Dr
    let u := szToR r0 + szToR r1 * t
    szToR a0 * (Dr : ℝ) ^ 5 + szToR a1 * (Dr : ℝ) ^ 4 * u +
      szToR a2 * (Dr : ℝ) ^ 3 * u ^ 2 + szToR a3 * (Dr : ℝ) ^ 2 * u ^ 3 +
      szToR a4 * (Dr : ℝ) * u ^ 4 + szToR a5 * u ^ 5 =
      szToR q.1 + szToR q.2.1 * t + szToR q.2.2.1 * t ^ 2 +
        szToR q.2.2.2.1 * t ^ 3 + szToR q.2.2.2.2.1 * t ^ 4 + szToR q.2.2.2.2.2 * t ^ 5 := by
  have hmul : ∀ a b : Nat, ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b => Nat.cast_mul
    a b
  simp only [shiftPoly5Z, szToR_add, szToR_mul, szToR_mulPosNat, hmul]
  push_cast; ring

private theorem p2b3Z_eval (c0 c1 c2 c3 : SZ) (t : ℝ) :
    let b := p2b3Z c0 c1 c2 c3
    3 * (szToR c0 + szToR c1 * t + szToR c2 * t ^ 2 + szToR c3 * t ^ 3) =
      evalBern3R (szToR b.1) (szToR b.2.1) (szToR b.2.2.1) (szToR b.2.2.2) t := by
  simp only [p2b3Z, evalBern3R, szToR_add, szToR_mulPosNat]
  push_cast; ring

private theorem p2b5Z_eval (c0 c1 c2 c3 c4 c5 : SZ) (t : ℝ) :
    let b := p2b5Z c0 c1 c2 c3 c4 c5
    10 * (szToR c0 + szToR c1 * t + szToR c2 * t ^ 2 +
        szToR c3 * t ^ 3 + szToR c4 * t ^ 4 + szToR c5 * t ^ 5) =
      evalBern5R (szToR b.1) (szToR b.2.1) (szToR b.2.2.1)
        (szToR b.2.2.2.1) (szToR b.2.2.2.2.1) (szToR b.2.2.2.2.2) t := by
  simp only [p2b5Z, evalBern5R, szToR_add, szToR_mulPosNat]
  push_cast; ring

private theorem allPosP2B3Z_pos {c0 c1 c2 c3 : SZ} (h : allPosP2B3Z c0 c1 c2 c3 = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < szToR c0 + szToR c1 * t + szToR c2 * t ^ 2 + szToR c3 * t ^ 3 := by
  simp only [allPosP2B3Z, Bool.and_eq_true] at h
  have hp0 := sz_posB_sound h.1.1.1
  have hp1 := sz_posB_sound h.1.1.2
  have hp2 := sz_posB_sound h.1.2
  have hp3 := sz_posB_sound h.2
  simp only [szToR_add, szToR_mulPosNat, Nat.cast_ofNat] at hp1 hp2 hp3
  have hb := evalBern3R_pos (by linarith : 0 < 3 * szToR c0) hp1 hp2 (by linarith : 0 < 3 * (szToR
    c0 + (szToR c1 + (szToR c2 + szToR c3)))) ht0 ht1
  have heq : 3 * (szToR c0 + szToR c1 * t + szToR c2 * t ^ 2 + szToR c3 * t ^ 3) =
      evalBern3R (3 * szToR c0) (3 * szToR c0 + szToR c1) (3 * szToR c0 + (2 * szToR c1 + szToR c2))
        (3 * (szToR c0 + (szToR c1 + (szToR c2 + szToR c3)))) t := by
    unfold evalBern3R; ring
  linarith

private theorem allPosP2B5Z_pos {c0 c1 c2 c3 c4 c5 : SZ} (h : allPosP2B5Z c0 c1 c2 c3 c4 c5 = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < szToR c0 + szToR c1 * t + szToR c2 * t ^ 2 +
        szToR c3 * t ^ 3 + szToR c4 * t ^ 4 + szToR c5 * t ^ 5 := by
  simp only [allPosP2B5Z, Bool.and_eq_true] at h
  have hp0 := sz_posB_sound h.1.1.1.1.1
  have hp1 := sz_posB_sound h.1.1.1.1.2
  have hp2 := sz_posB_sound h.1.1.1.2
  have hp3 := sz_posB_sound h.1.1.2
  have hp4 := sz_posB_sound h.1.2
  have hp5 := sz_posB_sound h.2
  simp only [szToR_add, szToR_mulPosNat, Nat.cast_ofNat] at hp1 hp2 hp3 hp4 hp5
  have hb := evalBern5R_pos (by linarith : 0 < 10 * szToR c0) (by linarith : 0 < 2 * (5 * szToR c0 +
    szToR c1))
    hp2 hp3 (by linarith : 0 < 2 * (5 * szToR c0 + (4 * szToR c1 + (3 * szToR c2 + (2 * szToR c3 +
      szToR c4)))))
    (by linarith : 0 < 10 * (szToR c0 + (szToR c1 + (szToR c2 + (szToR c3 + (szToR c4 + szToR
      c5)))))) ht0 ht1
  have heq : 10 * (szToR c0 + szToR c1 * t + szToR c2 * t ^ 2 +
      szToR c3 * t ^ 3 + szToR c4 * t ^ 4 + szToR c5 * t ^ 5) =
      evalBern5R (10 * szToR c0) (2 * (5 * szToR c0 + szToR c1))
        (10 * szToR c0 + (4 * szToR c1 + szToR c2))
        (10 * szToR c0 + (6 * szToR c1 + (3 * szToR c2 + szToR c3)))
        (2 * (5 * szToR c0 + (4 * szToR c1 + (3 * szToR c2 + (2 * szToR c3 + szToR c4)))))
        (10 * (szToR c0 + (szToR c1 + (szToR c2 + (szToR c3 + (szToR c4 + szToR c5)))))) t := by
    unfold evalBern5R; ring
  linarith

private theorem wSumK_wf (k : Fin 7) : nratWf (wSumK k) := by
  fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wSumK_toR (k : Fin 7) :
    nratToR (wSumK k) =
      let w := cornerWingsQR k
      (qrVal w.1 : ℝ) + (qrVal w.2.1 : ℝ) + (qrVal w.2.2.1 : ℝ) + (qrVal w.2.2.2 : ℝ) := by
  fin_cases k <;>
    (simp only [wSumK, cornerWingsQR, wHiQR, wLoQR, nratToR, qrVal_eq_div]; norm_num)

private theorem evalPoly2D_mix_eq
    (s t y1 y4 m1 m4 rA rBb wsum rC : ℝ) (pLo pHi : Poly2D)
    (hm1 : (qrVal pLo.m1 : ℝ) = m1) (hm1' : (qrVal pHi.m1 : ℝ) = m1)
    (hm4 : (qrVal pLo.m4 : ℝ) = m4) (hm4' : (qrVal pHi.m4 : ℝ) = m4) :
    (s * (qrVal pLo.c00 : ℝ) + t * (qrVal pHi.c00 : ℝ) + rA * m1 + rBb * wsum + rC) +
      (s * (qrVal pLo.c10 : ℝ) + t * (qrVal pHi.c10 : ℝ) + rA) * (y1 - m1) +
      (s * (qrVal pLo.c01 : ℝ) + t * (qrVal pHi.c01 : ℝ)) * (y4 - m4) +
      (s * (qrVal pLo.c20 : ℝ) + t * (qrVal pHi.c20 : ℝ)) * (y1 - m1) ^ 2 +
      (s * (qrVal pLo.c11 : ℝ) + t * (qrVal pHi.c11 : ℝ)) * ((y1 - m1) * (y4 - m4)) +
      (s * (qrVal pLo.c02 : ℝ) + t * (qrVal pHi.c02 : ℝ)) * (y4 - m4) ^ 2 +
      (s * (qrVal pLo.c30 : ℝ) + t * (qrVal pHi.c30 : ℝ)) * (y1 - m1) ^ 3 +
      (s * (qrVal pLo.c21 : ℝ) + t * (qrVal pHi.c21 : ℝ)) * ((y1 - m1) ^ 2 * (y4 - m4)) +
      (s * (qrVal pLo.c12 : ℝ) + t * (qrVal pHi.c12 : ℝ)) * ((y1 - m1) * (y4 - m4) ^ 2) +
      (s * (qrVal pLo.c03 : ℝ) + t * (qrVal pHi.c03 : ℝ)) * (y4 - m4) ^ 3 +
      (s * (qrVal pLo.c40 : ℝ) + t * (qrVal pHi.c40 : ℝ)) * (y1 - m1) ^ 4 +
      (s * (qrVal pLo.c31 : ℝ) + t * (qrVal pHi.c31 : ℝ)) * ((y1 - m1) ^ 3 * (y4 - m4)) +
      (s * (qrVal pLo.c22 : ℝ) + t * (qrVal pHi.c22 : ℝ)) * ((y1 - m1) ^ 2 * (y4 - m4) ^ 2) +
      (s * (qrVal pLo.c13 : ℝ) + t * (qrVal pHi.c13 : ℝ)) * ((y1 - m1) * (y4 - m4) ^ 3) +
      (s * (qrVal pLo.c04 : ℝ) + t * (qrVal pHi.c04 : ℝ)) * (y4 - m4) ^ 4 +
      (s * (qrVal pLo.c50 : ℝ) + t * (qrVal pHi.c50 : ℝ)) * (y1 - m1) ^ 5 +
      (s * (qrVal pLo.c41 : ℝ) + t * (qrVal pHi.c41 : ℝ)) * ((y1 - m1) ^ 4 * (y4 - m4)) +
      (s * (qrVal pLo.c32 : ℝ) + t * (qrVal pHi.c32 : ℝ)) * ((y1 - m1) ^ 3 * (y4 - m4) ^ 2) +
      (s * (qrVal pLo.c23 : ℝ) + t * (qrVal pHi.c23 : ℝ)) * ((y1 - m1) ^ 2 * (y4 - m4) ^ 3) +
      (s * (qrVal pLo.c14 : ℝ) + t * (qrVal pHi.c14 : ℝ)) * ((y1 - m1) * (y4 - m4) ^ 4) +
      (s * (qrVal pLo.c05 : ℝ) + t * (qrVal pHi.c05 : ℝ)) * (y4 - m4) ^ 5 =
    s * evalPoly2D pLo y1 y4 + t * evalPoly2D pHi y1 y4 + rA * y1 + rBb * wsum + rC := by
  unfold evalPoly2D; rw [hm1, hm1', hm4, hm4']; ring

private theorem evalPoly2D_mix_bump_eq
    (s t y1 y4 m1 m4 rA rBb wsum rC : ℝ) (pLo pHi : Poly2D)
    (hm1 : (qrVal pLo.m1 : ℝ) = m1) (hm1' : (qrVal pHi.m1 : ℝ) = m1)
    (hm4 : (qrVal pLo.m4 : ℝ) = m4) (hm4' : (qrVal pHi.m4 : ℝ) = m4) :
    ((s * (qrVal pLo.c00 : ℝ) + t * (qrVal pHi.c00 : ℝ) + rA * m1 + rBb * wsum + rC) +
        125000 / 106929 * ((m4 / 2 - 63 / 50) ^ 2 - (m1 / 2 - 63 / 50) ^ 2)) +
      ((s * (qrVal pLo.c10 : ℝ) + t * (qrVal pHi.c10 : ℝ) + rA) - 125000 / 106929 * (m1 / 2 - 63 /
        50)) * (y1 - m1) +
      ((s * (qrVal pLo.c01 : ℝ) + t * (qrVal pHi.c01 : ℝ)) + 125000 / 106929 * (m4 / 2 - 63 / 50)) *
        (y4 - m4) +
      ((s * (qrVal pLo.c20 : ℝ) + t * (qrVal pHi.c20 : ℝ)) - 31250 / 106929) * (y1 - m1) ^ 2 +
      (s * (qrVal pLo.c11 : ℝ) + t * (qrVal pHi.c11 : ℝ)) * ((y1 - m1) * (y4 - m4)) +
      ((s * (qrVal pLo.c02 : ℝ) + t * (qrVal pHi.c02 : ℝ)) + 31250 / 106929) * (y4 - m4) ^ 2 +
      (s * (qrVal pLo.c30 : ℝ) + t * (qrVal pHi.c30 : ℝ)) * (y1 - m1) ^ 3 +
      (s * (qrVal pLo.c21 : ℝ) + t * (qrVal pHi.c21 : ℝ)) * ((y1 - m1) ^ 2 * (y4 - m4)) +
      (s * (qrVal pLo.c12 : ℝ) + t * (qrVal pHi.c12 : ℝ)) * ((y1 - m1) * (y4 - m4) ^ 2) +
      (s * (qrVal pLo.c03 : ℝ) + t * (qrVal pHi.c03 : ℝ)) * (y4 - m4) ^ 3 +
      (s * (qrVal pLo.c40 : ℝ) + t * (qrVal pHi.c40 : ℝ)) * (y1 - m1) ^ 4 +
      (s * (qrVal pLo.c31 : ℝ) + t * (qrVal pHi.c31 : ℝ)) * ((y1 - m1) ^ 3 * (y4 - m4)) +
      (s * (qrVal pLo.c22 : ℝ) + t * (qrVal pHi.c22 : ℝ)) * ((y1 - m1) ^ 2 * (y4 - m4) ^ 2) +
      (s * (qrVal pLo.c13 : ℝ) + t * (qrVal pHi.c13 : ℝ)) * ((y1 - m1) * (y4 - m4) ^ 3) +
      (s * (qrVal pLo.c04 : ℝ) + t * (qrVal pHi.c04 : ℝ)) * (y4 - m4) ^ 4 +
      (s * (qrVal pLo.c50 : ℝ) + t * (qrVal pHi.c50 : ℝ)) * (y1 - m1) ^ 5 +
      (s * (qrVal pLo.c41 : ℝ) + t * (qrVal pHi.c41 : ℝ)) * ((y1 - m1) ^ 4 * (y4 - m4)) +
      (s * (qrVal pLo.c32 : ℝ) + t * (qrVal pHi.c32 : ℝ)) * ((y1 - m1) ^ 3 * (y4 - m4) ^ 2) +
      (s * (qrVal pLo.c23 : ℝ) + t * (qrVal pHi.c23 : ℝ)) * ((y1 - m1) ^ 2 * (y4 - m4) ^ 3) +
      (s * (qrVal pLo.c14 : ℝ) + t * (qrVal pHi.c14 : ℝ)) * ((y1 - m1) * (y4 - m4) ^ 4) +
      (s * (qrVal pLo.c05 : ℝ) + t * (qrVal pHi.c05 : ℝ)) * (y4 - m4) ^ 5 =
    s * evalPoly2D pLo y1 y4 + t * evalPoly2D pHi y1 y4 +
      125000 / 106929 * ((y4 / 2 - 63 / 50) ^ 2 - (y1 / 2 - 63 / 50) ^ 2) + rA * y1 + rBb * wsum +
        rC := by
  unfold evalPoly2D; rw [hm1, hm1', hm4, hm4']; ring

private theorem poly5_scale_eq
    (c00 c01 c02 c03 c04 c05 c10 c11 c12 c13 c14 c20 c21 c22 c23 c30 c31 c32 c40 c41 c50
     d0 d1r d2r d3r d4r d5r d1 d4 u1 u4 : ℝ) :
    10 * d0 * d1r * d2r * d3r * d4r * d5r * d1 ^ 5 * d4 ^ 5 *
      (c00 + c10 * u1 + c01 * u4 + c20 * u1 ^ 2 + c11 * (u1 * u4) + c02 * u4 ^ 2 +
        c30 * u1 ^ 3 + c21 * (u1 ^ 2 * u4) + c12 * (u1 * u4 ^ 2) + c03 * u4 ^ 3 +
        c40 * u1 ^ 4 + c31 * (u1 ^ 3 * u4) + c22 * (u1 ^ 2 * u4 ^ 2) + c13 * (u1 * u4 ^ 3) + c04 *
          u4 ^ 4 +
        c50 * u1 ^ 5 + c41 * (u1 ^ 4 * u4) + c32 * (u1 ^ 3 * u4 ^ 2) + c23 * (u1 ^ 2 * u4 ^ 3) +
        c14 * (u1 * u4 ^ 4) + c05 * u4 ^ 5) =
    d1r * (d2r * d3r) * (d4r * d5r) * d1 ^ 5 *
        (10 * (d0 * d4 ^ 5 * (c00 + c01 * u4 + c02 * u4 ^ 2 + c03 * u4 ^ 3 + c04 * u4 ^ 4 + c05 * u4
          ^ 5))) +
      d0 * (d2r * d3r) * (d4r * d5r) * d1 ^ 4 *
        (10 * (d1r * d4 ^ 5 * (c10 + c11 * u4 + c12 * u4 ^ 2 + c13 * u4 ^ 3 + c14 * u4 ^ 4))) * (d1
          * u1) +
      d0 * d1r * d3r * (d4r * d5r) * d1 ^ 3 *
        (10 * (d2r * d4 ^ 5 * (c20 + c21 * u4 + c22 * u4 ^ 2 + c23 * u4 ^ 3))) * (d1 * u1) ^ 2 +
      d0 * d1r * d2r * (d4r * d5r) * d1 ^ 2 *
        (10 * (d3r * d4 ^ 5 * (c30 + c31 * u4 + c32 * u4 ^ 2))) * (d1 * u1) ^ 3 +
      d0 * d1r * (d2r * d3r) * d5r * d1 *
        (10 * (d4r * d4 ^ 5 * (c40 + c41 * u4))) * (d1 * u1) ^ 4 +
      d0 * d1r * (d2r * d3r) * d4r *
        (10 * (d5r * d4 ^ 5 * c50)) * (d1 * u1) ^ 5 := by
  ring

private theorem poly3_scale_eq
    (c00 c01 c02 c03 c10 c11 c12 c20 c21 c30 d0 d1r d2r d3r d1 d4 u1 u4 : ℝ) :
    3 * d0 * d1r * d2r * d3r * d1 ^ 3 * d4 ^ 3 *
      (c00 + c10 * u1 + c01 * u4 + c20 * u1 ^ 2 + c11 * (u1 * u4) + c02 * u4 ^ 2 +
        c30 * u1 ^ 3 + c21 * (u1 ^ 2 * u4) + c12 * (u1 * u4 ^ 2) + c03 * u4 ^ 3) =
    d1r * (d2r * d3r) * d1 ^ 3 *
        (3 * (d0 * d4 ^ 3 * (c00 + c01 * u4 + c02 * u4 ^ 2 + c03 * u4 ^ 3))) +
      d0 * (d2r * d3r) * d1 ^ 2 *
        (3 * (d1r * d4 ^ 3 * (c10 + c11 * u4 + c12 * u4 ^ 2))) * (d1 * u1) +
      d0 * d1r * d3r * d1 *
        (3 * (d2r * d4 ^ 3 * (c20 + c21 * u4))) * (d1 * u1) ^ 2 +
      d0 * d1r * d2r *
        (3 * (d3r * d4 ^ 3 * c30)) * (d1 * u1) ^ 3 := by
  ring

private theorem row5_scale_eq (a0 a1 a2 a3 a4 a5 c0 c1 c2 c3 c4 c5 d0 d4 r0 r1 t u : ℝ)
    (hd0 : d0 ≠ 0) (hd4 : d4 ≠ 0)
    (ha0 : a0 / d0 = c0) (ha1 : a1 / d0 = c1) (ha2 : a2 / d0 = c2)
    (ha3 : a3 / d0 = c3) (ha4 : a4 / d0 = c4) (ha5 : a5 / d0 = c5)
    (hu : u = (r0 + r1 * t) / d4) :
    a0 * d4 ^ 5 + a1 * d4 ^ 4 * (r0 + r1 * t) + a2 * d4 ^ 3 * (r0 + r1 * t) ^ 2 +
      a3 * d4 ^ 2 * (r0 + r1 * t) ^ 3 + a4 * d4 * (r0 + r1 * t) ^ 4 + a5 * (r0 + r1 * t) ^ 5 =
      d0 * d4 ^ 5 * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5) := by
  rw [← ha0, ← ha1, ← ha2, ← ha3, ← ha4, ← ha5, hu]; field_simp

private theorem row3_scale_eq (a0 a1 a2 a3 c0 c1 c2 c3 d0 d4 r0 r1 t u : ℝ)
    (hd0 : d0 ≠ 0) (hd4 : d4 ≠ 0)
    (ha0 : a0 / d0 = c0) (ha1 : a1 / d0 = c1) (ha2 : a2 / d0 = c2) (ha3 : a3 / d0 = c3)
    (hu : u = (r0 + r1 * t) / d4) :
    a0 * d4 ^ 3 + a1 * d4 ^ 2 * (r0 + r1 * t) + a2 * d4 * (r0 + r1 * t) ^ 2 + a3 * (r0 + r1 * t) ^ 3
      =
      d0 * d4 ^ 3 * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) := by
  rw [← ha0, ← ha1, ← ha2, ← ha3, hu]; field_simp

private theorem lin_scale_eq (r0 r1 d t u : ℝ) (hd : d ≠ 0) (hu : u = (r0 + r1 * t) / d) :
    r0 + r1 * t = d * u := by
  rw [hu]; field_simp

private theorem swap5_eval (x00 x01 x02 x03 x04 x05 x10 x11 x12 x13 x14 x15
    x20 x21 x22 x23 x24 x25 x30 x31 x32 x33 x34 x35
    x40 x41 x42 x43 x44 x45 x50 x51 x52 x53 x54 x55
    K0 K1 K2 K3 K4 K5 D1 D2 D3 D4 D5 U t4 : ℝ) :
    evalBern5R
      (K0 * x00 * D5 + K1 * x10 * D4 * U + K2 * x20 * D3 * U^2 + K3 * x30 * D2 * U^3 + K4 * x40 * D1
        * U^4 + K5 * x50 * U^5)
      (K0 * x01 * D5 + K1 * x11 * D4 * U + K2 * x21 * D3 * U^2 + K3 * x31 * D2 * U^3 + K4 * x41 * D1
        * U^4 + K5 * x51 * U^5)
      (K0 * x02 * D5 + K1 * x12 * D4 * U + K2 * x22 * D3 * U^2 + K3 * x32 * D2 * U^3 + K4 * x42 * D1
        * U^4 + K5 * x52 * U^5)
      (K0 * x03 * D5 + K1 * x13 * D4 * U + K2 * x23 * D3 * U^2 + K3 * x33 * D2 * U^3 + K4 * x43 * D1
        * U^4 + K5 * x53 * U^5)
      (K0 * x04 * D5 + K1 * x14 * D4 * U + K2 * x24 * D3 * U^2 + K3 * x34 * D2 * U^3 + K4 * x44 * D1
        * U^4 + K5 * x54 * U^5)
      (K0 * x05 * D5 + K1 * x15 * D4 * U + K2 * x25 * D3 * U^2 + K3 * x35 * D2 * U^3 + K4 * x45 * D1
        * U^4 + K5 * x55 * U^5) t4 =
    K0 * D5 * evalBern5R x00 x01 x02 x03 x04 x05 t4 +
    K1 * D4 * evalBern5R x10 x11 x12 x13 x14 x15 t4 * U +
    K2 * D3 * evalBern5R x20 x21 x22 x23 x24 x25 t4 * U^2 +
    K3 * D2 * evalBern5R x30 x31 x32 x33 x34 x35 t4 * U^3 +
    K4 * D1 * evalBern5R x40 x41 x42 x43 x44 x45 t4 * U^4 +
    K5 * evalBern5R x50 x51 x52 x53 x54 x55 t4 * U^5 := by
  unfold evalBern5R; ring

private theorem swap3_eval (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33
    K0 K1 K2 K3 D1 D2 D3 U t4 : ℝ) :
    evalBern3R
      (K0 * x00 * D3 + K1 * x10 * D2 * U + K2 * x20 * D1 * U^2 + K3 * x30 * U^3)
      (K0 * x01 * D3 + K1 * x11 * D2 * U + K2 * x21 * D1 * U^2 + K3 * x31 * U^3)
      (K0 * x02 * D3 + K1 * x12 * D2 * U + K2 * x22 * D1 * U^2 + K3 * x32 * U^3)
      (K0 * x03 * D3 + K1 * x13 * D2 * U + K2 * x23 * D1 * U^2 + K3 * x33 * U^3) t4 =
    K0 * D3 * evalBern3R x00 x01 x02 x03 t4 +
    K1 * D2 * evalBern3R x10 x11 x12 x13 t4 * U +
    K2 * D1 * evalBern3R x20 x21 x22 x23 t4 * U^2 +
    K3 * evalBern3R x30 x31 x32 x33 t4 * U^3 := by
  unfold evalBern3R; ring

private def polyNRatWf (P : PolyNRat) : Prop :=
  nratWf P.c00 ∧ nratWf P.c10 ∧ nratWf P.c01 ∧ nratWf P.c20 ∧ nratWf P.c11 ∧ nratWf P.c02 ∧
  nratWf P.c30 ∧ nratWf P.c21 ∧ nratWf P.c12 ∧ nratWf P.c03 ∧
  nratWf P.c40 ∧ nratWf P.c31 ∧ nratWf P.c22 ∧ nratWf P.c13 ∧ nratWf P.c04 ∧
  nratWf P.c50 ∧ nratWf P.c41 ∧ nratWf P.c32 ∧ nratWf P.c23 ∧ nratWf P.c14 ∧ nratWf P.c05

private theorem mkCornerPoly_wf {s t : NRat} (hs : nratWf s) (ht : nratWf t)
    (pLo pHi : Poly2D) (hasBump : Bool) {rA rBb wsum rC : NRat}
    (hrA : nratWf rA) (hrBb : nratWf rBb) (hwsum : nratWf wsum) (hrC : nratWf rC) :
    polyNRatWf (mkCornerPoly s t pLo pHi hasBump rA rBb wsum rC) := by
  have hm1w : nratWf (NRat.ofQR pLo.m1) := nratWf_ofQR pLo.m1
  have hm4w : nratWf (NRat.ofQR pLo.m4) := nratWf_ofQR pLo.m4
  have hhalfw : nratWf (.pos 1 2) := ⟨by decide, by decide⟩
  have hh0w : nratWf (.pos 63 50) := ⟨by decide, by decide⟩
  have hkbw : nratWf (.pos 125000 106929) := ⟨by decide, by decide⟩
  have hd20w : nratWf (.neg 31250 106929) := ⟨by decide, by decide⟩
  have hd02w : nratWf (.pos 31250 106929) := ⟨by decide, by decide⟩
  have hc00bw : nratWf (NRat.add (mixK s t pLo.c00 pHi.c00)
      (NRat.add (NRat.mul rA (NRat.ofQR pLo.m1)) (NRat.add (NRat.mul rBb wsum) rC))) :=
    nratWf_add (nratMixK_wf hs ht pLo.c00 pHi.c00)
      (nratWf_add (nratWf_mul hrA hm1w) (nratWf_add (nratWf_mul hrBb hwsum) hrC))
  have hc10bw : nratWf (NRat.add (mixK s t pLo.c10 pHi.c10) rA) :=
    nratWf_add (nratMixK_wf hs ht pLo.c10 pHi.c10) hrA
  cases hasBump <;> simp only [mkCornerPoly, polyNRatWf]
  · refine ⟨hc00bw, hc10bw, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _⟩
  · have ha1bw := nratWf_sub (nratWf_mul hm1w hhalfw) hh0w
    have ha4bw := nratWf_sub (nratWf_mul hm4w hhalfw) hh0w
    refine ⟨nratWf_add hc00bw (nratWf_mul hkbw (nratWf_sub (nratWf_mul ha4bw ha4bw) (nratWf_mul
      ha1bw ha1bw))),
      nratWf_add hc10bw (nratWf_mul hkbw (nratWf_flip ha1bw)),
      nratWf_add (nratMixK_wf hs ht _ _) (nratWf_mul hkbw ha4bw),
      nratWf_add (nratMixK_wf hs ht _ _) hd20w, nratMixK_wf hs ht _ _,
      nratWf_add (nratMixK_wf hs ht _ _) hd02w, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _,
      nratMixK_wf hs ht _ _, nratMixK_wf hs ht _ _⟩

private theorem mkCornerPoly_eval {s t : NRat} (hs : nratWf s) (ht : nratWf t)
    (pLo pHi : Poly2D) (hm1R : (qrVal pLo.m1 : ℝ) = (qrVal pHi.m1 : ℝ))
    (hm4R : (qrVal pLo.m4 : ℝ) = (qrVal pHi.m4 : ℝ))
    (hasBump : Bool) {rA rBb wsum rC : NRat}
    (hrA : nratWf rA) (hrBb : nratWf rBb) (hwsum : nratWf wsum) (hrC : nratWf rC) (y1 y4 : ℝ) :
    let P := mkCornerPoly s t pLo pHi hasBump rA rBb wsum rC
    let u1 := y1 - (qrVal pLo.m1 : ℝ)
    let u4 := y4 - (qrVal pLo.m4 : ℝ)
    nratToR P.c00 + nratToR P.c10 * u1 + nratToR P.c01 * u4 +
      nratToR P.c20 * u1 ^ 2 + nratToR P.c11 * (u1 * u4) + nratToR P.c02 * u4 ^ 2 +
      nratToR P.c30 * u1 ^ 3 + nratToR P.c21 * (u1 ^ 2 * u4) + nratToR P.c12 * (u1 * u4 ^ 2) +
      nratToR P.c03 * u4 ^ 3 + nratToR P.c40 * u1 ^ 4 + nratToR P.c31 * (u1 ^ 3 * u4) +
      nratToR P.c22 * (u1 ^ 2 * u4 ^ 2) + nratToR P.c13 * (u1 * u4 ^ 3) + nratToR P.c04 * u4 ^ 4 +
      nratToR P.c50 * u1 ^ 5 + nratToR P.c41 * (u1 ^ 4 * u4) + nratToR P.c32 * (u1 ^ 3 * u4 ^ 2) +
      nratToR P.c23 * (u1 ^ 2 * u4 ^ 3) + nratToR P.c14 * (u1 * u4 ^ 4) + nratToR P.c05 * u4 ^ 5 =
    nratToR s * evalPoly2D pLo y1 y4 + nratToR t * evalPoly2D pHi y1 y4
      + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
      + nratToR rA * y1 + nratToR rBb * nratToR wsum + nratToR rC := by
  have hm1w := nratWf_ofQR pLo.m1
  have hm4w := nratWf_ofQR pLo.m4
  have hm1_eq : nratToR (NRat.ofQR pLo.m1) = (qrVal pLo.m1 : ℝ) := nratToR_ofQR _
  have hm4_eq : nratToR (NRat.ofQR pLo.m4) = (qrVal pLo.m4 : ℝ) := nratToR_ofQR _
  have hhalfw : nratWf (.pos 1 2) := ⟨by decide, by decide⟩
  have hh0w : nratWf (.pos 63 50) := ⟨by decide, by decide⟩
  have hkbw : nratWf (.pos 125000 106929) := ⟨by decide, by decide⟩
  have hd20w : nratWf (.neg 31250 106929) := ⟨by decide, by decide⟩
  have hd02w : nratWf (.pos 31250 106929) := ⟨by decide, by decide⟩
  have hc00bw : nratWf (NRat.add (mixK s t pLo.c00 pHi.c00)
      (NRat.add (NRat.mul rA (NRat.ofQR pLo.m1)) (NRat.add (NRat.mul rBb wsum) rC))) :=
    nratWf_add (nratMixK_wf hs ht _ _) (nratWf_add (nratWf_mul hrA hm1w) (nratWf_add (nratWf_mul
      hrBb hwsum) hrC))
  have hc10bw : nratWf (NRat.add (mixK s t pLo.c10 pHi.c10) rA) :=
    nratWf_add (nratMixK_wf hs ht _ _) hrA
  have hc00b_eq : nratToR (NRat.add (mixK s t pLo.c00 pHi.c00)
      (NRat.add (NRat.mul rA (NRat.ofQR pLo.m1)) (NRat.add (NRat.mul rBb wsum) rC))) =
      nratToR s * (qrVal pLo.c00 : ℝ) + nratToR t * (qrVal pHi.c00 : ℝ) +
        nratToR rA * (qrVal pLo.m1 : ℝ) + nratToR rBb * nratToR wsum + nratToR rC := by
    rw [nratToR_add (nratMixK_wf hs ht _ _) (nratWf_add (nratWf_mul hrA hm1w) (nratWf_add
      (nratWf_mul hrBb hwsum) hrC)),
        nratToR_add (nratWf_mul hrA hm1w) (nratWf_add (nratWf_mul hrBb hwsum) hrC),
        nratToR_add (nratWf_mul hrBb hwsum) hrC,
        nratMixK_toR hs ht, nratToR_mul, nratToR_mul, hm1_eq]; ring
  have hc10b_eq : nratToR (NRat.add (mixK s t pLo.c10 pHi.c10) rA) =
      nratToR s * (qrVal pLo.c10 : ℝ) + nratToR t * (qrVal pHi.c10 : ℝ) + nratToR rA := by
    rw [nratToR_add (nratMixK_wf hs ht _ _) hrA, nratMixK_toR hs ht]
  cases hasBump <;> simp only [mkCornerPoly, Bool.false_eq_true, ↓reduceIte, add_zero]
  · rw [hc00b_eq, hc10b_eq]
    simp only [nratMixK_toR hs ht]
    exact evalPoly2D_mix_eq _ _ y1 y4 _ _ _ _ _ _ pLo pHi rfl hm1R.symm rfl hm4R.symm
  · have ha1bw := nratWf_sub (nratWf_mul hm1w hhalfw) hh0w
    have ha4bw := nratWf_sub (nratWf_mul hm4w hhalfw) hh0w
    rw [nratToR_add hc00bw (nratWf_mul hkbw (nratWf_sub (nratWf_mul ha4bw ha4bw) (nratWf_mul ha1bw
      ha1bw))),
        nratToR_add hc10bw (nratWf_mul hkbw (nratWf_flip ha1bw)),
        nratToR_add (nratMixK_wf hs ht _ _) (nratWf_mul hkbw ha4bw),
        nratToR_add (nratMixK_wf hs ht _ _) hd20w,
        nratToR_add (nratMixK_wf hs ht _ _) hd02w,
        nratToR_mul, nratToR_mul, nratToR_mul, nratToR_flip,
        nratToR_sub (nratWf_mul ha4bw ha4bw) (nratWf_mul ha1bw ha1bw),
        nratToR_mul, nratToR_mul, nratToR_sub (nratWf_mul hm1w hhalfw) hh0w,
        nratToR_sub (nratWf_mul hm4w hhalfw) hh0w, nratToR_mul, nratToR_mul,
        hm1_eq, hm4_eq, hc00b_eq, hc10b_eq]
    rw [show nratToR (NRat.pos 1 2) = (1 : ℝ) / 2 by simp [nratToR],
        show nratToR (NRat.pos 63 50) = 63 / 50 by simp [nratToR],
        show nratToR (NRat.pos 125000 106929) = 125000 / 106929 by simp [nratToR],
        show nratToR (NRat.neg 31250 106929) = -(31250 / 106929) by simp [nratToR]; ring,
        show nratToR (NRat.pos 31250 106929) = 31250 / 106929 by simp [nratToR]]
    simp only [nratMixK_toR hs ht]
    have hbump_id : bump (y1 / 2) - bump (y4 / 2) =
        (125000 : ℝ) / 106929 * ((y4 / 2 - 63 / 50) ^ 2 - (y1 / 2 - 63 / 50) ^ 2) := by
      unfold bump h0 hplus; norm_num; ring
    rw [hbump_id]
    have heq := evalPoly2D_mix_bump_eq (nratToR s) (nratToR t) y1 y4
      (qrVal pLo.m1 : ℝ) (qrVal pLo.m4 : ℝ)
      (nratToR rA) (nratToR rBb) (nratToR wsum) (nratToR rC)
      pLo pHi rfl hm1R.symm rfl hm4R.symm
    rw [← heq]; ring

private def cornerDegreeFiveCheck (cp : PolyNRat) (r10 r11 r40 r41 : SZ) (d1 d4 : Nat) : Bool :=
  let (a00, a01, a02, a03, a04, a05, d0) := common6Z cp.c00 cp.c01 cp.c02 cp.c03 cp.c04 cp.c05
  let (a10, a11, a12, a13, a14, _, d1r) := common6Z cp.c10 cp.c11 cp.c12 cp.c13 cp.c14 .zero
  let (a20, a21, a22, a23, d2r) := common4Z cp.c20 cp.c21 cp.c22 cp.c23
  let (a30, a31, a32, _, d3r) := common4Z cp.c30 cp.c31 cp.c32 .zero
  let (a40, a41, _, _, d4r) := common4Z cp.c40 cp.c41 .zero .zero
  let (a50, _, d5r) := common2Z cp.c50 .zero
  let (q00, q01, q02, q03, q04, q05) := shiftPoly5Z a00 a01 a02 a03 a04 a05 r40 r41 d4
  let (b00, b01, b02, b03, b04, b05) := p2b5Z q00 q01 q02 q03 q04 q05
  let (q10, q11, q12, q13, q14, q15) := shiftPoly5Z a10 a11 a12 a13 a14 .zero r40 r41 d4
  let (b10, b11, b12, b13, b14, b15) := p2b5Z q10 q11 q12 q13 q14 q15
  let (q20, q21, q22, q23, q24, q25) := shiftPoly5Z a20 a21 a22 a23 .zero .zero r40 r41 d4
  let (b20, b21, b22, b23, b24, b25) := p2b5Z q20 q21 q22 q23 q24 q25
  let (q30, q31, q32, q33, q34, q35) := shiftPoly5Z a30 a31 a32 .zero .zero .zero r40 r41 d4
  let (b30, b31, b32, b33, b34, b35) := p2b5Z q30 q31 q32 q33 q34 q35
  let (q40, q41, q42, q43, q44, q45) := shiftPoly5Z a40 a41 .zero .zero .zero .zero r40 r41 d4
  let (b40, b41, b42, b43, b44, b45) := p2b5Z q40 q41 q42 q43 q44 q45
  let (q50, q51, q52, q53, q54, q55) := shiftPoly5Z a50 .zero .zero .zero .zero .zero r40 r41 d4
  let (b50, b51, b52, b53, b54, b55) := p2b5Z q50 q51 q52 q53 q54 q55
  let k01 := Nat.mul d0 d1r
  let k23 := Nat.mul d2r d3r
  let k45 := Nat.mul d4r d5r
  let k0 := Nat.mul (Nat.mul d1r k23) k45
  let k1 := Nat.mul (Nat.mul d0 k23) k45
  let k2 := Nat.mul (Nat.mul k01 d3r) k45
  let k3 := Nat.mul (Nat.mul k01 d2r) k45
  let k4 := Nat.mul (Nat.mul k01 k23) d5r
  let k5 := Nat.mul (Nat.mul k01 k23) d4r
  let chkCol := fun (v0 v1 v2 v3 v4 v5 : SZ) =>
    let (u0, u1, u2, u3, u4, u5) :=
      shiftPoly5Z (v0.mulPosNat k0) (v1.mulPosNat k1) (v2.mulPosNat k2)
                  (v3.mulPosNat k3) (v4.mulPosNat k4) (v5.mulPosNat k5) r10 r11 d1
    allPosP2B5Z u0 u1 u2 u3 u4 u5
  chkCol b00 b10 b20 b30 b40 b50 &&
  chkCol b01 b11 b21 b31 b41 b51 &&
  chkCol b02 b12 b22 b32 b42 b52 &&
  chkCol b03 b13 b23 b33 b43 b53 &&
  chkCol b04 b14 b24 b34 b44 b54 &&
  chkCol b05 b15 b25 b35 b45 b55

private theorem checkCornerDegreeFive_sound {cp : PolyNRat} (hw : polyNRatWf cp)
    {r10 r11 r40 r41 : SZ} {d1 d4 : ℕ} (hd1 : 0 < d1) (hd4 : 0 < d4)
    {t1 t4 u1 u4 : ℝ} (ht1_0 : 0 ≤ t1) (ht1_1 : t1 ≤ 1)
    (ht4_0 : 0 ≤ t4) (ht4_1 : t4 ≤ 1)
    (hu1 : u1 = (szToR r10 + szToR r11 * t1) / (d1 : ℝ))
    (hu4 : u4 = (szToR r40 + szToR r41 * t4) / (d4 : ℝ))
    (h : cornerDegreeFiveCheck cp r10 r11 r40 r41 d1 d4 = true) :
    0 < nratToR cp.c00 + nratToR cp.c10 * u1 + nratToR cp.c01 * u4 +
      nratToR cp.c20 * u1 ^ 2 + nratToR cp.c11 * (u1 * u4) + nratToR cp.c02 * u4 ^ 2 +
      nratToR cp.c30 * u1 ^ 3 + nratToR cp.c21 * (u1 ^ 2 * u4) + nratToR cp.c12 * (u1 * u4 ^ 2) +
      nratToR cp.c03 * u4 ^ 3 + nratToR cp.c40 * u1 ^ 4 + nratToR cp.c31 * (u1 ^ 3 * u4) +
      nratToR cp.c22 * (u1 ^ 2 * u4 ^ 2) + nratToR cp.c13 * (u1 * u4 ^ 3) +
      nratToR cp.c04 * u4 ^ 4 + nratToR cp.c50 * u1 ^ 5 + nratToR cp.c41 * (u1 ^ 4 * u4) +
      nratToR cp.c32 * (u1 ^ 3 * u4 ^ 2) + nratToR cp.c23 * (u1 ^ 2 * u4 ^ 3) +
      nratToR cp.c14 * (u1 * u4 ^ 4) + nratToR cp.c05 * u4 ^ 5 := by
  unfold cornerDegreeFiveCheck at h
  obtain ⟨hc00w, hc10w, hc01w, hc20w, hc11w, hc02w, hc30w, hc21w, hc12w, hc03w,
    hc40w, hc31w, hc22w, hc13w, hc04w, hc50w, hc41w, hc32w, hc23w, hc14w, hc05w⟩ := hw
  have hd1pos : (0 : ℝ) < d1 := Nat.cast_pos.mpr hd1
  have hd4pos : (0 : ℝ) < d4 := Nat.cast_pos.mpr hd4
  have hs0 := common6Z_sound hc00w hc01w hc02w hc03w hc04w hc05w
  have hs1 := common6Z_sound hc10w hc11w hc12w hc13w hc14w (a5 := .zero) trivial
  have hs2 := common4Z_sound hc20w hc21w hc22w hc23w
  have hs3 := common4Z_sound hc30w hc31w hc32w (a3 := .zero) trivial
  have hs4 := common4Z_sound hc40w hc41w (a2 := .zero) trivial (a3 := .zero) trivial
  have hs5 := common2Z_sound hc50w (b := .zero) trivial
  rcases h0def : common6Z cp.c00 cp.c01 cp.c02 cp.c03 cp.c04 cp.c05 with ⟨a00, a01, a02, a03,
    a04, a05, d0⟩
  rcases h1def : common6Z cp.c10 cp.c11 cp.c12 cp.c13 cp.c14 .zero with ⟨a10, a11, a12, a13,
    a14, _, d1r⟩
  rcases h2def : common4Z cp.c20 cp.c21 cp.c22 cp.c23 with ⟨a20, a21, a22, a23, d2r⟩
  rcases h3def : common4Z cp.c30 cp.c31 cp.c32 .zero with ⟨a30, a31, a32, _, d3r⟩
  rcases h4def : common4Z cp.c40 cp.c41 .zero .zero with ⟨a40, a41, _, _, d4r⟩
  rcases h5def : common2Z cp.c50 .zero with ⟨a50, _, d5r⟩
  rw [h0def, h1def, h2def, h3def, h4def, h5def] at h; dsimp only at h
  rw [h0def] at hs0; rw [h1def] at hs1; rw [h2def] at hs2
  rw [h3def] at hs3; rw [h4def] at hs4; rw [h5def] at hs5
  dsimp only at hs0 hs1 hs2 hs3 hs4 hs5
  obtain ⟨hd0, ha00, ha01, ha02, ha03, ha04, ha05⟩ := hs0
  obtain ⟨hd1r, ha10, ha11, ha12, ha13, ha14, _⟩ := hs1
  obtain ⟨hd2r, ha20, ha21, ha22, ha23⟩ := hs2
  obtain ⟨hd3r, ha30, ha31, ha32, _⟩ := hs3
  obtain ⟨hd4r, ha40, ha41, _, _⟩ := hs4
  obtain ⟨hd5r, ha50, _⟩ := hs5
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩ := h
  have hcol0 := allPosP2B5Z_pos hc0 ht1_0 ht1_1
  have hcol1 := allPosP2B5Z_pos hc1 ht1_0 ht1_1
  have hcol2 := allPosP2B5Z_pos hc2 ht1_0 ht1_1
  have hcol3 := allPosP2B5Z_pos hc3 ht1_0 ht1_1
  have hcol4 := allPosP2B5Z_pos hc4 ht1_0 ht1_1
  have hcol5 := allPosP2B5Z_pos hc5 ht1_0 ht1_1
  rw [← shiftPoly5Z_eval] at hcol0 hcol1 hcol2 hcol3 hcol4 hcol5
  have hp := evalBern5R_pos hcol0 hcol1 hcol2 hcol3 hcol4 hcol5 ht4_0 ht4_1
  have hmul : ∀ a b : Nat, ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b =>
    Nat.cast_mul a b
  simp only [szToR_mulPosNat, hmul] at hp
  rw [swap5_eval, ← p2b5Z_eval, ← p2b5Z_eval, ← p2b5Z_eval, ← p2b5Z_eval, ← p2b5Z_eval, ←
    p2b5Z_eval,
      ← shiftPoly5Z_eval, ← shiftPoly5Z_eval, ← shiftPoly5Z_eval,
      ← shiftPoly5Z_eval, ← shiftPoly5Z_eval, ← shiftPoly5Z_eval] at hp
  have hd0pos : (0 : ℝ) < d0 := Nat.cast_pos.mpr hd0
  have hd1rpos : (0 : ℝ) < d1r := Nat.cast_pos.mpr hd1r
  have hd2rpos : (0 : ℝ) < d2r := Nat.cast_pos.mpr hd2r
  have hd3rpos : (0 : ℝ) < d3r := Nat.cast_pos.mpr hd3r
  have hd4rpos : (0 : ℝ) < d4r := Nat.cast_pos.mpr hd4r
  have hd5rpos : (0 : ℝ) < d5r := Nat.cast_pos.mpr hd5r
  have hscale : (0 : ℝ) <
      10 * (d0 : ℝ) * (d1r : ℝ) * (d2r : ℝ) * (d3r : ℝ) * (d4r : ℝ) * (d5r : ℝ) *
        (d1 : ℝ) ^ 5 * (d4 : ℝ) ^ 5 := by positivity
  have hrow0 := row5_scale_eq (szToR a00) (szToR a01) (szToR a02) (szToR a03) (szToR a04) (szToR
    a05)
    (nratToR cp.c00) (nratToR cp.c01) (nratToR cp.c02) (nratToR cp.c03) (nratToR cp.c04)
      (nratToR cp.c05)
    (d0 : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 u4
    hd0pos.ne' hd4pos.ne' ha00 ha01 ha02 ha03 ha04 ha05 hu4
  have hrow1 := row5_scale_eq (szToR a10) (szToR a11) (szToR a12) (szToR a13) (szToR a14) (szToR
    .zero)
    (nratToR cp.c10) (nratToR cp.c11) (nratToR cp.c12) (nratToR cp.c13) (nratToR cp.c14) 0
    (d1r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 u4
    hd1rpos.ne' hd4pos.ne' ha10 ha11 ha12 ha13 ha14 (by simp [szToR]) hu4
  have hrow2 := row5_scale_eq (szToR a20) (szToR a21) (szToR a22) (szToR a23) (szToR .zero)
    (szToR .zero)
    (nratToR cp.c20) (nratToR cp.c21) (nratToR cp.c22) (nratToR cp.c23) 0 0
    (d2r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 u4
    hd2rpos.ne' hd4pos.ne' ha20 ha21 ha22 ha23 (by simp [szToR]) (by simp [szToR]) hu4
  have hrow3 := row5_scale_eq (szToR a30) (szToR a31) (szToR a32) (szToR .zero) (szToR .zero)
    (szToR .zero)
    (nratToR cp.c30) (nratToR cp.c31) (nratToR cp.c32) 0 0 0
    (d3r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 u4
    hd3rpos.ne' hd4pos.ne' ha30 ha31 ha32 (by simp [szToR]) (by simp [szToR]) (by simp [szToR])
      hu4
  have hrow4 := row5_scale_eq (szToR a40) (szToR a41) (szToR .zero) (szToR .zero) (szToR .zero)
    (szToR .zero)
    (nratToR cp.c40) (nratToR cp.c41) 0 0 0 0
    (d4r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 u4
    hd4rpos.ne' hd4pos.ne' ha40 ha41 (by simp [szToR]) (by simp [szToR]) (by simp [szToR]) (by
      simp [szToR]) hu4
  have hrow5 := row5_scale_eq (szToR a50) (szToR .zero) (szToR .zero) (szToR .zero) (szToR
    .zero) (szToR .zero)
    (nratToR cp.c50) 0 0 0 0 0
    (d5r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 u4
    hd5rpos.ne' hd4pos.ne' ha50 (by simp [szToR]) (by simp [szToR]) (by simp [szToR]) (by simp
      [szToR]) (by simp [szToR]) hu4
  have hU := lin_scale_eq (szToR r10) (szToR r11) (d1 : ℝ) t1 u1
    hd1pos.ne' hu1
  simp only [zero_mul, add_zero] at hrow1 hrow2 hrow3 hrow4 hrow5
  rw [hrow0, hrow1, hrow2, hrow3, hrow4, hrow5, hU] at hp
  have heq_main := poly5_scale_eq
    (nratToR cp.c00) (nratToR cp.c01) (nratToR cp.c02) (nratToR cp.c03) (nratToR cp.c04)
      (nratToR cp.c05)
    (nratToR cp.c10) (nratToR cp.c11) (nratToR cp.c12) (nratToR cp.c13) (nratToR cp.c14)
    (nratToR cp.c20) (nratToR cp.c21) (nratToR cp.c22) (nratToR cp.c23)
    (nratToR cp.c30) (nratToR cp.c31) (nratToR cp.c32) (nratToR cp.c40) (nratToR cp.c41)
      (nratToR cp.c50)
    (d0 : ℝ) (d1r : ℝ) (d2r : ℝ) (d3r : ℝ) (d4r : ℝ) (d5r : ℝ) (d1 : ℝ) (d4 : ℝ)
    u1 u4
  exact (mul_pos_iff_of_pos_left hscale).mp (by rwa [heq_main])

private theorem checkCornerK_sound {s t : NRat} (hs : nratWf s) (ht : nratWf t)
    (hst : nratToR s = 1 - nratToR t)
    {pLo pHi : Poly2D} {hasBump : Bool} {rA rBb wsum rC ra1 rb1 ra4 rb4 : NRat}
    (hrA : nratWf rA) (hrBb : nratWf rBb) (hwsum : nratWf wsum) (hrC : nratWf rC)
    (ha1 : nratWf ra1) (hb1 : nratWf rb1) (ha4 : nratWf ra4) (hb4 : nratWf rb4)
    (h : checkCornerK s t pLo pHi hasBump rA rBb wsum rC ra1 rb1 ra4 rb4 = true)
    {y1 y4 : ℝ} (h1l : nratToR ra1 ≤ y1) (h1h : y1 ≤ nratToR rb1)
    (h4l : nratToR ra4 ≤ y4) (h4h : y4 ≤ nratToR rb4) :
    0 < nratToR s * evalPoly2D pLo y1 y4 + nratToR t * evalPoly2D pHi y1 y4
        + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
        + nratToR rA * y1 + nratToR rBb * nratToR wsum + nratToR rC := by
  let _ := hst
  unfold checkCornerK at h
  dsimp only at h
  cases hm : (NRat.eqB (NRat.ofQR pLo.m1) (NRat.ofQR pHi.m1) &&
      NRat.eqB (NRat.ofQR pLo.m4) (NRat.ofQR pHi.m4))
  · simp [hm] at h
  · rw [hm] at h; dsimp only at h
    simp only [Bool.and_eq_true] at hm
    have hm1R := nratEqB_sound (nratWf_ofQR pLo.m1) (nratWf_ofQR pHi.m1) hm.1
    have hm4R := nratEqB_sound (nratWf_ofQR pLo.m4) (nratWf_ofQR pHi.m4) hm.2
    rw [nratToR_ofQR, nratToR_ofQR] at hm1R hm4R
    obtain ⟨t1, ht1_0, ht1_1, hy1⟩ := unit_param_exists h1l h1h
    obtain ⟨t4, ht4_0, ht4_1, hy4⟩ := unit_param_exists h4l h4h
    set m1 := NRat.ofQR pLo.m1
    set m4 := NRat.ofQR pLo.m4
    have hm1w : nratWf m1 := nratWf_ofQR pLo.m1
    have hm4w : nratWf m4 := nratWf_ofQR pLo.m4
    set cp := mkCornerPoly s t pLo pHi hasBump rA rBb wsum rC
    have hcpw := mkCornerPoly_wf hs ht pLo pHi hasBump hrA hrBb hwsum hrC
    have hbump_eq := mkCornerPoly_eval hs ht pLo pHi hm1R hm4R hasBump hrA hrBb hwsum hrC y1 y4
    dsimp only at hbump_eq
    rw [← hbump_eq]
    have h1w := nratWf_sub ha1 hm1w
    have h1w' := nratWf_sub hb1 ha1
    have h4w := nratWf_sub ha4 hm4w
    have h4w' := nratWf_sub hb4 ha4
    have hs1r := common2Z_sound h1w h1w'
    have hs4r := common2Z_sound h4w h4w'
    rcases hr1def : common2Z (NRat.sub ra1 m1) (NRat.sub rb1 ra1) with ⟨r10, r11, d1⟩
    rcases hr4def : common2Z (NRat.sub ra4 m4) (NRat.sub rb4 ra4) with ⟨r40, r41, d4⟩
    rw [hr1def, hr4def] at h; dsimp only at h
    rw [hr1def] at hs1r; rw [hr4def] at hs4r
    dsimp only at hs1r hs4r
    obtain ⟨hd1, hr10, hr11⟩ := hs1r
    obtain ⟨hd4, hr40, hr41⟩ := hs4r
    have hd1pos : (0 : ℝ) < d1 := Nat.cast_pos.mpr hd1
    have hd4pos : (0 : ℝ) < d4 := Nat.cast_pos.mpr hd4
    have hu1 : y1 - (qrVal pLo.m1 : ℝ) = (szToR r10 + szToR r11 * t1) / (d1 : ℝ) := by
      have hm1_eq : nratToR m1 = (qrVal pLo.m1 : ℝ) := nratToR_ofQR _
      have hr10' : szToR r10 / (d1 : ℝ) = nratToR ra1 - (qrVal pLo.m1 : ℝ) := by
        rw [hr10, nratToR_sub ha1 hm1w, hm1_eq]
      have hr11' : szToR r11 / (d1 : ℝ) = nratToR rb1 - nratToR ra1 := by
        rw [hr11, nratToR_sub hb1 ha1]
      have hsub1 : nratToR ra1 + (nratToR rb1 - nratToR ra1) * t1 - (qrVal pLo.m1 : ℝ) =
          (nratToR ra1 - (qrVal pLo.m1 : ℝ)) + (nratToR rb1 - nratToR ra1) * t1 := by ring
      rw [hy1, hsub1, ← hr10', ← hr11']; ring
    have hu4 : y4 - (qrVal pLo.m4 : ℝ) = (szToR r40 + szToR r41 * t4) / (d4 : ℝ) := by
      have hm4_eq : nratToR m4 = (qrVal pLo.m4 : ℝ) := nratToR_ofQR _
      have hr40' : szToR r40 / (d4 : ℝ) = nratToR ra4 - (qrVal pLo.m4 : ℝ) := by
        rw [hr40, nratToR_sub ha4 hm4w, hm4_eq]
      have hr41' : szToR r41 / (d4 : ℝ) = nratToR rb4 - nratToR ra4 := by
        rw [hr41, nratToR_sub hb4 ha4]
      have hsub4 : nratToR ra4 + (nratToR rb4 - nratToR ra4) * t4 - (qrVal pLo.m4 : ℝ) =
          (nratToR ra4 - (qrVal pLo.m4 : ℝ)) + (nratToR rb4 - nratToR ra4) * t4 := by ring
      rw [hy4, hsub4, ← hr40', ← hr41']; ring
    set isDeg3 :=
      cp.c40.isZero && cp.c31.isZero && cp.c22.isZero && cp.c13.isZero && cp.c04.isZero &&
      cp.c50.isZero && cp.c41.isZero && cp.c32.isZero && cp.c23.isZero && cp.c14.isZero &&
        cp.c05.isZero
    cases hd3 : isDeg3
    · rw [hd3] at h; dsimp only at h
      exact checkCornerDegreeFive_sound hcpw hd1 hd4 ht1_0 ht1_1 ht4_0 ht4_1 hu1 hu4 h
    · rw [hd3] at h; dsimp only at h
      simp only [isDeg3, Bool.and_eq_true] at hd3
      have hz40 := nratIsZero_sound hd3.1.1.1.1.1.1.1.1.1.1
      have hz31 := nratIsZero_sound hd3.1.1.1.1.1.1.1.1.1.2
      have hz22 := nratIsZero_sound hd3.1.1.1.1.1.1.1.1.2
      have hz13 := nratIsZero_sound hd3.1.1.1.1.1.1.1.2
      have hz04 := nratIsZero_sound hd3.1.1.1.1.1.1.2
      have hz50 := nratIsZero_sound hd3.1.1.1.1.1.2
      have hz41 := nratIsZero_sound hd3.1.1.1.1.2
      have hz32 := nratIsZero_sound hd3.1.1.1.2
      have hz23 := nratIsZero_sound hd3.1.1.2
      have hz14 := nratIsZero_sound hd3.1.2
      have hz05 := nratIsZero_sound hd3.2
      obtain ⟨hc00w, hc10w, hc01w, hc20w, hc11w, hc02w, hc30w, hc21w, hc12w, hc03w,
        _, _, _, _, _, _, _, _, _, _, _⟩ := hcpw
      have hs0 := common4Z_sound hc00w hc01w hc02w hc03w
      have hs1 := common4Z_sound hc10w hc11w hc12w (a3 := .zero) trivial
      have hs2 := common2Z_sound hc20w hc21w
      have hs3 := common2Z_sound hc30w (b := .zero) trivial
      rcases h0def : common4Z cp.c00 cp.c01 cp.c02 cp.c03 with ⟨a00, a01, a02, a03, d0⟩
      rcases h1def : common4Z cp.c10 cp.c11 cp.c12 .zero with ⟨a10, a11, a12, _, d1r⟩
      rcases h2def : common2Z cp.c20 cp.c21 with ⟨a20, a21, d2r⟩
      rcases h3def : common2Z cp.c30 .zero with ⟨a30, _, d3r⟩
      rw [h0def, h1def, h2def, h3def] at h; dsimp only at h
      rw [h0def] at hs0; rw [h1def] at hs1; rw [h2def] at hs2; rw [h3def] at hs3
      dsimp only at hs0 hs1 hs2 hs3
      obtain ⟨hd0, ha00, ha01, ha02, ha03⟩ := hs0
      obtain ⟨hd1r, ha10, ha11, ha12, _⟩ := hs1
      obtain ⟨hd2r, ha20, ha21⟩ := hs2
      obtain ⟨hd3r, ha30, _⟩ := hs3
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := h
      have hcol0 := allPosP2B3Z_pos hc0 ht1_0 ht1_1
      have hcol1 := allPosP2B3Z_pos hc1 ht1_0 ht1_1
      have hcol2 := allPosP2B3Z_pos hc2 ht1_0 ht1_1
      have hcol3 := allPosP2B3Z_pos hc3 ht1_0 ht1_1
      rw [← shiftPoly3Z_eval] at hcol0 hcol1 hcol2 hcol3
      have hp := evalBern3R_pos hcol0 hcol1 hcol2 hcol3 ht4_0 ht4_1
      have hmul : ∀ a b : Nat, ((Nat.mul a b : Nat) : ℝ) = (a : ℝ) * (b : ℝ) := fun a b =>
        Nat.cast_mul a b
      simp only [szToR_mulPosNat, hmul] at hp
      rw [swap3_eval, ← p2b3Z_eval, ← p2b3Z_eval, ← p2b3Z_eval, ← p2b3Z_eval,
          ← shiftPoly3Z_eval, ← shiftPoly3Z_eval, ← shiftPoly3Z_eval, ← shiftPoly3Z_eval] at hp
      have hd0pos : (0 : ℝ) < d0 := Nat.cast_pos.mpr hd0
      have hd1rpos : (0 : ℝ) < d1r := Nat.cast_pos.mpr hd1r
      have hd2rpos : (0 : ℝ) < d2r := Nat.cast_pos.mpr hd2r
      have hd3rpos : (0 : ℝ) < d3r := Nat.cast_pos.mpr hd3r
      have hscale : (0 : ℝ) < 3 * (d0 : ℝ) * (d1r : ℝ) * (d2r : ℝ) * (d3r : ℝ) *
          (d1 : ℝ) ^ 3 * (d4 : ℝ) ^ 3 := by positivity
      have hrow0 := row3_scale_eq (szToR a00) (szToR a01) (szToR a02) (szToR a03)
        (nratToR cp.c00) (nratToR cp.c01) (nratToR cp.c02) (nratToR cp.c03)
        (d0 : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 (y4 - (qrVal pLo.m4 : ℝ))
        hd0pos.ne' hd4pos.ne' ha00 ha01 ha02 ha03 hu4
      have hrow1 := row3_scale_eq (szToR a10) (szToR a11) (szToR a12) (szToR .zero)
        (nratToR cp.c10) (nratToR cp.c11) (nratToR cp.c12) 0
        (d1r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 (y4 - (qrVal pLo.m4 : ℝ))
        hd1rpos.ne' hd4pos.ne' ha10 ha11 ha12 (by simp [szToR]) hu4
      have hrow2 := row3_scale_eq (szToR a20) (szToR a21) (szToR .zero) (szToR .zero)
        (nratToR cp.c20) (nratToR cp.c21) 0 0
        (d2r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 (y4 - (qrVal pLo.m4 : ℝ))
        hd2rpos.ne' hd4pos.ne' ha20 ha21 (by simp [szToR]) (by simp [szToR]) hu4
      have hrow3 := row3_scale_eq (szToR a30) (szToR .zero) (szToR .zero) (szToR .zero)
        (nratToR cp.c30) 0 0 0
        (d3r : ℝ) (d4 : ℝ) (szToR r40) (szToR r41) t4 (y4 - (qrVal pLo.m4 : ℝ))
        hd3rpos.ne' hd4pos.ne' ha30 (by simp [szToR]) (by simp [szToR]) (by simp [szToR]) hu4
      have hU := lin_scale_eq (szToR r10) (szToR r11) (d1 : ℝ) t1 (y1 - (qrVal pLo.m1 : ℝ))
        hd1pos.ne' hu1
      simp only [zero_mul, add_zero] at hrow1 hrow2 hrow3
      rw [hrow0, hrow1, hrow2, hrow3, hU] at hp
      have heq_main := poly3_scale_eq
        (nratToR cp.c00) (nratToR cp.c01) (nratToR cp.c02) (nratToR cp.c03)
        (nratToR cp.c10) (nratToR cp.c11) (nratToR cp.c12)
        (nratToR cp.c20) (nratToR cp.c21) (nratToR cp.c30)
        (d0 : ℝ) (d1r : ℝ) (d2r : ℝ) (d3r : ℝ) (d1 : ℝ) (d4 : ℝ)
        (y1 - (qrVal pLo.m1 : ℝ)) (y4 - (qrVal pLo.m4 : ℝ))
      rw [hz40, hz31, hz22, hz13, hz04, hz50, hz41, hz32, hz23, hz14, hz05]
      simp only [zero_mul, add_zero]
      exact (mul_pos_iff_of_pos_left hscale).mp (by rwa [heq_main])

/-- **Master 7-corner Bernstein soundness**: if `checkSlice7Corners = true`, then for EVERY
canonical corner `k : Fin 7` and EVERY `(y1, y4) ∈ [a1, b1] x [a4, b4]`, the convex combination
of `(pLo k, pHi k)` at `cB` plus exact `bump` + linear terms is strictly positive! -/
theorem checkSlice7Corners_sound {cdLo cdHi : QR}
    {pLo pHi : Fin 7 → Poly2D}
    {hasBump : Bool} {cB cA cBb cC a1 b1 a4 b4 : QR}
    (h : checkSlice7Corners cdLo cdHi pLo pHi hasBump cB cA cBb cC a1 b1 a4 b4 = true) :
    (qrVal cdLo : ℝ) ≤ (qrVal cB : ℝ) ∧ (qrVal cB : ℝ) ≤ (qrVal cdHi : ℝ) ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (qrVal cB : ℝ) = (1 - t) * (qrVal cdLo : ℝ) + t * (qrVal cdHi : ℝ) ∧
      ∀ (k : Fin 7) (y1 y4 : ℝ),
        (qrVal a1 : ℝ) ≤ y1 → y1 ≤ (qrVal b1 : ℝ) →
        (qrVal a4 : ℝ) ≤ y4 → y4 ≤ (qrVal b4 : ℝ) →
        let w := cornerWingsQR k
        0 < (1 - t) * evalPoly2D (pLo k) y1 y4 + t * evalPoly2D (pHi k) y1 y4
            + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
            + (qrVal cA : ℝ) * y1
            + (qrVal cBb : ℝ) * ((qrVal w.1 : ℝ) + (qrVal w.2.1 : ℝ) + (qrVal w.2.2.1 : ℝ) + (qrVal
              w.2.2.2 : ℝ))
            + (qrVal cC : ℝ) := by
  unfold checkSlice7Corners checkSlice7CornersK at h
  dsimp only at h
  set rLo := NRat.ofQR cdLo
  set rHi := NRat.ofQR cdHi
  set rB := NRat.ofQR cB
  have hLow : nratWf rLo := nratWf_ofQR cdLo
  have hHiw : nratWf rHi := nratWf_ofQR cdHi
  have hBw : nratWf rB := nratWf_ofQR cB
  cases hIn : (rLo.leB rB && rB.leB rHi)
  · simp [hIn] at h
  · simp only [hIn, Bool.true_and] at h
    simp only [Bool.and_eq_true] at hIn
    have hLoR : (qrVal cdLo : ℝ) ≤ (qrVal cB : ℝ) := by
      simpa [rLo, rB, nratToR_ofQR] using nratLeB_sound hLow hBw hIn.1
    have hHiR : (qrVal cB : ℝ) ≤ (qrVal cdHi : ℝ) := by
      simpa [rHi, rB, nratToR_ofQR] using nratLeB_sound hBw hHiw hIn.2
    refine ⟨hLoR, hHiR, ?_⟩
    set tN : NRat := Bool.casesOn (rLo.eqB rHi) (NRat.div (rB.sub rLo) (rHi.sub rLo)) .zero
    set sN : NRat := NRat.sub (.pos 1 1) tN
    have htw : nratWf tN := by
      dsimp only [tN]; cases heq : rLo.eqB rHi
      · exact nratWf_div (nratWf_sub hBw hLow) (nratWf_sub hHiw hLow)
      · trivial
    have hsw : nratWf sN := nratWf_sub (by simp [nratWf]) htw
    have ht_props : 0 ≤ nratToR tN ∧ nratToR tN ≤ 1 ∧
        (qrVal cB : ℝ) = (1 - nratToR tN) * (qrVal cdLo : ℝ) + nratToR tN * (qrVal cdHi : ℝ) := by
      dsimp only [tN]
      cases heq : rLo.eqB rHi
      · have hne : nratToR rLo ≠ nratToR rHi := nratNe_of_eqB_false hLow hHiw heq
        have hsub_ne : nratToR (rHi.sub rLo) ≠ 0 := by
          rw [nratToR_sub hHiw hLow]; exact sub_ne_zero.mpr (Ne.symm hne)
        rw [nratToR_div (nratWf_sub hBw hLow) (nratWf_sub hHiw hLow) hsub_ne,
            nratToR_sub hBw hLow, nratToR_sub hHiw hLow,
            nratToR_ofQR, nratToR_ofQR, nratToR_ofQR]
        have hpos : 0 < (qrVal cdHi : ℝ) - (qrVal cdLo : ℝ) := by
          have hlt : (qrVal cdLo : ℝ) < (qrVal cdHi : ℝ) :=
            lt_of_le_of_ne (le_trans hLoR hHiR) (by simpa [rLo, rHi, nratToR_ofQR] using hne)
          linarith
        refine ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith), ?_⟩
        have hne' : (qrVal cdHi : ℝ) - (qrVal cdLo : ℝ) ≠ 0 := ne_of_gt hpos
        field_simp [hne']; ring
      · have heqR : (qrVal cdLo : ℝ) = (qrVal cdHi : ℝ) := by
          simpa [rLo, rHi, nratToR_ofQR] using nratEqB_sound hLow hHiw heq
        simp only [nratToR]; refine ⟨le_rfl, by norm_num, by linarith⟩
    have hst : nratToR sN = 1 - nratToR tN := by
      dsimp only [sN]; rw [nratToR_sub (by simp [nratWf]) htw]; simp [nratToR]
    refine ⟨nratToR tN, ht_props.1, ht_props.2.1, ht_props.2.2, ?_⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hk0, hk1⟩, hk2⟩, hk3⟩, hk4⟩, hk5⟩, hk6⟩ := h
    intro k y1 y4 h1l h1h h4l h4h
    have h1l' : nratToR (NRat.ofQR a1) ≤ y1 := by rwa [nratToR_ofQR]
    have h1h' : y1 ≤ nratToR (NRat.ofQR b1) := by rwa [nratToR_ofQR]
    have h4l' : nratToR (NRat.ofQR a4) ≤ y4 := by rwa [nratToR_ofQR]
    have h4h' : y4 ≤ nratToR (NRat.ofQR b4) := by rwa [nratToR_ofQR]
    have hrAw := nratWf_ofQR cA
    have hrBbw := nratWf_ofQR cBb
    have hrCw := nratWf_ofQR cC
    have ha1w := nratWf_ofQR a1
    have hb1w := nratWf_ofQR b1
    have ha4w := nratWf_ofQR a4
    have hb4w := nratWf_ofQR b4
    have hfin : ∀ hk : checkCornerK sN tN (pLo k) (pHi k) hasBump
        (NRat.ofQR cA) (NRat.ofQR cBb) (wSumK k) (NRat.ofQR cC)
        (NRat.ofQR a1) (NRat.ofQR b1) (NRat.ofQR a4) (NRat.ofQR b4) = true,
        0 < (1 - nratToR tN) * evalPoly2D (pLo k) y1 y4 + nratToR tN * evalPoly2D (pHi k) y1 y4
            + (if hasBump then bump (y1 / 2) - bump (y4 / 2) else 0)
            + (qrVal cA : ℝ) * y1
            + (qrVal cBb : ℝ) * ((qrVal (cornerWingsQR k).1 : ℝ) + (qrVal (cornerWingsQR k).2.1 : ℝ)
              +
                (qrVal (cornerWingsQR k).2.2.1 : ℝ) + (qrVal (cornerWingsQR k).2.2.2 : ℝ))
            + (qrVal cC : ℝ) := by
      intro hk
      have hpos := checkCornerK_sound hsw htw hst hrAw hrBbw (wSumK_wf k) hrCw
        ha1w hb1w ha4w hb4w hk h1l' h1h' h4l' h4h'
      rwa [hst, nratToR_ofQR, nratToR_ofQR, nratToR_ofQR, wSumK_toR] at hpos
    fin_cases k
    · exact hfin hk0
    · exact hfin hk1
    · exact hfin hk2
    · exact hfin hk3
    · exact hfin hk4
    · exact hfin hk5
    · exact hfin hk6

end Kepler.Nli.OxCompact.Masters
