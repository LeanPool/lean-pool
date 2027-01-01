/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.CornerGuardCore
public import LeanPool.Kepler.Nli.Engines.OxCompact.CoreSound
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks5
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks17

/-!
# Corner Guard Sound

Kepler.Nli.Engines.RestCompact.CornerGuardSound — Mathlib-side Soundness for
`CornerGuardCore` + Multi-Variable Guarded Downward-Fermat Positivity (`pos_of_downward_fermat`).

Connects:
1. `QNorm` reduced rational evaluation -> real values (`evalRhoSub8DeltaQ`, `evalEta2DiffQ`).
2. Landed `Kepler.NliBanks5.HW_1..HW_6` (`rad2X` monotonicity on `[6.0650528, 7.02674064] x [4,
8]^5`)
   + 5-line algebraic `eta_y^2` monotonicity on `[4, 8]^3`.
3. `checkCornerGuardB_sound` for ALL 6 `CornerGuardKind` variants and `checkOrdGuardB_sound`.
4. `pos_of_downward_fermat`: compact-box minimization + left-slope Fermat theorem for
   arbitrary variable subsets `S : Finset (Fin 6)` and downward-closed guards `G`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB qrVal qrVal_le qrVal_lt)
open Kepler.NliBanks5 (HW_1 HW_2 HW_3 HW_4 HW_5 HW_6)


/-! ## 1. Real Value & Faithfulness of `QNorm` -/

/-- Interpret the encoded numerator and positive denominator as a real quotient. -/
noncomputable def QNorm.toR (q : QNorm) : ℝ :=
  (q.n : ℝ) / ((q.d + 1 : Nat) : ℝ)

private theorem qnorm_den_pos (d : Nat) : (0 : ℝ) < ((d + 1 : Nat) : ℝ) := by
  exact_mod_cast Nat.succ_pos d

theorem QNorm.mkRed_toR (num : Int) (den : Nat) (hd : 0 < den) :
    (QNorm.mkRed num den).toR = (num : ℝ) / (den : ℝ) := by
  unfold QNorm.mkRed QNorm.toR
  set g := Nat.gcd num.natAbs den
  by_cases hg : g ≤ 1
  · simp only [hg, ↓reduceIte]
    have hden : den - 1 + 1 = den := Nat.sub_add_cancel hd
    rw [hden]
  · simp only [hg, ↓reduceIte]
    have hg_pos : 0 < g := by omega
    have hg_dvd_den : g ∣ den := Nat.gcd_dvd_right num.natAbs den
    have hq_pos : 0 < den / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_den) hg_pos
    have hden_sub : den / g - 1 + 1 = den / g := Nat.sub_add_cancel hq_pos
    rw [hden_sub]
    have hg_mul_den : g * (den / g) = den := Nat.mul_div_cancel' hg_dvd_den
    have hg_dvd_abs : g ∣ num.natAbs := Nat.gcd_dvd_left num.natAbs den
    have hg_dvd_num : (g : Int) ∣ num := Int.ofNat_dvd_left.mpr hg_dvd_abs
    have hg_mul_num : (num / (g : Int)) * (g : Int) = num := Int.ediv_mul_cancel hg_dvd_num
    have hgR_ne : ((g : Nat) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
    have hdenR : (den : ℝ) = ((g : Nat) : ℝ) * ((den / g : Nat) : ℝ) := by exact_mod_cast
      hg_mul_den.symm
    have hnumR : (num : ℝ) = ((num / (g : Int) : Int) : ℝ) * ((g : Nat) : ℝ) := by exact_mod_cast
      hg_mul_num.symm
    have hqg_ne : ((den / g : Nat) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
    rw [hnumR, hdenR]
    field_simp [hgR_ne, hqg_ne]

theorem QNorm.ofQR_toR (q : OxI.QR) : (QNorm.ofQR q).toR = (qrVal q : ℝ) := by
  unfold QNorm.ofQR
  rw [QNorm.mkRed_toR q.n (q.d + 1) (Nat.succ_pos q.d)]
  unfold qrVal
  push_cast; rfl

theorem QNorm.ofInt_toR (k : Int) : (QNorm.ofInt k).toR = (k : ℝ) := by
  unfold QNorm.ofInt QNorm.toR; norm_num

theorem QNorm.add_toR (a b : QNorm) : (a.add b).toR = a.toR + b.toR := by
  unfold QNorm.add
  have hd : 0 < (a.d + 1) * (b.d + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [QNorm.mkRed_toR _ _ hd]
  unfold QNorm.toR
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt (qnorm_den_pos a.d)
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt (qnorm_den_pos b.d)
  push_cast
  field_simp [ha, hb]

theorem QNorm.sub_toR (a b : QNorm) : (a.sub b).toR = a.toR - b.toR := by
  unfold QNorm.sub
  have hd : 0 < (a.d + 1) * (b.d + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [QNorm.mkRed_toR _ _ hd]
  unfold QNorm.toR
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt (qnorm_den_pos a.d)
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt (qnorm_den_pos b.d)
  push_cast
  field_simp [ha, hb]

theorem QNorm.mul_toR (a b : QNorm) : (a.mul b).toR = a.toR * b.toR := by
  unfold QNorm.mul
  have hd : 0 < (a.d + 1) * (b.d + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [QNorm.mkRed_toR _ _ hd]
  unfold QNorm.toR
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt (qnorm_den_pos a.d)
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt (qnorm_den_pos b.d)
  push_cast
  field_simp [ha, hb]

theorem QNorm.sq_toR (a : QNorm) : a.sq.toR = a.toR * a.toR :=
  QNorm.mul_toR a a

theorem QNorm.sqMin8_toR (a : QNorm) : a.sqMin8.toR = min 8 (a.toR * a.toR) := by
  unfold QNorm.sqMin8
  set s := a.sq
  have hs : s.toR = a.toR * a.toR := QNorm.sq_toR a
  have hden : (0 : ℝ) < ((s.d + 1 : Nat) : ℝ) := qnorm_den_pos s.d
  by_cases h : (8 : Int) * ((s.d + 1 : Nat) : Int) < s.n
  · simp only [decide_eq_true h, ↓reduceIte]
    have hlt : (8 : ℝ) < s.toR := by
      unfold QNorm.toR
      rw [lt_div_iff₀ hden]
      exact_mod_cast h
    have h8 : (⟨8, 0⟩ : QNorm).toR = 8 := by unfold QNorm.toR; norm_num
    rw [h8, ← hs, min_eq_left (le_of_lt hlt)]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    have hle : s.toR ≤ 8 := by
      unfold QNorm.toR
      rw [div_le_iff₀ hden]
      have h' : s.n ≤ (8 : Int) * ((s.d + 1 : Nat) : Int) := not_lt.mp h
      exact_mod_cast h'
    rw [← hs, min_eq_right hle]

theorem QNorm.isPos_sound {a : QNorm} (h : a.isPos = true) : 0 < a.toR := by
  unfold QNorm.isPos at h; simp only [decide_eq_true_eq] at h
  unfold QNorm.toR
  exact div_pos (by exact_mod_cast h) (qnorm_den_pos a.d)

theorem QNorm.isNeg_sound {a : QNorm} (h : a.isNeg = true) : a.toR < 0 := by
  unfold QNorm.isNeg at h; simp only [decide_eq_true_eq] at h
  unfold QNorm.toR
  exact div_neg_of_neg_of_pos (by exact_mod_cast h) (qnorm_den_pos a.d)

theorem evalRhoSub8DeltaQ_toR (x1 x2 x3 x4 x5 x6 : QNorm) :
    (evalRhoSub8DeltaQ x1 x2 x3 x4 x5 x6).toR =
      rhoX x1.toR x2.toR x3.toR x4.toR x5.toR x6.toR -
        8 * deltaX x1.toR x2.toR x3.toR x4.toR x5.toR x6.toR := by
  unfold evalRhoSub8DeltaQ
  simp only [QNorm.add_toR, QNorm.sub_toR, QNorm.mul_toR, QNorm.sq_toR, QNorm.ofInt_toR]
  unfold rhoX deltaX
  push_cast; ring

theorem evalEta2DiffQ_toR (xa xb xc t : QNorm) :
    (evalEta2DiffQ xa xb xc t).toR =
      xa.toR * xb.toR * xc.toR - t.toR * upsX xa.toR xb.toR xc.toR := by
  unfold evalEta2DiffQ
  simp only [QNorm.add_toR, QNorm.sub_toR, QNorm.mul_toR, QNorm.sq_toR, QNorm.ofInt_toR]
  unfold upsX
  push_cast; ring

/-! ## 2. 6-Axis `HW` Monotonicity & 3-Axis `eta_y^2` Monotonicity -/

/-- Chained 6-axis monotonicity of `H(x) = rhoX x - 8 * deltaX x` on `[6.0650528, 7.02674064] x [4,
8]^5`. -/
theorem H_mono_all {a b : Fin 6 → ℝ}
    (ha0 : (6.0650528 : ℝ) ≤ a 0) (hb0 : b 0 ≤ 7.02674064)
    (ha : ∀ i : Fin 6, i ≠ 0 → (4 : ℝ) ≤ a i)
    (hb : ∀ i : Fin 6, i ≠ 0 → b i ≤ 8)
    (hle : ∀ i : Fin 6, a i ≤ b i) :
    rhoX (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) - 8 * deltaX (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) ≤
      rhoX (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) - 8 * deltaX (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) :=
        by
  have ha1 := ha 1 (by decide); have ha2 := ha 2 (by decide); have ha3 := ha 3 (by decide)
  have ha4 := ha 4 (by decide); have ha5 := ha 5 (by decide)
  have hb1 := hb 1 (by decide); have hb2 := hb 2 (by decide); have hb3 := hb 3 (by decide)
  have hb4 := hb 4 (by decide); have hb5 := hb 5 (by decide)
  have h1 := HW_1 (a 0) (b 0) (a 1) (a 2) (a 3) (a 4) (a 5)
    ha0 (hle 0) (by linarith) ha1 (by linarith [hle 1]) ha2 (by linarith [hle 2])
    ha3 (by linarith [hle 3]) ha4 (by linarith [hle 4]) ha5 (by linarith [hle 5])
  have h2 := HW_2 (a 1) (b 1) (b 0) (a 2) (a 3) (a 4) (a 5)
    ha1 (hle 1) hb1 (by linarith [hle 0]) hb0 ha2 (by linarith [hle 2])
    ha3 (by linarith [hle 3]) ha4 (by linarith [hle 4]) ha5 (by linarith [hle 5])
  have h3 := HW_3 (a 2) (b 2) (b 0) (b 1) (a 3) (a 4) (a 5)
    ha2 (hle 2) hb2 (by linarith [hle 0]) hb0 (by linarith [hle 1]) hb1
    ha3 (by linarith [hle 3]) ha4 (by linarith [hle 4]) ha5 (by linarith [hle 5])
  have h4 := HW_4 (a 3) (b 3) (b 0) (b 1) (b 2) (a 4) (a 5)
    ha3 (hle 3) hb3 (by linarith [hle 0]) hb0 (by linarith [hle 1]) hb1
    (by linarith [hle 2]) hb2 ha4 (by linarith [hle 4]) ha5 (by linarith [hle 5])
  have h5 := HW_5 (a 4) (b 4) (b 0) (b 1) (b 2) (b 3) (a 5)
    ha4 (hle 4) hb4 (by linarith [hle 0]) hb0 (by linarith [hle 1]) hb1
    (by linarith [hle 2]) hb2 (by linarith [hle 3]) hb3 ha5 (by linarith [hle 5])
  have h6 := HW_6 (a 5) (b 5) (b 0) (b 1) (b 2) (b 3) (b 4)
    ha5 (hle 5) hb5 (by linarith [hle 0]) hb0 (by linarith [hle 1]) hb1
    (by linarith [hle 2]) hb2 (by linarith [hle 3]) hb3 (by linarith [hle 4]) hb4
  linarith

/-- Strict positivity of `upsX` on `[4, 8]^3` (`upsX ≥ 16 > 0`). -/
theorem upsX_pos_4_8 {x y z : ℝ}
    (hx1 : (4 : ℝ) ≤ x) (hx2 : x ≤ 8) (hy1 : (4 : ℝ) ≤ y) (hy2 : y ≤ 8)
    (hz1 : (4 : ℝ) ≤ z) (hz2 : z ≤ 8) : 0 < upsX x y z := by
  have hid : upsX x y z = z * (2 * (x + y) - z) - (x - y) ^ 2 := by unfold upsX; ring
  have hsq : (x - y) ^ 2 ≤ 16 := by nlinarith
  have hlin : (32 : ℝ) ≤ z * (2 * (x + y) - z) := by nlinarith
  linarith

/-- Exact 1-axis monotonicity of `etaX^2 = x1*x2*x3 / upsX x1 x2 x3` on `[4, 8]^3`. -/
theorem etaX_sq_mono_1 {a b x2 x3 : ℝ}
    (ha : (4 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 8)
    (h2l : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 8) (h3l : (4 : ℝ) ≤ x3) (h3h : x3 ≤ 8) :
    a * x2 * x3 / upsX a x2 x3 ≤ b * x2 * x3 / upsX b x2 x3 := by
  have hua : 0 < upsX a x2 x3 := upsX_pos_4_8 ha (by linarith) h2l h2h h3l h3h
  have hub : 0 < upsX b x2 x3 := upsX_pos_4_8 (by linarith) hb h2l h2h h3l h3h
  rw [div_le_div_iff₀ hua hub]
  have hid : b * x2 * x3 * upsX a x2 x3 - a * x2 * x3 * upsX b x2 x3 =
      x2 * x3 * (b - a) * (a * b - (x2 - x3) ^ 2) := by unfold upsX; ring
  have h1 : (0 : ℝ) ≤ a * b - (x2 - x3) ^ 2 := by nlinarith
  have h2 : (0 : ℝ) ≤ x2 * x3 * (b - a) := mul_nonneg (by positivity) (by linarith)
  linarith [mul_nonneg h2 h1]

/-- Exact 3-axis monotonicity of `eta_y^2` on `[2, sqrt 8]^3` (in squared coords `[4, 8]^3`). -/
theorem etaX_sq_mono_all {a1 a2 a3 b1 b2 b3 : ℝ}
    (h1l : (4 : ℝ) ≤ a1) (h12 : a1 ≤ b1) (h1h : b1 ≤ 8)
    (h2l : (4 : ℝ) ≤ a2) (h22 : a2 ≤ b2) (h2h : b2 ≤ 8)
    (h3l : (4 : ℝ) ≤ a3) (h32 : a3 ≤ b3) (h3h : b3 ≤ 8) :
    a1 * a2 * a3 / upsX a1 a2 a3 ≤ b1 * b2 * b3 / upsX b1 b2 b3 := by
  have s1 := etaX_sq_mono_1 h1l h12 h1h h2l (by linarith) h3l (by linarith)
  have s2 := etaX_sq_mono_1 h2l h22 h2h (by linarith) h1h h3l (by linarith)
  have s3 := etaX_sq_mono_1 h3l h32 h3h (by linarith) h1h (by linarith) h2h
  have e2a : upsX a2 b1 a3 = upsX b1 a2 a3 := by unfold upsX; ring
  have e2b : upsX b2 b1 a3 = upsX b1 b2 a3 := by unfold upsX; ring
  have e3a : upsX a3 b1 b2 = upsX b1 b2 a3 := by unfold upsX; ring
  have e3b : upsX b3 b1 b2 = upsX b1 b2 b3 := by unfold upsX; ring
  rw [e2a, e2b, show a2 * b1 * a3 = b1 * a2 * a3 by ring,
      show b2 * b1 * a3 = b1 * b2 * a3 by ring] at s2
  rw [e3a, e3b, show a3 * b1 * b2 = b1 * b2 * a3 by ring,
      show b3 * b1 * b2 = b1 * b2 * b3 by ring] at s3
  linarith

/-- Explicit rational formula for `eta_y y1 y2 y3 ^ 2` on `[2, sqrt 8]^3`. -/
theorem eta_y_sq_eq {y1 y2 y3 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ Real.sqrt 8)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ Real.sqrt 8)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ Real.sqrt 8) :
    etaAtEdgeLengths y1 y2 y3 ^ 2 =
      (y1 * y1) * (y2 * y2) * (y3 * y3) / upsX (y1 * y1) (y2 * y2) (y3 * y3) :=
      by
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hx1 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 8 := ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg 8]⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 8 := ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg 8]⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 8 := ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg 8]⟩
  have hu : 0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) :=
    upsX_pos_4_8 hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
  unfold etaAtEdgeLengths etaY etaX
  exact Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hu))

/-! ## 3. Soundness of `checkCornerGuardB` & `checkOrdGuardB` -/

/-- Real-valued predicate corresponding to each `CornerGuardKind`. -/
def cornerGuardProp (cg : CornerGuardKind) (x : Fin 6 → ℝ) : Prop :=
  match cg with
  | .rad2Gt2   => yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
  | .rad2Lt2   => yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2
  | .eta126Gt  => etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 > 1.34 ^ 2
  | .eta126Lt  => etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 < 1.34 ^ 2
  | .eta126Gt2 => etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 > 2
  | .eta135Gt  => etaAtEdgeLengths (x 0) (x 2) (x 4) ^ 2 > 1.34 ^ 2

/-- Standard physical domain hypothesis for corner guards on any `Rest` box
(satisfied automatically via `nb17_two_hminus_bounds`, `w1_two_hplus`, and `nliRestFWGKMBZ`). -/
def RestCornerDom (x : Fin 6 → ℝ) : Prop :=
  (2.4635 : ℝ) ≤ x 0 ∧ x 0 ≤ 2.6508 ∧
  (∀ i : Fin 6, (2 : ℝ) ≤ x i ∧ x i ≤ Real.sqrt 8) ∧
  0 < yOfX deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Root-box lower-bound invariant ensuring `lo` corners lie inside `HW_1..HW_6` / `eta` domain. -/
def RestBoxDom (b : CBox6) : Prop :=
  (2.4635 : ℝ) ≤ (qrVal (b.lo 0) : ℝ) ∧ (∀ i : Fin 6, (2 : ℝ) ≤ (qrVal (b.lo i) : ℝ))

private theorem sq_le_8_of_le_sqrt8 {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ Real.sqrt 8) : y * y ≤ 8 := by
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 8]

/-- Master soundness of `checkCornerGuardB` for ALL 6 `CornerGuardKind` variants. -/
theorem checkCornerGuardB_sound (cg : CornerGuardKind) (cur : CBox6) (x : Fin 6 → ℝ)
    (hdom : RestCornerDom x) (hbdom : RestBoxDom cur) (hx : cur.mem x)
    (hchk : checkCornerGuardB cg cur = true) :
    cornerGuardProp cg x := by
  rcases hdom with ⟨hx0l, hx0h, hx_rng, hdel_pos⟩
  have hsq_x : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ 8 := fun i =>
    ⟨by nlinarith [(hx_rng i).1], sq_le_8_of_le_sqrt8 (by linarith [(hx_rng i).1]) (hx_rng i).2⟩
  have hsq_x0 : (6.0650528 : ℝ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ 7.02674064 :=
    ⟨by nlinarith, by nlinarith⟩
  have hlo_le : ∀ i : Fin 6, (qrVal (cur.lo i) : ℝ) * (qrVal (cur.lo i) : ℝ) ≤ x i * x i := fun i =>
    by
    have h1 : (qrVal (cur.lo i) : ℝ) ≤ x i := (hx i).1
    have h2 := hbdom.2 i; nlinarith
  have hlo_ge4 : ∀ i : Fin 6, (4 : ℝ) ≤ (qrVal (cur.lo i) : ℝ) * (qrVal (cur.lo i) : ℝ) := fun i =>
    by
    have h2 := hbdom.2 i; nlinarith
  have hhi_ge : ∀ i : Fin 6, x i * x i ≤ min 8 ((qrVal (cur.hi i) : ℝ) * (qrVal (cur.hi i) : ℝ)) :=
    fun i => by
    refine le_min (hsq_x i).2 ?_
    have h1 : x i ≤ (qrVal (cur.hi i) : ℝ) := (hx i).2
    have h2 := (hx_rng i).1; nlinarith
  cases cg with
  | rad2Gt2 =>
    unfold checkCornerGuardB at hchk
    have hpos := QNorm.isPos_sound hchk
    rw [evalRhoSub8DeltaQ_toR] at hpos
    simp only [QNorm.sq_toR, QNorm.ofQR_toR] at hpos
    have hmono := H_mono_all
      (a := fun i => (qrVal (cur.lo i) : ℝ) * (qrVal (cur.lo i) : ℝ))
      (b := fun i => x i * x i)
      (by have := hbdom.1; nlinarith) hsq_x0.2
      (fun i _ => hlo_ge4 i) (fun i _ => (hsq_x i).2) hlo_le
    have hH_pos : 0 < rhoX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) -
        8 * deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
          linarith
    change yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
    simp only [yOfX, rad2X] at hdel_pos ⊢
    rw [gt_iff_lt, lt_div_iff₀ (by linarith)]
    linarith
  | rad2Lt2 =>
    unfold checkCornerGuardB at hchk
    have hneg := QNorm.isNeg_sound hchk
    rw [evalRhoSub8DeltaQ_toR] at hneg
    simp only [QNorm.sqMin8_toR, QNorm.ofQR_toR] at hneg
    have hhi0_ub : min 8 ((qrVal (cur.hi 0) : ℝ) * (qrVal (cur.hi 0) : ℝ)) ≤ 7.02674064 ∨
        7.02674064 < min 8 ((qrVal (cur.hi 0) : ℝ) * (qrVal (cur.hi 0) : ℝ)) := le_or_gt _ _
    -- Note: for `rad2Lt2`, `HW_1` accepts `b ≤ 8` while `HW_2..6` need `x1 ≤ 7.02674064`,
    -- so apply `HW_2..6` first at `x 0 * x 0 ≤ 7.02674064` and `HW_1` LAST!
    have ha0 := hsq_x0.1; have ha0h := hsq_x0.2
    set a := fun i : Fin 6 => x i * x i
    set b := fun i : Fin 6 => min 8 ((qrVal (cur.hi i) : ℝ) * (qrVal (cur.hi i) : ℝ))
    have h2 := HW_2 (a 1) (b 1) (a 0) (a 2) (a 3) (a 4) (a 5)
      (hsq_x 1).1 (hhi_ge 1) (min_le_left _ _) ha0 ha0h (hsq_x 2).1 (hsq_x 2).2
      (hsq_x 3).1 (hsq_x 3).2 (hsq_x 4).1 (hsq_x 4).2 (hsq_x 5).1 (hsq_x 5).2
    have h3 := HW_3 (a 2) (b 2) (a 0) (b 1) (a 3) (a 4) (a 5)
      (hsq_x 2).1 (hhi_ge 2) (min_le_left _ _) ha0 ha0h (by linarith [hhi_ge 1, (hsq_x 1).1])
        (min_le_left _ _)
      (hsq_x 3).1 (hsq_x 3).2 (hsq_x 4).1 (hsq_x 4).2 (hsq_x 5).1 (hsq_x 5).2
    have h4 := HW_4 (a 3) (b 3) (a 0) (b 1) (b 2) (a 4) (a 5)
      (hsq_x 3).1 (hhi_ge 3) (min_le_left _ _) ha0 ha0h (by linarith [hhi_ge 1, (hsq_x 1).1])
        (min_le_left _ _)
      (by linarith [hhi_ge 2, (hsq_x 2).1]) (min_le_left _ _) (hsq_x 4).1 (hsq_x 4).2 (hsq_x 5).1
        (hsq_x 5).2
    have h5 := HW_5 (a 4) (b 4) (a 0) (b 1) (b 2) (b 3) (a 5)
      (hsq_x 4).1 (hhi_ge 4) (min_le_left _ _) ha0 ha0h (by linarith [hhi_ge 1, (hsq_x 1).1])
        (min_le_left _ _)
      (by linarith [hhi_ge 2, (hsq_x 2).1]) (min_le_left _ _) (by linarith [hhi_ge 3, (hsq_x 3).1])
        (min_le_left _ _)
      (hsq_x 5).1 (hsq_x 5).2
    have h6 := HW_6 (a 5) (b 5) (a 0) (b 1) (b 2) (b 3) (b 4)
      (hsq_x 5).1 (hhi_ge 5) (min_le_left _ _) ha0 ha0h (by linarith [hhi_ge 1, (hsq_x 1).1])
        (min_le_left _ _)
      (by linarith [hhi_ge 2, (hsq_x 2).1]) (min_le_left _ _) (by linarith [hhi_ge 3, (hsq_x 3).1])
        (min_le_left _ _)
      (by linarith [hhi_ge 4, (hsq_x 4).1]) (min_le_left _ _)
    have h1 := HW_1 (a 0) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
      ha0 (hhi_ge 0) (min_le_left _ _)
      (by linarith [hhi_ge 1, (hsq_x 1).1]) (min_le_left _ _)
      (by linarith [hhi_ge 2, (hsq_x 2).1]) (min_le_left _ _)
      (by linarith [hhi_ge 3, (hsq_x 3).1]) (min_le_left _ _)
      (by linarith [hhi_ge 4, (hsq_x 4).1]) (min_le_left _ _)
      (by linarith [hhi_ge 5, (hsq_x 5).1]) (min_le_left _ _)
    have hH_neg : rhoX (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) - 8 * deltaX (a 0) (a 1) (a 2) (a 3) (a
      4) (a 5) < 0 := by
      linarith
    change yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2
    simp only [yOfX, rad2X] at hdel_pos ⊢
    rw [div_lt_iff₀ (by linarith)]
    linarith
  | eta126Gt =>
    unfold checkCornerGuardB at hchk
    have hpos := QNorm.isPos_sound hchk
    rw [evalEta2DiffQ_toR] at hpos
    simp only [QNorm.sq_toR, QNorm.ofQR_toR] at hpos
    have hq : qEta134Sq.toR = (1.34 : ℝ) ^ 2 := by unfold qEta134Sq QNorm.toR; norm_num
    rw [hq] at hpos
    have hu := upsX_pos_4_8 (hlo_ge4 0) (by linarith [hlo_le 0, (hsq_x 0).2])
      (hlo_ge4 1) (by linarith [hlo_le 1, (hsq_x 1).2])
      (hlo_ge4 5) (by linarith [hlo_le 5, (hsq_x 5).2])
    have hgt : (1.34 : ℝ) ^ 2 <
        ((qrVal (cur.lo 0) : ℝ) * (qrVal (cur.lo 0) : ℝ)) *
        ((qrVal (cur.lo 1) : ℝ) * (qrVal (cur.lo 1) : ℝ)) *
        ((qrVal (cur.lo 5) : ℝ) * (qrVal (cur.lo 5) : ℝ)) /
        upsX ((qrVal (cur.lo 0) : ℝ) * (qrVal (cur.lo 0) : ℝ))
             ((qrVal (cur.lo 1) : ℝ) * (qrVal (cur.lo 1) : ℝ))
             ((qrVal (cur.lo 5) : ℝ) * (qrVal (cur.lo 5) : ℝ)) :=
      (lt_div_iff₀ hu).mpr (by linarith)
    have hmono := etaX_sq_mono_all (hlo_ge4 0) (hlo_le 0) (hsq_x 0).2
      (hlo_ge4 1) (hlo_le 1) (hsq_x 1).2 (hlo_ge4 5) (hlo_le 5) (hsq_x 5).2
    change etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 > 1.34 ^ 2
    rw [eta_y_sq_eq (hx_rng 0).1 (hx_rng 0).2 (hx_rng 1).1 (hx_rng 1).2 (hx_rng 5).1 (hx_rng 5).2]
    linarith
  | eta126Lt =>
    unfold checkCornerGuardB at hchk
    have hneg := QNorm.isNeg_sound hchk
    rw [evalEta2DiffQ_toR] at hneg
    simp only [QNorm.sqMin8_toR, QNorm.ofQR_toR] at hneg
    have hq : qEta134Sq.toR = (1.34 : ℝ) ^ 2 := by unfold qEta134Sq QNorm.toR; norm_num
    rw [hq] at hneg
    have hu := upsX_pos_4_8
      (x := min 8 ((qrVal (cur.hi 0) : ℝ) * (qrVal (cur.hi 0) : ℝ)))
      (y := min 8 ((qrVal (cur.hi 1) : ℝ) * (qrVal (cur.hi 1) : ℝ)))
      (z := min 8 ((qrVal (cur.hi 5) : ℝ) * (qrVal (cur.hi 5) : ℝ)))
      (by linarith [hhi_ge 0, (hsq_x 0).1]) (min_le_left _ _)
      (by linarith [hhi_ge 1, (hsq_x 1).1]) (min_le_left _ _)
      (by linarith [hhi_ge 5, (hsq_x 5).1]) (min_le_left _ _)
    have hlt :
        min 8 ((qrVal (cur.hi 0) : ℝ) * (qrVal (cur.hi 0) : ℝ)) *
        min 8 ((qrVal (cur.hi 1) : ℝ) * (qrVal (cur.hi 1) : ℝ)) *
        min 8 ((qrVal (cur.hi 5) : ℝ) * (qrVal (cur.hi 5) : ℝ)) /
        upsX (min 8 ((qrVal (cur.hi 0) : ℝ) * (qrVal (cur.hi 0) : ℝ)))
             (min 8 ((qrVal (cur.hi 1) : ℝ) * (qrVal (cur.hi 1) : ℝ)))
             (min 8 ((qrVal (cur.hi 5) : ℝ) * (qrVal (cur.hi 5) : ℝ))) < (1.34 : ℝ) ^ 2 :=
      (div_lt_iff₀ hu).mpr (by linarith)
    have hmono := etaX_sq_mono_all (hsq_x 0).1 (hhi_ge 0) (min_le_left _ _)
      (hsq_x 1).1 (hhi_ge 1) (min_le_left _ _) (hsq_x 5).1 (hhi_ge 5) (min_le_left _ _)
    change etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 < 1.34 ^ 2
    rw [eta_y_sq_eq (hx_rng 0).1 (hx_rng 0).2 (hx_rng 1).1 (hx_rng 1).2 (hx_rng 5).1 (hx_rng 5).2]
    linarith
  | eta126Gt2 =>
    unfold checkCornerGuardB at hchk
    have hpos := QNorm.isPos_sound hchk
    rw [evalEta2DiffQ_toR] at hpos
    simp only [QNorm.sq_toR, QNorm.ofQR_toR] at hpos
    have hq : qTwo.toR = 2 := by unfold qTwo QNorm.toR; norm_num
    rw [hq] at hpos
    have hu := upsX_pos_4_8 (hlo_ge4 0) (by linarith [hlo_le 0, (hsq_x 0).2])
      (hlo_ge4 1) (by linarith [hlo_le 1, (hsq_x 1).2])
      (hlo_ge4 5) (by linarith [hlo_le 5, (hsq_x 5).2])
    have hgt : (2 : ℝ) <
        ((qrVal (cur.lo 0) : ℝ) * (qrVal (cur.lo 0) : ℝ)) *
        ((qrVal (cur.lo 1) : ℝ) * (qrVal (cur.lo 1) : ℝ)) *
        ((qrVal (cur.lo 5) : ℝ) * (qrVal (cur.lo 5) : ℝ)) /
        upsX ((qrVal (cur.lo 0) : ℝ) * (qrVal (cur.lo 0) : ℝ))
             ((qrVal (cur.lo 1) : ℝ) * (qrVal (cur.lo 1) : ℝ))
             ((qrVal (cur.lo 5) : ℝ) * (qrVal (cur.lo 5) : ℝ)) :=
      (lt_div_iff₀ hu).mpr (by linarith)
    have hmono := etaX_sq_mono_all (hlo_ge4 0) (hlo_le 0) (hsq_x 0).2
      (hlo_ge4 1) (hlo_le 1) (hsq_x 1).2 (hlo_ge4 5) (hlo_le 5) (hsq_x 5).2
    change etaAtEdgeLengths (x 0) (x 1) (x 5) ^ 2 > 2
    rw [eta_y_sq_eq (hx_rng 0).1 (hx_rng 0).2 (hx_rng 1).1 (hx_rng 1).2 (hx_rng 5).1 (hx_rng 5).2]
    linarith
  | eta135Gt =>
    unfold checkCornerGuardB at hchk
    have hpos := QNorm.isPos_sound hchk
    rw [evalEta2DiffQ_toR] at hpos
    simp only [QNorm.sq_toR, QNorm.ofQR_toR] at hpos
    have hq : qEta134Sq.toR = (1.34 : ℝ) ^ 2 := by unfold qEta134Sq QNorm.toR; norm_num
    rw [hq] at hpos
    have hu := upsX_pos_4_8 (hlo_ge4 0) (by linarith [hlo_le 0, (hsq_x 0).2])
      (hlo_ge4 2) (by linarith [hlo_le 2, (hsq_x 2).2])
      (hlo_ge4 4) (by linarith [hlo_le 4, (hsq_x 4).2])
    have hgt : (1.34 : ℝ) ^ 2 <
        ((qrVal (cur.lo 0) : ℝ) * (qrVal (cur.lo 0) : ℝ)) *
        ((qrVal (cur.lo 2) : ℝ) * (qrVal (cur.lo 2) : ℝ)) *
        ((qrVal (cur.lo 4) : ℝ) * (qrVal (cur.lo 4) : ℝ)) /
        upsX ((qrVal (cur.lo 0) : ℝ) * (qrVal (cur.lo 0) : ℝ))
             ((qrVal (cur.lo 2) : ℝ) * (qrVal (cur.lo 2) : ℝ))
             ((qrVal (cur.lo 4) : ℝ) * (qrVal (cur.lo 4) : ℝ)) :=
      (lt_div_iff₀ hu).mpr (by linarith)
    have hmono := etaX_sq_mono_all (hlo_ge4 0) (hlo_le 0) (hsq_x 0).2
      (hlo_ge4 2) (hlo_le 2) (hsq_x 2).2 (hlo_ge4 4) (hlo_le 4) (hsq_x 4).2
    change etaAtEdgeLengths (x 0) (x 2) (x 4) ^ 2 > 1.34 ^ 2
    rw [eta_y_sq_eq (hx_rng 0).1 (hx_rng 0).2 (hx_rng 2).1 (hx_rng 2).2 (hx_rng 4).1 (hx_rng 4).2]
    linarith

/-- Soundness of `checkOrdGuardB a b cur`: `cur.hi a < cur.lo b` proves `x a < x b`. -/
theorem checkOrdGuardB_sound (a b : Fin 6) (cur : CBox6) (x : Fin 6 → ℝ)
    (hx : cur.mem x) (hchk : checkOrdGuardB a b cur = true) :
    x a < x b := by
  have hlt : (qrVal (cur.hi a) : ℝ) < (qrVal (cur.lo b) : ℝ) := by
    exact_mod_cast (qrVal_lt _ _).mp (by simpa only [checkOrdGuardB] using hchk)
  have h1 : x a ≤ (qrVal (cur.hi a) : ℝ) := (hx a).2
  have h2 : (qrVal (cur.lo b) : ℝ) ≤ x b := (hx b).1
  linarith

/-! ## 4. Multi-Variable Guarded Downward-Fermat Positivity (`pos_of_downward_fermat`) -/

/-- Left-endpoint Fermat lemma: if `g` minimizes on `[a, y]` at `z ∈ (a, y]` and `HasDerivAt g d z`,
then `d ≤ 0`. -/
private theorem hasDerivAt_nonpos_of_isMinOn_Icc {g : ℝ → ℝ} {a z d : ℝ}
    (haz : a < z) (hmin : ∀ t, a ≤ t → t ≤ z → g z ≤ g t)
    (hderiv : HasDerivAt g d z) : d ≤ 0 := by
  have htend := hderiv.tendsto_slope_zero_left
  have hev : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Iio 0), c⁻¹ • (g (z + c) - g z) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr haz)] with c hc
    have hge : g z ≤ g (z + c) := hmin (z + c) (by linarith [hc.1]) (by linarith [hc.2])
    simp only [smul_eq_mul]
    have hc_neg : c⁻¹ < 0 := inv_lt_zero.mpr hc.2
    nlinarith
  exact le_of_tendsto htend hev

/-- **Multi-Variable Guarded Downward-Fermat Positivity**:
For ANY coordinate subset `S : Finset (Fin 6)` and ANY downward-closed guard `G`:
if `0 < F ∨ G` holds on every lower face `y_k = a_k` (`k ∈ S`), AND at every point in `[a, b]`
either `0 < F y`, or `G y`, or some `k ∈ S` has `∂_k F(y) > 0`, then `0 < F y ∨ G y` on ALL of `[a,
b]`! -/
theorem pos_of_downward_fermat
    {F : (Fin 6 → ℝ) → ℝ} {G : (Fin 6 → ℝ) → Prop}
    {a b : Fin 6 → ℝ} {S : Finset (Fin 6)}
    (hF_cont : ContinuousOn F (Set.pi Set.univ fun i => Set.Icc (a i) (b i)))
    (hG_down : ∀ y z, (∀ i, a i ≤ z i ∧ z i ≤ y i) → (∀ i, y i ≤ b i) →
      (∀ i, i ∉ S → z i = y i) → G z → G y)
    (hfaces : ∀ k ∈ S, ∀ y, (∀ i, a i ≤ y i ∧ y i ≤ b i) → y k = a k → 0 < F y ∨ G y)
    (hbulk : ∀ y, (∀ i, a i ≤ y i ∧ y i ≤ b i) →
      0 < F y ∨ G y ∨ ∃ k ∈ S, ∃ d : ℝ, HasDerivAt (fun t => F (Function.update y k t)) d (y k) ∧ 0
        < d) :
    ∀ y, (∀ i, a i ≤ y i ∧ y i ≤ b i) → 0 < F y ∨ G y := by
  intro y hy
  by_cases hGy : G y
  · exact Or.inr hGy
  · left
    let K : Set (Fin 6 → ℝ) := Set.pi Set.univ fun i => Set.Icc (if i ∈ S then a i else y i) (y i)
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hyK : y ∈ K := by
      intro i _; dsimp only
      split_ifs <;> exact ⟨by linarith [(hy i).1], le_rfl⟩
    have hK_sub : K ⊆ Set.pi Set.univ fun i => Set.Icc (a i) (b i) := by
      intro z hz i _
      have hzi := hz i (Set.mem_univ i)
      dsimp only at hzi
      split_ifs at hzi
      · exact ⟨hzi.1, le_trans hzi.2 (hy i).2⟩
      · exact ⟨by linarith [(hy i).1, hzi.1], le_trans hzi.2 (hy i).2⟩
    obtain ⟨z, hzK, hzMin⟩ := hK_comp.exists_isMinOn ⟨y, hyK⟩ (hF_cont.mono hK_sub)
    have hz_ab : ∀ i, a i ≤ z i ∧ z i ≤ b i := fun i => hK_sub hzK i (Set.mem_univ i)
    have hz_le_y : ∀ i, a i ≤ z i ∧ z i ≤ y i := fun i => ⟨(hz_ab i).1, (hzK i (Set.mem_univ i)).2⟩
    have hz_fix : ∀ i, i ∉ S → z i = y i := fun i hi => by
      have hzi := hzK i (Set.mem_univ i)
      simp only [hi, ↓reduceIte] at hzi
      exact le_antisymm hzi.2 hzi.1
    have hGz : ¬ G z := fun h => hGy (hG_down y z hz_le_y (fun i => (hy i).2) hz_fix h)
    have hFz_le : F z ≤ F y := hzMin hyK
    by_cases hface : ∃ k ∈ S, z k = a k
    · obtain ⟨k, hkS, hzk⟩ := hface
      rcases hfaces k hkS z hz_ab hzk with hpos | hG
      · linarith
      · exact absurd hG hGz
    · push Not at hface
      rcases hbulk z hz_ab with hpos | hG | ⟨k, hkS, d, hderiv, hd_pos⟩
      · linarith
      · exact absurd hG hGz
      · have haz : a k < z k := lt_of_le_of_ne (hz_ab k).1 (Ne.symm (hface k hkS))
        have hmin_k : ∀ t, a k ≤ t → t ≤ z k → F z ≤ F (Function.update z k t) := by
          intro t hat htz
          have huK : Function.update z k t ∈ K := by
            intro i _
            by_cases hik : i = k
            · subst hik; simp only [Function.update_self, hkS, ↓reduceIte]
              exact ⟨hat, le_trans htz (hz_le_y i).2⟩
            · simp only [Function.update_of_ne hik]; exact hzK i (Set.mem_univ i)
          exact hzMin huK
        have hderiv' : HasDerivAt (fun t => F (Function.update z k t)) d (z k) := hderiv
        have hmin_k' : ∀ t, a k ≤ t → t ≤ z k →
            (fun t => F (Function.update z k t)) (z k) ≤ (fun t => F (Function.update z k t)) t :=
              by
          intro t hat htz; simp only [Function.update_eq_self]; exact hmin_k t hat htz
        have hd_nonpos := hasDerivAt_nonpos_of_isMinOn_Icc haz hmin_k' hderiv'
        linarith

/-- Convenience downward-closure of `yOfX rad2X x > 2` on ANY `S : Finset (Fin 6)`
via `HW_1..HW_6` (valid on `[2.4635, 2.6508] x [2, sqrt 8]^5` with `deltaX > 0`). -/
theorem rad2Gt2_downward {y z : Fin 6 → ℝ}
    (hy_dom : RestCornerDom y) (hz_dom : RestCornerDom z)
    (hle : ∀ i, z i ≤ y i)
    (hGz : yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2) :
    yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2 := by
  have hsq_z : ∀ i, (4 : ℝ) ≤ z i * z i ∧ z i * z i ≤ 8 := fun i =>
    ⟨by nlinarith [(hz_dom.2.2.1 i).1], sq_le_8_of_le_sqrt8 (by linarith [(hz_dom.2.2.1 i).1])
      (hz_dom.2.2.1 i).2⟩
  have hsq_y : ∀ i, (4 : ℝ) ≤ y i * y i ∧ y i * y i ≤ 8 := fun i =>
    ⟨by nlinarith [(hy_dom.2.2.1 i).1], sq_le_8_of_le_sqrt8 (by linarith [(hy_dom.2.2.1 i).1])
      (hy_dom.2.2.1 i).2⟩
  have hmono := H_mono_all
    (a := fun i => z i * z i) (b := fun i => y i * y i)
    (by have := hz_dom.1; nlinarith) (by have := hy_dom.2.1; have := (hy_dom.2.2.1 0).1; nlinarith)
    (fun i _ => (hsq_z i).1) (fun i _ => (hsq_y i).2)
    (fun i => by have := (hz_dom.2.2.1 i).1; have := hle i; nlinarith)
  have hdel_z := hz_dom.2.2.2
  have hdel_y := hy_dom.2.2.2
  simp only [yOfX, rad2X] at hGz hdel_z hdel_y ⊢
  rw [gt_iff_lt, lt_div_iff₀ (by linarith)] at hGz ⊢
  linarith

end Kepler.Nli.Engines.RestCompact
