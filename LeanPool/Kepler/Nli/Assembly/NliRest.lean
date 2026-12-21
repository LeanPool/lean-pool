/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks3
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks5
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks8
public import LeanPool.Kepler.Nli.Certs.Rqwuddu.Close
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.IntervalClose
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Close
public import LeanPool.Kepler.Nli.Certs.Backport3.IxpotpaFlat56Close
public import LeanPool.Kepler.Nli.Certs.Backport3.Backport3PolyClose
public import LeanPool.Kepler.Nli.Masters.RM1RestQ6
public import LeanPool.Kepler.Nli.Masters.RM2RestHQB0
public import LeanPool.Kepler.Nli.Masters.RM3bMQ1Sub
public import LeanPool.Kepler.Nli.Masters.RM5GlfSupercrit
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW1B
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW2
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW3

/-!
# Nli Rest

Kepler/Nli/Assembly/NliRest — Stage 1 Split (Component 1d: all 62 Rest inequalities).
  Wires Tier1Diet D2/W6 + Backport3 + Kepler 2.0 Parametric Masters (RM1/RM2/RM3b/RM5)
  + remaining 22 unique RestCompact theorems (True Standard Three).
-/

@[expose] public section

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-! ### Private W2b algebraic helpers (self-contained copy for `nliRestJSPEVYT`) -/
private theorem w2bsqrt2 :
    (1.4142:ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4143:ℝ) := by
  refine ⟨?_, ?_⟩
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · have h1 : Real.sqrt 2 ≤ Real.sqrt ((1.4143:ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt ((1.4143:ℝ)^2) = (1.4143:ℝ) := Real.sqrt_sq (by norm_num)
    linarith

/--
Flyspeck references: `marchalQuartic x < lfun x`.
(<unk>2 linearization: u = <unk>2 slope K(x) <unk> 0 to above 1.4143 Q in x = 1.225 −d)
. d-Certificate-Extension-Certificate-Designation Number).
-/
private theorem w2bMqLtLfun (x : ℝ) (hlo : (1.2:ℝ) ≤ x) (hhi : x ≤ (1.225:ℝ)) :
    marchalQuartic x < (1.26 - x) / (0.26:ℝ) := by
  obtain ⟨hsq2lb, hsq2ub⟩ := w2bsqrt2
  -- P(x) = (1.3254-x) (17x-9x2-3)
  have hp1 : (0.1004:ℝ) ≤ 1.3254 - x := by linarith only [hhi]
  have hp1n : (0:ℝ) ≤ 1.3254 - x := by linarith only [hp1]
  have hx2 : x ^ 2 ≤ 1.225 * x := by nlinarith only [hlo, hhi]
  have hp2 : (4.17:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith only [hx2, hlo]
  have hp2n : (0:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith only [hp2]
  -- K(x) = 1.627(1.26−x) − 0.26·P(x) ≤ 0
  have hPlo : (0.1004 * 4.17:ℝ) ≤ (1.3254 - x) * (17 * x - 9 * x ^ 2 - 3) :=
    mul_le_mul hp1 hp2 (by norm_num) hp1n
  have h126x : (1.627:ℝ) * (1.26 - x) ≤ 1.627 * 0.06 :=
    mul_le_mul_of_nonneg_left (by linarith only [hlo] : (1.26:ℝ) - x ≤ 0.06) (by norm_num)
  have hP26 : (0.26:ℝ) * (0.1004 * 4.17) ≤ 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) :=
    mul_le_mul_of_nonneg_left hPlo (by norm_num)
  have hKle : (0:ℝ) ≥ 1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) := by linarith only [h126x, hP26]
  -- Target expand + denominator constant merge
  unfold marchalQuartic hplus
  rw [show ((Real.sqrt 2 - x) * (x - 1.3254)) * (9 * x ^ 2 - 17 * x + 3)
        = (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) by ring,
      show ((Real.sqrt 2 - 1) * 5 * ((1.3254:ℝ) - 1)) = (Real.sqrt 2 - 1) * 1.627
        by rw [mul_assoc]; norm_num]
  -- Q Expand d-certificate at an angle x = 1.225 – d (coefficient accuracy, Python Fracing review)
  have hQexp : (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = 0.0022481772255 + 0.32376762589 * (1.225 - x)
        - 1.4589402152 * (1.225 - x)^2 - 0.635102 * (1.225 - x)^3
        + 2.34 * (1.225 - x)^4 := by ring
  have hd0 : (0:ℝ) ≤ 1.225 - x := by linarith only [hhi]
  have hd1 : 1.225 - x ≤ 0.025 := by linarith only [hlo]
  have hdsq : (1.225 - x)^2 ≤ 0.000625 := by nlinarith only [hd0, hd1]
  have hdcu : (1.225 - x)^3 ≤ 0.000015625 := by
    have hstep : (1.225 - x)^2 * (1.225 - x) ≤ 0.000625 * (1.225 - x) :=
      mul_le_mul_of_nonneg_right hdsq hd0
    rw [pow_succ]
    linarith only [hstep, hd1]
  have t1 : (0:ℝ) ≤ 0.32376762589 * (1.225 - x) := mul_nonneg (by norm_num) hd0
  have t2 : (0:ℝ) ≤ 2.34 * (1.225 - x)^4 := by positivity
  have t3 : (0:ℝ) ≤ -1.4589402152 * (1.225 - x)^2 + 0.0009118376345 := by
    linarith only [hdsq]
  have t4 : (0:ℝ) ≤ -0.635102 * (1.225 - x)^3 + 0.00000992346875 := by
    linarith only [hdcu]
  have hQ0 : (0:ℝ) < (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith only [hQexp, t1, t2, t3, t4]
  -- u-linear convergence: H(<unk>2) <unk> H(1.4143) = Q > 0
  have hsplit : (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
        - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
        + (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
            - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  have hprod : (0:ℝ) ≤ (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith only [hsq2ub]) hKle
  have hmain : (0:ℝ) < (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
      - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith only [hsplit, hQ0, hprod]
  -- Go to the denominator and finish it.
  have hDpos : (0:ℝ) < (Real.sqrt 2 - 1) * 1.627 :=
    mul_pos (by linarith only [hsq2lb]) (by norm_num)
  rw [div_lt_iff₀ hDpos, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0:ℝ) < 0.26)]
  have hcomm : (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) * 0.26
      = 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  linarith only [hcomm, hmain]

/--
w2b service: `hminus > 49/40` (spec equation + sign counter).
-/
private theorem w2bHminusGt : (49:ℝ)/40 < hminus := by
  obtain ⟨h12, h13, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push Not at hcon
  have h40 : ((49:ℝ)/40 : ℝ) = 1.225 := by norm_num
  have hbran : lmfun hminus = (1.26 - hminus) / (0.26:ℝ) := by
    have h0e : h0 = (1.26:ℝ) := rfl
    unfold lmfun
    rw [h0e, ite_eq_left (show hminus ≤ 1.26 by linarith),
        show ((1.26:ℝ) - 1) = (0.26:ℝ) by norm_num]
  rw [hbran] at hspec
  have hgap := w2bMqLtLfun hminus h12 (by linarith [hcon, h40])
  linarith

/--
W2b Service line: `3/2 < hminus²`((49/40)2 = 2401/1600 = 3/2 + 1/1600).
It can later be elevated to a public point of reference.
-/
private theorem w2bHminusSq : (3:ℝ)/2 < hminus ^ 2 := by
  have h1 : (49:ℝ)/40 * hminus < hminus * hminus :=
    mul_lt_mul_of_pos_right w2bHminusGt (by linarith [mi_hminus_prop.1])
  have h2 : ((49:ℝ)/40) * ((49:ℝ)/40) < (49:ℝ)/40 * hminus :=
    mul_lt_mul_of_pos_left w2bHminusGt (by norm_num)
  rw [pow_two]
  linarith [h1, h2]

/--
W2b service delivery: cross-phase multiplied by denominator (0 < denominator, not negative).
-/
private theorem w2bdivCross {A B U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (h : 0 ≤ B * U - A * V) : A / U ≤ B / V := by
  refine (div_le_iff₀ hU).mpr ?_
  have h2 : B / V * U = B * U / V := div_mul_eq_mul_div B V U
  rw [h2]
  exact le_div_iff₀ hV |>.mpr (by linarith)

/--
w2b service:upsX slot exchange symmetry.
-/
private theorem w2bhsymP (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

/--
w2b Service: `fun x => x*b*c/ups(x,b,c)` First slot sequence (discretion = factor length
(a1a2−(b-c)2)).
-/
private theorem w2betaStep1 (b c a1 a2 : ℝ) (hbc : 0 ≤ b * c) (hu1 : 0 < upsX a1 b c)
    (hu2 : 0 < upsX a2 b c) (h1 : a1 ≤ a2) (h2 : (b - c) ^ 2 ≤ a1 * a2) :
    a1 * b * c / upsX a1 b c ≤ a2 * b * c / upsX a2 b c := by
  have hkey : a2 * upsX a1 b c - a1 * upsX a2 b c
      = (a2 - a1) * (a1 * a2 - (b - c) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (a2 - a1) * (a1 * a2 - (b - c) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ b * c * ((a2 - a1) * (a1 * a2 - (b - c) ^ 2)) :=
    mul_nonneg hbc hnonneg
  have e1 : a2 * b * c * upsX a1 b c - a1 * b * c * upsX a2 b c
      = b * c * (a2 * upsX a1 b c - a1 * upsX a2 b c) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/--
W2b service: `fun z => a*b*z/ups(a,b,z)` 3rd slot sequence (same constant equation).
-/
private theorem w2betaStep3 (a b c1 c2 : ℝ) (hab : 0 ≤ a * b) (hu1 : 0 < upsX a b c1)
    (hu2 : 0 < upsX a b c2) (h1 : c1 ≤ c2) (h2 : (a - b) ^ 2 ≤ c1 * c2) :
    a * b * c1 / upsX a b c1 ≤ a * b * c2 / upsX a b c2 := by
  have hkey : c2 * upsX a b c1 - c1 * upsX a b c2
      = (c2 - c1) * (c1 * c2 - (a - b) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (c2 - c1) * (c1 * c2 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ a * b * ((c2 - c1) * (c1 * c2 - (a - b) ^ 2)) :=
    mul_nonneg hab hnonneg
  have e1 : a * b * c2 * upsX a b c1 - a * b * c1 * upsX a b c2
      = a * b * (c2 * upsX a b c1 - c1 * upsX a b c2) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/--
W2b Service: upsX in [6,8] 2x [4,8] slot constant (downline 72 - 16 = 56 > 0].
-/
private theorem w2bupsPos : ∀ x y z : ℝ, (6:ℝ) ≤ x → x ≤ 8 →
    (6:ℝ) ≤ y → y ≤ 8 → (4:ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith only [hyu, hz]
    have t2 : z - y ≤ 4 := by linarith only [hy, hzu]
    nlinarith only [t1, t2]
  have hmin : (12:ℝ) ≤ 2 * (y + z) - x := by linarith only [hxu, hy, hz]
  have hxn : (0:ℝ) ≤ x := by linarith only [hx]
  have hm : (6:ℝ) * 12 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul hx hmin (by norm_num) hxn
  have h72 : (72:ℝ) ≤ (6:ℝ) * 12 := by norm_num
  linarith only [hform, hyz, hm, h72]

/-! Component 1d: the remaining 62 `rest` leaves of the 81-entry non-`ox3q1h` list.
Each named theorem `nliRest*` corresponds 1-to-1 with a `bank_*` conjunction entry in
`PackingAuto21.pack_nonlinear_rest` (in `IdLists` registration order) and its projection
`proj_bank_*`; 60 entries are standard 6-variable boxes and 2 (`6096597438 a`, `ZTGIJCF0`)
are 1-variable boxes. The final conjunction `nliPackNonlinearRest` assembles all 62
verified proofs under True Standard Three. -/





theorem nliRest6096597438b : bank_6096597438b :=
  Kepler.Nli.Tier1Diet.IntervalClose.bank_6096597438b_proved

/--
rest 2/62: HOL ineq entry `6096597438 a` (ineq.hl:1650, 1 variable box
[1,1];PA21 `bank_6096597438a` / `proj_bank_6096597438a`).
Benbo closed: pure constant algorithm after `lfun 1 = 1` (`div_self`)
(0.591 − 0.0331·64 + 0.506 + 1 = −0.0214 < 0).
-/
theorem nliRest6096597438a : bank_6096597438a := by
  intro _h _hl _hh
  have hne : (h0 - 1 : ℝ) ≠ 0 := by norm_num [h0]
  have hlf : lfun 1 = 1 := by
    unfold lfun
    exact div_self hne
  rw [hlf]
  norm_num

/--
Flyspeck references: `1965189142 a`, ineq.hl:1598.
[1.0,1.26]×[3,34]×[1,1]⁴;PA21 `bank_1965189142a` /
`proj_bank_1965189142a`. Asset status: deferred-compute (`asnFnhk`)
Content, certificate is not in the library.** Achieved 2026-11-12** (biefjhu-tm-w2): certificate
launched
`Kepler.Interval.Cases.C1965189142aHull` (300 leaf `by decide +kernel`,
Flyspeck references: `Kepler.Text.packIneqABIEFJHUa`.
(PA22 `pka_bief_close` <unk> certificate positive).
--NEEDS: G4 Certificate Launch (~original ~ ~ realized); §2a Checklist main wave (nli 28+127)
- The rest remains unchanged.
-/
theorem nliRest1965189142a : bank_1965189142a :=
  Kepler.Nli.Tier1Diet.IntervalClose.bank_1965189142a_proved

/--
Rest 4/62: Hol ineq entry `1965189142 34` (ineq.hl:1587, box)
[1.0,1.26]×[1,1]⁵;PA21 `bank_1965189142x34` /
`proj_bank_1965189142x34`).
Benbo is closed: x1 <unk>1 to `lfunY1 … ≤ 1`, constant part 0.591 − 0.0331 = 0.5344
G4 certificates leading (over balance <unk>0.0284). Interval/Cases.C 1965189142x34) are redundant in
the library
(The adhesive inductive inductive wave, which is not dependent on the ingenuity closure).
-/
theorem nliRest1965189142x34 : bank_1965189142x34 := by
  intro x1 x2 x3 x4 x5 x6 h1l _h1h _h2l _h2h _h3l _h3h _h4l _h4h _h5l _h5h _h6l _h6h
  have hlf : lfunY1 x1 x2 x3 x4 x5 x6 ≤ 1 := by
    unfold lfunY1 lfun h0
    exact (div_le_one (by norm_num : (0 : ℝ) < 1.26 - 1)).mpr (by linarith)
  have hc : (0.591 : ℝ) - 0.0331 * 34 = -0.5344 := by norm_num
  linarith

private theorem w2bCorner_gt {A : ℝ} (hA : (6 : ℝ) < A) :
    (1.34 : ℝ) ^ 2 < A * A * 4 / (16 * A - 16) := by
  have hf : (0 : ℝ) ≤ (A - 6) * (5 * A - 6) :=
    mul_nonneg (sub_nonneg.mpr hA.le) (by linarith only [hA])
  have hpos16 : (0 : ℝ) < 16 * A - 16 := by linarith only [hA]
  rw [lt_div_iff₀ hpos16]
  nlinarith only [hf, hA]

private theorem w2bEtaBox_gt {A a b c : ℝ} (hA6 : (6 : ℝ) < A) (hA8 : A ≤ 8)
    (ha : A ≤ a) (hau : a ≤ 8) (hb : A ≤ b) (hbu : b ≤ 8)
    (hc : (4 : ℝ) ≤ c) (hcu : c ≤ 8) :
    (1.34 : ℝ) ^ 2 < a * b * c / upsX a b c := by
  have ha0 : 0 ≤ a := by linarith only [hA6, ha]
  have hb0 : 0 ≤ b := by linarith only [hA6, hb]
  have gA : (6 : ℝ) ≤ A := hA6.le
  have ga : (6 : ℝ) ≤ a := gA.trans ha
  have gb : (6 : ℝ) ≤ b := gA.trans hb
  have huabc : 0 < upsX a b c := w2bupsPos _ _ _ ga hau gb hbu hc hcu
  have huab4 : 0 < upsX a b 4 := w2bupsPos _ _ _ ga hau gb hbu (by norm_num) (by norm_num)
  have huAb4 : 0 < upsX A b 4 := w2bupsPos _ _ _ gA hA8 gb hbu (by norm_num) (by norm_num)
  have huAA4 : 0 < upsX A A 4 := w2bupsPos _ _ _ gA hA8 gA hA8 (by norm_num) (by norm_num)
  have huB44 : 0 < upsX b A 4 := w2bupsPos _ _ _ gb hbu gA hA8 (by norm_num) (by norm_num)
  have hab4 : (a - b) ^ 2 ≤ 4 * c := by
    have u1 : a - b ≤ 2 := by linarith only [hau, gb]
    have u2 : b - a ≤ 2 := by linarith only [hbu, ga]
    have s4 : (a - b) ^ 2 ≤ 4 := by nlinarith only [u1, u2]
    linarith only [s4, hc]
  have hsb4 : (b - 4) ^ 2 ≤ A * a := by
    have u1 : b - 4 ≤ 4 := by linarith only [hbu]
    have u2 : 4 - b ≤ 4 := by linarith only [gb]
    have s4 : (b - 4) ^ 2 ≤ 16 := by nlinarith only [u1, u2]
    have hAA : (16 : ℝ) ≤ A * a := by nlinarith only [gA, ha]
    linarith only [s4, hAA]
  have hss4 : (A - 4) ^ 2 ≤ A * b := by
    have u1 : A - 4 ≤ 4 := by linarith only [hA8]
    have u2 : 4 - A ≤ 4 := by linarith only [gA]
    have s4 : (A - 4) ^ 2 ≤ 16 := by nlinarith only [u1, u2]
    have hAA : (16 : ℝ) ≤ A * b := by nlinarith only [gA, hb]
    linarith only [s4, hAA]
  have s3 : a * b * 4 / upsX a b 4 ≤ a * b * c / upsX a b c :=
    w2betaStep3 _ _ _ _ (mul_nonneg ha0 hb0) huab4 huabc hc hab4
  have s2 : A * b * 4 / upsX A b 4 ≤ a * b * 4 / upsX a b 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg hb0 (by norm_num)) huAb4 huab4 ha hsb4
  have s1pre : A * A * 4 / upsX A A 4 ≤ b * A * 4 / upsX b A 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg (by linarith only [gA]) (by norm_num)) huAA4 huB44 hb hss4
  have s1 : A * A * 4 / upsX A A 4 ≤ A * b * 4 / upsX A b 4 := by
    have c1 : b * A * 4 / upsX b A 4 = A * b * 4 / upsX A b 4 := by
      rw [w2bhsymP b A 4]; ring
    linarith only [s1pre, c1]
  have hups4 : upsX A A 4 = 16 * A - 16 := by unfold upsX; ring
  have hcorner : (1.34 : ℝ) ^ 2 < A * A * 4 / upsX A A 4 := by
    rw [hups4]; exact w2bCorner_gt hA6
  linarith only [s1, s2, s3, hcorner]

/--
Flyspeck references: `JSPEVYT`, ineq.hl:1495.
[1,1]³×[2hmin,√8]²×[2,√8];PA21 `bank_JSPEVYT` / `proj_bank_JSPEVYT`).
Asset status:
**W2b Pure Lean Closed** (nli-w2b-hminus 2026-10-28): Same as CIHTIUM
(W2b block `3/2 < hminus²` + CJFZZDW slot-by-show smoothing): eta_y2 = a b.c/ups in
[4hminus 2, <unk>8] 2x [4, <unk>8] Three-step sequence to an angle (2hminus, 2hminus, 2), angular
point value
4 (4hminus2) 2/(16 4hminus 2-416) <unk> 9/5 > 1.342 metametric algorithm (9/5 factor)
Flyspeck references: `$S/nli-w2b-hminus/probe_jspevyt.log`.
`#print axioms Kepler.Assembly.nliRestJSPEVYT` = Standard III
(propext/choice/Quot. sound, zero sorryAx/native_decide).
The statement is not moved word for word (certify only + repeat w2b block).
-/
theorem nliRestJSPEVYT : bank_JSPEVYT := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨_h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0:ℝ) ≤ hminus := by linarith only [_h12]
  have hH : (3:ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6:ℝ) < 4 * hminus ^ 2 := by linarith only [hH]
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3:ℝ) ^ 2 := by nlinarith only [h13, hmn]
    linarith only [hsq]
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8n : (0:ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hsq2m : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
  have b4 : 4 * hminus ^ 2 ≤ y4 * y4 :=
    hsq2m ▸ mul_le_mul h4l h4l (by linarith only [hmn]) (by linarith only [hmn, h4l])
  have b4u : y4 * y4 ≤ 8 :=
    (mul_le_mul h4h h4h (by linarith only [hmn, h4l]) hs8n).trans_eq hs8
  have b5 : 4 * hminus ^ 2 ≤ y5 * y5 :=
    hsq2m ▸ mul_le_mul h5l h5l (by linarith only [hmn]) (by linarith only [hmn, h5l])
  have b5u : y5 * y5 ≤ 8 :=
    (mul_le_mul h5h h5h (by linarith only [hmn, h5l]) hs8n).trans_eq hs8
  have b6 : (4:ℝ) ≤ y6 * y6 := by nlinarith only [h6l]
  have b6u : y6 * y6 ≤ 8 :=
    (mul_le_mul h6h h6h (by linarith only [h6l]) hs8n).trans_eq hs8
  have hlt := w2bEtaBox_gt hA6 hA8 b4 b4u b5 b5u b6 b6u
  have hpos : 0 ≤ (y4 * y4) * (y5 * y5) * (y6 * y6) / upsX (y4 * y4) (y5 * y5) (y6 * y6) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg y4) (mul_self_nonneg y5)) (mul_self_nonneg
      y6))
      (w2bupsPos _ _ _ (hA6.le.trans b4) b4u (hA6.le.trans b5) b5u b6 b6u).le
  have heq : eta_y y4 y5 y6 ^ 2 = (y4 * y4) * (y5 * y5) * (y6 * y6) / upsX (y4 * y4) (y5 * y5) (y6 *
    y6) := by
    change Real.sqrt _ ^ 2 = _
    exact Real.sq_sqrt hpos
  linarith [hlt, heq]


/--
Rest 7/62: Hol ineq entry `IXPOTPA` (ineq.hl:1265, box)
[2hmin,2hplus]×[2,2hmin]²×[√8,4hmin]×[2,2hmin]²;PA21 `bank_IXPOTPA` /
Flyspeck references: `proj_bank_IXPOTPA`, `IXPOTPA_MERGED`.
Asset status: deferred-compute (certificate is not in the library).
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestIXPOTPA : bank_IXPOTPA :=
  Kepler.Nli.Backport3.IxpotpaFlat56Close.nliRestIXPOTPA

/--
Rest 8/62: Hol ineq entry `TXQTPVC` (ineq.hl:1241, box)
[2hmin,2hplus]×[2,2hmin]²×[2,√8]×[2,2hmin]²;PA21 `bank_TXQTPVC` /
Flyspeck references: `proj_bank_TXQTPVC`, `TXQTPVC_MERGED`.
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestTXQTPVC : bank_TXQTPVC :=
  Kepler.Nli.RestCompact.CloseW2.nliRestTXQTPVC

/--
Rest 11/62: Hol ineq entry `PEMKWKU` (ineq.hl:1169, box)
[2hmin,2hplus]×[2,√8]×[2,2hmin]×[2,√8]×[2,2hmin]×[2,√8];PA21
`bank_PEMKWU` / `proj_bank_PEMKWU`. Asset status: paid-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestPEMKWU : bank_PEMKWU :=
  Kepler.Nli.RestCompact.CloseW2.nliRestPEMKWU

/--
Rest 12/62: Hol ineq entry `TEWNSCJ` (ineq.hl:1146, box)
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]²;PA21 `bank_TEWNSCJ` /
`proj_bank_TEWNSCJ` — PA25 `TEWNSCJ_MERGED` Consumed, rad/he1/he2 bridge
`p25_gamma23Full8X_yOfX_eq` in position. Asset status: paid-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestTEWNSCJ : bank_TEWNSCJ :=
  Kepler.Nli.RestCompact.CloseW2.nliRestTEWNSCJ

/--
Rest 13/62: Hol ineq entry `QITNPEA 5400790175 b` (ineq.hl:1121, box)
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²;PA21
`bank_QITNPEA5400790175b` / `proj_bank_QITNPEA5400790175b`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA5400790175b : bank_QITNPEA5400790175b :=
  Kepler.Nli.Masters.RM2_RestHQB0.nliRestQITNPEA5400790175b_proved

/--
rest 14/62:HOL ineq entry `QITNPEA 5400790175 a`(ineq.hl:1103,
box with rest 13; PA21 `bank_QITNPEA5400790175a`/
`proj_bank_QITNPEA5400790175a`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA5400790175a : bank_QITNPEA5400790175a :=
  Kepler.Nli.RestCompact.CloseW3.nliRestQITNPEA5400790175a

/--
Rest 15/62: Hol ineq entry `QITNPEA 3848804089` (ineq.hl:1059, box)
[2hmin,2hplus]×[2,2hmin]⁵;PA21 `bank_QITNPEA3848804089` /
`proj_bank_QITNPEA3848804089`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA3848804089 : bank_QITNPEA3848804089 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestQITNPEA3848804089_proved

/--
rest 17/62: Hol ineq entry `QITNPEA 6206775865` (ineq.hl:1023, same box)
rest 15;PA21 `bank_QITNPEA6206775865` / `proj_bank_QITNPEA6206775865`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA6206775865 : bank_QITNPEA6206775865 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestQITNPEA6206775865_proved

/--
Rest 18/62: Hol ineq entry `QITNPEA 5653753305` (ineq.hl:1004, box)
[2hmin,2hplus]×[2,2hmin]⁵;PA21 `bank_QITNPEA5653753305` /
`proj_bank_QITNPEA5653753305`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA5653753305 : bank_QITNPEA5653753305 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestQITNPEA5653753305_proved

/--
Rest 19/62: Hol ineq entry `BIXPCGW 9455898160` (ineq.hl:985, box)
[2hmin, 2hplus] x [2,2hmin] 5, HOL literally `-- #0.00569` double negative; PA21
`bank_BIXPCGW9455898160` / `proj_bank_BIXPCGW9455898160`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestBIXPCGW9455898160 : bank_BIXPCGW9455898160 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestBIXPCGW9455898160_proved

/--
Rest 20/62: Hol ineq entry `FWGKMBZ` (ineq.hl:967, box)
[2hmin,2hplus]×[2,√8]⁵;PA21 `bank_FWGKMBZ` / `proj_bank_FWGKMBZ`).

Certificate (nli A1 Drive, 2026-10-22): Certificate in library G4
`Kepler.Interval.Cases.CFWGKMBZ` (605 + Base, 205,418,
`CFWGKMBZ_pos`) Paste via `evalReal` (Certificate expression = `yOfX deltaX`, all multiple)
Flyspeck references: `mi_hminus_prop`.
-/
theorem nliRestFWGKMBZ : bank_FWGKMBZ :=
  Kepler.Nli.Tier1Diet.IntervalClose.bank_FWGKMBZ_proved

/--
rest 21/62:HOL ineq entry `FHBVYXZ b`(ineq.hl:942;PA21
`bank_FHBVYXZb` / `proj_bank_FHBVYXZb`. Asset status: paid-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestFHBVYXZb : bank_FHBVYXZb :=
  Kepler.Nli.RestCompact.CloseW0.nliRestFHBVYXZb

/--
rest 23/62:HOL ineq entry `FHBVYXZv2 a`(ineq.hl:888;PA21
`bank_FHBVYXZv2a` / `proj_bank_FHBVYXZv2a`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestFHBVYXZv2a : bank_FHBVYXZv2a :=
  Kepler.Nli.RestCompact.CloseW3.nliRestFHBVYXZv2a

/--
rest 22/62:HOL ineq entry `FHBVYXZ a`(ineq.hl:914;PA21
`bank_FHBVYXZa` / `proj_bank_FHBVYXZa`. Asset status:** by eco-truth**
(fhb-sym-split-w1, 2026-12-01) by `Kepler.Text.fhb_a_of_v2a` (sym23)
No change + `0.0057 > 0`, Standard 300 `sorryAx`) direct by rest 23
`nliRestFHBVYXZv2a` extrapolates, no independent debt leaves (coding down below)
`nliPackNonlinearRest` remains 22 #23; to be `nliRestFHBVYXZv2a`
After the closure of the `fhb-hybrid-pilot-w1`, both are simultaneously standard three.
-/
theorem nliRestFHBVYXZa : bank_FHBVYXZa := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hv := nliRestFHBVYXZv2a y1 y3 y2 y4 y6 y5 h1 h1' h3 h3' h2 h2' h4 h4' h6 h6' h5 h5'
  have hinv := Kepler.Nli.Engines.RestCompact.v4_perm_invariants
    Kepler.Nli.Engines.OxCompact.cOxIdx1 (Or.inl rfl)
    (Kepler.Nli.Engines.OxCompact.vec6 y1 y3 y2 y4 y6 y5)
  have hgsym := hinv.2.2.2.1
  have hrsym := hinv.2.1
  simp only [Kepler.Nli.Engines.RestCompact.permAct, Kepler.Nli.Engines.OxCompact.cOxIdx1,
    Kepler.Nli.Engines.OxCompact.vec6] at hgsym hrsym
  rcases hv with hg | hr | he
  · exact Or.inl (by rw [hgsym]; linarith)
  · exact Or.inr (Or.inl (by rw [hrsym]; exact hr))
  · exact Or.inr (Or.inr he)

/--
Rest 24/62: Hol ineq entry `QITNPEA 2134082733` (ineq.hl:864, box)
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²;PA21
`bank_QITNPEA2134082733` / `proj_bank_QITNPEA2134082733`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA2134082733 : bank_QITNPEA2134082733 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestQITNPEA2134082733

/--
rest 25/62:HOL idv `QITNPEA1 2 2 9063653052 A`(ineq.hl:845-862
make_F4/add_QITNPEA1 cycle;PA21 `bank_QITNPEA1_2_2 = bank_QITNPEA1tmpl
2 ` / `proj_bank_QITNPEA1_2_2`. Asset status:deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA1_2_2 : bank_QITNPEA1_2_2 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_2

/--
rest 26/62: Hol idv `QITNPEA1 2 1 9063653052 A` (same cycle; PA21)
`bank_QITNPEA1_2_1` / `proj_bank_QITNPEA1_2_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA1_2_1 : bank_QITNPEA1_2_1 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_1

/--
Rest 27/62: HOL idv `QITNPEA1 2 0 9063653052 A` (same cycle; PA21)
`bank_QITNPEA1_2_0` / `proj_bank_QITNPEA1_2_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA1_2_0 : bank_QITNPEA1_2_0 :=
  Kepler.Nli.Masters.RM3b_MQ1Sub.nliRestQITNPEA1_2_0_proved

/--
Rest 28/62: Hol idv `QITNPEA1 1 2 9063653052 A` (same cycle; PA21)
`bank_QITNPEA1_1_2` / `proj_bank_QITNPEA1_1_2`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2 :=
  Kepler.Nli.Tier1Diet.W64b5b.nliRestQITNPEA1_1_2

/--
rest 29/62: Hol idv `QITNPEA1 1 1 9063653052 A` (same cycle; PA21)
`bank_QITNPEA1_1_1` / `proj_bank_QITNPEA1_1_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA1_1_1 : bank_QITNPEA1_1_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestQITNPEA1_1_1

/--
Rest 30/62: HOL idv `QITNPEA1 1 0 9063653052 A` (same cycle; PA21)
`bank_QITNPEA1_1_0` / `proj_bank_QITNPEA1_1_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA1_1_0 : bank_QITNPEA1_1_0 :=
  Kepler.Nli.Masters.RM3b_MQ1Sub.nliRestQITNPEA1_1_0_proved

/--
Rest 31/62: Hol ineq entry `QITNPEA 9939613598` (ineq.hl:798, box)
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]²;PA21
`bank_QITNPEA9939613598` / `proj_bank_QITNPEA9939613598`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestQITNPEA9939613598 : bank_QITNPEA9939613598 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestQITNPEA9939613598

/--
Flyspeck references: `BIXPCGW 7274157868 a`, ineq.hl:776.
rest 31;PA21 `bank_BIXPCGW7274157868a` /
`proj_bank_BIXPCGW7274157868a`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestBIXPCGW7274157868a : bank_BIXPCGW7274157868a :=
  Kepler.Nli.RestCompact.CloseW0.nliRestBIXPCGW7274157868a

/--
Flyspeck references: `BIXPCGW 1738910218 a2`, ineq.hl:739.
Same as rest 33; PA21 `bank_BIXPCGW1738910218a2`/
`proj_bank_BIXPCGW1738910218a2`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliRestBIXPCGW1738910218a2

/--
Rest 35/62: Hol ineq entry `BIXPCGW 7080972881 a2` (ineq.hl:721, box)
[2hmin,2hplus]×[2hmin,√8]×[2,√8]⁴;PA21 `bank_BIXPCGW7080972881a2` /
`proj_bank_BIXPCGW7080972881a2`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliRestBIXPCGW7080972881a2

/--
Flyspeck references: `BIXPCGW 6652007036 a2`, ineq.hl:701.
[2hmin,2hplus]×[2,√8]⁵;PA21 `bank_BIXPCGW6652007036a2` /
`proj_bank_BIXPCGW6652007036a2`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliRestBIXPCGW6652007036a2

/--
rest 38/62:HOL ineq entry `GLFVCVK4 2477216213 y4supercrit`
(ineq.hl:649, boxes [2hmin, 2hplus] x [2,2hn] x [2,2hmin] x [2hplus,8] x
[2,2hmin]²;PA21 `bank_GLFVCVK4y4supercrit` /
`proj_bank_GLFVCVK4y4supercrit`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestGLFVCVK4y4supercrit : bank_GLFVCVK4y4supercrit :=
  Kepler.Nli.Masters.RM5_GlfSupercrit.nliRestGLFVCVK4y4supercrit_proved

/--
Rest 40/62: Hol ineq entry `GLFVCVK4a 8328676778` (ineq.hl:586, box)
[2hmin,2hplus]×[2,2hmin]²×[2hmin,2hplus]×[2,2hmin]²;PA21
`bank_GLFVCVK4a8328676778` / `proj_bank_GLFVCVK4a8328676778`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestGLFVCVK4a8328676778 : bank_GLFVCVK4a8328676778 :=
  Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved

/--
Rest 41/62: Hol ineq entry `GLFVCVK4 2477216213` (ineq.hl:559, box)
[2hmin,2hplus]×[2,√8]⁵;PA21 `bank_GLFVCVK4` / `proj_bank_GLFVCVK4`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestGLFVCVK4 : bank_GLFVCVK4 :=
  Kepler.Nli.RestCompact.CloseW1B.nliRestGLFVCVK4

/--
Flyspeck references: `MKFKQWU`, ineq.hl:502.
[2hmin,2hplus]×[2hmin,√8]²×[2,√8]×[2hmin,√8]²;PA21 `bank_MKFKQWU` /
`proj_bank_MKFKQWU`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestMKFKQWU : bank_MKFKQWU :=
  Kepler.NliBanks3.nliRestMKFKQWU

/--
rest 44/62:HOL idv `ZTGIJCF4 1 1 1 1 1821661595`(ineq.hl:486-499
make_F4 loop; PA21 `bank_ZTGIJCF4_1_1_1_1 = bank_ZTGIJCF4tmpl 1 1 1 1`/
`proj_bank_ZTGIJCF4_1_1_1_1`). Asset status: spent-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_1_1_1 : bank_ZTGIJCF4_1_1_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_1

/--
rest 45/62: HOL idv `ZTGIJCF4 1 1 1 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_1_1_1_0` / `proj_bank_ZTGIJCF4_1_1_1_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_1_1_0 : bank_ZTGIJCF4_1_1_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_0

/--
rest 46/62: HOL idv `ZTGIJCF4 1 1 0 1 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_1_1_0_1` / `proj_bank_ZTGIJCF4_1_1_0_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_1_0_1 : bank_ZTGIJCF4_1_1_0_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_0_1

/--
rest 47/62: HOL idv `ZTGIJCF4 1 1 0 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_1_1_0_0` / `proj_bank_ZTGIJCF4_1_1_0_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_1_0_0 : bank_ZTGIJCF4_1_1_0_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_1_1_0_0

/--
Rest 48/62: HOL idv `ZTGIJCF4 1 0 1 1 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_1_0_1_1` / `proj_bank_ZTGIJCF4_1_0_1_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_0_1_1 : bank_ZTGIJCF4_1_0_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_1

/--
rest 49/62: HOL idv `ZTGIJCF4 1 0 1 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_1_0_1_0` / `proj_bank_ZTGIJCF4_1_0_1_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_0_1_0 : bank_ZTGIJCF4_1_0_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_0

/--
rest 50/62: Hol idv `ZTGIJCF4 1 0 0 1 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_1_0_0_1` / `proj_bank_ZTGIJCF4_1_0_0_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_0_0_1 : bank_ZTGIJCF4_1_0_0_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_1_0_0_1

/--
Rest 51/62: Hol idv `ZTGIJCF4 1 0 0 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_1_0_0_0` / `proj_bank_ZTGIJCF4_1_0_0_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_1_0_0_0 : bank_ZTGIJCF4_1_0_0_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_1_0_0_0

/--
Rest 52/62: HOL idv `ZTGIJCF4 0 1 1 1 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_1_1_1` / `proj_bank_ZTGIJCF4_0_1_1_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_1_1_1 : bank_ZTGIJCF4_0_1_1_1 :=
  Kepler.NliBanks5.nliRestZTGIJCF4_0_1_1_1

/--
Rest 53/62: Hol idv `ZTGIJCF4 0 1 1 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_1_1_0` / `proj_bank_ZTGIJCF4_0_1_1_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_1_1_0 : bank_ZTGIJCF4_0_1_1_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_1_1_0

/--
rest 54/62: HOL idv `ZTGIJCF4 0 1 0 1 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_1_0_1` / `proj_bank_ZTGIJCF4_0_1_0_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_1_0_1 : bank_ZTGIJCF4_0_1_0_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_1_0_1

/--
rest 55/62: HOL idv `ZTGIJCF4 0 1 0 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_1_0_0` / `proj_bank_ZTGIJCF4_0_1_0_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_1_0_0 : bank_ZTGIJCF4_0_1_0_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_1_0_0

/--
rest 56/62: HOL idv `ZTGIJCF4 0 0 1 1 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_0_1_1` / `proj_bank_ZTGIJCF4_0_0_1_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_0_1_1 : bank_ZTGIJCF4_0_0_1_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_0_1_1

/--
rest 57/62: Hol idv `ZTGIJCF4 0 0 1 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_0_1_0` / `proj_bank_ZTGIJCF4_0_0_1_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_0_1_0 : bank_ZTGIJCF4_0_0_1_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_0_1_0

/--
rest 58/62: Hol idv `ZTGIJCF4 0 0 0 1 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_0_0_1` / `proj_bank_ZTGIJCF4_0_0_0_1`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_0_0_1 : bank_ZTGIJCF4_0_0_0_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_0_0_1

/--
rest 59/62: Hol idv `ZTGIJCF4 0 0 0 0 1821661595` (same cycle; PA21)
`bank_ZTGIJCF4_0_0_0_0` / `proj_bank_ZTGIJCF4_0_0_0_0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestZTGIJCF4_0_0_0_0 : bank_ZTGIJCF4_0_0_0_0 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestZTGIJCF4_0_0_0_0_proved

/--
Flyspeck references: `GCKBQEA`, ineq.hl:1352.
[2hmin,2hplus]×[2,√8]⁵;PA21 `bank_GCKBQEA` / `proj_bank_GCKBQEA`).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestGCKBQEA : bank_GCKBQEA :=
  Kepler.NliBanks8.nliRestGCKBQEA

/--
Flyspeck references: `RQWUDDU`, ineq.hl:1332.
PA21 `bank_RQWUDDU` / `proj_bank_RQWUDDU`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliRestRQWUDDU : bank_RQWUDDU :=
  Kepler.Nli.Rqwuddu.rqwudduClosed

/--
1d Body: 62 rest leaf visible assembly (photo PA21)
`pack_nonlinear_rest` Align by place, bits = IdLists registration; each component =
Flyspeck references: `proj_bank_*`.
- NEEDS: Unindependent debt - Bones debt flows only from 59 open components above.
-/
theorem nliPackNonlinearRest : pack_nonlinear_rest :=
  ⟨nliRest6096597438b, nliRest6096597438a, nliRest1965189142a,
    nliRest1965189142x34, nliRestJSPEVYT, nliRestIXPOTPA, nliRestTXQTPVC,
    nliRestPEMKWU, nliRestTEWNSCJ, nliRestQITNPEA5400790175b,
    nliRestQITNPEA5400790175a, nliRestQITNPEA3848804089,
    nliRestQITNPEA6206775865, nliRestQITNPEA5653753305,
    nliRestBIXPCGW9455898160, nliRestFWGKMBZ, nliRestFHBVYXZb,
    nliRestFHBVYXZa, nliRestFHBVYXZv2a, nliRestQITNPEA2134082733,
    nliRestQITNPEA1_2_2, nliRestQITNPEA1_2_1, nliRestQITNPEA1_2_0,
    nliRestQITNPEA1_1_2, nliRestQITNPEA1_1_1, nliRestQITNPEA1_1_0,
    nliRestQITNPEA9939613598, nliRestBIXPCGW7274157868a,
    nliRestBIXPCGW1738910218a2, nliRestBIXPCGW7080972881a2,
    nliRestBIXPCGW6652007036a2,
    nliRestGLFVCVK4y4supercrit,
    nliRestGLFVCVK4a8328676778, nliRestGLFVCVK4,
    nliRestMKFKQWU, nliRestZTGIJCF4_1_1_1_1, nliRestZTGIJCF4_1_1_1_0,
    nliRestZTGIJCF4_1_1_0_1, nliRestZTGIJCF4_1_1_0_0,
    nliRestZTGIJCF4_1_0_1_1, nliRestZTGIJCF4_1_0_1_0,
    nliRestZTGIJCF4_1_0_0_1, nliRestZTGIJCF4_1_0_0_0,
    nliRestZTGIJCF4_0_1_1_1, nliRestZTGIJCF4_0_1_1_0,
    nliRestZTGIJCF4_0_1_0_1, nliRestZTGIJCF4_0_1_0_0,
    nliRestZTGIJCF4_0_0_1_1, nliRestZTGIJCF4_0_0_1_0,
    nliRestZTGIJCF4_0_0_0_1, nliRestZTGIJCF4_0_0_0_0,
    nliRestGCKBQEA, nliRestRQWUDDU⟩

end Kepler.Assembly
