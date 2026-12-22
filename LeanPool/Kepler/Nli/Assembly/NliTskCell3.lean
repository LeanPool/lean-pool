/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Kepler/Nli/Assembly/NliTskCell3 — Stage 1 Split (Component 1a/1b/1c: Cell3 + Tsk + Grk).
  Preserves exact `Kepler.Assembly` theorem names & types with True Standard Three.
-/
module

public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

public import LeanPool.Kepler.Nli.Certs.TskCell3.TskGxsa
public import LeanPool.Kepler.Nli.Certs.TskCell3.TskRibSharp
public import LeanPool.Kepler.Nli.Certs.TskCell3.Cell3Sound
public import LeanPool.Kepler.Nli.Certs.TskCell3.Cell3Close
public import LeanPool.Kepler.Nli.Certs.TskCell3.WkgXllClose
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Close
public import LeanPool.Kepler.Nli.Certs.Backport3.IyouSharpV2Close
public import LeanPool.Kepler.Nli.Certs.Backport3.Backport3PolyClose
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW1A

/-! Per-entry decomposition of Components 1a (`cell3_bank`, 7 entries) and 1b (`tsk_bank`,
10 entries). Each named theorem `nliCell3<NAME>` / `nliTsk<NAME>` corresponds 1-to-1 with
its `bank_*` definition in `PackingAuto21` in exact conjunction order (`cell3_hyp` and
`tsk_hyp` from `merge_ineq.hl`), all closed under True Standard Three. -/

@[expose] public section

open Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-! #### Component 1/6 `pack_nonlinear_non_ox3q1h` (81 entries: 7 `cell3` + 10 `TSKAJXY` + 2
`GRKIBMP` + 62 `rest`) -/

/-- Flyspeck QZECFIC at weight zero, checked by the covering interval certificates. -/
theorem nliCell3QZECFICwt0 : bankQZECFICwt0 :=
  Kepler.Nli.Tier1Diet.W64b5b.nliCell3QZECFICwt0

/--
1a 2/7:HOL ineq entry `QZECFIC wt0 corner`(ineq.hl:1389;PA21
`bank_QZECFICwt0corner`, Box [1,1]3x [2,2.01]3. Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliCell3QZECFICwt0corner : bankQZECFICwt0corner :=
  Kepler.Nli.TskCell3.nliCell3QZECFICwt0corner

/-- The QZECFIC weight-zero case with the upper interval ending at `√8`. -/
theorem nliCell3QZECFICwt0sqrt8 : bankQZECFICwt0sqrt8 :=
  Kepler.Nli.TskCell3.nliCell3QZECFICwt0sqrt8

/-- The Flyspeck QZECFIC weight-one inequality (`ineq.hl:1425`). -/
theorem nliCell3QZECFICwt1 : bankQZECFICwt1 :=
  Kepler.Nli.Tier1Diet.W64b5b.nliCell3QZECFICwt1

/-- The Flyspeck QZECFIC weight-two inequality (`ineq.hl:1443`). -/
theorem nliCell3QZECFICwt2A : bankQZECFICwt2A :=
  Kepler.Nli.TskCell3.nliCell3QZECFICwt2A


/-! ## W2b Helpers: Lower Bound on `hminus` and Slot-Wise Monotonicity of `eta_y^2` on `[2*hminus,
sqrt 8]` -/

/-- Rational lower and upper bounds on the square root of two. -/
private theorem w2bsqrt2 :
    (1.4142 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4143 : ℝ) := by
  refine ⟨?_, ?_⟩
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · have h1 : Real.sqrt 2 ≤ Real.sqrt ((1.4143 : ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt ((1.4143 : ℝ)^2) = (1.4143 : ℝ) := Real.sqrt_sq (by norm_num)
    linarith

/-- On the interval `[1.2, 1.225]`, the Marchal quartic lies below `lfun`. -/
private theorem w2bMqLtLfun (x : ℝ) (hlo : (1.2 : ℝ) ≤ x) (hhi : x ≤ (1.225 : ℝ)) :
    marchalQuartic x < (1.26 - x) / (0.26 : ℝ) := by
  obtain ⟨hsq2lb, hsq2ub⟩ := w2bsqrt2
  -- P(x) = (1.3254-x) (17x-9x2-3)
  have hp1 : (0.1004 : ℝ) ≤ 1.3254 - x := by linarith only [hhi]
  have hp1n : (0 : ℝ) ≤ 1.3254 - x := by linarith only [hp1]
  have hx2 : x ^ 2 ≤ 1.225 * x := by nlinarith only [hlo, hhi]
  have hp2 : (4.17 : ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith only [hx2, hlo]
  have hp2n : (0 : ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith only [hp2]
  -- K(x) = 1.627(1.26−x) − 0.26·P(x) ≤ 0
  have hPlo : (0.1004 * 4.17 : ℝ) ≤ (1.3254 - x) * (17 * x - 9 * x ^ 2 - 3) :=
    mul_le_mul hp1 hp2 (by norm_num) hp1n
  have h126x : (1.627 : ℝ) * (1.26 - x) ≤ 1.627 * 0.06 :=
    mul_le_mul_of_nonneg_left (by linarith only [hlo] : (1.26 : ℝ) - x ≤ 0.06) (by norm_num)
  have hP26 : (0.26 : ℝ) * (0.1004 * 4.17) ≤ 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) :=
    mul_le_mul_of_nonneg_left hPlo (by norm_num)
  have hKle : (0 : ℝ) ≥ 1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) := by linarith only [h126x, hP26]
  -- Target expand + denominator constant merge
  unfold marchalQuartic hplus
  rw [show ((Real.sqrt 2 - x) * (x - 1.3254)) * (9 * x ^ 2 - 17 * x + 3)
        = (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) by ring,
      show ((Real.sqrt 2 - 1) * 5 * ((1.3254 : ℝ) - 1)) = (Real.sqrt 2 - 1) * 1.627
        by rw [mul_assoc]; norm_num]
  -- Q Expand d-certificate at an angle x = 1.225 – d (coefficient accuracy, Python Fracing review)
  have hQexp : (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = 0.0022481772255 + 0.32376762589 * (1.225 - x)
        - 1.4589402152 * (1.225 - x)^2 - 0.635102 * (1.225 - x)^3
        + 2.34 * (1.225 - x)^4 := by ring
  have hd0 : (0 : ℝ) ≤ 1.225 - x := by linarith only [hhi]
  have hd1 : 1.225 - x ≤ 0.025 := by linarith only [hlo]
  have hdsq : (1.225 - x)^2 ≤ 0.000625 := by nlinarith only [hd0, hd1]
  have hdcu : (1.225 - x)^3 ≤ 0.000015625 := by
    have hstep : (1.225 - x)^2 * (1.225 - x) ≤ 0.000625 * (1.225 - x) :=
      mul_le_mul_of_nonneg_right hdsq hd0
    rw [pow_succ]
    linarith only [hstep, hd1]
  have t1 : (0 : ℝ) ≤ 0.32376762589 * (1.225 - x) := mul_nonneg (by norm_num) hd0
  have t2 : (0 : ℝ) ≤ 2.34 * (1.225 - x)^4 := by positivity
  have t3 : (0 : ℝ) ≤ -1.4589402152 * (1.225 - x)^2 + 0.0009118376345 := by
    linarith only [hdsq]
  have t4 : (0 : ℝ) ≤ -0.635102 * (1.225 - x)^3 + 0.00000992346875 := by
    linarith only [hdcu]
  have hQ0 : (0 : ℝ) < (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith only [hQexp, t1, t2, t3, t4]
  -- Use the rational upper bound on the square root of two in the linear term.
  have hsplit : (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
        - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
        + (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
            - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  have hprod : (0 : ℝ) ≤ (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith only [hsq2ub]) hKle
  have hmain : (0 : ℝ) < (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
      - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith only [hsplit, hQ0, hprod]
  -- Go to the denominator and finish it.
  have hDpos : (0 : ℝ) < (Real.sqrt 2 - 1) * 1.627 :=
    mul_pos (by linarith only [hsq2lb]) (by norm_num)
  rw [div_lt_iff₀ hDpos, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.26)]
  have hcomm : (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) * 0.26
      = 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  linarith only [hcomm, hmain]

/--
w2b service: `hminus > 49/40` (spec equation + sign counter).
-/
private theorem w2bHminusGt : (49 : ℝ)/40 < hminus := by
  obtain ⟨h12, h13, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push Not at hcon
  have h40 : ((49 : ℝ)/40 : ℝ) = 1.225 := by norm_num
  have hbran : lmfun hminus = (1.26 - hminus) / (0.26 : ℝ) := by
    have h0e : h0 = (1.26 : ℝ) := rfl
    unfold lmfun
    rw [h0e, ite_eq_left (show hminus ≤ 1.26 by linarith),
        show ((1.26 : ℝ) - 1) = (0.26 : ℝ) by norm_num]
  rw [hbran] at hspec
  have hgap := w2bMqLtLfun hminus h12 (by linarith [hcon, h40])
  linarith

/--
W2b Service line: `3/2 < hminus²`((49/40)2 = 2401/1600 = 3/2 + 1/1600).
It can later be elevated to a public point of reference.
-/
private theorem w2bHminusSq : (3 : ℝ)/2 < hminus ^ 2 := by
  have h1 : (49 : ℝ)/40 * hminus < hminus * hminus :=
    mul_lt_mul_of_pos_right w2bHminusGt (by linarith [mi_hminus_prop.1])
  have h2 : ((49 : ℝ)/40) * ((49 : ℝ)/40) < (49 : ℝ)/40 * hminus :=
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
private theorem w2bupsPos : ∀ x y z : ℝ, (6 : ℝ) ≤ x → x ≤ 8 →
    (6 : ℝ) ≤ y → y ≤ 8 → (4 : ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith only [hyu, hz]
    have t2 : z - y ≤ 4 := by linarith only [hy, hzu]
    nlinarith only [t1, t2]
  have hmin : (12 : ℝ) ≤ 2 * (y + z) - x := by linarith only [hxu, hy, hz]
  have hxn : (0 : ℝ) ≤ x := by linarith only [hx]
  have hm : (6 : ℝ) * 12 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul hx hmin (by norm_num) hxn
  have h72 : (72 : ℝ) ≤ (6 : ℝ) * 12 := by norm_num
  linarith only [hform, hyz, hm, h72]

/--
Flyspeck CIHTIUM (`ineq.hl:1462`). Compare the squared circumradius to the box corner using the
lower bound on `hminus`.
-/
theorem nliCell3CIHTIUM : bankCIHTIUM := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0 : ℝ) ≤ hminus := by linarith only [h12]
  have hH : (3 : ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6 : ℝ) < 4 * hminus ^ 2 := by linarith only [hH]
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3 : ℝ) ^ 2 := by nlinarith only [h13, hmn]
    linarith only [hsq]
  -- Each squared edge lies between `4 * hminus ^ 2` and `8`.
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8n : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hsq2m : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
  have b4 : 4 * hminus ^ 2 ≤ y4 * y4 :=
    hsq2m ▸ mul_le_mul h4l h4l (by linarith only [hmn]) (by linarith only [hmn, h4l])
  have b4u : y4 * y4 ≤ 8 :=
    (mul_le_mul h4h h4h (by linarith only [hmn, h4l]) hs8n).trans_eq hs8
  have b5 : 4 * hminus ^ 2 ≤ y5 * y5 :=
    hsq2m ▸ mul_le_mul h5l h5l (by linarith only [hmn]) (by linarith only [hmn, h5l])
  have b5u : y5 * y5 ≤ 8 :=
    (mul_le_mul h5h h5h (by linarith only [hmn, h5l]) hs8n).trans_eq hs8
  have b6 : 4 * hminus ^ 2 ≤ y6 * y6 :=
    hsq2m ▸ mul_le_mul h6l h6l (by linarith only [hmn]) (by linarith only [hmn, h6l])
  have b6u : y6 * y6 ≤ 8 :=
    (mul_le_mul h6h h6h (by linarith only [hmn, h6l]) hs8n).trans_eq hs8
  have h4n : (0 : ℝ) ≤ y4 * y4 := mul_self_nonneg y4
  have h5n : (0 : ℝ) ≤ y5 * y5 := mul_self_nonneg y5
  have h6n : (0 : ℝ) ≤ y6 * y6 := mul_self_nonneg y6
  -- 6 - Down bounds (Hello w2bupsPos)
  have g4 : (6 : ℝ) ≤ y4 * y4 := hA6.le.trans b4
  have g5 : (6 : ℝ) ≤ y5 * y5 := hA6.le.trans b5
  have g6 : (6 : ℝ) ≤ y6 * y6 := hA6.le.trans b6
  -- Ups positive (four examples)
  have hA4 : (4 : ℝ) ≤ 4 * hminus ^ 2 := by linarith only [hA6]
  have hA0 : (0 : ℝ) ≤ 4 * hminus ^ 2 := by linarith only [hA6]
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (by linarith only [g6]) b6u
  have huabA : 0 < upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u hA4 hA8
  have huAbA : 0 < upsX (4*hminus^2) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 g5 b5u hA4 hA8
  have huAAA : 0 < upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 hA6.le hA8 hA4 hA8
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  --  Slot difference squared
  have hab2 : ((y4*y4) - (y5*y5))^2 ≤ 4*hminus^2 * (y6*y6) := by nlinarith only [b4, b4u, b5, b5u,
    b6, hA6]
  have hsb2 : ((y5*y5) - 4*hminus^2)^2 ≤ 4*hminus^2 * (y4*y4) := by nlinarith only [b4, b5, b5u,
    hA6, hA8]
  have hss0 : (4*hminus^2 - 4*hminus^2)^2 ≤ 4*hminus^2 * (y5*y5) := by nlinarith only [h5n, hA6]
  -- Single-telelink: E(a, b, c) E(a, b, A) E (A, b, A) E (A, A) = 4 hminus2/3 > 2
  have s3 : (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2betaStep3 _ _ _ _ hprod huabA huabc b6 hab2
  have s2 : (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg h5n hA0) huAbA huabA b4 hsb2
  have huBAA : 0 < upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ g5 b5u hA6.le hA8 hA4 hA8
  have s1pre : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (y5*y5) * (4*hminus^2) * (4*hminus^2) / upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg hA0 hA0) huAAA huBAA b5 hss0
  have s1 : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
    have c1 : (y5*y5) * (4*hminus^2) * (4*hminus^2)
        / upsX (y5*y5) (4*hminus^2) (4*hminus^2)
        = (4*hminus^2) * (y5*y5) * (4*hminus^2)
          / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
      rw [w2bhsymP (y5*y5) (4*hminus^2) (4*hminus^2)]; ring
    linarith only [s1pre, c1]
  have hcorner : (2 : ℝ) < (4*hminus^2)*(4*hminus^2)*(4*hminus^2)
      / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := by
    have hups : upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
        = 3*((4*hminus^2)*(4*hminus^2)) := by unfold upsX; ring
    have hApos : (0 : ℝ) < 4*hminus^2 := by linarith only [hA6]
    have hAne : (0 : ℝ) < (4*hminus^2)*(4*hminus^2) := mul_pos hApos hApos
    have hDne : (0 : ℝ) < 3*((4*hminus^2)*(4*hminus^2)) :=
      mul_pos (by norm_num) hAne
    have hkey : (6 : ℝ)*((4*hminus^2)*(4*hminus^2))
        < (4*hminus^2)*(4*hminus^2)*(4*hminus^2) := by
      have h := mul_lt_mul_of_pos_right hA6 hAne
      linarith only [h]
    rw [hups, lt_div_iff₀ hDne]
    linarith only [hkey]
  have heq : etaAtEdgeLengths y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : etaAtEdgeLengths y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc etaAtEdgeLengths y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) := s3
    _ ≥ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := s2
    _ ≥ (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
          / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := s1
    _ > 2 := hcorner


/--
1a body: cell3-7 Visible assembly (photos PA21 `cell3_bank` def)
(a) Aligning in place; each component = top of which has a skeletal composition).
- NEEDS: Unindependent debt - debt for the skeletons came only from 7 open components above.
-/
theorem nliCell3Bank : cell3Bank :=
  ⟨nliCell3QZECFICwt0, nliCell3QZECFICwt0corner, nliCell3QZECFICwt0sqrt8,
    nliCell3QZECFICwt1, nliCell3QZECFICwt2A, nliCell3CIHTIUM⟩

/--
1b 1/10:HOL ineq entry `TSKAJXY-GXSABWC DIV`(ineq.hl:359;PA21
`bank_TSKAJXYGXSA`, x-spacebox [2.82,8] x [4,2.012] 2 x [2.82,8] x [4,2.012] 2,
SolEuler/ldih Four and Decline `1/12`, parsing the second `deltaX < 0`). Asset status:
deferred-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliTskGXSA : bankTSKAJXYGXSA :=
  Kepler.Nli.TskCell3.nliTskGXSA

/-- The sharp TSKAJXY IYOUOBF bound from `ineq.hl:242`. -/
theorem nliTskIYOUOBFsharpv2 : bankTSKAJXYIYOUOBFsharpv2 :=
  Kepler.Nli.Backport3.IyouSharpV2Close.nliTskIYOUOBFsharpv2

/-- The symmetry-reduced TSKAJXY IYOUOBF bound from `ineq.hl:223`. -/
theorem nliTskIYOUOBFsym : bankTSKAJXYIYOUOBFsym :=
  Kepler.Nli.RestCompact.CloseW1A.nliTskIYOUOBFsym

/--
1b 4/10:HOL ineq entry `TSKAJXY-RIBCYXU sharp`(ineq.hl:165;PA21
`bank_TSKAJXYRIBCYXUsharp`, Box [2,2.001]6.

**2026-11-05 Fax (`gamma4-w4` Drive)**: certificate route is not possible for this item (angular
point is 0), go
Coordinate Monophonic: `Kepler.Text.Gamma4Feed.g4d_bank_RIBCYXUsharp` on `[2,2.001]⁶`
Give `∂gamma4fgcy/∂yᵢ ≥ 0.0207 > 0` (six slots) via PA21
`bank_TSKAJXYRIBCYXUsharp_of_mono` assembly;`#print axioms` = Standard III.
Flyspeck references: `Gamma4EnvAtoms/Env/EnvNum/Mono0/Mono/Mono2/VolY/Feed`.
-/
theorem nliTskRIBCYXUsharp : bankTSKAJXYRIBCYXUsharp :=
  Kepler.Nli.TskCell3.nliTskRIBCYXUsharp

/--
1b 5/10:HOL ineq entry `TSKAJXY-RIBCYXU sym`(ineq.hl:183;PA21
`bank_TSKAJXYRIBCYXUsym`, Box [2.001,2hmin] x [2,2hmin]5, disassembly of eight sequences).
Asset status: delivered-compute.
- NEEDS: G4 certificate launch + glue into § 2a check sheet (nli 28+127 connection main wave).
-/
theorem nliTskRIBCYXUsym : bankTSKAJXYRIBCYXUsym :=
  Kepler.Nli.RestCompact.CloseW1A.nliTskRIBCYXUsym

/-- The squared circumradius bound TSKAJXY TADIAMB from `ineq.hl:127`. -/
theorem nliTskTADIAMB : bankTSKAJXYTADIAMB :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliTskTADIAMB

/-- The symmetry-reduced TSKAJXY WKGUESB bound from `ineq.hl:281`. -/
theorem nliTskWKGUESBsym : bankTSKAJXYWKGUESBsym :=
  Kepler.Nli.TskCell3.nliTskWKGUESBsym

/-- The TSKAJXY XLLIPLS bound from `ineq.hl:304`, verified by interval certificates. -/
theorem nliTskXLLIPLS : bankTSKAJXYXLLIPLS :=
  Kepler.Nli.TskCell3.nliTskXLLIPLS

/-- A lower bound on the fourth partial derivative of the tetrahedron determinant. -/
theorem nliTskdx4 : bankTSKAJXYdx4 := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h1h' : x1 ≤ 4.0401 := by linarith only [h1h, e]
  have h2h' : x2 ≤ 4.0401 := by linarith only [h2h, e]
  have h4h' : x4 ≤ 4.0401 := by linarith only [h4h, e]
  have h5h' : x5 ≤ 4.0401 := by linarith only [h5h, e]
  have n1 : (0 : ℝ) ≤ x1 := by linarith only [h1l]
  have n2 : (0 : ℝ) ≤ x2 := by linarith only [h2l]
  have n3 : (0 : ℝ) ≤ x3 := by linarith only [h3l]
  have n4 : (0 : ℝ) ≤ x4 := by linarith only [h4l]
  have n5 : (0 : ℝ) ≤ x5 := by linarith only [h5l]
  have n6 : (0 : ℝ) ≤ x6 := by linarith only [h6l]
  have p11 : x1 * x1 ≤ 4.0401 * 4.0401 := mul_le_mul h1h' h1h' n1 (by norm_num)
  have p12 : (4 : ℝ) * 4 ≤ x1 * x2 := mul_le_mul h1l h2l (by norm_num) n1
  have p13 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x3 :=
    mul_le_mul h1l h3l (by norm_num) n1
  have p14 : x1 * x4 ≤ 4.0401 * 4.0401 :=
    mul_le_mul h1h' h4h' n4 (by norm_num)
  have p15 : (4 : ℝ) * 4 ≤ x1 * x5 := mul_le_mul h1l h5l (by norm_num) n1
  have p16 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x6 :=
    mul_le_mul h1l h6l (by norm_num) n1
  have p23 : x2 * x3 ≤ 4.0401 * 8 := mul_le_mul h2h' h3h n3 (by norm_num)
  have p25 : (4 : ℝ) * 4 ≤ x2 * x5 := mul_le_mul h2l h5l (by norm_num) n2
  have p36 : (2.8 : ℝ) ^ 2 * (2.8 : ℝ) ^ 2 ≤ x3 * x6 :=
    mul_le_mul h3l h6l (by norm_num) n3
  have p56 : x5 * x6 ≤ 4.0401 * 8 := mul_le_mul h5h' h6h n6 (by norm_num)
  unfold deltaX4
  linarith only [p11, p12, p13, p14, p15, p16, p23, p25, p36, p56]

/-- Positivity of the Euler expression over the TSKAJXY box. -/
theorem nliTskeulerA : bankTSKAJXYeulerA := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h5h' : x5 ≤ 4.0401 := by linarith only [h5h, e]
  have h6h' : x6 ≤ 4.0401 := by linarith only [h6h, e]
  have r1 : (2.8 : ℝ) ≤ Real.sqrt x1 :=
    (Real.le_sqrt (by norm_num) (by linarith only [h1l])).mpr h1l
  have r2 : (2 : ℝ) ≤ Real.sqrt x2 :=
    (Real.le_sqrt (by norm_num) (by linarith only [h2l])).mpr (by linarith only [h2l])
  have r3 : (2 : ℝ) ≤ Real.sqrt x3 :=
    (Real.le_sqrt (by norm_num) (by linarith only [h3l])).mpr (by linarith only [h3l])
  have hsx1 : (0 : ℝ) ≤ Real.sqrt x1 := Real.sqrt_nonneg x1
  have hsx2 : (0 : ℝ) ≤ Real.sqrt x2 := Real.sqrt_nonneg x2
  have hsx3 : (0 : ℝ) ≤ Real.sqrt x3 := Real.sqrt_nonneg x3
  have t2 : (0 : ℝ) ≤ x2 + x3 - x4 := by linarith only [h2l, h3l, h4h]
  have e1 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
  have t3 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x3 - x5 := by
    linarith only [e1, h1l, h3l, h5h']
  have t4 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x2 - x6 := by
    linarith only [e1, h1l, h2l, h6h']
  have p12 : (2.8 : ℝ) * 2 ≤ Real.sqrt x1 * Real.sqrt x2 :=
    mul_le_mul r1 r2 (by norm_num) hsx1
  have p123 : (2.8 : ℝ) * 2 * 2 ≤ Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 :=
    mul_le_mul p12 r3 (by norm_num) (mul_nonneg hsx1 hsx2)
  have z2 : (0 : ℝ) ≤ Real.sqrt x1 * (x2 + x3 - x4) :=
    mul_nonneg hsx1 t2
  have q3 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x2 * (x1 + x3 - x5) :=
    mul_le_mul r2 t3 (by norm_num) hsx2
  have q4 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x3 * (x1 + x2 - x6) :=
    mul_le_mul r3 t4 (by norm_num) hsx3
  unfold eulerAX
  linarith only [p123, z2, q3, q4]

/--
1b body: Visible assembly of TSKAJXY 10 pieces (photos PA21 `tsk_bank` dev)
Aligning = merge_ineq.hl:1370-1377 string.
- NEEDS : No independent debt — debt for the skeletons is flowing only from the top eight open
components.
-/
theorem nliTskBank : tskBank :=
  ⟨nliTskGXSA, nliTskIYOUOBFsharpv2, nliTskIYOUOBFsym, nliTskRIBCYXUsharp,
    nliTskRIBCYXUsym, nliTskTADIAMB, nliTskWKGUESBsym, nliTskXLLIPLS,
    nliTskdx4, nliTskeulerA⟩

/-- Assemble the GRK inequality bank from its component bounds. -/
theorem nliGrkBank : grkBank :=
  ⟨bank_GRKIBMPAV2_proof, bank_GRKIBMPBV2_proof⟩

end Kepler.Assembly
