/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.CertCore56
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticTetra56Sound
public import Mathlib.Tactic.Ring

/-!
# Lin3DAnalytic Sound

Kepler.Text.Local.PentHexDirect.Lin3DAnalyticSound

  Soundness of the 3D-to-6D affine lift `phLin3DBox6K` and constant-Jacobian
  `J^T H6 J` pullback `phLin3DPullbackK` used by `evalPhLin3DDirect56` to reuse
  `AnalyticTetra56` closed-form `delta` and `delta4_k` jets.

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect.Lin3DSound

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 qrMid qrRad)
open Kepler.Nli.Engines.OxCompact.Partial2
  (coord partial1 partial2 differentiableAt_partial1 partial2_comm)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound


private theorem ph_siAdd_zero_r (I : SI) : siAdd I .zero = I := by
  cases I <;> rfl

theorem phMAK_eq (acc s x : SI) : phMAK acc s x = siAdd acc (siMul56 s x) := by
  cases s with
  | zero => simp [phMAK, siMul56, ph_siAdd_zero_r]
  | pos _ _ | neg _ _ | mix _ _ => simp [phMAK, siAddK_eq, siMul56K_eq]

private theorem ph_siAbs_eq_zero {s : SI} {sr : ℝ} (h0 : siAbs s = 0) (hs : siMem s sr) :
    sr = 0 ∧ ∀ x, siMem (siMul56 s x) 0 := by
  have hpS := pSNat56_pos_R
  have hz_nat : ∀ a : Nat, (a : ℝ) / (pSNat56 : ℝ) ≤ 0 → a = 0 := fun a h => by
    have : (a : ℝ) ≤ 0 := by have := (div_le_iff₀ hpS).mp h; linarith
    exact_mod_cast le_antisymm this (Nat.cast_nonneg a)
  have hsh0 : Nat.shiftRight 0 56 = 0 := rfl
  have hz_mul_pos : ∀ x : SI, siMem (siMulP56 0 0 x) 0 := fun x => by
    cases x with
    | zero => exact siMem_zero
    | pos _ _ => simp only [siMulP56, siMem, Nat.zero_mul, hsh0, Nat.cast_zero, Nat.cast_one,
      zero_add]; exact ⟨by simp, by positivity⟩
    | neg _ _ => simp only [siMulP56, siMem, Nat.zero_mul, hsh0, Nat.cast_zero, Nat.cast_one,
      zero_add]; exact ⟨by rw [neg_div]; linarith [show 0 ≤ (1 : ℝ) / (pSNat56 : ℝ) by positivity],
      by simp⟩
    | mix _ _ => simp only [siMulP56, siMem, Nat.zero_mul, hsh0, Nat.cast_one, zero_add]; exact ⟨by
      rw [neg_div]; linarith [show 0 ≤ (1 : ℝ) / (pSNat56 : ℝ) by positivity], by positivity⟩
  have hz_mul_neg : ∀ x : SI, siMem (siMulN56 0 0 x) 0 := fun x => by
    cases x with
    | zero => exact siMem_zero
    | pos _ _ => simp only [siMulN56, siMem, Nat.zero_mul, hsh0, Nat.cast_zero, Nat.cast_one,
      zero_add]; exact ⟨by rw [neg_div]; linarith [show 0 ≤ (1 : ℝ) / (pSNat56 : ℝ) by positivity],
      by simp⟩
    | neg _ _ => simp only [siMulN56, siMem, Nat.zero_mul, hsh0, Nat.cast_zero, Nat.cast_one,
      zero_add]; exact ⟨by simp, by positivity⟩
    | mix _ _ => simp only [siMulN56, siMem, Nat.zero_mul, hsh0, Nat.cast_one, zero_add]; exact ⟨by
      rw [neg_div]; linarith [show 0 ≤ (1 : ℝ) / (pSNat56 : ℝ) by positivity], by positivity⟩
  have hz_mul_mix : ∀ x : SI, siMem (siMulM56 0 0 x) 0 := fun x => by
    cases x with
    | zero => exact siMem_zero
    | pos _ _ => simp only [siMulM56, siMem, Nat.zero_mul, hsh0, Nat.cast_one, zero_add]; exact ⟨by
      rw [neg_div]; linarith [show 0 ≤ (1 : ℝ) / (pSNat56 : ℝ) by positivity], by positivity⟩
    | neg _ _ => simp only [siMulM56, siMem, Nat.zero_mul, hsh0, Nat.cast_one, zero_add]; exact ⟨by
      rw [neg_div]; linarith [show 0 ≤ (1 : ℝ) / (pSNat56 : ℝ) by positivity], by positivity⟩
    | mix _ _ =>
      simp only [siMulM56, siMem, Nat.zero_mul, hsh0, Nat.cast_one, zero_add, ite_self]
      exact ⟨by rw [neg_div]; linarith [show 0 ≤ (1 : ℝ) / (pSNat56 : ℝ) by positivity],
        by positivity⟩
  cases s with
  | zero => exact ⟨by simpa [siMem] using hs, fun _ => siMem_zero⟩
  | pos a b =>
    simp only [siAbs] at h0; subst h0
    simp only [siMem, Nat.cast_zero, zero_div] at hs
    have ha : a = 0 := hz_nat a (le_trans hs.1 hs.2); subst ha
    exact ⟨le_antisymm hs.2 (by simpa using hs.1), hz_mul_pos⟩
  | neg a b =>
    simp only [siAbs] at h0; subst h0
    simp only [siMem, Nat.cast_zero, neg_zero, zero_div] at hs
    have hb : b = 0 := hz_nat b (by have h := le_trans hs.1 hs.2; rw [neg_div] at h; linarith)
    subst hb
    exact ⟨le_antisymm (by simpa using hs.2) hs.1, hz_mul_neg⟩
  | mix a b =>
    simp only [siAbs] at h0
    have hab : a = 0 ∧ b = 0 := by split_ifs at h0 <;> omega
    rcases hab with ⟨rfl, rfl⟩
    simp only [siMem, Nat.cast_zero, zero_div, neg_zero] at hs
    exact ⟨by linarith [hs.1, hs.2], hz_mul_mix⟩

private theorem ph_siMem_mul_act {w wOut : Nat} {s x : SI} {sr xr : ℝ}
    (hpos : 0 < w) (hw : wOut = 0 → wAbs w s = 0)
    (hs : siMem s sr) (hx : decide (0 < wOut) = true → siMem x xr) :
    siMem (siMul56 s x) (sr * xr) := by
  by_cases hwo : 0 < wOut
  · exact siMem_mul56 hs (hx (decide_eq_true hwo))
  · have hwa : wAbs w s = 0 := hw (by omega)
    have hwa_eq : wAbs w s = w * siAbs s := by cases s <;> simp [wAbs, siAbs]
    have hsi0 : siAbs s = 0 := by
      rw [hwa_eq] at hwa; exact (Nat.mul_eq_zero.mp hwa).resolve_left (Nat.ne_of_gt hpos)
    obtain ⟨hz, hmz⟩ := ph_siAbs_eq_zero hsi0 hs
    rw [hz, zero_mul]; exact hmz x

private theorem ph_siMem_ma_act {acc s x : SI} {ar sr xr : ℝ} {w wOut : Nat}
    (hacc : siMem acc ar) (hpos : 0 < w) (hw : wOut = 0 → wAbs w s = 0)
    (hs : siMem s sr) (hx : decide (0 < wOut) = true → siMem x xr) :
    siMem (phMAK acc s x) (ar + sr * xr) := by
  rw [phMAK_eq]; exact siMem_add hacc (ph_siMem_mul_act hpos hw hs hx)

private theorem ph_natCeilShift56_ge (n : Nat) :
    (n : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) ≤ (natCeilShift56 n : ℝ) / (pSNat56 : ℝ) := by
  have hpS : (0 : ℝ) < (pSNat56 : ℝ) := pSNat56_pos_R
  have hnat : n ≤ natCeilShift56 n * pSNat56 := by
    cases n with
    | zero => simp [natCeilShift56]
    | succ k =>
      simp only [natCeilShift56, pSNat56]
      have hsr : k.shiftRight 56 = k / 2 ^ 56 := Nat.shiftRight_eq_div_pow k 56
      rw [hsr]
      have hd := Nat.div_add_mod k (2 ^ 56)
      have hm := Nat.mod_lt k (show 0 < 2 ^ 56 by norm_num)
      omega
  have hR : (n : ℝ) ≤ (natCeilShift56 n : ℝ) * (pSNat56 : ℝ) := by exact_mod_cast hnat
  rw [div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith

private theorem ph_natCeilShift56_zero {a n : Nat} (h : a ≤ n) (hz : natCeilShift56 n = 0) :
    a = 0 := by
  cases n with
  | zero => omega
  | succ k => simp [natCeilShift56] at hz

/-- Convert a rational to the certificate's numerator and denominator-minus-one representation. -/
def phQToQR (q : ℚ) : OxI.QR := ⟨q.num, q.den - 1⟩

private theorem ph_qrToQ_qToQR (q : ℚ) : qrToQ (phQToQR q) = q := by
  unfold qrToQ phQToQR
  have hdn : ((q.den - 1 : Nat) : ℚ) + 1 = (q.den : ℚ) := by
    exact_mod_cast (by have := q.pos; omega : (q.den - 1) + 1 = q.den)
  rw [hdn]; exact q.num_div_den

private theorem ph_qrMid_qToQR (m r : ℚ) :
    (qrToQ (qrMid (phQToQR (m - r)) (phQToQR (m + r))) : ℝ) = (m : ℝ) := by
  rw [qrMid_toQ_v2, ph_qrToQ_qToQR, ph_qrToQ_qToQR]; push_cast; ring

private theorem ph_qrRad_qToQR (m r : ℚ) :
    (qrToQ (qrRad (phQToQR (m - r)) (phQToQR (m + r))) : ℝ) = (r : ℝ) := by
  rw [qrRad_toQ_v2, ph_qrToQ_qToQR, ph_qrToQ_qToQR]; push_cast; ring

private theorem ph_qr_le_qToQR {a b : ℚ} (h : a ≤ b) :
    (phQToQR a).le (phQToQR b) = true := by
  have hq : qrToQ (phQToQR a) ≤ qrToQ (phQToQR b) := by
    rw [ph_qrToQ_qToQR, ph_qrToQ_qToQR]; exact h
  have hda : (0 : Int) < ((phQToQR a).d : Int) + 1 := by omega
  have hdb : (0 : Int) < ((phQToQR b).d : Int) + 1 := by omega
  have hm : (phQToQR a).n * (((phQToQR b).d : Int) + 1) ≤
      (phQToQR b).n * (((phQToQR a).d : Int) + 1) := by
    have hq' : ((phQToQR a).n : ℚ) / (((phQToQR a).d : ℚ) + 1) ≤
        ((phQToQR b).n : ℚ) / (((phQToQR b).d : ℚ) + 1) := hq
    rw [div_le_div_iff₀ (by exact_mod_cast hda) (by exact_mod_cast hdb)] at hq'
    exact_mod_cast hq'
  change decide ((phQToQR a).n * ((phQToQR b).d + 1 : Int) ≤ (phQToQR b).n * ((phQToQR a).d + 1 :
    Int)) = true
  exact decide_eq_true hm

/-- Embed three free coordinates into six edge coordinates using the affine dependent edges. -/
def phLin3DMap (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1, x 2,
    d3_0 + s3_0 * x 0 + s3_1 * (x 1 + x 2),
    d4_0 + s4 * (x 0 + x 2),
    d5_0 + s5 * (x 0 + x 1)]

/-- Construct the six-coordinate rational bounding box for the affine three-coordinate slice. -/
def phLin3DBox6C (cur : CBox6) (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR) : CBox6 :=
  let m0 := qrToQ (qrMid (cur.lo 0) (cur.hi 0))
  let m1 := qrToQ (qrMid (cur.lo 1) (cur.hi 1))
  let m2 := qrToQ (qrMid (cur.lo 2) (cur.hi 2))
  let rd0 := qrToQ (qrRad (cur.lo 0) (cur.hi 0))
  let rd1 := qrToQ (qrRad (cur.lo 1) (cur.hi 1))
  let rd2 := qrToQ (qrRad (cur.lo 2) (cur.hi 2))
  let m3 := qrToQ d3_0 + qrToQ s3_0 * m0 + qrToQ s3_1 * (m1 + m2)
  let r3 := |qrToQ s3_0| * rd0 + |qrToQ s3_1| * (rd1 + rd2)
  let m4 := qrToQ d4_0 + qrToQ s4 * (m0 + m2)
  let r4 := |qrToQ s4| * (rd0 + rd2)
  let m5 := qrToQ d5_0 + qrToQ s5 * (m0 + m1)
  let r5 := |qrToQ s5| * (rd0 + rd1)
  ⟨vec6 (cur.lo 0) (cur.lo 1) (cur.lo 2) (phQToQR (m3 - r3)) (phQToQR (m4 - r4)) (phQToQR (m5 -
      r5)),
   vec6 (cur.hi 0) (cur.hi 1) (cur.hi 2) (phQToQR (m3 + r3)) (phQToQR (m4 + r4)) (phQToQR (m5 +
     r5))⟩

theorem phLin3DBox6K_ok {cur : CBox6} (hb : SBoxOk (mkSBox56 cur) cur)
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR)
    {d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S : SI}
    (hd3_0 : siMem d3_0S (qrToQ d3_0 : ℝ)) (hs3_0 : siMem s3_0S (qrToQ s3_0 : ℝ))
    (hs3_1 : siMem s3_1S (qrToQ s3_1 : ℝ)) (hd4_0 : siMem d4_0S (qrToQ d4_0 : ℝ))
    (hs4 : siMem s4S (qrToQ s4 : ℝ)) (hd5_0 : siMem d5_0S (qrToQ d5_0 : ℝ))
    (hs5 : siMem s5S (qrToQ s5 : ℝ)) :
    let box6 := phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
    let b6 := phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
    let F := phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
      (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)
    SBoxOk box6 b6 ∧ boxMidV2 b6 = F (boxMidV2 cur) ∧
    (∀ ξ, boxMemV2 cur ξ → boxMemV2 b6 (F ξ)) := by
  have hpS : (0 : ℝ) < (pSNat56 : ℝ) := pSNat56_pos_R
  have hrad_nn : ∀ i : Fin 6, 0 ≤ qrToQ (qrRad (cur.lo i) (cur.hi i)) := fun i => by
    have hle := qrToQ_le_R (List.all_eq_true.mp hb.valid i (List.mem_finRange i))
    rw [qrRad_toQ_v2]
    have hq : (qrToQ (cur.lo i) : ℚ) ≤ qrToQ (cur.hi i) := by exact_mod_cast hle
    linarith
  have hr3_nn : 0 ≤ |qrToQ s3_0| * qrToQ (qrRad (cur.lo 0) (cur.hi 0)) +
      |qrToQ s3_1| * (qrToQ (qrRad (cur.lo 1) (cur.hi 1)) + qrToQ (qrRad (cur.lo 2) (cur.hi 2))) :=
        by
    have := hrad_nn 0; have := hrad_nn 1; have := hrad_nn 2; positivity
  have hr4_nn : 0 ≤ |qrToQ s4| * (qrToQ (qrRad (cur.lo 0) (cur.hi 0)) + qrToQ (qrRad (cur.lo 2)
    (cur.hi 2))) := by
    have := hrad_nn 0; have := hrad_nn 2; positivity
  have hr5_nn : 0 ≤ |qrToQ s5| * (qrToQ (qrRad (cur.lo 0) (cur.hi 0)) + qrToQ (qrRad (cur.lo 1)
    (cur.hi 1))) := by
    have := hrad_nn 0; have := hrad_nn 1; positivity
  have hwterm : ∀ (i : Fin 6) (s : SI) (sr : ℝ), siMem s sr →
      |sr| * (qrToQ (qrRad (cur.lo i) (cur.hi i)) : ℝ) ≤
        (wAbs ((mkSBox56 cur).w.get i) s : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := fun i s sr hs =>
          by
    have h1 := hb.w_ge i
    have h2 := siMem_wAbs ((mkSBox56 cur).w.get i) hs
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg sr)
    have h4 := div_le_div_of_nonneg_right h2 (le_of_lt hpS)
    calc |sr| * (qrToQ (qrRad (cur.lo i) (cur.hi i)) : ℝ)
        ≤ |sr| * (((mkSBox56 cur).w.get i : ℝ) / (pSNat56 : ℝ)) := h3
      _ = ((mkSBox56 cur).w.get i : ℝ) * |sr| / (pSNat56 : ℝ) := by ring
      _ ≤ (wAbs ((mkSBox56 cur).w.get i) s : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := h4
      _ = (wAbs ((mkSBox56 cur).w.get i) s : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by rw [div_div]
  refine ⟨?_, ?_, ?_⟩
  · refine {
      valid := List.all_eq_true.mpr fun i _ => by
        fin_cases i
        · exact List.all_eq_true.mp hb.valid 0 (List.mem_finRange 0)
        · exact List.all_eq_true.mp hb.valid 1 (List.mem_finRange 1)
        · exact List.all_eq_true.mp hb.valid 2 (List.mem_finRange 2)
        · exact ph_qr_le_qToQR (by linarith)
        · exact ph_qr_le_qToQR (by linarith)
        · exact ph_qr_le_qToQR (by linarith)
      c_mem := fun i => by
        fin_cases i
        · simpa [phLin3DBox6K, phLin3DBox6C, SBoxC.get, boxMidV2, vec6] using hb.c_mem 0
        · simpa [phLin3DBox6K, phLin3DBox6C, SBoxC.get, boxMidV2, vec6] using hb.c_mem 1
        · simpa [phLin3DBox6K, phLin3DBox6C, SBoxC.get, boxMidV2, vec6] using hb.c_mem 2
        · simp only [phLin3DBox6K, phLin3DBox6C, SBoxC.get, boxMidV2, vec6,
            siAddK_eq, siMul56K_eq, ph_qrMid_qToQR]; push_cast
          exact siMem_add (siMem_add hd3_0 (siMem_mul56 hs3_0 (hb.c_mem 0)))
            (siMem_mul56 hs3_1 (siMem_add (hb.c_mem 1) (hb.c_mem 2)))
        · simp only [phLin3DBox6K, phLin3DBox6C, SBoxC.get, boxMidV2, vec6,
            siAddK_eq, siMul56K_eq, ph_qrMid_qToQR]; push_cast
          exact siMem_add hd4_0 (siMem_mul56 hs4 (siMem_add (hb.c_mem 0) (hb.c_mem 2)))
        · simp only [phLin3DBox6K, phLin3DBox6C, SBoxC.get, boxMidV2, vec6,
            siAddK_eq, siMul56K_eq, ph_qrMid_qToQR]; push_cast
          exact siMem_add hd5_0 (siMem_mul56 hs5 (siMem_add (hb.c_mem 0) (hb.c_mem 1)))
      w_ge := fun i => by
        fin_cases i
        · simpa [phLin3DBox6K, phLin3DBox6C, SBoxW.get, vec6] using hb.w_ge 0
        · simpa [phLin3DBox6K, phLin3DBox6C, SBoxW.get, vec6] using hb.w_ge 1
        · simpa [phLin3DBox6K, phLin3DBox6C, SBoxW.get, vec6] using hb.w_ge 2
        · simp only [phLin3DBox6K, phLin3DBox6C, SBoxW.get, vec6,
            natCeilShift56K_eq, wAbsK_eq, ph_qrRad_qToQR]; push_cast
          have h0 := hwterm 0 s3_0S (qrToQ s3_0 : ℝ) hs3_0
          have h1 := hwterm 1 s3_1S (qrToQ s3_1 : ℝ) hs3_1
          have h2 := hwterm 2 s3_1S (qrToQ s3_1 : ℝ) hs3_1
          have hsum := ph_natCeilShift56_ge
            (wAbs (mkSBox56 cur).w.w0 s3_0S + (wAbs (mkSBox56 cur).w.w1 s3_1S + wAbs (mkSBox56
              cur).w.w2 s3_1S))
          simp only [Nat.cast_add, add_div] at hsum
          simp only [SBoxW.get] at h0 h1 h2
          have hma : |((qrToQ s3_1 : ℚ) : ℝ)| * ((qrToQ (qrRad (cur.lo 1) (cur.hi 1)) : ℝ) +
              (qrToQ (qrRad (cur.lo 2) (cur.hi 2)) : ℝ)) =
              |((qrToQ s3_1 : ℚ) : ℝ)| * (qrToQ (qrRad (cur.lo 1) (cur.hi 1)) : ℝ) +
              |((qrToQ s3_1 : ℚ) : ℝ)| * (qrToQ (qrRad (cur.lo 2) (cur.hi 2)) : ℝ) := mul_add _ _ _
          change _ ≤ (natCeilShift56 (wAbs (mkSBox56 cur).w.w0 s3_0S + (wAbs (mkSBox56 cur).w.w1
            s3_1S + wAbs (mkSBox56 cur).w.w2 s3_1S)) : ℝ) / (pSNat56 : ℝ)
          linarith
        · simp only [phLin3DBox6K, phLin3DBox6C, SBoxW.get, vec6,
            natCeilShift56K_eq, wAbsK_eq, ph_qrRad_qToQR]; push_cast
          have h0 := hwterm 0 s4S (qrToQ s4 : ℝ) hs4
          have h2 := hwterm 2 s4S (qrToQ s4 : ℝ) hs4
          have hsum := ph_natCeilShift56_ge (wAbs (mkSBox56 cur).w.w0 s4S + wAbs (mkSBox56 cur).w.w2
            s4S)
          simp only [Nat.cast_add, add_div] at hsum
          simp only [SBoxW.get] at h0 h2
          have hma : |((qrToQ s4 : ℚ) : ℝ)| * ((qrToQ (qrRad (cur.lo 0) (cur.hi 0)) : ℝ) +
              (qrToQ (qrRad (cur.lo 2) (cur.hi 2)) : ℝ)) =
              |((qrToQ s4 : ℚ) : ℝ)| * (qrToQ (qrRad (cur.lo 0) (cur.hi 0)) : ℝ) +
              |((qrToQ s4 : ℚ) : ℝ)| * (qrToQ (qrRad (cur.lo 2) (cur.hi 2)) : ℝ) := mul_add _ _ _
          change _ ≤ (natCeilShift56 (wAbs (mkSBox56 cur).w.w0 s4S + wAbs (mkSBox56 cur).w.w2 s4S) :
            ℝ) / (pSNat56 : ℝ)
          linarith
        · simp only [phLin3DBox6K, phLin3DBox6C, SBoxW.get, vec6,
            natCeilShift56K_eq, wAbsK_eq, ph_qrRad_qToQR]; push_cast
          have h0 := hwterm 0 s5S (qrToQ s5 : ℝ) hs5
          have h1 := hwterm 1 s5S (qrToQ s5 : ℝ) hs5
          have hsum := ph_natCeilShift56_ge (wAbs (mkSBox56 cur).w.w0 s5S + wAbs (mkSBox56 cur).w.w1
            s5S)
          simp only [Nat.cast_add, add_div] at hsum
          simp only [SBoxW.get] at h0 h1
          have hma : |((qrToQ s5 : ℚ) : ℝ)| * ((qrToQ (qrRad (cur.lo 0) (cur.hi 0)) : ℝ) +
              (qrToQ (qrRad (cur.lo 1) (cur.hi 1)) : ℝ)) =
              |((qrToQ s5 : ℚ) : ℝ)| * (qrToQ (qrRad (cur.lo 0) (cur.hi 0)) : ℝ) +
              |((qrToQ s5 : ℚ) : ℝ)| * (qrToQ (qrRad (cur.lo 1) (cur.hi 1)) : ℝ) := mul_add _ _ _
          change _ ≤ (natCeilShift56 (wAbs (mkSBox56 cur).w.w0 s5S + wAbs (mkSBox56 cur).w.w1 s5S) :
            ℝ) / (pSNat56 : ℝ)
          linarith
      a_eq := fun i => by
        have hbz : ∀ n : Nat, Bool.casesOn (Nat.beq n Nat.zero) true false = decide (0 < n) := fun n
          => by
          cases n <;> rfl
        fin_cases i
        · exact hb.a_eq 0
        · exact hb.a_eq 1
        · exact hb.a_eq 2
        · exact hbz _
        · exact hbz _
        · exact hbz _ }
  · funext i; fin_cases i <;> simp [phLin3DBox6C, phLin3DMap, boxMidV2, vec6, ph_qrMid_qToQR]
  · intro ξ hξ i
    have hbnd : ∀ j : Fin 6, |ξ j - boxMidV2 cur j| ≤ (qrToQ (qrRad (cur.lo j) (cur.hi j)) : ℝ) :=
      fun j => by
      have ⟨hlo, hhi⟩ := hξ j
      rw [boxMidV2, qrMid_toQ_v2, qrRad_toQ_v2, abs_le]; push_cast; exact ⟨by linarith, by linarith⟩
    fin_cases i
    · exact hξ 0
    · exact hξ 1
    · exact hξ 2
    · simp only [phLin3DBox6C, phLin3DMap, vec6, ph_qrToQ_qToQR]; push_cast
      have h0 := hbnd 0; have h1 := hbnd 1; have h2 := hbnd 2
      have hdiff : |(qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * ξ 0 + (qrToQ s3_1 : ℝ) * (ξ 1 + ξ 2) -
          ((qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * boxMidV2 cur 0 +
            (qrToQ s3_1 : ℝ) * (boxMidV2 cur 1 + boxMidV2 cur 2))| ≤
          |(qrToQ s3_0 : ℝ)| * (qrToQ (qrRad (cur.lo 0) (cur.hi 0)) : ℝ) +
          |(qrToQ s3_1 : ℝ)| * ((qrToQ (qrRad (cur.lo 1) (cur.hi 1)) : ℝ) +
            (qrToQ (qrRad (cur.lo 2) (cur.hi 2)) : ℝ)) := by
        rw [show (qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * ξ 0 + (qrToQ s3_1 : ℝ) * (ξ 1 + ξ 2) -
            ((qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * boxMidV2 cur 0 +
              (qrToQ s3_1 : ℝ) * (boxMidV2 cur 1 + boxMidV2 cur 2)) =
            (qrToQ s3_0 : ℝ) * (ξ 0 - boxMidV2 cur 0) +
            (qrToQ s3_1 : ℝ) * ((ξ 1 - boxMidV2 cur 1) + (ξ 2 - boxMidV2 cur 2)) by ring]
        calc _ ≤ |(qrToQ s3_0 : ℝ) * (ξ 0 - boxMidV2 cur 0)| +
                 |(qrToQ s3_1 : ℝ) * ((ξ 1 - boxMidV2 cur 1) + (ξ 2 - boxMidV2 cur 2))| :=
                   abs_add_le _ _
          _ ≤ |(qrToQ s3_0 : ℝ)| * |ξ 0 - boxMidV2 cur 0| +
              |(qrToQ s3_1 : ℝ)| * (|ξ 1 - boxMidV2 cur 1| + |ξ 2 - boxMidV2 cur 2|) := by
                rw [abs_mul, abs_mul]; gcongr; exact abs_add_le _ _
          _ ≤ _ := by gcongr
      rw [abs_le] at hdiff
      simp only [boxMidV2, qrMid_toQ_v2, qrRad_toQ_v2] at hdiff ⊢; push_cast at hdiff ⊢
      exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
    · simp only [phLin3DBox6C, phLin3DMap, vec6, ph_qrToQ_qToQR]; push_cast
      have h0 := hbnd 0; have h2 := hbnd 2
      have hdiff : |(qrToQ d4_0 : ℝ) + (qrToQ s4 : ℝ) * (ξ 0 + ξ 2) -
          ((qrToQ d4_0 : ℝ) + (qrToQ s4 : ℝ) * (boxMidV2 cur 0 + boxMidV2 cur 2))| ≤
          |(qrToQ s4 : ℝ)| * ((qrToQ (qrRad (cur.lo 0) (cur.hi 0)) : ℝ) +
            (qrToQ (qrRad (cur.lo 2) (cur.hi 2)) : ℝ)) := by
        rw [show (qrToQ d4_0 : ℝ) + (qrToQ s4 : ℝ) * (ξ 0 + ξ 2) -
            ((qrToQ d4_0 : ℝ) + (qrToQ s4 : ℝ) * (boxMidV2 cur 0 + boxMidV2 cur 2)) =
            (qrToQ s4 : ℝ) * ((ξ 0 - boxMidV2 cur 0) + (ξ 2 - boxMidV2 cur 2)) by ring, abs_mul]
        calc _ ≤ |(qrToQ s4 : ℝ)| * (|ξ 0 - boxMidV2 cur 0| + |ξ 2 - boxMidV2 cur 2|) := by
                gcongr; exact abs_add_le _ _
          _ ≤ _ := by gcongr
      rw [abs_le] at hdiff
      simp only [boxMidV2, qrMid_toQ_v2, qrRad_toQ_v2] at hdiff ⊢; push_cast at hdiff ⊢
      exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
    · simp only [phLin3DBox6C, phLin3DMap, vec6, ph_qrToQ_qToQR]; push_cast
      have h0 := hbnd 0; have h1 := hbnd 1
      have hdiff : |(qrToQ d5_0 : ℝ) + (qrToQ s5 : ℝ) * (ξ 0 + ξ 1) -
          ((qrToQ d5_0 : ℝ) + (qrToQ s5 : ℝ) * (boxMidV2 cur 0 + boxMidV2 cur 1))| ≤
          |(qrToQ s5 : ℝ)| * ((qrToQ (qrRad (cur.lo 0) (cur.hi 0)) : ℝ) +
            (qrToQ (qrRad (cur.lo 1) (cur.hi 1)) : ℝ)) := by
        rw [show (qrToQ d5_0 : ℝ) + (qrToQ s5 : ℝ) * (ξ 0 + ξ 1) -
            ((qrToQ d5_0 : ℝ) + (qrToQ s5 : ℝ) * (boxMidV2 cur 0 + boxMidV2 cur 1)) =
            (qrToQ s5 : ℝ) * ((ξ 0 - boxMidV2 cur 0) + (ξ 1 - boxMidV2 cur 1)) by ring, abs_mul]
        calc _ ≤ |(qrToQ s5 : ℝ)| * (|ξ 0 - boxMidV2 cur 0| + |ξ 1 - boxMidV2 cur 1|) := by
                gcongr; exact abs_add_le _ _
          _ ≤ _ := by gcongr
      rw [abs_le] at hdiff
      simp only [boxMidV2, qrMid_toQ_v2, qrRad_toQ_v2] at hdiff ⊢; push_cast at hdiff ⊢
      exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩

private theorem ph_lin3D_p1 {d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ}
    {g : (Fin 6 → ℝ) → ℝ} (hg : ∀ z, DifferentiableAt ℝ g z) (x : Fin 6 → ℝ) :
    let F := phLin3DMap d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
    partial1 0 (g ∘ F) x = partial1 0 g (F x) + s3_0 * partial1 3 g (F x) + s4 * partial1 4 g (F x)
      + s5 * partial1 5 g (F x) ∧
    partial1 1 (g ∘ F) x = partial1 1 g (F x) + s3_1 * partial1 3 g (F x) + s5 * partial1 5 g (F x)
      ∧
    partial1 2 (g ∘ F) x = partial1 2 g (F x) + s3_1 * partial1 3 g (F x) + s4 * partial1 4 g (F x)
      ∧
    (∀ i : Fin 6, 3 ≤ i.val → partial1 i (g ∘ F) x = 0) := by
  intro F
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k : Fin 6 =>
    let cl := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
    match k.val with
    | 0 => cl 0 | 1 => cl 1 | 2 => cl 2
    | 3 => s3_0 • cl 0 + s3_1 • cl 1 + s3_1 • cl 2
    | 4 => s4 • cl 0 + s4 • cl 2
    | _ => s5 • cl 0 + s5 • cl 1
  have hF_fd : HasFDerivAt F L x := hasFDerivAt_pi.mpr fun k => by
    fin_cases k
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0).hasFDerivAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1).hasFDerivAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2).hasFDerivAt
    · change HasFDerivAt (fun y : Fin 6 → ℝ => d3_0 + s3_0 * y 0 + s3_1 * (y 1 + y 2)) _ x
      have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0).hasFDerivAt (x :=
        x)
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1).hasFDerivAt (x :=
        x)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2).hasFDerivAt (x :=
        x)
      have hadd := ((hasFDerivAt_const d3_0 x).add (h0.const_mul s3_0)).add ((h1.add h2).const_mul
        s3_1)
      have heq : (((0 : (Fin 6 → ℝ) →L[ℝ] ℝ) + s3_0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _
        : Fin 6 => ℝ) 0) +
          s3_1 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2)) =
          s3_0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
          s3_1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 +
          s3_1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2 := by
        ext v; simp [smul_eq_mul]; ring
      rwa [heq] at hadd
    · change HasFDerivAt (fun y : Fin 6 → ℝ => d4_0 + s4 * (y 0 + y 2)) _ x
      have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0).hasFDerivAt (x :=
        x)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2).hasFDerivAt (x :=
        x)
      have hadd := (hasFDerivAt_const d4_0 x).add ((h0.add h2).const_mul s4)
      have heq : ((0 : (Fin 6 → ℝ) →L[ℝ] ℝ) +
          s4 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2)) =
          s4 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
          s4 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2 := by
        ext v; simp [smul_eq_mul]
      rwa [heq] at hadd
    · change HasFDerivAt (fun y : Fin 6 → ℝ => d5_0 + s5 * (y 0 + y 1)) _ x
      have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0).hasFDerivAt (x :=
        x)
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1).hasFDerivAt (x :=
        x)
      have hadd := (hasFDerivAt_const d5_0 x).add ((h0.add h1).const_mul s5)
      have heq : ((0 : (Fin 6 → ℝ) →L[ℝ] ℝ) +
          s5 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1)) =
          s5 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
          s5 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 := by
        ext v; simp [smul_eq_mul]
      rwa [heq] at hadd
  have hfd := (hg (F x)).hasFDerivAt.comp x hF_fd
  have hcoord : ∀ i : Fin 6, partial1 i (g ∘ F) x =
      ∑ k : Fin 6, partial1 k g (F x) * (match i.val, k.val with
        | 0, 0 => 1 | 0, 3 => s3_0 | 0, 4 => s4 | 0, 5 => s5
        | 1, 1 => 1 | 1, 3 => s3_1 | 1, 5 => s5
        | 2, 2 => 1 | 2, 3 => s3_1 | 2, 4 => s4
        | _, _ => 0) := fun i => by
    unfold partial1; rw [hfd.fderiv]; dsimp only [ContinuousLinearMap.comp_apply]
    have hvec : L (coord i) = ∑ k : Fin 6, (match i.val, k.val with
        | 0, 0 => 1 | 0, 3 => s3_0 | 0, 4 => s4 | 0, 5 => s5
        | 1, 1 => 1 | 1, 3 => s3_1 | 1, 5 => s5
        | 2, 2 => 1 | 2, 3 => s3_1 | 2, 4 => s4
        | _, _ => 0) • coord k := by
      funext j; fin_cases i <;> fin_cases j <;> simp [L, coord, Pi.single_apply]
    rw [hvec, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · rw [hcoord 0, Fin.sum_univ_six]; norm_num; ring
  · rw [hcoord 1, Fin.sum_univ_six]; norm_num; ring
  · rw [hcoord 2, Fin.sum_univ_six]; norm_num; ring
  · fin_cases i
    · simp at hi
    · simp at hi
    · simp at hi
    · change partial1 3 (g ∘ F) x = 0; rw [hcoord 3, Fin.sum_univ_six]; norm_num
    · change partial1 4 (g ∘ F) x = 0; rw [hcoord 4, Fin.sum_univ_six]; norm_num
    · change partial1 5 (g ∘ F) x = 0; rw [hcoord 5, Fin.sum_univ_six]; norm_num

private theorem ph_p1_const_zero {f : (Fin 6 → ℝ) → ℝ} {a : Fin 6} {ξ : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f ξ) (hc : ∀ t : ℝ, f (Function.update ξ a t) = f ξ) :
    partial1 a f ξ = 0 := by
  have hupd : (fun t : ℝ => Function.update ξ a t) = fun t : ℝ => ξ + (t - ξ a) • coord a := by
    funext t j; by_cases hj : j = a
    · subst hj; simp [coord]
    · simp [Function.update, hj, coord]
  have hd1 : HasDerivAt (fun t : ℝ => ξ + (t - ξ a) • coord a) (coord a) (ξ a) := by
    simpa using ((hasDerivAt_id (ξ a)).sub_const (ξ a)).smul_const (coord a) |>.const_add ξ
  have hf_at : HasFDerivAt f (fderiv ℝ f ξ) (ξ + (ξ a - ξ a) • coord a) := by
    simpa using hf.hasFDerivAt
  have hcomp := hf_at.comp_hasDerivAt (ξ a) hd1
  have hconst : HasDerivAt (fun t : ℝ => f (Function.update ξ a t)) 0 (ξ a) := by
    rw [show (fun t : ℝ => f (Function.update ξ a t)) = fun _ => f ξ from funext hc]
    exact hasDerivAt_const _ _
  have hcomp' : HasDerivAt (fun t : ℝ => f (Function.update ξ a t)) (fderiv ℝ f ξ (coord a)) (ξ a)
    := by
    rwa [← hupd] at hcomp
  exact hcomp'.unique hconst

private theorem ph_lin3D_contDiffAt
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR) :
  let F := phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
    (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)
  ∀ x, ContDiffAt ℝ 2 F x := fun x =>
    contDiffAt_pi.mpr fun k => by
      fin_cases k
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0).contDiff.contDiffAt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1).contDiff.contDiffAt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2).contDiff.contDiffAt
      · change ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => _ + _ * y 0 + _ * (y 1 + y 2)) x; fun_prop
      · change ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => _ + _ * (y 0 + y 2)) x; fun_prop
      · change ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => _ + _ * (y 0 + y 1)) x; fun_prop

private def phLin3DHessianFormula (F : (Fin 6 → ℝ) → Fin 6 → ℝ) (g : (Fin 6 → ℝ) → ℝ)
    (s3_0 s3_1 s4 s5 : ℝ) : Prop :=
  ∀ (j i : Fin 6) (ξ : Fin 6 → ℝ),
      (j.val = 0 → i.val = 0 → partial2 0 0 (g ∘ F) ξ =
        (partial2 0 0 g (F ξ) + s3_0 * partial2 3 0 g (F ξ) + s4 * partial2
          4 0 g (F ξ) + s5 * partial2 5 0 g (F ξ)) +
        s3_0 * (partial2 0 3 g (F ξ) + s3_0 * partial2 3 3 g (F ξ) + s4 * partial2 4 3 g (F ξ) + s5
          * partial2 5 3 g (F ξ)) +
        s4 * (partial2 0 4 g (F ξ) + s3_0 * partial2 3 4 g (F ξ) + s4 * partial2 4 4 g (F ξ) + s5 *
          partial2 5 4 g (F ξ)) +
        s5 * (partial2 0 5 g (F ξ) + s3_0 * partial2 3 5 g (F ξ) + s4 * partial2 4 5 g (F ξ) + s5 *
          partial2 5 5 g (F ξ))) ∧
      (j.val = 0 → i.val = 1 → partial2 0 1 (g ∘ F) ξ =
        (partial2 0 1 g (F ξ) + s3_0 * partial2 3 1 g (F ξ) + s4 * partial2
          4 1 g (F ξ) + s5 * partial2 5 1 g (F ξ)) +
        s3_1 * (partial2 0 3 g (F ξ) + s3_0 * partial2 3 3 g (F ξ) + s4 * partial2 4 3 g (F ξ) + s5
          * partial2 5 3 g (F ξ)) +
        s5 * (partial2 0 5 g (F ξ) + s3_0 * partial2 3 5 g (F ξ) + s4 * partial2 4 5 g (F ξ) + s5 *
          partial2 5 5 g (F ξ))) ∧
      (j.val = 0 → i.val = 2 → partial2 0 2 (g ∘ F) ξ =
        (partial2 0 2 g (F ξ) + s3_0 * partial2 3 2 g (F ξ) + s4 * partial2
          4 2 g (F ξ) + s5 * partial2 5 2 g (F ξ)) +
        s3_1 * (partial2 0 3 g (F ξ) + s3_0 * partial2 3 3 g (F ξ) + s4 * partial2 4 3 g (F ξ) + s5
          * partial2 5 3 g (F ξ)) +
        s4 * (partial2 0 4 g (F ξ) + s3_0 * partial2 3 4 g (F ξ) + s4 * partial2 4 4 g (F ξ) + s5 *
          partial2 5 4 g (F ξ))) ∧
      (j.val = 1 → i.val = 1 → partial2 1 1 (g ∘ F) ξ =
        (partial2 1 1 g (F ξ) + s3_1 * partial2 3 1 g (F ξ) + s5 * partial2
          5 1 g (F ξ)) +
        s3_1 * (partial2 1 3 g (F ξ) + s3_1 * partial2 3 3 g (F ξ) + s5 * partial2 5 3 g (F ξ)) +
        s5 * (partial2 1 5 g (F ξ) + s3_1 * partial2 3 5 g (F ξ) + s5 * partial2 5 5 g (F ξ))) ∧
      (j.val = 1 → i.val = 2 → partial2 1 2 (g ∘ F) ξ =
        (partial2 1 2 g (F ξ) + s3_1 * partial2 3 2 g (F ξ) + s5 * partial2
          5 2 g (F ξ)) +
        s3_1 * (partial2 1 3 g (F ξ) + s3_1 * partial2 3 3 g (F ξ) + s5 * partial2 5 3 g (F ξ)) +
        s4 * (partial2 1 4 g (F ξ) + s3_1 * partial2 3 4 g (F ξ) + s5 * partial2 5 4 g (F ξ))) ∧
      (j.val = 2 → i.val = 2 → partial2 2 2 (g ∘ F) ξ =
        (partial2 2 2 g (F ξ) + s3_1 * partial2 3 2 g (F ξ) + s4 * partial2
          4 2 g (F ξ)) +
        s3_1 * (partial2 2 3 g (F ξ) + s3_1 * partial2 3 3 g (F ξ) + s4 * partial2 4 3 g (F ξ)) +
        s4 * (partial2 2 4 g (F ξ) + s3_1 * partial2 3 4 g (F ξ) + s4 * partial2 4 4 g (F ξ)))

private theorem ph_lin3D_p2 (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR)
    {g : (Fin 6 → ℝ) → ℝ} (hcd : ∀ z, ContDiffAt ℝ 2 g z) :
  let F := phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
    (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)
  phLin3DHessianFormula F g (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ s4 : ℝ) (qrToQ s5 : ℝ) := by
  have hdiff1 : ∀ z, DifferentiableAt ℝ g z := fun z => (hcd z).differentiableAt (by norm_num)
  have hdiffp1 : ∀ k z, DifferentiableAt ℝ (partial1 k g) z :=
    fun k z => differentiableAt_partial1 (hcd z) k
  have hcdF := ph_lin3D_contDiffAt d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  have hp1 := fun x => ph_lin3D_p1 (d3_0 := (qrToQ d3_0 : ℝ)) (s3_0 := (qrToQ s3_0 : ℝ))
    (s3_1 := (qrToQ s3_1 : ℝ)) (d4_0 := (qrToQ d4_0 : ℝ)) (s4 := (qrToQ s4 : ℝ))
    (d5_0 := (qrToQ d5_0 : ℝ)) (s5 := (qrToQ s5 : ℝ)) hdiff1 x
  intro F
  unfold phLin3DHessianFormula
  intro j i ξ
  have hdp : ∀ k : Fin 6, DifferentiableAt ℝ (fun y => partial1 k g (F y)) ξ :=
    fun k => (hdiffp1 k (F ξ)).comp ξ ((hcdF ξ).differentiableAt (by norm_num))
  have hl := fun k => ph_lin3D_p1 (d3_0 := (qrToQ d3_0 : ℝ)) (s3_0 := (qrToQ s3_0 : ℝ))
    (s3_1 := (qrToQ s3_1 : ℝ)) (d4_0 := (qrToQ d4_0 : ℝ)) (s4 := (qrToQ s4 : ℝ))
    (d5_0 := (qrToQ d5_0 : ℝ)) (s5 := (qrToQ s5 : ℝ)) (hdiffp1 k) ξ
  have p1_lin : ∀ (a : Fin 6) (f1 f2 : (Fin 6 → ℝ) → ℝ) (c : ℝ),
      DifferentiableAt ℝ f1 ξ → DifferentiableAt ℝ f2 ξ →
      partial1 a (fun y => f1 y + c * f2 y) ξ = partial1 a f1 ξ + c * partial1 a f2 ξ :=
    fun a f1 f2 c hf1 hf2 => by
      have h := (hf1.hasFDerivAt.add (hf2.hasFDerivAt.const_mul c)).fderiv
      unfold partial1
      change (fderiv ℝ (f1 + fun y => c * f2 y) ξ) (coord a) = _
      rw [h]; simp [smul_eq_mul]
  have p1_lin4 : ∀ (a : Fin 6) (k0 k1 k2 k3 : Fin 6) (c1 c2 c3 : ℝ),
      partial1 a (fun y => partial1 k0 g (F y) + c1 * partial1 k1 g (F y) +
        c2 * partial1 k2 g (F y) + c3 * partial1 k3 g (F y)) ξ =
      partial1 a (partial1 k0 g ∘ F) ξ + c1 * partial1 a (partial1 k1 g ∘ F) ξ +
      c2 * partial1 a (partial1 k2 g ∘ F) ξ + c3 * partial1 a (partial1 k3 g ∘ F) ξ := by
    intro a k0 k1 k2 k3 c1 c2 c3
    rw [p1_lin a (fun y => partial1 k0 g (F y) + c1 * partial1 k1 g (F y) + c2 * partial1 k2 g (F
      y))
          (fun y => partial1 k3 g (F y)) c3
          (((hdp k0).add ((hdp k1).const_mul c1)).add ((hdp k2).const_mul c2)) (hdp k3),
        p1_lin a (fun y => partial1 k0 g (F y) + c1 * partial1 k1 g (F y))
          (fun y => partial1 k2 g (F y)) c2
          ((hdp k0).add ((hdp k1).const_mul c1)) (hdp k2),
        p1_lin a (fun y => partial1 k0 g (F y)) (fun y => partial1 k1 g (F y)) c1 (hdp k0) (hdp
          k1)]
    rfl
  have p1_lin3 : ∀ (a : Fin 6) (k0 k1 k2 : Fin 6) (c1 c2 : ℝ),
      partial1 a (fun y => partial1 k0 g (F y) + c1 * partial1 k1 g (F y) +
        c2 * partial1 k2 g (F y)) ξ =
      partial1 a (partial1 k0 g ∘ F) ξ + c1 * partial1 a (partial1 k1 g ∘ F) ξ +
      c2 * partial1 a (partial1 k2 g ∘ F) ξ := by
    intro a k0 k1 k2 c1 c2
    rw [p1_lin a (fun y => partial1 k0 g (F y) + c1 * partial1 k1 g (F y))
          (fun y => partial1 k2 g (F y)) c2
          ((hdp k0).add ((hdp k1).const_mul c1)) (hdp k2),
        p1_lin a (fun y => partial1 k0 g (F y)) (fun y => partial1 k1 g (F y)) c1 (hdp k0) (hdp
          k1)]
    rfl
  have h0e : partial1 0 (g ∘ F) = fun y =>
      partial1 0 g (F y) + (qrToQ s3_0 : ℝ) * partial1 3 g (F y) +
      (qrToQ s4 : ℝ) * partial1 4 g (F y) + (qrToQ s5 : ℝ) * partial1 5 g (F y) :=
    funext fun y => (hp1 y).1
  have h1e : partial1 1 (g ∘ F) = fun y =>
      partial1 1 g (F y) + (qrToQ s3_1 : ℝ) * partial1 3 g (F y) +
      (qrToQ s5 : ℝ) * partial1 5 g (F y) := funext fun y => (hp1 y).2.1
  have h2e : partial1 2 (g ∘ F) = fun y =>
      partial1 2 g (F y) + (qrToQ s3_1 : ℝ) * partial1 3 g (F y) +
      (qrToQ s4 : ℝ) * partial1 4 g (F y) := funext fun y => (hp1 y).2.2.1
  have hl_0 : ∀ k : Fin 6, partial1 0 (partial1 k g ∘ F) ξ =
      partial2 0 k g (F ξ) + (qrToQ s3_0 : ℝ) * partial2 3 k g (F ξ) +
      (qrToQ s4 : ℝ) * partial2 4 k g (F ξ) + (qrToQ s5 : ℝ) * partial2 5 k g (F ξ) := fun k =>
        (hl k).1
  have hl_1 : ∀ k : Fin 6, partial1 1 (partial1 k g ∘ F) ξ =
      partial2 1 k g (F ξ) + (qrToQ s3_1 : ℝ) * partial2 3 k g (F ξ) +
      (qrToQ s5 : ℝ) * partial2 5 k g (F ξ) := fun k => (hl k).2.1
  have hl_2 : ∀ k : Fin 6, partial1 2 (partial1 k g ∘ F) ξ =
      partial2 2 k g (F ξ) + (qrToQ s3_1 : ℝ) * partial2 3 k g (F ξ) +
      (qrToQ s4 : ℝ) * partial2 4 k g (F ξ) := fun k => (hl k).2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; change partial1 0 (partial1 0 (g ∘ F)) ξ = _; rw [h0e, p1_lin4]; simp only [hl_0]
  · intro _ _; change partial1 0 (partial1 1 (g ∘ F)) ξ = _; rw [h1e, p1_lin3]; simp only [hl_0]
  · intro _ _; change partial1 0 (partial1 2 (g ∘ F)) ξ = _; rw [h2e, p1_lin3]; simp only [hl_0]
  · intro _ _; change partial1 1 (partial1 1 (g ∘ F)) ξ = _; rw [h1e, p1_lin3]; simp only [hl_1]
  · intro _ _; change partial1 1 (partial1 2 (g ∘ F)) ξ = _; rw [h2e, p1_lin3]; simp only [hl_1]
  · intro _ _; change partial1 2 (partial1 2 (g ∘ F)) ξ = _; rw [h2e, p1_lin3]; simp only [hl_2]

private theorem ph_lin3D_activity_bounds {cur : CBox6} (hb : SBoxOk (mkSBox56 cur) cur)
    (d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S : SI) :
    let box6 := phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
    ((mkSBox56 cur).a.a0 = true → 0 < (mkSBox56 cur).w.w0) ∧
    ((mkSBox56 cur).a.a1 = true → 0 < (mkSBox56 cur).w.w1) ∧
    ((mkSBox56 cur).a.a2 = true → 0 < (mkSBox56 cur).w.w2) ∧
    (box6.w.w3 = 0 → wAbs (mkSBox56 cur).w.w0 s3_0S = 0) ∧
    (box6.w.w3 = 0 → wAbs (mkSBox56 cur).w.w1 s3_1S = 0) ∧
    (box6.w.w3 = 0 → wAbs (mkSBox56 cur).w.w2 s3_1S = 0) ∧
    (box6.w.w4 = 0 → wAbs (mkSBox56 cur).w.w0 s4S = 0) ∧
    (box6.w.w4 = 0 → wAbs (mkSBox56 cur).w.w2 s4S = 0) ∧
    (box6.w.w5 = 0 → wAbs (mkSBox56 cur).w.w0 s5S = 0) ∧
    (box6.w.w5 = 0 → wAbs (mkSBox56 cur).w.w1 s5S = 0) := by
  intro box6
  have hw0p : (mkSBox56 cur).a.a0 = true → 0 < (mkSBox56 cur).w.w0 :=
    fun ha => of_decide_eq_true (by have := hb.a_eq 0; simpa only [SBoxA.get, SBoxW.get] using this
      ▸ ha)
  have hw1p : (mkSBox56 cur).a.a1 = true → 0 < (mkSBox56 cur).w.w1 :=
    fun ha => of_decide_eq_true (by have := hb.a_eq 1; simpa only [SBoxA.get, SBoxW.get] using this
      ▸ ha)
  have hw2p : (mkSBox56 cur).a.a2 = true → 0 < (mkSBox56 cur).w.w2 :=
    fun ha => of_decide_eq_true (by have := hb.a_eq 2; simpa only [SBoxA.get, SBoxW.get] using this
      ▸ ha)
  have hle_w3_0 : box6.w.w3 = 0 → wAbs (mkSBox56 cur).w.w0 s3_0S = 0 := fun hz => by
    dsimp only [box6, phLin3DBox6K] at hz; simp only [natCeilShift56K_eq, wAbsK_eq] at hz
    exact ph_natCeilShift56_zero (show _ ≤ wAbs _ _ + (wAbs _ _ + wAbs _ _) by omega) hz
  have hle_w3_1 : box6.w.w3 = 0 → wAbs (mkSBox56 cur).w.w1 s3_1S = 0 := fun hz => by
    dsimp only [box6, phLin3DBox6K] at hz; simp only [natCeilShift56K_eq, wAbsK_eq] at hz
    exact ph_natCeilShift56_zero (show _ ≤ wAbs _ _ + (wAbs _ _ + wAbs _ _) by omega) hz
  have hle_w3_2 : box6.w.w3 = 0 → wAbs (mkSBox56 cur).w.w2 s3_1S = 0 := fun hz => by
    dsimp only [box6, phLin3DBox6K] at hz; simp only [natCeilShift56K_eq, wAbsK_eq] at hz
    exact ph_natCeilShift56_zero (show _ ≤ wAbs _ _ + (wAbs _ _ + wAbs _ _) by omega) hz
  have hle_w4_0 : box6.w.w4 = 0 → wAbs (mkSBox56 cur).w.w0 s4S = 0 := fun hz => by
    dsimp only [box6, phLin3DBox6K] at hz; simp only [natCeilShift56K_eq, wAbsK_eq] at hz
    exact ph_natCeilShift56_zero (show _ ≤ wAbs _ _ + wAbs _ _ by omega) hz
  have hle_w4_2 : box6.w.w4 = 0 → wAbs (mkSBox56 cur).w.w2 s4S = 0 := fun hz => by
    dsimp only [box6, phLin3DBox6K] at hz; simp only [natCeilShift56K_eq, wAbsK_eq] at hz
    exact ph_natCeilShift56_zero (show _ ≤ wAbs _ _ + wAbs _ _ by omega) hz
  have hle_w5_0 : box6.w.w5 = 0 → wAbs (mkSBox56 cur).w.w0 s5S = 0 := fun hz => by
    dsimp only [box6, phLin3DBox6K] at hz; simp only [natCeilShift56K_eq, wAbsK_eq] at hz
    exact ph_natCeilShift56_zero (show _ ≤ wAbs _ _ + wAbs _ _ by omega) hz
  have hle_w5_1 : box6.w.w5 = 0 → wAbs (mkSBox56 cur).w.w1 s5S = 0 := fun hz => by
    dsimp only [box6, phLin3DBox6K] at hz; simp only [natCeilShift56K_eq, wAbsK_eq] at hz
    exact ph_natCeilShift56_zero (show _ ≤ wAbs _ _ + wAbs _ _ by omega) hz
  exact ⟨hw0p, hw1p, hw2p,
    hle_w3_0, hle_w3_1, hle_w3_2, hle_w4_0, hle_w4_2, hle_w5_0, hle_w5_1⟩

private theorem ph_lin3D_active_hessian {cur : CBox6} (hb : SBoxOk (mkSBox56 cur) cur)
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR)
    {d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S : SI}
    (hs3_0 : siMem s3_0S (qrToQ s3_0 : ℝ)) (hs3_1 : siMem s3_1S (qrToQ s3_1 : ℝ))
    (hs4 : siMem s4S (qrToQ s4 : ℝ)) (hs5 : siMem s5S (qrToQ s5 : ℝ))
    {g : (Fin 6 → ℝ) → ℝ} (hcd : ∀ z, ContDiffAt ℝ 2 g z)
    {v : SI} {gv : SVec6} {ge : SHess6}
    (hb6 : SBoxOk (phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S)
      (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5))
    (hmem6 : ∀ ξ, boxMemV2 cur ξ →
      boxMemV2 (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5)
        (phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
          (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) ξ))
    (hgE : SActiveEncl (phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S)
      (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5) g (.full v gv ge))
    (hzs : (phIsZeroK s3_0S && phIsZeroK s3_1S && phIsZeroK s4S && phIsZeroK s5S) = false) :
  let F := phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
    (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)
  ∀ (i j : Fin 6), (mkSBox56 cur).a.get i = true → (mkSBox56 cur).a.get j = true →
    ∀ ξ, boxMemV2 cur ξ →
      siMem ((phLin3DPullbackK (mkSBox56 cur).a s3_0S s3_1S s4S s5S (.full v gv ge)).getE i j)
        (partial2 j i (g ∘ F) ξ) := by
  intro F i j hi hj ξ hξ
  set box6 := phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
  have hdiff1 : ∀ z, DifferentiableAt ℝ g z := fun z => (hcd z).differentiableAt (by norm_num)
  have hcdF := ph_lin3D_contDiffAt d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  have hp1 := fun x => ph_lin3D_p1 (d3_0 := (qrToQ d3_0 : ℝ)) (s3_0 := (qrToQ s3_0 : ℝ))
    (s3_1 := (qrToQ s3_1 : ℝ)) (d4_0 := (qrToQ d4_0 : ℝ)) (s4 := (qrToQ s4 : ℝ))
    (d5_0 := (qrToQ d5_0 : ℝ)) (s5 := (qrToQ s5 : ℝ)) hdiff1 x
  have hp2 : phLin3DHessianFormula F g (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
      (qrToQ s4 : ℝ) (qrToQ s5 : ℝ) := ph_lin3D_p2 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 hcd
  unfold phLin3DHessianFormula at hp2
  obtain ⟨hw0p, hw1p, hw2p,
    hle_w3_0, hle_w3_1, hle_w3_2, hle_w4_0, hle_w4_2, hle_w5_0, hle_w5_1⟩ :=
    ph_lin3D_activity_bounds hb d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
  have hget_e : ∀ (k l : Fin 6) (ξ : Fin 6 → ℝ), boxMemV2 cur ξ → box6.a.get k = true → box6.a.get l
    = true →
      siMem (ge.get k l) (partial2 l k g (F ξ)) := fun k l ξ hξ hk hl =>
    hgE.e_mem k l hk hl (F ξ) (hmem6 ξ hξ)
  rw [phLin3DPullbackK, hzs]
  dsimp only
  have hcol0 : ∀ (k : Fin 6), (mkSBox56 cur).a.a0 = true → box6.a.get k = true →
      siMem (phMAK (phMAK (phMAK (ge.get k 0) s3_0S (ge.get k 3)) s4S (ge.get k 4)) s5S
        (ge.get k 5))
        (partial2 0 k g (F ξ) + (qrToQ s3_0 : ℝ) * partial2 3 k g (F ξ) +
          (qrToQ s4 : ℝ) * partial2 4 k g (F ξ) + (qrToQ s5 : ℝ) * partial2 5 k g (F ξ)) :=
            fun k ha0 hk =>
    ph_siMem_ma_act
      (ph_siMem_ma_act
        (ph_siMem_ma_act (hget_e k 0 ξ hξ hk ha0) (hw0p ha0) hle_w3_0 hs3_0
          (fun h => hget_e k 3 ξ hξ hk (by rw [hb6.a_eq 3]; exact h)))
        (hw0p ha0) hle_w4_0 hs4
        (fun h => hget_e k 4 ξ hξ hk (by rw [hb6.a_eq 4]; exact h)))
      (hw0p ha0) hle_w5_0 hs5
      (fun h => hget_e k 5 ξ hξ hk (by rw [hb6.a_eq 5]; exact h))
  have hcol1 : ∀ (k : Fin 6), (mkSBox56 cur).a.a1 = true → box6.a.get k = true →
      siMem (phMAK (phMAK (ge.get k 1) s3_1S (ge.get k 3)) s5S (ge.get k 5))
        (partial2 1 k g (F ξ) + (qrToQ s3_1 : ℝ) * partial2 3 k g (F ξ) +
          (qrToQ s5 : ℝ) * partial2 5 k g (F ξ)) := fun k ha1 hk =>
    ph_siMem_ma_act
      (ph_siMem_ma_act (hget_e k 1 ξ hξ hk ha1) (hw1p ha1) hle_w3_1 hs3_1
        (fun h => hget_e k 3 ξ hξ hk (by rw [hb6.a_eq 3]; exact h)))
      (hw1p ha1) hle_w5_1 hs5
      (fun h => hget_e k 5 ξ hξ hk (by rw [hb6.a_eq 5]; exact h))
  have hcol2 : ∀ (k : Fin 6), (mkSBox56 cur).a.a2 = true → box6.a.get k = true →
      siMem (phMAK (phMAK (ge.get k 2) s3_1S (ge.get k 3)) s4S (ge.get k 4))
        (partial2 2 k g (F ξ) + (qrToQ s3_1 : ℝ) * partial2 3 k g (F ξ) +
          (qrToQ s4 : ℝ) * partial2 4 k g (F ξ)) := fun k ha2 hk =>
    ph_siMem_ma_act
      (ph_siMem_ma_act (hget_e k 2 ξ hξ hk ha2) (hw2p ha2) hle_w3_2 hs3_1
        (fun h => hget_e k 3 ξ hξ hk (by rw [hb6.a_eq 3]; exact h)))
      (hw2p ha2) hle_w4_2 hs4
      (fun h => hget_e k 4 ξ hξ hk (by rw [hb6.a_eq 4]; exact h))
  have hzero_l : ∀ (a : Fin 6), 3 ≤ a.val → ∀ b : Fin 6, partial2 b a (g ∘ F) ξ = 0 := by
    intro a ha b
    unfold partial2
    rw [show (fun y => partial1 a (g ∘ F) y) = fun _ => 0 from funext fun y => (hp1 y).2.2.2 a ha]
    simp
  have hzero_g : ∀ (a : Fin 6), 3 ≤ a.val → ∀ b : Fin 6, partial2 a b (g ∘ F) ξ = 0 := by
    intro a ha b
    rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ))]
    exact hzero_l a ha b
  have he_00 (ha0 : (mkSBox56 cur).a.a0 = true) :
      siMem (phMAK (phMAK (phMAK
        (phMAK (phMAK (phMAK ge.r012.e00 s3_0S (ge.r3.getD sRow3Zero).e30) s4S (ge.r4.getD
          sRow4Zero).e40) s5S (ge.r5.getD sRow5Zero).e50)
        s3_0S (phMAK (phMAK (phMAK (ge.r3.getD sRow3Zero).e30 s3_0S (ge.r3.getD
          sRow3Zero).e33) s4S (ge.r4.getD sRow4Zero).e43) s5S (ge.r5.getD sRow5Zero).e53))
        s4S (phMAK (phMAK (phMAK (ge.r4.getD sRow4Zero).e40 s3_0S (ge.r4.getD sRow4Zero).e43)
          s4S (ge.r4.getD sRow4Zero).e44) s5S (ge.r5.getD sRow5Zero).e54))
        s5S (phMAK (phMAK (phMAK (ge.r5.getD sRow5Zero).e50 s3_0S (ge.r5.getD sRow5Zero).e53)
          s4S (ge.r5.getD sRow5Zero).e54) s5S (ge.r5.getD sRow5Zero).e55))
        (partial2 0 0 (g ∘ F) ξ) := by
    rw [(hp2 0 0 ξ).1 rfl rfl]
    exact ph_siMem_ma_act
      (ph_siMem_ma_act
        (ph_siMem_ma_act (hcol0 0 ha0 ha0) (hw0p ha0) hle_w3_0 hs3_0
          (fun h => hcol0 3 ha0 (by rw [hb6.a_eq 3]; exact h)))
        (hw0p ha0) hle_w4_0 hs4
        (fun h => hcol0 4 ha0 (by rw [hb6.a_eq 4]; exact h)))
      (hw0p ha0) hle_w5_0 hs5
      (fun h => hcol0 5 ha0 (by rw [hb6.a_eq 5]; exact h))
  have he_10 (ha0 : (mkSBox56 cur).a.a0 = true) (ha1 : (mkSBox56 cur).a.a1 = true) :
      siMem (phMAK (phMAK
        (phMAK (phMAK (phMAK ge.r012.e10 s3_0S (ge.r3.getD sRow3Zero).e31) s4S (ge.r4.getD
          sRow4Zero).e41) s5S (ge.r5.getD sRow5Zero).e51)
        s3_1S (phMAK (phMAK (phMAK (ge.r3.getD sRow3Zero).e30 s3_0S (ge.r3.getD
          sRow3Zero).e33) s4S (ge.r4.getD sRow4Zero).e43) s5S (ge.r5.getD sRow5Zero).e53))
        s5S (phMAK (phMAK (phMAK (ge.r5.getD sRow5Zero).e50 s3_0S (ge.r5.getD sRow5Zero).e53)
          s4S (ge.r5.getD sRow5Zero).e54) s5S (ge.r5.getD sRow5Zero).e55))
        (partial2 0 1 (g ∘ F) ξ) := by
    rw [(hp2 0 1 ξ).2.1 rfl rfl]
    exact ph_siMem_ma_act
      (ph_siMem_ma_act (hcol0 1 ha0 ha1) (hw1p ha1) hle_w3_1 hs3_1
        (fun h => hcol0 3 ha0 (by rw [hb6.a_eq 3]; exact h)))
      (hw1p ha1) hle_w5_1 hs5
      (fun h => hcol0 5 ha0 (by rw [hb6.a_eq 5]; exact h))
  have he_20 (ha0 : (mkSBox56 cur).a.a0 = true) (ha2 : (mkSBox56 cur).a.a2 = true) :
      siMem (phMAK (phMAK
        (phMAK (phMAK (phMAK ge.r012.e20 s3_0S (ge.r3.getD sRow3Zero).e32) s4S (ge.r4.getD
          sRow4Zero).e42) s5S (ge.r5.getD sRow5Zero).e52)
        s3_1S (phMAK (phMAK (phMAK (ge.r3.getD sRow3Zero).e30 s3_0S (ge.r3.getD
          sRow3Zero).e33) s4S (ge.r4.getD sRow4Zero).e43) s5S (ge.r5.getD sRow5Zero).e53))
        s4S (phMAK (phMAK (phMAK (ge.r4.getD sRow4Zero).e40 s3_0S (ge.r4.getD sRow4Zero).e43)
          s4S (ge.r4.getD sRow4Zero).e44) s5S (ge.r5.getD sRow5Zero).e54))
        (partial2 0 2 (g ∘ F) ξ) := by
    rw [(hp2 0 2 ξ).2.2.1 rfl rfl]
    exact ph_siMem_ma_act
      (ph_siMem_ma_act (hcol0 2 ha0 ha2) (hw2p ha2) hle_w3_2 hs3_1
        (fun h => hcol0 3 ha0 (by rw [hb6.a_eq 3]; exact h)))
      (hw2p ha2) hle_w4_2 hs4
      (fun h => hcol0 4 ha0 (by rw [hb6.a_eq 4]; exact h))
  have he_11 (ha1 : (mkSBox56 cur).a.a1 = true) :
      siMem (phMAK (phMAK
        (phMAK (phMAK ge.r012.e11 s3_1S (ge.r3.getD sRow3Zero).e31) s5S (ge.r5.getD
          sRow5Zero).e51)
        s3_1S (phMAK (phMAK (ge.r3.getD sRow3Zero).e31 s3_1S (ge.r3.getD sRow3Zero).e33) s5S
          (ge.r5.getD sRow5Zero).e53))
        s5S (phMAK (phMAK (ge.r5.getD sRow5Zero).e51 s3_1S (ge.r5.getD sRow5Zero).e53) s5S
          (ge.r5.getD sRow5Zero).e55))
        (partial2 1 1 (g ∘ F) ξ) := by
    rw [(hp2 1 1 ξ).2.2.2.1 rfl rfl]
    exact ph_siMem_ma_act
      (ph_siMem_ma_act (hcol1 1 ha1 ha1) (hw1p ha1) hle_w3_1 hs3_1
        (fun h => hcol1 3 ha1 (by rw [hb6.a_eq 3]; exact h)))
      (hw1p ha1) hle_w5_1 hs5
      (fun h => hcol1 5 ha1 (by rw [hb6.a_eq 5]; exact h))
  have he_21 (ha1 : (mkSBox56 cur).a.a1 = true) (ha2 : (mkSBox56 cur).a.a2 = true) :
      siMem (phMAK (phMAK
        (phMAK (phMAK ge.r012.e21 s3_1S (ge.r3.getD sRow3Zero).e32) s5S (ge.r5.getD
          sRow5Zero).e52)
        s3_1S (phMAK (phMAK (ge.r3.getD sRow3Zero).e31 s3_1S (ge.r3.getD sRow3Zero).e33) s5S
          (ge.r5.getD sRow5Zero).e53))
        s4S (phMAK (phMAK (ge.r4.getD sRow4Zero).e41 s3_1S (ge.r4.getD sRow4Zero).e43) s5S
          (ge.r5.getD sRow5Zero).e54))
        (partial2 1 2 (g ∘ F) ξ) := by
    rw [(hp2 1 2 ξ).2.2.2.2.1 rfl rfl]
    exact ph_siMem_ma_act
      (ph_siMem_ma_act (hcol1 2 ha1 ha2) (hw2p ha2) hle_w3_2 hs3_1
        (fun h => hcol1 3 ha1 (by rw [hb6.a_eq 3]; exact h)))
      (hw2p ha2) hle_w4_2 hs4
      (fun h => hcol1 4 ha1 (by rw [hb6.a_eq 4]; exact h))
  have he_22 (ha2 : (mkSBox56 cur).a.a2 = true) :
      siMem (phMAK (phMAK
        (phMAK (phMAK ge.r012.e22 s3_1S (ge.r3.getD sRow3Zero).e32) s4S (ge.r4.getD
          sRow4Zero).e42)
        s3_1S (phMAK (phMAK (ge.r3.getD sRow3Zero).e32 s3_1S (ge.r3.getD sRow3Zero).e33) s4S
          (ge.r4.getD sRow4Zero).e43))
        s4S (phMAK (phMAK (ge.r4.getD sRow4Zero).e42 s3_1S (ge.r4.getD sRow4Zero).e43) s4S
          (ge.r4.getD sRow4Zero).e44))
        (partial2 2 2 (g ∘ F) ξ) := by
    rw [(hp2 2 2 ξ).2.2.2.2.2 rfl rfl]
    exact ph_siMem_ma_act
      (ph_siMem_ma_act (hcol2 2 ha2 ha2) (hw2p ha2) hle_w3_2 hs3_1
        (fun h => hcol2 3 ha2 (by rw [hb6.a_eq 3]; exact h)))
      (hw2p ha2) hle_w4_2 hs4
      (fun h => hcol2 4 ha2 (by rw [hb6.a_eq 4]; exact h))
  have hopt3 : Option.rec sRow3Zero (fun v => id v) ge.r3 = ge.r3.getD sRow3Zero := by cases
    ge.r3 <;> rfl
  have hopt4 : Option.rec sRow4Zero (fun v => id v) ge.r4 = ge.r4.getD sRow4Zero := by cases
    ge.r4 <;> rfl
  have hopt5 : Option.rec sRow5Zero (fun v => id v) ge.r5 = ge.r5.getD sRow5Zero := by cases
    ge.r5 <;> rfl
  fin_cases i <;> fin_cases j <;>
    (simp only [SBoxA.get] at hi hj; dsimp only [SJet56.getE, SHess6.get];
     simp only [hi, hj, Option.getD_some, hopt3, hopt4, hopt5, Fin.zero_eta, Fin.mk_one,
       Fin.reduceFinMk])
  all_goals try first
    | rw [hzero_g 3 (by omega)]; exact siMem_zero
    | rw [hzero_g 4 (by omega)]; exact siMem_zero
    | rw [hzero_g 5 (by omega)]; exact siMem_zero
    | rw [hzero_l 3 (by omega)]; exact siMem_zero
    | rw [hzero_l 4 (by omega)]; exact siMem_zero
    | rw [hzero_l 5 (by omega)]; exact siMem_zero
  · exact he_00 hi
  · rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ))]; exact he_10 hi hj
  · rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ))]; exact he_20 hi hj
  · exact he_10 hj hi
  · exact he_11 hi
  · rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ))]; exact he_21 hi hj
  · exact he_20 hj hi
  · exact he_21 hj hi
  · exact he_22 hi

private theorem ph_lin3D_zero_hessian {cur : CBox6}
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR)
    {d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S : SI}
    {g : (Fin 6 → ℝ) → ℝ} (hcd : ∀ z, ContDiffAt ℝ 2 g z)
    {v : SI} {gv : SVec6} {ge : SHess6}
    (hmem6 : ∀ ξ, boxMemV2 cur ξ →
      boxMemV2 (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5)
        (phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
          (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) ξ))
    (hgE : SActiveEncl (phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S)
      (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5) g (.full v gv ge))
    (hzs : (phIsZeroK s3_0S && phIsZeroK s3_1S && phIsZeroK s4S && phIsZeroK s5S) = true)
    (hzr30 : (qrToQ s3_0 : ℝ) = 0) (hzr31 : (qrToQ s3_1 : ℝ) = 0)
    (hzr4 : (qrToQ s4 : ℝ) = 0) (hzr5 : (qrToQ s5 : ℝ) = 0) :
  let F := phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
    (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)
  ∀ (i j : Fin 6), (mkSBox56 cur).a.get i = true → (mkSBox56 cur).a.get j = true →
    ∀ ξ, boxMemV2 cur ξ →
      siMem ((phLin3DPullbackK (mkSBox56 cur).a s3_0S s3_1S s4S s5S (.full v gv ge)).getE i j)
        (partial2 j i (g ∘ F) ξ) := by
  intro F i j hi hj ξ hξ
  set box6 := phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
  have hdiff1 : ∀ z, DifferentiableAt ℝ g z := fun z => (hcd z).differentiableAt (by norm_num)
  have hcdF := ph_lin3D_contDiffAt d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  have hp1 := fun x => ph_lin3D_p1 (d3_0 := (qrToQ d3_0 : ℝ)) (s3_0 := (qrToQ s3_0 : ℝ))
    (s3_1 := (qrToQ s3_1 : ℝ)) (d4_0 := (qrToQ d4_0 : ℝ)) (s4 := (qrToQ s4 : ℝ))
    (d5_0 := (qrToQ d5_0 : ℝ)) (s5 := (qrToQ s5 : ℝ)) hdiff1 x
  have hp2 : phLin3DHessianFormula F g (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
      (qrToQ s4 : ℝ) (qrToQ s5 : ℝ) := ph_lin3D_p2 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 hcd
  unfold phLin3DHessianFormula at hp2
  have hget_e : ∀ (k l : Fin 6) (ξ : Fin 6 → ℝ), boxMemV2 cur ξ → box6.a.get k = true → box6.a.get l
    = true →
      siMem (ge.get k l) (partial2 l k g (F ξ)) := fun k l ξ hξ hk hl =>
    hgE.e_mem k l hk hl (F ξ) (hmem6 ξ hξ)
  rw [phLin3DPullbackK, hzs]
  dsimp only
  have h00 := (hp2 0 0 ξ).1; have h01 := (hp2 0 1 ξ).2.1; have h02 := (hp2 0 2 ξ).2.2.1
  have h11 := (hp2 1 1 ξ).2.2.2.1; have h12 := (hp2 1 2 ξ).2.2.2.2.1; have h22 := (hp2 2 2
    ξ).2.2.2.2.2
  simp only [hzr30, hzr31, hzr4, hzr5, zero_mul, add_zero] at h00 h01 h02 h11 h12 h22
  have hzl : ∀ (a : Fin 6), 3 ≤ a.val → ∀ b : Fin 6, partial2 b a (g ∘ F) ξ = 0 := fun a ha b
    => by
    unfold partial2
    rw [show (fun y => partial1 a (g ∘ F) y) = fun _ => 0 from funext fun y => (hp1 y).2.2.2 a
      ha]
    simp
  have hzg : ∀ (a : Fin 6), 3 ≤ a.val → ∀ b : Fin 6, partial2 a b (g ∘ F) ξ = 0 := fun a ha b
    => by
    rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ))]; exact hzl a ha b
  fin_cases i <;> fin_cases j <;>
    (simp only [SBoxA.get] at hi hj; dsimp only [SJet56.getE, SHess6.get];
     simp only [hi, hj, Option.getD_some,
       sRow3Zero, sRow4Zero, sRow5Zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
  · rw [h00 rfl rfl]; exact hget_e 0 0 ξ hξ hi hj
  · rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ)), h01 rfl rfl, partial2_comm (hcd (F ξ))];
    exact hget_e 0 1 ξ hξ hi hj
  · rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ)), h02 rfl rfl, partial2_comm (hcd (F ξ))];
    exact hget_e 0 2 ξ hξ hi hj
  · rw [hzg 3 (by omega)]; exact siMem_zero
  · rw [hzg 4 (by omega)]; exact siMem_zero
  · rw [hzg 5 (by omega)]; exact siMem_zero
  · rw [h01 rfl rfl]; exact hget_e 1 0 ξ hξ hi hj
  · rw [h11 rfl rfl]; exact hget_e 1 1 ξ hξ hi hj
  · rw [partial2_comm ((hcd (F ξ)).comp ξ (hcdF ξ)), h12 rfl rfl, partial2_comm (hcd (F ξ))];
    exact hget_e 1 2 ξ hξ hi hj
  · rw [hzg 3 (by omega)]; exact siMem_zero
  · rw [hzg 4 (by omega)]; exact siMem_zero
  · rw [hzg 5 (by omega)]; exact siMem_zero
  · rw [h02 rfl rfl]; exact hget_e 2 0 ξ hξ hi hj
  · rw [h12 rfl rfl]; exact hget_e 2 1 ξ hξ hi hj
  · rw [h22 rfl rfl]; exact hget_e 2 2 ξ hξ hi hj
  · rw [hzg 3 (by omega)]; exact siMem_zero
  · rw [hzg 4 (by omega)]; exact siMem_zero
  · rw [hzg 5 (by omega)]; exact siMem_zero
  · rw [hzl 3 (by omega)]; exact siMem_zero
  · rw [hzl 3 (by omega)]; exact siMem_zero
  · rw [hzl 3 (by omega)]; exact siMem_zero
  · rw [hzl 3 (by omega)]; exact siMem_zero
  · rw [hzl 3 (by omega)]; exact siMem_zero
  · rw [hzl 3 (by omega)]; exact siMem_zero
  · rw [hzl 4 (by omega)]; exact siMem_zero
  · rw [hzl 4 (by omega)]; exact siMem_zero
  · rw [hzl 4 (by omega)]; exact siMem_zero
  · rw [hzl 4 (by omega)]; exact siMem_zero
  · rw [hzl 4 (by omega)]; exact siMem_zero
  · rw [hzl 4 (by omega)]; exact siMem_zero
  · rw [hzl 5 (by omega)]; exact siMem_zero
  · rw [hzl 5 (by omega)]; exact siMem_zero
  · rw [hzl 5 (by omega)]; exact siMem_zero
  · rw [hzl 5 (by omega)]; exact siMem_zero
  · rw [hzl 5 (by omega)]; exact siMem_zero
  · rw [hzl 5 (by omega)]; exact siMem_zero

theorem phLin3DPullbackK_encl {cur : CBox6} (hb : SBoxOk (mkSBox56 cur) cur)
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR)
    {d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S : SI}
    (hs3_0 : siMem s3_0S (qrToQ s3_0 : ℝ)) (hs3_1 : siMem s3_1S (qrToQ s3_1 : ℝ))
    (hs4 : siMem s4S (qrToQ s4 : ℝ)) (hs5 : siMem s5S (qrToQ s5 : ℝ))
    {g : (Fin 6 → ℝ) → ℝ} (hcd : ∀ z, ContDiffAt ℝ 2 g z)
    {v : SI} {gv : SVec6} {ge : SHess6}
    (hb6 : SBoxOk (phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S)
      (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5))
    (hmid6 : boxMidV2 (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5) =
      phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (boxMidV2 cur))
    (hmem6 : ∀ ξ, boxMemV2 cur ξ →
      boxMemV2 (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5)
        (phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
          (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) ξ))
    (hgE : SActiveEncl (phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S)
      (phLin3DBox6C cur d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5) g (.full v gv ge)) :
    SActiveEncl (mkSBox56 cur) cur
      (g ∘ phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ))
      (phLin3DPullbackK (mkSBox56 cur).a s3_0S s3_1S s4S s5S (.full v gv ge)) := by
  set F := phLin3DMap (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
    (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)
  set box6 := phLin3DBox6K (mkSBox56 cur) d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
  have hdiff1 : ∀ z, DifferentiableAt ℝ g z := fun z => (hcd z).differentiableAt (by norm_num)
  have hcdF := ph_lin3D_contDiffAt d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  have hp1 := fun x => ph_lin3D_p1 (d3_0 := (qrToQ d3_0 : ℝ)) (s3_0 := (qrToQ s3_0 : ℝ))
    (s3_1 := (qrToQ s3_1 : ℝ)) (d4_0 := (qrToQ d4_0 : ℝ)) (s4 := (qrToQ s4 : ℝ))
    (d5_0 := (qrToQ d5_0 : ℝ)) (s5 := (qrToQ s5 : ℝ)) hdiff1 x
  obtain ⟨hw0p, hw1p, hw2p,
    hle_w3_0, hle_w3_1, hle_w3_2, hle_w4_0, hle_w4_2, hle_w5_0, hle_w5_1⟩ :=
    ph_lin3D_activity_bounds hb d3_0S s3_0S s3_1S d4_0S s4S d5_0S s5S
  have hz_zero : ∀ {s : SI} {sr : ℝ}, phIsZeroK s = true → siMem s sr → sr = 0 := fun {s _} hz hs =>
    by
    cases s with
    | zero => simpa [siMem] using hs
    | pos _ _ | neg _ _ | mix _ _ => cases hz
  have hget_g : ∀ k : Fin 6, box6.a.get k = true → siMem (gv.get k) (partial1 k g (F (boxMidV2
    cur))) :=
    fun k hk => by rw [← hmid6]; exact hgE.g_mem k hk
  unfold phLin3DPullbackK; dsimp only
  cases hzs : (phIsZeroK s3_0S && phIsZeroK s3_1S && phIsZeroK s4S && phIsZeroK s5S)
  · dsimp only
    refine {
      diff2 := fun x _ => (hcd (F x)).comp x (hcdF x)
      v_mem := by dsimp only [SJet56.val, Function.comp_apply]; rw [← hmid6]; exact hgE.v_mem
      g_mem := fun i hi => by
        fin_cases i
        · have ha0 : (mkSBox56 cur).a.a0 = true := hi
          rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, (hp1 _).1]
          simp only [SJet56.getG, SVec6.get, ha0]
          exact ph_siMem_ma_act
            (ph_siMem_ma_act
              (ph_siMem_ma_act (hget_g 0 ha0) (hw0p ha0) hle_w3_0 hs3_0
                (fun h => hget_g 3 (by rw [hb6.a_eq 3]; exact h)))
              (hw0p ha0) hle_w4_0 hs4
              (fun h => hget_g 4 (by rw [hb6.a_eq 4]; exact h)))
            (hw0p ha0) hle_w5_0 hs5
            (fun h => hget_g 5 (by rw [hb6.a_eq 5]; exact h))
        · have ha1 : (mkSBox56 cur).a.a1 = true := hi
          rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, (hp1 _).2.1]
          simp only [SJet56.getG, SVec6.get, ha1]
          exact ph_siMem_ma_act
            (ph_siMem_ma_act (hget_g 1 ha1) (hw1p ha1) hle_w3_1 hs3_1
              (fun h => hget_g 3 (by rw [hb6.a_eq 3]; exact h)))
            (hw1p ha1) hle_w5_1 hs5
            (fun h => hget_g 5 (by rw [hb6.a_eq 5]; exact h))
        · have ha2 : (mkSBox56 cur).a.a2 = true := hi
          rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, (hp1 _).2.2.1]
          simp only [SJet56.getG, SVec6.get, ha2]
          exact ph_siMem_ma_act
            (ph_siMem_ma_act (hget_g 2 ha2) (hw2p ha2) hle_w3_2 hs3_1
              (fun h => hget_g 3 (by rw [hb6.a_eq 3]; exact h)))
            (hw2p ha2) hle_w4_2 hs4
            (fun h => hget_g 4 (by rw [hb6.a_eq 4]; exact h))
        · change siMem .zero (partial1 3 (g ∘ F) _); rw [(hp1 _).2.2.2 3 (by omega)]; exact
          siMem_zero
        · change siMem .zero (partial1 4 (g ∘ F) _); rw [(hp1 _).2.2.2 4 (by omega)]; exact
          siMem_zero
        · change siMem .zero (partial1 5 (g ∘ F) _); rw [(hp1 _).2.2.2 5 (by omega)]; exact
          siMem_zero
      e_mem := fun i j hi hj ξ hξ => by
        simpa only [phLin3DPullbackK, hzs] using
          ph_lin3D_active_hessian hb d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
            hs3_0 hs3_1 hs4 hs5 hcd hb6 hmem6 hgE hzs i j hi hj ξ hξ
      const_ok := fun _ h => by cases h
      lin_ok := fun _ _ h => by cases h
      hess_rows := fun _ _ _ h => by
        cases h; exact ⟨fun ha => by simp [ha], fun ha => by simp [ha], fun ha => by simp [ha]⟩ }
  · have hz := hzs
    simp only [Bool.and_eq_true] at hz
    obtain ⟨⟨⟨hz30, hz31⟩, hz4⟩, hz5⟩ := hz
    have hzr30 := hz_zero hz30 hs3_0; have hzr31 := hz_zero hz31 hs3_1
    have hzr4 := hz_zero hz4 hs4; have hzr5 := hz_zero hz5 hs5
    refine {
      diff2 := fun x _ => (hcd (F x)).comp x (hcdF x)
      v_mem := by dsimp only [SJet56.val, Function.comp_apply]; rw [← hmid6]; exact hgE.v_mem
      g_mem := fun i hi => by
        fin_cases i
        · have ha0 : (mkSBox56 cur).a.a0 = true := hi
          have hg0 := hget_g 0 hi; dsimp only [F] at hg0
          rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, (hp1 _).1]
          rw [hzr30, hzr4, hzr5] at hg0 ⊢
          simp only [zero_mul, add_zero, SJet56.getG, SVec6.get, ha0]
          exact hg0
        · have ha1 : (mkSBox56 cur).a.a1 = true := hi
          have hg1 := hget_g 1 hi; dsimp only [F] at hg1
          rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, (hp1 _).2.1]
          rw [hzr31, hzr5] at hg1 ⊢
          simp only [zero_mul, add_zero, SJet56.getG, SVec6.get, ha1]
          exact hg1
        · have ha2 : (mkSBox56 cur).a.a2 = true := hi
          have hg2 := hget_g 2 hi; dsimp only [F] at hg2
          rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, (hp1 _).2.2.1]
          rw [hzr31, hzr4] at hg2 ⊢
          simp only [zero_mul, add_zero, SJet56.getG, SVec6.get, ha2]
          exact hg2
        · change siMem .zero (partial1 3 (g ∘ F) _); rw [(hp1 _).2.2.2 3 (by omega)]; exact
          siMem_zero
        · change siMem .zero (partial1 4 (g ∘ F) _); rw [(hp1 _).2.2.2 4 (by omega)]; exact
          siMem_zero
        · change siMem .zero (partial1 5 (g ∘ F) _); rw [(hp1 _).2.2.2 5 (by omega)]; exact
          siMem_zero
      e_mem := fun i j hi hj ξ hξ => by
        simpa only [phLin3DPullbackK, hzs] using
          ph_lin3D_zero_hessian d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
            hcd hmem6 hgE hzs hzr30 hzr31 hzr4 hzr5 i j hi hj ξ hξ
      const_ok := fun _ h => by cases h
      lin_ok := fun _ _ h => by cases h
      hess_rows := fun _ _ _ h => by
        cases h; exact ⟨fun ha => by simp [ha], fun ha => by simp [ha], fun ha => by simp [ha]⟩ }

end Kepler.Text.Local.PentHexDirect.Lin3DSound
