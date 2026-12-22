/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Backport3.IyouAnalyticCore
public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.GeomSound
public import LeanPool.Kepler.Nli.Engines.OxCompact.BoxBase

/-!
# Iyou Analytic Sound

Kepler.Nli.Backport3.IyouAnalyticSound — Mathlib Soundness Bridge for `IyouAnalyticCore`.

Replaces `DagFoldBridge` + `IyouSharpV2Fold` (1,327L) for `bank_TSKAJXYIYOUOBFsharpv2`
with direct `AnalyticBase56` `AEncl` soundness proofs.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Backport3.IyouAnalytic

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight
  pi_bounds_real mm1_bounds_real mm2_bounds_real sol0_bounds_real)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Kepler.Nli.Engines.AnalyticBase56


/-! ## 1. Exact Mathematical Targets (Matching `IyouSharpV2Close`) -/

/-- Coefficient of the solid-angle derivative in the IYOU target expressions. -/
noncomputable def c1_iyou : ℝ :=
  2 * (sol0 * Real.sqrt 8) * ((4 * Real.pi - 20 * sol0)⁻¹ * Real.pi⁻¹)

/-- Coefficient of the weighted dihedral derivative in the IYOU target expressions. -/
noncomputable def c2_iyou : ℝ :=
  (2 / 3 : ℝ) * ((6 * sol0 - Real.pi) * Real.sqrt 8) * ((4 * Real.pi - 20 * sol0)⁻¹ * Real.pi⁻¹)

/-- Real target of the first IYOU interval check. -/
noncomputable def target_hS1 (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y4 := x 3; let x1 := y1 * y1; let x4 := y4 * y4
  let m16x1 := 16 - x1
  let l4 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y4
  let dv := (1 / 12 : ℝ) * (y4 * (m16x1 * (16 - 2 * x1 - x4)))
  let ds := 4 * (y1 * y4) + 4 * m16x1 - 32 * y4
  let ddh := 2 * (l4 * m16x1) - 16 * y4
  c1_iyou * ds - c2_iyou * ddh - dv

/-- Real target of the fourth IYOU interval check. -/
noncomputable def target_hS4 (x : Fin 6 → ℝ) : ℝ :=
  let y1 := Real.sqrt 8; let y4 := x 3; let x4 := y4 * y4
  let m16x4 := 16 - x4
  let sq := Real.sqrt (8 - x4)
  let l4 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y4
  let dv := (1 / 12 : ℝ) * (y1 * (m16x4 * (8 - 2 * x4)))
  let ds := 4 * (y1 * y4) + 4 * m16x4 - 32 * y1
  let ddh := l4 * (2 * (y1 * y4)) - 16 * y1
  dv - c1_iyou * ds + c2_iyou * ddh - c2_iyou * (50 / 13 : ℝ) * (m16x4 * sq)

/-- Real target of the IYOU interval check on its restricted slice. -/
noncomputable def target_hSlice (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y4 := x 3; let x1 := y1 * y1; let x4 := y4 * y4
  let m16x1 := 16 - x1; let m16x4 := 16 - x4
  let sq_arg := m16x1 - x4; let sq := Real.sqrt sq_arg
  let vol := (1 / 12 : ℝ) * (y1 * y4 * sq)
  let v1 := (sq_arg - x4) * (2 * (y4 * sq) + m16x1)⁻¹
  let dih1 := Real.pi / 2 - 2 * Real.arctan v1
  let v4 := (sq_arg - x1) * (2 * (y1 * sq) + m16x4)⁻¹
  let dih4 := Real.pi / 2 - 2 * Real.arctan v4
  let sq14 := Real.sqrt (m16x1 * m16x4)
  let v2 := y1 * y4 * (4 * sq + sq14)⁻¹
  let dih2 := Real.pi / 2 - 2 * Real.arctan v2
  let s := 2 * dih1 + 2 * dih4 + 8 * dih2 - 4 * Real.pi
  let l4 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y4
  let dh := l4 * dih4 + 4 * dih2
  vol - c1_iyou * s + c2_iyou * dh

/-- First partial derivative of the discriminant in the squared-edge coordinates. -/
noncomputable def dX1_iyou (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  a4 * (a2 - 2 * a1 + a3 + a5 - a4 + a6) + a2 * a5 + a3 * a6 - a3 * a5 - a2 * a6

/-- Fourth partial derivative of the discriminant in the squared-edge coordinates. -/
noncomputable def dX4_iyou (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  a1 * (a2 - a1 + a3 + a5 - 2 * a4 + a6) + a2 * a5 + a3 * a6 - a2 * a3 - a5 * a6

/-- Real target of the second IYOU interval check. -/
noncomputable def target_hS2 (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y4 := x 3; let y5 := x 4; let y6 := x 5
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let delX := deltaX x1 x2 x3 x4 x5 x6
  let sqD := Real.sqrt delX
  let iu126 := (upsX x1 x2 x6)⁻¹
  let iu234 := (upsX x2 x3 x4)⁻¹
  let t1 := -2 * (y1 * y2 * (dX1_iyou x3 x1 x2 x6 x4 x5 * iu126))
  let d4p := dX4_iyou x2 x3 x1 x5 x6 x4
  let d1p := dX1_iyou x2 x3 x1 x5 x6 x4
  let linp := x3 - 2 * x2 + x1 + x6 - 2 * x5 + x4
  let num2 := d4p * delX + x2 * (d4p * d1p) - 2 * (x2 * (delX * linp))
  let t2 := 2 * (num2 * (iu234 * iu126))
  let t3 := -2 * (y3 * y2 * (dX1_iyou x1 x3 x2 x4 x6 x5 * iu234))
  let t4 := -2 * (y4 * y2 * (dX4_iyou x3 x4 x5 x6 x1 x2 * iu234))
  let t5 := 2 * (y5 * y2)
  let t6 := -2 * (y6 * y2 * (dX4_iyou x1 x6 x5 x4 x3 x2 * iu126))
  let lm := fun yi => (63 / 13 : ℝ) - (25 / 13 : ℝ) * yi
  let two_c1 := 2 * c1_iyou
  let comb := two_c1 * t1
    + (two_c1 - c2_iyou * lm y2) * t2
    + (two_c1 - c2_iyou * lm y3) * t3
    + (two_c1 - c2_iyou * lm y4) * t4
    + (two_c1 - c2_iyou * lm y5) * t5
    + (two_c1 - c2_iyou * lm y6) * t6
  let dv := (1 / 12 : ℝ) * (y2 * dX1_iyou x2 x1 x3 x5 x4 x6)
  dv - comb - c2_iyou * ((25 / 13 : ℝ) * (Real.pi / 2)) * sqD

/-! ## 2. Verified Constant Memberships -/

private theorem siMem_zero_iy : siMem SI.zero 0 := by simp [siMem]

private theorem siMem_eq_iy {s : SI} {a b : ℝ} (h : siMem s a) (he : b = a) : siMem s b := he ▸ h

private theorem siC1Iyou_mem : siMem siC1Iyou c1_iyou := by
  have heq : c1_iyou = 2 * mm1 / Real.pi := by unfold c1_iyou mm1 tau0; ring
  rw [heq]
  obtain ⟨h1, h2⟩ := mm1_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2; have hpi := Real.pi_pos
  exact ⟨by rw [le_div_iff₀ hpi]; norm_num [siC1Iyou, pSNat56]; nlinarith,
         by rw [div_le_iff₀ hpi]; norm_num [siC1Iyou, pSNat56]; nlinarith⟩

private theorem siC2Iyou_mem : siMem siC2Iyou c2_iyou := by
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by
      norm_num)]
  have heq : c2_iyou = 8 * mm2 / Real.pi := by
    unfold c2_iyou mm2 tau0; rw [hs8]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  obtain ⟨h1, h2⟩ := mm2_div_pi_bounds
  exact ⟨by rw [show 8 * mm2 / Real.pi = 8 * (mm2 / Real.pi) by ring]; norm_num [siC2Iyou, pSNat56]
    at h1 ⊢; linarith,
         by rw [show 8 * mm2 / Real.pi = 8 * (mm2 / Real.pi) by ring]; norm_num [siC2Iyou, pSNat56]
           at h2 ⊢; linarith⟩

private theorem siSqrt8Iyou_mem : siMem siSqrt8Iyou (Real.sqrt 8) := by
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num [siSqrt8Iyou, pSNat56]) (by norm_num)]; norm_num [siSqrt8Iyou,
    pSNat56]
  · rw [Real.sqrt_le_iff]; constructor <;> norm_num [siSqrt8Iyou, pSNat56]

private theorem si4PiIyou_mem : siMem si4PiIyou (4 * Real.pi) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real; push_cast at h1 h2
  exact ⟨by norm_num [si4PiIyou, pSNat56]; linarith, by norm_num [si4PiIyou, pSNat56]; linarith⟩

private theorem siC2SlopePi2_mem : siMem siC2SlopePi2 (c2_iyou * ((25 / 13 : ℝ) * (Real.pi / 2))) :=
  by
  obtain ⟨h1, h2⟩ := siC2Iyou_mem; obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2; norm_num [siC2Iyou, pSNat56] at h1 h2
  have hm1 := mul_le_mul h1 hp1 (by norm_num) (by linarith)
  have hm2 := mul_le_mul h2 hp2 (by linarith) (by norm_num)
  exact ⟨by rw [show c2_iyou * ((25 / 13 : ℝ) * (Real.pi / 2)) = (25 / 26 : ℝ) * (c2_iyou * Real.pi)
    by ring]; norm_num [siC2SlopePi2, pSNat56]; linarith,
         by rw [show c2_iyou * ((25 / 13 : ℝ) * (Real.pi / 2)) = (25 / 26 : ℝ) * (c2_iyou * Real.pi)
           by ring]; norm_num [siC2SlopePi2, pSNat56]; linarith⟩

private theorem si63_13_mem : siMem si63_13 (63 / 13 : ℝ) :=
  siMem_eq_iy (siMem_packQR56K ⟨63, 12⟩) (by norm_num [V2Sound.qrToQ])
private theorem si25_13_mem : siMem si25_13 (25 / 13 : ℝ) :=
  siMem_eq_iy (siMem_packQR56K ⟨25, 12⟩) (by norm_num [V2Sound.qrToQ])
private theorem si50_13_mem : siMem si50_13 (50 / 13 : ℝ) :=
  siMem_eq_iy (siMem_packQR56K ⟨50, 12⟩) (by norm_num [V2Sound.qrToQ])
private theorem si1_12_mem : siMem si1_12 (1 / 12 : ℝ) :=
  siMem_eq_iy (siMem_packQR56K ⟨1, 11⟩) (by norm_num [V2Sound.qrToQ])
private theorem si8_mem : siMem si8 (8 : ℝ) :=
  siMem_eq_iy (siMem_packQR56K ⟨8, 0⟩) (by norm_num [V2Sound.qrToQ])
private theorem si16_mem : siMem si16 (16 : ℝ) :=
  siMem_eq_iy (siMem_packQR56K ⟨16, 0⟩) (by norm_num [V2Sound.qrToQ])
private theorem si32_mem : siMem si32 (32 : ℝ) :=
  siMem_eq_iy (siMem_packQR56K ⟨32, 0⟩) (by norm_num [V2Sound.qrToQ])

/-! ## 3. Primitive `AJ` Enclosures -/

private theorem iyFgSet_get (k : Fin 6) (v : SI) (i : Fin 6) :
    fgGet (iyFgSet k.val v) i = if i = k then v else .zero := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem iyConst_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) {cI : SI} {c : ℝ}
    (hc : siMem cI c) : AEncl b (fun _ => c) (iyConst cI) :=
  ⟨hv, fun _ _ => contDiffAt_const, hc,
   fun i => by rw [partial1_const6]; fin_cases i <;> exact siMem_zero_iy,
   fun i j ξ _ => by rw [partial2_const6]; fin_cases i <;> fin_cases j <;> exact siMem_zero_iy⟩

private theorem iyCoord_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6) :
    AEncl b (fun x => x k) (iyCoord k.val ((mkSBox56 b).c.get k)) := by
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  refine ⟨hv, fun x _ => (contDiff_coord6 k).contDiffAt, hb.c_mem k, ?_, ?_⟩
  · intro i; rw [partial1_coord6]; change siMem (fgGet (iyFgSet k.val siOne) i) _
    rw [iyFgSet_get]; split_ifs <;> [exact siOne_mem; exact siMem_zero_iy]
  · intro i j ξ _; rw [partial2_coord6]; fin_cases i <;> fin_cases j <;> exact siMem_zero_iy

private theorem iyAddC_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} {cI : SI} {c : ℝ}
    (hA : AEncl b f A) (hc : siMem cI c) : AEncl b (fun x => f x + c) (iyAddC A cI) := by
  have h := aEncl_const_add hA hc
  have h' : AEncl b (fun x => c + f x) (iyAddC A cI) :=
    ⟨h.valid, h.diff2, by rw [add_comm]; exact siMem_addK hA.v_mem hc, h.g_mem, h.e_mem⟩
  exact aEncl_of_ev h' fun _ _ => Filter.Eventually.of_forall fun _ => add_comm _ _

private theorem iyMul_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x * g x) (iyMul (mkSBox56 b) A B) :=
  aMulWith_encl hA hB
    (fun _ hx => (aCalcVBPB_mem hA hx).1) (fun i _ hx => (aCalcVBPB_mem hA hx).2 i)
    (fun _ hx => (aCalcVBPB_mem hB hx).1) (fun i _ hx => (aCalcVBPB_mem hB hx).2 i)

private theorem iyQuad_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) : AEncl b (fun x => 4 * f x) (iyQuad A) :=
  aEncl_of_ev (aDbl_encl (aDbl_encl hA)) fun _ _ => Filter.Eventually.of_forall fun _ => by ring

private theorem iyLm_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) : AEncl b (fun x => (63 / 13 : ℝ) - (25 / 13 : ℝ) * f x) (iyLm A) :=
  aEncl_of_ev (iyAddC_encl (aMulK_encl (aNeg_encl hA) si25_13_mem) si63_13_mem)
    fun _ _ => Filter.Eventually.of_forall fun _ => by ring

private theorem iyDx1_encl {b : CBox6} {f1 f2 f3 f4 f5 f6 : (Fin 6 → ℝ) → ℝ}
    {A1 A2 A3 A4 A5 A6 : AJ}
    (h1 : AEncl b f1 A1) (h2 : AEncl b f2 A2) (h3 : AEncl b f3 A3)
    (h4 : AEncl b f4 A4) (h5 : AEncl b f5 A5) (h6 : AEncl b f6 A6) :
    AEncl b (fun x => dX1_iyou (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x))
      (iyDx1 (mkSBox56 b) A1 A2 A3 A4 A5 A6) := by
  unfold iyDx1
  have ht1 := iyMul_encl h4 (aSub_encl (aAdd_encl (aAdd_encl (aAdd_encl (aSub_encl h2 (aDbl_encl
    h1)) h3) h5) h6) h4)
  exact aEncl_of_ev (aSub_encl (aSub_encl (aAdd_encl (aAdd_encl ht1 (iyMul_encl h2 h5)) (iyMul_encl
    h3 h6))
    (iyMul_encl h3 h5)) (iyMul_encl h2 h6))
    fun _ _ => Filter.Eventually.of_forall fun _ => by unfold dX1_iyou; ring

private theorem iyDx4_encl {b : CBox6} {f1 f2 f3 f4 f5 f6 : (Fin 6 → ℝ) → ℝ}
    {A1 A2 A3 A4 A5 A6 : AJ}
    (h1 : AEncl b f1 A1) (h2 : AEncl b f2 A2) (h3 : AEncl b f3 A3)
    (h4 : AEncl b f4 A4) (h5 : AEncl b f5 A5) (h6 : AEncl b f6 A6) :
    AEncl b (fun x => dX4_iyou (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x))
      (iyDx4 (mkSBox56 b) A1 A2 A3 A4 A5 A6) := by
  unfold iyDx4
  have ht1 := iyMul_encl h1 (aSub_encl (aAdd_encl (aAdd_encl (aAdd_encl (aSub_encl h2 h1) h3) h5)
    h6) (aDbl_encl h4))
  exact aEncl_of_ev (aSub_encl (aSub_encl (aAdd_encl (aAdd_encl ht1 (iyMul_encl h2 h5)) (iyMul_encl
    h3 h6))
    (iyMul_encl h2 h3)) (iyMul_encl h5 h6))
    fun _ _ => Filter.Eventually.of_forall fun _ => by unfold dX4_iyou; ring

private theorem iyUps_encl {b : CBox6} {fa fb fc : (Fin 6 → ℝ) → ℝ} {A B C : AJ}
    (ha : AEncl b fa A) (hb : AEncl b fb B) (hc : AEncl b fc C) :
    AEncl b (fun x => upsX (fa x) (fb x) (fc x)) (iyUps (mkSBox56 b) A B C) := by
  unfold iyUps
  exact aEncl_of_ev
    (aSub_encl (aSub_encl (aSub_encl (aDbl_encl (aAdd_encl (aAdd_encl (iyMul_encl ha hb) (iyMul_encl
      ha hc)) (iyMul_encl hb hc)))
      (iyMul_encl ha ha)) (iyMul_encl hb hb)) (iyMul_encl hc hc))
    fun _ _ => Filter.Eventually.of_forall fun _ => by unfold upsX; ring

private theorem iyDelta_encl {b : CBox6} {f1 f2 f3 f4 f5 f6 : (Fin 6 → ℝ) → ℝ}
    {A1 A2 A3 A4 A5 A6 : AJ}
    (h1 : AEncl b f1 A1) (h2 : AEncl b f2 A2) (h3 : AEncl b f3 A3)
    (h4 : AEncl b f4 A4) (h5 : AEncl b f5 A5) (h6 : AEncl b f6 A6) :
    AEncl b (fun x => deltaX (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x))
      (iyDelta (mkSBox56 b) A1 A2 A3 A4 A5 A6) := by
  unfold iyDelta
  have t1 := iyMul_encl (iyMul_encl h1 h4) (aSub_encl (aAdd_encl (aAdd_encl (aAdd_encl (aSub_encl h2
    h1) h3) h5) h6) h4)
  have t2 := iyMul_encl (iyMul_encl h2 h5) (aSub_encl (aAdd_encl (aAdd_encl (aAdd_encl (aSub_encl h1
    h2) h3) h4) h6) h5)
  have t3 := iyMul_encl (iyMul_encl h3 h6) (aSub_encl (aAdd_encl (aAdd_encl (aAdd_encl (aSub_encl h1
    h3) h2) h4) h5) h6)
  have s1 := iyMul_encl (iyMul_encl h2 h3) h4
  have s2 := iyMul_encl (iyMul_encl h1 h3) h5
  have s3 := iyMul_encl (iyMul_encl h1 h2) h6
  have s4 := iyMul_encl (iyMul_encl h4 h5) h6
  exact aEncl_of_ev (aSub_encl (aSub_encl (aSub_encl (aSub_encl (aAdd_encl (aAdd_encl t1 t2) t3) s1)
    s2) s3) s4)
    fun _ _ => Filter.Eventually.of_forall fun _ => by unfold deltaX; ring

/-! ## 4. Evaluator Soundness (`hS1`, `hS4`, `hSlice`, `hS2`) -/

theorem evalIyouHS1AJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    AEncl b target_hS1 (evalIyouHS1AJ (mkSBox56 b)) := by
  unfold evalIyouHS1AJ
  have hy1 := iyCoord_encl hv 0
  have hy4 := iyCoord_encl hv 3
  have hx1 := iyMul_encl hy1 hy1
  have hx4 := iyMul_encl hy4 hy4
  have hm16 := aSub_encl (iyConst_encl hv si16_mem) hx1
  have hl4 := iyLm_encl hy4
  have hdv := aMulK_encl (iyMul_encl hy4 (iyMul_encl hm16 (aSub_encl (aSub_encl (iyConst_encl hv
    si16_mem) (aDbl_encl hx1)) hx4))) si1_12_mem
  have hds := aSub_encl (aAdd_encl (iyQuad_encl (iyMul_encl hy1 hy4)) (iyQuad_encl hm16))
    (aMulK_encl hy4 si32_mem)
  have hddh := aSub_encl (aDbl_encl (iyMul_encl hl4 hm16)) (aMulK_encl hy4 si16_mem)
  exact aEncl_of_ev (aSub_encl (aSub_encl (aMulK_encl hds siC1Iyou_mem) (aMulK_encl hddh
    siC2Iyou_mem)) hdv)
    fun _ _ => Filter.Eventually.of_forall fun _ => by unfold target_hS1; ring

theorem evalIyouHS4AJ_encl {b : CBox6} {sq : List QR} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalIyouHS4AJ sq (mkSBox56 b) = some R) :
    AEncl b target_hS4 R := by
  match sq with
  | [s0, s1, s2, s3] =>
    unfold evalIyouHS4AJ at hok; dsimp only at hok
    obtain ⟨sq8, hsq8_ok, hok⟩ := opt_some hok
    injection hok with hR; subst hR
    have hy1 := iyConst_encl hv siSqrt8Iyou_mem
    have hy4 := iyCoord_encl hv 3
    have hx4 := iyMul_encl hy4 hy4
    have hm16 := aSub_encl (iyConst_encl hv si16_mem) hx4
    obtain ⟨_, hsq8⟩ := aSqrt_encl (aSub_encl (iyConst_encl hv si8_mem) hx4) hsq8_ok
    have hl4 := iyLm_encl hy4
    have hdv := aMulK_encl (iyMul_encl hy1 (iyMul_encl hm16 (aSub_encl (iyConst_encl hv si8_mem)
      (aDbl_encl hx4)))) si1_12_mem
    have hds := aSub_encl (aAdd_encl (iyQuad_encl (iyMul_encl hy1 hy4)) (iyQuad_encl hm16))
      (aMulK_encl hy1 si32_mem)
    have hddh := aSub_encl (iyMul_encl hl4 (aDbl_encl (iyMul_encl hy1 hy4))) (aMulK_encl hy1
      si16_mem)
    have htail := aMulK_encl (iyMul_encl hm16 hsq8) (siMem_mul56K siC2Iyou_mem si50_13_mem)
    exact aEncl_of_ev (aSub_encl (aAdd_encl (aSub_encl hdv (aMulK_encl hds siC1Iyou_mem))
      (aMulK_encl hddh siC2Iyou_mem)) htail)
      fun _ _ => Filter.Eventually.of_forall fun _ => by unfold target_hS4; ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [evalIyouHS4AJ] at hok

theorem evalIyouHSliceAJ_encl {b : CBox6} {sq : List QR} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalIyouHSliceAJ sq (mkSBox56 b) = some R) :
    AEncl b target_hSlice R := by
  match sq with
  | [s0, s1, s2, s3, s4, s5, s6, s7] =>
    unfold evalIyouHSliceAJ at hok; dsimp only at hok
    obtain ⟨sqR, hsqR_ok, hok⟩ := opt_some hok
    obtain ⟨sq14, hsq14_ok, hok⟩ := opt_some hok
    obtain ⟨i1, hi1_ok, hok⟩ := opt_some hok
    obtain ⟨i4, hi4_ok, hok⟩ := opt_some hok
    obtain ⟨i2, hi2_ok, hok⟩ := opt_some hok
    injection hok with hR; subst hR
    have hy1 := iyCoord_encl hv 0
    have hy4 := iyCoord_encl hv 3
    have hx1 := iyMul_encl hy1 hy1
    have hx4 := iyMul_encl hy4 hy4
    have hm16x1 := aSub_encl (iyConst_encl hv si16_mem) hx1
    have hm16x4 := aSub_encl (iyConst_encl hv si16_mem) hx4
    have hsqArg := aSub_encl hm16x1 hx4
    obtain ⟨_, hsqR⟩ := aSqrt_encl hsqArg hsqR_ok
    obtain ⟨_, hsq14⟩ := aSqrt_encl (iyMul_encl hm16x1 hm16x4) hsq14_ok
    have hy1y4 := iyMul_encl hy1 hy4
    have hvol := aMulK_encl (iyMul_encl hy1y4 hsqR) si1_12_mem
    obtain ⟨_, hi1⟩ := aInvPos_encl (aAdd_encl (aDbl_encl (iyMul_encl hy4 hsqR)) hm16x1) hi1_ok
    obtain ⟨_, hi4⟩ := aInvPos_encl (aAdd_encl (aDbl_encl (iyMul_encl hy1 hsqR)) hm16x4) hi4_ok
    obtain ⟨_, hi2⟩ := aInvPos_encl (aAdd_encl (iyQuad_encl hsqR) hsq14) hi2_ok
    have hdih1 := aSub_encl (iyConst_encl hv siPi2_mem) (aDbl_encl (aAtan_encl (iyMul_encl
      (aSub_encl hsqArg hx4) hi1)))
    have hdih4 := aSub_encl (iyConst_encl hv siPi2_mem) (aDbl_encl (aAtan_encl (iyMul_encl
      (aSub_encl hsqArg hx1) hi4)))
    have hdih2 := aSub_encl (iyConst_encl hv siPi2_mem) (aDbl_encl (aAtan_encl (iyMul_encl hy1y4
      hi2)))
    have hs := aSub_encl (aAdd_encl (aAdd_encl (aDbl_encl hdih1) (aDbl_encl hdih4)) (aDbl_encl
      (iyQuad_encl hdih2))) (iyConst_encl hv si4PiIyou_mem)
    have hdh := aAdd_encl (iyMul_encl (iyLm_encl hy4) hdih4) (iyQuad_encl hdih2)
    exact aEncl_of_ev (aAdd_encl (aSub_encl hvol (aMulK_encl hs siC1Iyou_mem)) (aMulK_encl hdh
      siC2Iyou_mem))
      fun _ _ => Filter.Eventually.of_forall fun _ => by unfold target_hSlice; ring_nf
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _,
    _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [evalIyouHSliceAJ] at hok

theorem evalIyouHS2AJ_encl {b : CBox6} {sq : List QR} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalIyouHS2AJ sq (mkSBox56 b) = some R) :
    AEncl b target_hS2 R := by
  match sq with
  | [s0, s1, s2, s3] =>
    unfold evalIyouHS2AJ at hok; dsimp only at hok
    obtain ⟨sqD, hsqD_ok, hok⟩ := opt_some hok
    obtain ⟨iu126, hiu126_ok, hok⟩ := opt_some hok
    obtain ⟨iu234, hiu234_ok, hok⟩ := opt_some hok
    injection hok with hR; subst hR
    have hy1 := iyCoord_encl hv 0; have hy2 := iyCoord_encl hv 1; have hy3 := iyCoord_encl hv 2
    have hy4 := iyCoord_encl hv 3; have hy5 := iyCoord_encl hv 4; have hy6 := iyCoord_encl hv 5
    have hx1 := iyMul_encl hy1 hy1; have hx2 := iyMul_encl hy2 hy2; have hx3 := iyMul_encl hy3 hy3
    have hx4 := iyMul_encl hy4 hy4; have hx5 := iyMul_encl hy5 hy5; have hx6 := iyMul_encl hy6 hy6
    have hdelX := iyDelta_encl hx1 hx2 hx3 hx4 hx5 hx6
    obtain ⟨_, hsqD⟩ := aSqrt_encl hdelX hsqD_ok
    obtain ⟨_, hiu126⟩ := aInvPos_encl (iyUps_encl hx1 hx2 hx6) hiu126_ok
    obtain ⟨_, hiu234⟩ := aInvPos_encl (iyUps_encl hx2 hx3 hx4) hiu234_ok
    have ht1 := aNeg_encl (aDbl_encl (iyMul_encl (iyMul_encl hy1 hy2) (iyMul_encl (iyDx1_encl hx3
      hx1 hx2 hx6 hx4 hx5) hiu126)))
    have hd4p := iyDx4_encl hx2 hx3 hx1 hx5 hx6 hx4
    have hd1p := iyDx1_encl hx2 hx3 hx1 hx5 hx6 hx4
    have hlinp := aAdd_encl (aSub_encl (aAdd_encl (aAdd_encl (aSub_encl hx3 (aDbl_encl hx2)) hx1)
      hx6) (aDbl_encl hx5)) hx4
    have hnum2 := aSub_encl (aAdd_encl (iyMul_encl hd4p hdelX) (iyMul_encl hx2 (iyMul_encl hd4p
      hd1p)))
      (aDbl_encl (iyMul_encl hx2 (iyMul_encl hdelX hlinp)))
    have ht2 := aDbl_encl (iyMul_encl hnum2 (iyMul_encl hiu234 hiu126))
    have ht3 := aNeg_encl (aDbl_encl (iyMul_encl (iyMul_encl hy3 hy2) (iyMul_encl (iyDx1_encl hx1
      hx3 hx2 hx4 hx6 hx5) hiu234)))
    have ht4 := aNeg_encl (aDbl_encl (iyMul_encl (iyMul_encl hy4 hy2) (iyMul_encl (iyDx4_encl hx3
      hx4 hx5 hx6 hx1 hx2) hiu234)))
    have ht5 := aDbl_encl (iyMul_encl hy5 hy2)
    have ht6 := aNeg_encl (aDbl_encl (iyMul_encl (iyMul_encl hy6 hy2) (iyMul_encl (iyDx4_encl hx1
      hx6 hx5 hx4 hx3 hx2) hiu126)))
    have htwoC1 := iyConst_encl hv (siMem_dblK siC1Iyou_mem)
    have hw := fun {fy : (Fin 6 → ℝ) → ℝ} {Ay : AJ} (hy : AEncl b fy Ay) =>
      aSub_encl htwoC1 (aMulK_encl (iyLm_encl hy) siC2Iyou_mem)
    have hcomb := aAdd_encl (aAdd_encl (aAdd_encl (aAdd_encl (aAdd_encl
      (iyMul_encl htwoC1 ht1) (iyMul_encl (hw hy2) ht2)) (iyMul_encl (hw hy3) ht3))
      (iyMul_encl (hw hy4) ht4)) (iyMul_encl (hw hy5) ht5)) (iyMul_encl (hw hy6) ht6)
    have hdv := aMulK_encl (iyMul_encl hy2 (iyDx1_encl hx2 hx1 hx3 hx5 hx4 hx6)) si1_12_mem
    exact aEncl_of_ev (aSub_encl (aSub_encl hdv hcomb) (aMulK_encl hsqD siC2SlopePi2_mem))
      fun _ _ => Filter.Eventually.of_forall fun _ => by unfold target_hS2; ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [evalIyouHS2AJ] at hok

/-! ## 5. `checkIyouTree` Soundness -/

/-- Interpret a residual certificate DAG as the real function it bounds. -/
noncomputable def IyouSpec.target : IyouSpec → (Fin 6 → ℝ) → ℝ
  | .hS1 => target_hS1
  | .hS4 => target_hS4
  | .hSlice => target_hSlice
  | .hS2 => target_hS2

theorem iyouSpec_sound (sp : IyouSpec) {b : CBox6} {sq : List QR} {j : SJet56}
    (hv : boxValidB b.lo b.hi = true) (ho : sp.eval sq (mkSBox56 b) = some j) :
    SActiveEncl (mkSBox56 b) b sp.target j := by
  cases sp with
  | hS1 =>
    simp only [IyouSpec.eval, Option.some.injEq] at ho; subst ho
    exact (evalIyouHS1AJ_encl hv).toSActiveEncl
  | hS4 =>
    simp only [IyouSpec.eval, Option.map_eq_some_iff] at ho
    obtain ⟨A, hA, rfl⟩ := ho
    exact (evalIyouHS4AJ_encl hv hA).toSActiveEncl
  | hSlice =>
    simp only [IyouSpec.eval, Option.map_eq_some_iff] at ho
    obtain ⟨A, hA, rfl⟩ := ho
    exact (evalIyouHSliceAJ_encl hv hA).toSActiveEncl
  | hS2 =>
    simp only [IyouSpec.eval, Option.map_eq_some_iff] at ho
    obtain ⟨A, hA, rfl⟩ := ho
    exact (evalIyouHS2AJ_encl hv hA).toSActiveEncl

theorem checkIyouTree_sound (sp : IyouSpec) (box : CBox6) (tree : IyouTree)
    (hcert : checkIyouTree sp box tree = true) :
    ∀ x, boxMemV2 box x → 0 < sp.target x := by
  induction tree generalizing box with
  | k2t sq =>
    unfold checkIyouTree at hcert
    rw [bool_casesOn_eq_ite] at hcert
    split_ifs at hcert with hv
    · cases he : sp.eval sq (mkSBox56 box) with
      | none => simp [he] at hcert
      | some root =>
        simp only [he] at hcert
        exact sSlackOk56_pos (mkSBox56_ok hv) (iyouSpec_sound sp hv he) hcert
  | bisect dim cut l r ihl ihr =>
    simp only [checkIyouTree, Bool.and_eq_true] at hcert
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hcert
    intro x hx
    have hclo : (V2Sound.qrToQ (box.lo dim) : ℝ) ≤ (V2Sound.qrToQ cut : ℝ) := qrToQ_le_R hlo
    have hchi : (V2Sound.qrToQ cut : ℝ) ≤ (V2Sound.qrToQ (box.hi dim) : ℝ) := qrToQ_le_R hhi
    by_cases hxc : x dim ≤ (V2Sound.qrToQ cut : ℝ)
    · refine ihl (boxSplitLeft box dim cut) hl x fun i => ?_
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitLeft, ↓reduceIte]; exact ⟨(hx i).1, hxc⟩
      · simpa [boxSplitLeft, boxMemV2, hi] using hx i
    · refine ihr (boxSplitRight box dim cut) hr x fun i => ?_
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitRight, ↓reduceIte]; exact ⟨le_of_not_ge hxc, (hx
        i).2⟩
      · simpa [boxSplitRight, boxMemV2, hi] using hx i

end Kepler.Nli.Backport3.IyouAnalytic
