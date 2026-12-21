/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.TskCell3.QPadeAnalyticCore
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Sound
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound

/-!
# QPade Analytic Sound

Kepler.Nli.TskCell3.QPadeAnalyticSound — Soundness of `evalQPadeAJ` and `checkQPadeTree`
reusing `Analytic56SoundBase` + `Analytic56MulSound` + `Analytic56Sound`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.TskCell3

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox
  qrToQ qrToQ_def qrVal_le deltaXY dXPartY gchi1R)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact (SBox56 SI pSNat56 siPackQR56K siAddK siMul56K siDblK
  boxPinFace mkSBox56 sSlackOk56 sCheckMonoDir56 sCheckMonoDir56_sound)
open Kepler.Nli.Engines.LpCompact.V2Sound (siMem siMem_zero boxMemV2 boxMidV2
  mkSBox56_ok sBoxOk_delta_bound sSlackOk56_pos)
open Kepler.Nli.Engines.RestCompact


private theorem fin6_qp (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private theorem opt_some_qp {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : Option.rec none f o = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

private theorem qrToQ_cast_qp (q : QR) : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d + 1 : Nat) : ℝ) := by
  rw [qrToQ_def]; push_cast; rfl

private theorem qpC1_12_mem : siMem (siPackQR56K ⟨1, 11⟩) (1 / 12 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 11⟩; rw [qrToQ_cast_qp] at h; norm_num at h; exact h

private theorem qpCFive_mem : siMem qpCFive (5 : ℝ) := by
  have h := siMem_packQR56K ⟨5, 0⟩; rw [qrToQ_cast_qp] at h; norm_num at h; exact h

private theorem qpCTwelve_mem : siMem qpCTwelve (12 : ℝ) := by
  have h := siMem_packQR56K ⟨12, 0⟩; rw [qrToQ_cast_qp] at h; norm_num at h; exact h

private theorem qpC8_9_mem : siMem qpC8_9 (8 / 9 : ℝ) := by
  have h := siMem_packQR56K ⟨8, 8⟩; rw [qrToQ_cast_qp] at h; norm_num at h; exact h

private theorem qpC50_9_mem : siMem qpC50_9 (50 / 9 : ℝ) := by
  have h := siMem_packQR56K ⟨50, 8⟩; rw [qrToQ_cast_qp] at h; norm_num at h; exact h

private theorem aEncl_congr {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (h : AEncl b f A) (heq : ∀ x, f x = g x) : AEncl b g A := by
  have : f = g := funext heq
  exact this ▸ h

private theorem mulByYk_1_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {A : AJ} {VA : SI} {PA : FG}
    (hA : AEncl b f A)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x)) :
    let box := mkSBox56 b
    AEncl b (fun x => f x * x 1)
      (mulByYk 1 (ziInfA box.c.c1 box.w.w1) box.c.c1 A VA PA) := by
  dsimp only
  have hb := mkSBox56_ok hv
  have hY1 : ∀ x, boxMemV2 b x → siMem (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (x 1) :=
    fun x hx => siMem_ziInfA (hb.c_mem 1) (sBoxOk_delta_bound hb hx 1)
  have h := mulAJ1_1_encl hA 0 1 hVA hPA
    (by simpa using hb.c_mem 1) aOne_mem
    (by intro x hx; simpa using hY1 x hx) aOne_mem siMem_zero
  unfold mulByYk
  exact aEncl_congr h (fun x => by ring)

private theorem box_shared_qp {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let Y0 := ziInfA y0 box.w.w0; let Y1 := ziInfA y1 box.w.w1; let Y2 := ziInfA y2 box.w.w2
    let Y3 := ziInfA y3 box.w.w3; let Y4 := ziInfA y4 box.w.w4; let Y5 := ziInfA y5 box.w.w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
    let y10 := siDblK (siDblK (siMul56K Y1 Y0))
    let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
    let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1))
    let y32 := siDblK (siDblK (siMul56K Y3 Y2))
    let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1))
    let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
    let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1))
    let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3))
    let y54 := siDblK (siDblK (siMul56K Y5 Y4))
    (∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i)) ∧
    (∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5)
      (boxMidV2 b i * boxMidV2 b i)) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i)) ∧
    siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2
      +
      boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54)
      ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) := by
  dsimp only
  have hb := mkSBox56_ok hv
  have hy : ∀ i : Fin 6, siMem ((mkSBox56 b).c.get i) (boxMidV2 b i) := hb.c_mem
  have hY : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (ziInfA ((mkSBox56 b).c.get i) ((mkSBox56
    b).w.get i)) (ξ i) :=
    fun ξ hξ i => siMem_ziInfA (hb.c_mem i) (sBoxOk_delta_bound hb hξ i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases fin6_qp i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hy 0
    · exact hy 1
    · exact hy 2
    · exact hy 3
    · exact hy 4
    · exact hy 5
  · intro i; rcases fin6_qp i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hy 0) (hy 0)
    · exact siMem_mul56K (hy 1) (hy 1)
    · exact siMem_mul56K (hy 2) (hy 2)
    · exact siMem_mul56K (hy 3) (hy 3)
    · exact siMem_mul56K (hy 4) (hy 4)
    · exact siMem_mul56K (hy 5) (hy 5)
  · intro ξ hξ i; rcases fin6_qp i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hY ξ hξ 0) (hY ξ hξ 0)
    · exact siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 1)
    · exact siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 2)
    · exact siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 3)
    · exact siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 4)
    · exact siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 5)
  · exact siMem_addK (siMem_addK (siMem_addK (siMem_mul56K (hy 0) (hy 0)) (siMem_mul56K (hy 1) (hy
    1)))
      (siMem_mul56K (hy 2) (hy 2)))
      (siMem_addK (siMem_addK (siMem_mul56K (hy 3) (hy 3)) (siMem_mul56K (hy 4) (hy 4)))
        (siMem_mul56K (hy 5) (hy 5)))
      |> fun h => by
        rw [show boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2
          b 2 +
            boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5
              =
            ((boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b
              2) +
            (boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b
              5)) by ring]
        exact h
  · intro ξ hξ i j hji
    rcases fin6_qp i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_qp j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | (exfalso; omega)
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 3)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 3)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 4)))

/-- Exact target function matching `WkgXllClose.qPadeCFTarget`. -/
noncomputable def qPadeAnalyticTarget (x : Fin 6 → ℝ) : ℝ :=
  let diffC (k : Fin 6) : ℝ := restDerivCoef cfgXll k x * x 1 - restDerivCoef cfgXll 1 x * x k
  let upsA := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let upsB := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let alg :=
    x 1 * dXPartY 1 x * (1 / 12 : ℝ)
    + diffC 4 * x 4 * 2
    - (diffC 0 * x 0 * dXPartY 2 x + diffC 5 * x 5 * dXPartY 3 x) * upsA⁻¹ * 2
    - (diffC 2 * x 2 * dXPartY 0 x + diffC 3 * x 3 * dXPartY 5 x) * upsB⁻¹ * 2
  let D := deltaXY x
  let d5 := dXPartY 4 x
  let pDen := 5 * (d5 * d5) + 12 * (x 1 * x 1 * D)
  alg - gchi1R * ((8 / 9 : ℝ) * (x 1 * D * d5⁻¹) + (50 / 9 : ℝ) * (x 1 * D * d5 * pDen⁻¹))

private theorem evalQPadeAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) {R : AJ}
    (hres : evalQPadeAJ (mkSBox56 b) = some R) :
    AEncl b qPadeAnalyticTarget R := by
  have hvp_mem : ∀ {f : (Fin 6 → ℝ) → ℝ} {A : AJ}, AEncl b f A →
      ∀ x, boxMemV2 b x → siMem (aCalcVBPB (mkSBox56 b) A).1 (f x) ∧
        ∀ i : Fin 6, siMem (fgGet (aCalcVBPB (mkSBox56 b) A).2 i) (partial1 i f x) :=
    fun hA x hx => aCalcVBPB_mem hA hx
  obtain ⟨hy, hx, hX, hS, hY⟩ := box_shared_qp hv
  have hdx0 := mkDx0A_encl hv hy hx hX hS hY
  have hdx1 := mkDx1A_encl hv hy hx hX hS hY
  have hdx2 := mkDx2A_encl hv hy hx hX hS hY
  have hdx3 := mkDx3A_encl hv hy hx hX hS hY
  have hdx4 := mkDx4A_encl hv hy hx hX hS hY
  have hdx5 := mkDx5A_encl hv hy hx hX hS hY
  have hD := mkDeltaA_encl hv hy hx hX (fun i => by
    rcases fin6_qp i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hdx0.v_mem | exact hdx1.v_mem | exact hdx2.v_mem |
        exact hdx3.v_mem | exact hdx4.v_mem | exact hdx5.v_mem) hY
  unfold evalQPadeAJ at hres
  dsimp only at hres
  obtain ⟨⟨invA, ivbA, pA0, pA1, pA5⟩, hinvA, hres1⟩ := opt_some_qp hres
  obtain ⟨⟨invB, ivbB, pB1, pB2, pB3⟩, hinvB, hres2⟩ := opt_some_qp hres1
  obtain ⟨invD5, hinvD5, hres3⟩ := opt_some_qp hres2
  obtain ⟨invPDen, hinvPDen, hres4⟩ := opt_some_qp hres3
  have hR := Option.some.inj hres4; subst hR
  -- `alg`
  have htVol := aMulK_encl (mulByYk_1_encl hv hdx1 (fun x hx => (hvp_mem hdx1 x hx).1) (fun x hx =>
    (hvp_mem hdx1 x hx).2))
    qpC1_12_mem
  have htOpp := mkOppTermAJ_encl hv cfgXll 1 4 (by decide)
  have htA1 := mulDxBy2Term_encl cfgXll 1 0 (by decide) hdx2
    (fun x hx => (hvp_mem hdx2 x hx).1) (fun x hx => (hvp_mem hdx2 x hx).2)
  have htA2 := mulDxBy2Term_encl cfgXll 1 5 (by decide) hdx3
    (fun x hx => (hvp_mem hdx3 x hx).1) (fun x hx => (hvp_mem hdx3 x hx).2)
  have hsumA := aAdd_encl htA1 htA2
  have htB1 := mulDxBy2Term_encl cfgXll 1 2 (by decide) hdx0
    (fun x hx => (hvp_mem hdx0 x hx).1) (fun x hx => (hvp_mem hdx0 x hx).2)
  have htB2 := mulDxBy2Term_encl cfgXll 1 3 (by decide) hdx5
    (fun x hx => (hvp_mem hdx5 x hx).1) (fun x hx => (hvp_mem hdx5 x hx).2)
  have hsumB := aAdd_encl htB1 htB2
  obtain ⟨_, hJA, hvbA, hpA0, hpA1, hpA5⟩ := invUps3_encl hv 0 1 5 (by decide) (by decide) (by
    decide) hinvA
  have hfA := mulAJ3_015_encl hsumA hJA
    (fun x hx => (hvp_mem hsumA x hx).1) (fun x hx => (hvp_mem hsumA x hx).2) hvbA hpA0 hpA1 hpA5
  obtain ⟨_, hJB, hvbB, hpB1, hpB2, hpB3⟩ := invUps3_encl hv 1 2 3 (by decide) (by decide) (by
    decide) hinvB
  have hfB := mulAJ3_123_encl hsumB hJB
    (fun x hx => (hvp_mem hsumB x hx).1) (fun x hx => (hvp_mem hsumB x hx).2) hvbB hpB1 hpB2 hpB3
  have halg := aSub_encl (aSub_encl (aAdd_encl htVol htOpp) (aDbl_encl hfA)) (aDbl_encl hfB)
  -- Padé `[3,2]`
  have hy1D := mulByYk_1_encl hv hD (fun x hx => (hvp_mem hD x hx).1) (fun x hx => (hvp_mem hD x
    hx).2)
  have hx1D := mulByYk_1_encl hv hy1D (fun x hx => (hvp_mem hy1D x hx).1) (fun x hx => (hvp_mem hy1D
    x hx).2)
  have hd5sq := aMulWith_encl hdx4 hdx4
    (fun x hx => (hvp_mem hdx4 x hx).1) (fun x hx => (hvp_mem hdx4 x hx).1)
    (fun x hx => (hvp_mem hdx4 x hx).2) (fun x hx => (hvp_mem hdx4 x hx).2)
  have hpDen := aAdd_encl (aMulK_encl hd5sq qpCFive_mem) (aMulK_encl hx1D qpCTwelve_mem)
  obtain ⟨_, hi5⟩ := aInvPos_encl hdx4 hinvD5
  obtain ⟨_, hiP⟩ := aInvPos_encl hpDen hinvPDen
  have hy1Dd5 := aMulWith_encl hy1D hdx4
    (fun x hx => (hvp_mem hy1D x hx).1) (fun x hx => (hvp_mem hdx4 x hx).1)
    (fun x hx => (hvp_mem hy1D x hx).2) (fun x hx => (hvp_mem hdx4 x hx).2)
  have hp1 := aMulK_encl (aMulWith_encl hy1D hi5
    (fun x hx => (hvp_mem hy1D x hx).1) (fun x hx => (hvp_mem hi5 x hx).1)
    (fun x hx => (hvp_mem hy1D x hx).2) (fun x hx => (hvp_mem hi5 x hx).2)) qpC8_9_mem
  have hp2 := aMulK_encl (aMulWith_encl hy1Dd5 hiP
    (fun x hx => (hvp_mem hy1Dd5 x hx).1) (fun x hx => (hvp_mem hiP x hx).1)
    (fun x hx => (hvp_mem hy1Dd5 x hx).2) (fun x hx => (hvp_mem hiP x hx).2)) qpC50_9_mem
  have hfin := aSub_encl halg (aMulK_encl (aAdd_encl hp1 hp2) aGchi1_mem)
  refine aEncl_congr hfin fun x => ?_
  have huA : ups3Fun 0 1 5 x = upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := by
    unfold ups3Fun upsX
    ring
  have huB : ups3Fun 1 2 3 x = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by
    unfold ups3Fun upsX
    ring
  unfold qPadeAnalyticTarget diffCFun; rw [huA, huB]; ring

private theorem tBox_lo_qp (b : CBox6) (i : Fin 6) :
    (((tBox b).lo i).toQ : ℝ) = (qrToQ (b.lo i) : ℝ) := by
  simp [tBox, qrToQ_def]

private theorem tBox_hi_qp (b : CBox6) (i : Fin 6) :
    (((tBox b).hi i).toQ : ℝ) = (qrToQ (b.hi i) : ℝ) := by
  simp [tBox, qrToQ_def]

private theorem boxPinFace_mem_qp {cur : CBox6} {x : Fin 6 → ℝ}
    (hx : (tBox cur).mem x) (dim : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace cur dim toHi)).mem
      (Function.update x dim (qrToQ (if toHi then cur.hi dim else cur.lo dim) : ℝ)) := by
  intro i
  rw [tBox_lo_qp, tBox_hi_qp]
  by_cases hi : i = dim
  · subst hi; simp only [Function.update_self, boxPinFace, ↓reduceIte]; exact ⟨le_rfl, le_rfl⟩
  · simp only [Function.update_of_ne hi, boxPinFace, hi, ↓reduceIte]
    have hxi := hx i
    change (((tBox cur).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox cur).hi i).toQ : ℝ) at hxi
    rwa [tBox_lo_qp, tBox_hi_qp] at hxi

/-- Soundness of `checkQPadeTree`: certifies `0 < qPadeAnalyticTarget x` on `tBox cur`. -/
theorem checkQPadeTree_sound (tree : RestTree) :
    ∀ (cur : CBox6), checkQPadeTree cur tree = true →
      ∀ x, (tBox cur).mem x → 0 < qPadeAnalyticTarget x := by
  induction tree with
  | k2t tags sqrts =>
    intro cur hchk x hx
    unfold checkQPadeTree at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : evalQPadeAJ (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk
        have hAE := evalQPadeAJ_encl hv he
        exact sSlackOk56_pos (mkSBox56_ok hv) hAE.toSActiveEncl hchk x ((boxMemV2_iff_tBox cur
          x).mpr hx)
  | bisect dim cut l r ihl ihr =>
    intro cur hchk x hx
    unfold checkQPadeTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, hl⟩, hr⟩ := hchk
    have hsplit : (tBox (boxSplitLeft cur dim cut)).mem x ∨ (tBox (boxSplitRight cur dim cut)).mem x
      := by
      rcases le_total (x dim) (qrToQ cut : ℝ) with hle | hge
      · left; intro i
        rw [tBox_lo_qp, tBox_hi_qp]
        have hxi := hx i
        change (((tBox cur).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox cur).hi i).toQ : ℝ) at hxi
        rw [tBox_lo_qp, tBox_hi_qp] at hxi
        by_cases hi : i = dim
        · subst hi; simp only [boxSplitLeft, ↓reduceIte]; exact ⟨hxi.1, hle⟩
        · simp only [boxSplitLeft, hi, ↓reduceIte]; exact hxi
      · right; intro i
        rw [tBox_lo_qp, tBox_hi_qp]
        have hxi := hx i
        change (((tBox cur).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox cur).hi i).toQ : ℝ) at hxi
        rw [tBox_lo_qp, tBox_hi_qp] at hxi
        by_cases hi : i = dim
        · subst hi; simp only [boxSplitRight, ↓reduceIte]; exact ⟨hge, hxi.2⟩
        · simp only [boxSplitRight, hi, ↓reduceIte]; exact hxi
    rcases hsplit with hxL | hxR
    · exact ihl _ hl x hxL
    · exact ihr _ hr x hxR
  | monoPin dim toHi tags sqrts child ih =>
    intro cur hchk x hx
    unfold checkQPadeTree at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : evalQPadeAJ (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk; dsimp only at hchk
        cases hm : sCheckMonoDir56 (mkSBox56 cur) (ajToSJet (mkSBox56 cur) A) dim toHi with
        | false => rw [hm] at hchk; cases hchk
        | true =>
          rw [hm] at hchk
          have hAE := evalQPadeAJ_encl hv he
          have hle := sCheckMonoDir56_sound hv hAE.toSActiveEncl dim toHi hm x hx
          have hx' := boxPinFace_mem_qp hx dim toHi
          have hle' : qPadeAnalyticTarget (Function.update x dim (qrToQ (if toHi then cur.hi dim
            else cur.lo dim) : ℝ)) ≤
              qPadeAnalyticTarget x := by cases toHi <;> simpa using hle
          exact lt_of_lt_of_le (ih _ hchk _ hx') hle'
  | _ => intro _ hchk; cases hchk

end Kepler.Nli.TskCell3
