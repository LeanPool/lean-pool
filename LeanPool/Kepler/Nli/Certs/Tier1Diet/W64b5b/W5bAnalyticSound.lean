/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bAnalyticCore
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound

/-!
# W5b Analytic Sound

Kepler.Nli.Tier1Diet.W64b5b.W5bAnalyticSound — Mathlib Soundness Bridge for `W5bAnalyticCore`.

Proves `AEncl` soundness for `evalX4StarGtAJ`, `evalX4StarLtAJ`, `evalScoutTaumAJ`, and
`checkSimTreeW5b_sound` / `_1_sound` / `_2_sound` — zero `FlatJet56` dependency!

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b.W5bAnalytic

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox boxValidB boxSplitLeft boxSplitRight
  qrVal_le qrVal_lt)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Kepler.Nli.Engines.AnalyticBase56 (evalDihMobiusFromDen_encl siPi2 siPi4)
open Kepler.Nli.Tier1Diet.AnalyticExt
open Kepler.Nli.Tier1Diet.W64b5b (SimTreeL2Plus x4StarGtVal scoutTaumVal)
open Filter
open scoped Topology


/-! ## 1. Shared Primitive `AJ` Enclosures -/

private theorem afgSet_get_w (k : Fin 6) (v : SI) (i : Fin 6) :
    afgGet (afgSet k.val v) i = if i = k then v else .zero := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem afhDiag_get_w (k : Fin 6) (v : SI) (i j : Fin 6) :
    afhGet (afhDiag k.val v) i j = if i = k ∧ j = k then v else .zero := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

private theorem siMem_zero_w : siMem SI.zero 0 := by simp [siMem]

private theorem aConst_encl_w {b : CBox6} (hv : boxValidB b.lo b.hi = true) {cI : SI} {c : ℝ}
    (hc : siMem cI c) : AEncl b (fun _ => c) (aConst cI) :=
  ⟨hv, fun _ _ => contDiffAt_const, hc,
   fun i => by rw [partial1_const_lp]; fin_cases i <;> exact siMem_zero_w,
   fun i j ξ _ => by rw [partial2_const_lp]; fin_cases i <;> fin_cases j <;> exact siMem_zero_w⟩

private theorem mkCoordAJ_encl_w {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6) :
    AEncl b (fun x => x k) (mkCoordAJ k.val ((mkSBox56 b).c.get k)) := by
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  refine ⟨hv, fun _ _ => (contDiff_coord6_lp k).contDiffAt, hb.c_mem k, ?_, ?_⟩
  · intro i; rw [partial1_coord6]; change siMem (afgGet (afgSet k.val lOne) i) _
    rw [afgSet_get_w]; split_ifs <;> [exact lOne_mem; exact siMem_zero_w]
  · intro i j ξ _; rw [partial2_coord6]; fin_cases i <;> fin_cases j <;> exact siMem_zero_w

private theorem mkSqCoordAJ_encl_w {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6) :
    let yk := (mkSBox56 b).c.get k
    AEncl b (fun x => x k * x k) (mkSqCoordAJ k.val yk (siMul56K yk yk)) := by
  intro yk
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  refine ⟨hv, fun _ _ => (contDiff_coord6_lp k).contDiffAt.mul (contDiff_coord6_lp k).contDiffAt,
    siMem_mul56K (hb.c_mem k) (hb.c_mem k), ?_, ?_⟩
  · intro i; rw [partial1_sq_coord6]; change siMem (afgGet (afgSet k.val (siDblK yk)) i) _
    rw [afgSet_get_w]; split_ifs <;> [exact siMem_dblK (hb.c_mem k); exact siMem_zero_w]
  · intro i j ξ _; rw [partial2_sq_coord6]; change siMem (afhGet (afhDiag k.val lTwo) i j) _
    rw [afhDiag_get_w]; split_ifs <;> [exact lTwo_mem; exact siMem_zero_w]

private theorem mkRho0AJ_encl_w {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6) :
    AEncl b (fun x => rho (x k)) (mkRhoAJ k.val ((mkSBox56 b).c.get k) .zero) := by
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  set sR : ℝ := (25 / 13 : ℝ) * const1
  have hrho_eq : ∀ y : ℝ, rho y = 1 + (y - 2) * sR := fun y => by
    rw [Kepler.Nli.Kc.rho_eq]; dsimp only [sR]; ring
  refine ⟨hv, fun x _ => by simp only [hrho_eq]; fun_prop,
    by rw [hrho_eq, ← add_zero (1 + (boxMidV2 b k - 2) * sR)]; exact siMem_addK (siMem_addK lOne_mem
      (siMem_mul56K (siMem_subK (hb.c_mem k) lTwo_mem) lRhoSlope_mem)) siMem_zero_w,
    ?_, ?_⟩
  · intro i
    have hd := (((hasFDerivAt_coord6 k (boxMidV2 b)).sub_const 2).mul_const sR).const_add 1
    have hfun : (fun y : Fin 6 → ℝ => rho (y k)) = fun y => 1 + (y k - 2) * sR := funext fun y =>
      hrho_eq (y k)
    unfold partial1; rw [hfun, hd.fderiv]
    change siMem (afgGet (afgSet k.val lRhoSlope) i) _
    rw [afgSet_get_w]
    by_cases h : i = k
    · subst h
      simpa [coord, sR] using lRhoSlope_mem
    · simp only [h, ↓reduceIte]
      simpa [coord, h] using siMem_zero_w
  · intro i j ξ _
    have hp1 : (fun y : Fin 6 → ℝ => partial1 i (fun z => rho (z k)) y) =
        fun _ => if i = k then sR else 0 := by
      funext y
      have hd := (((hasFDerivAt_coord6 k y).sub_const 2).mul_const sR).const_add 1
      have hfun : (fun z : Fin 6 → ℝ => rho (z k)) = fun z => 1 + (z k - 2) * sR := funext fun z =>
        hrho_eq (z k)
      unfold partial1; rw [hfun, hd.fderiv]
      by_cases h : i = k
      · subst h; simp [coord]
      · simp [coord, h]
    unfold partial2; rw [hp1, fderiv_const_apply]
    change siMem _ ((0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (coord j))
    rw [show (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (coord j) = 0 from rfl]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> exact siMem_zero_w

private theorem eFour_mem_w : siMem eFour 4 := by
  have h := Kepler.Nli.Engines.AnalyticBase56.siMem_packQR56K ⟨4, 0⟩
  rwa [show (V2Sound.qrToQ ⟨4, 0⟩ : ℝ) = 4 by norm_num [V2Sound.qrToQ]] at h

private theorem aMulExt_encl_w {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x * g x) (aMulExt (mkSBox56 b) A B) :=
  aMulWithL_encl hA hB
    (fun _ hx => (aCalcVBPBL_mem hA hx).1) (fun i _ hx => (aCalcVBPBL_mem hA hx).2 i)
    (fun _ hx => (aCalcVBPBL_mem hB hx).1) (fun i _ hx => (aCalcVBPBL_mem hB hx).2 i)

private theorem toBaseAEncl_w {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (h : AEncl b f A) : Kepler.Nli.Engines.AnalyticBase56.AEncl b f A :=
  ⟨h.valid, h.diff2, h.v_mem, h.g_mem, h.e_mem⟩

private theorem ofBaseAEncl_w {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (h : Kepler.Nli.Engines.AnalyticBase56.AEncl b f A) : AEncl b f A :=
  ⟨h.valid, h.diff2, h.v_mem, h.g_mem, h.e_mem⟩

private theorem aAddConst_encl_w {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} {cI : SI} {c : ℝ}
    (hA : AEncl b f A) (hc : siMem cI c) : AEncl b (fun x => f x + c) (aAddConst A cI) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add contDiffAt_const
  v_mem := siMem_addK hA.v_mem hc
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) contDiffAt_const i]
    rw [partial1_const_lp, add_zero]; exact hA.g_mem i
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) contDiffAt_const j i]
    rw [partial2_const_lp, add_zero]; exact hA.e_mem i j ξ hξ

/-! ## 2. Evaluator Soundness (`x4StarGt`, `x4StarLt`, `scoutTaum`) -/

theorem evalX4StarGtAJ_encl (inv1pCtan lbSq : QR) {b : CBox6} {sq : List QR} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalX4StarGtAJ inv1pCtan lbSq sq (mkSBox56 b) = some R) :
    AEncl b (x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq : ℝ)) R := by
  match sq with
  | [u0, u1, u2, u3, v0, v1, v2, v3, c0, c1, c2, c3] =>
    unfold evalX4StarGtAJ at hok; dsimp only at hok
    obtain ⟨s126, hs126_ok, hok⟩ := opt_some_lp hok
    obtain ⟨s135, hs135_ok, hok⟩ := opt_some_lp hok
    obtain ⟨sC, hsC_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have hx1 := mkSqCoordAJ_encl_w hv 0
    have hx2 := mkSqCoordAJ_encl_w hv 1
    have hx3 := mkSqCoordAJ_encl_w hv 2
    have hx5 := mkSqCoordAJ_encl_w hv 4
    have hx6 := mkSqCoordAJ_encl_w hv 5
    have hp135 := aSubL_encl (aAddL_encl hx1 hx3) hx5
    have hp126 := aSubL_encl (aAddL_encl hx1 hx2) hx6
    have hu126 := aSubL_encl (aMulKL_encl (aMulExt_encl_w hx1 hx2) eFour_mem_w) (aMulExt_encl_w
      hp126 hp126)
    have hu135 := aSubL_encl (aMulKL_encl (aMulExt_encl_w hx1 hx3) eFour_mem_w) (aMulExt_encl_w
      hp135 hp135)
    obtain ⟨_, hs126⟩ := aSqrtL_encl hu126 hs126_ok
    obtain ⟨_, hs135⟩ := aSqrtL_encl hu135 hs135_ok
    obtain ⟨_, hsC⟩ := aSqrtL_encl (aConst_encl_w hv
      (Kepler.Nli.Engines.AnalyticBase56.siMem_packQR56K inv1pCtan)) hsC_ok
    have hd4s := aMulExt_encl_w (aMulExt_encl_w hs126 hs135) hsC
    have hlb : siMem (siNegK (siPackQR56K lbSq)) (-(qrToQ lbSq : ℝ)) := siMem_negK
      (Kepler.Nli.Engines.AnalyticBase56.siMem_packQR56K lbSq)
    have hrhs := aSubL_encl (aMulExt_encl_w (aDblL_encl hx1) (aAddConst_encl_w (aAddL_encl hx2 hx3)
      hlb))
      (aMulExt_encl_w hp126 hp135)
    exact aEncl_of_ev (aSubL_encl hrhs hd4s) (fun _ _ => Filter.Eventually.of_forall fun x => by
      unfold x4StarGtVal
      have h126 : x 0 * x 0 * (x 1 * x 1) * 4 - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x
        1 * x 1 - x 5 * x 5) =
          4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x
            1 - x 5 * x 5) := by ring
      have h135 : x 0 * x 0 * (x 2 * x 2) * 4 - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x
        2 * x 2 - x 4 * x 4) =
          4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x
            2 - x 4 * x 4) := by ring
      dsimp only; rw [h126, h135]; ring)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [evalX4StarGtAJ] at hok

theorem evalX4StarLtAJ_encl (inv1pCtan ubSq : QR) {b : CBox6} {sq : List QR} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalX4StarLtAJ inv1pCtan ubSq sq (mkSBox56 b) = some R) :
    AEncl b (fun x => -x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ ubSq : ℝ) x) R := by
  unfold evalX4StarLtAJ at hok
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hok
  exact aNegL_encl (evalX4StarGtAJ_encl inv1pCtan ubSq hv hA)

theorem evalScoutTaumAJ_encl (cTan cTau : QR) (sig : Nat) {b : CBox6} {sq : List QR} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hden2_pos : ∀ x, (tBox b).mem x →
      let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
      let x5 := x 4 * x 4; let p135 := x1 + x3 - x5
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) * Real.sqrt (4 * x1 * x3 - p135 * p135))
    (hden3_pos : ∀ x, (tBox b).mem x →
      let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
      let x6 := x 5 * x 5; let p126 := x1 + x2 - x6
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) * Real.sqrt (4 * x1 * x2 - p126 * p126))
    (hopen_d2 : ∀ x, boxMemV2 b x → ∀ᶠ y in 𝓝 x,
      let x1 := y 0 * y 0; let x2 := y 1 * y 1; let x3 := y 2 * y 2
      let x5 := y 4 * y 4; let p135 := x1 + x3 - x5
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 1) * Real.sqrt (4 * x1 * x3 - p135 * p135))
    (hopen_d3 : ∀ x, boxMemV2 b x → ∀ᶠ y in 𝓝 x,
      let x1 := y 0 * y 0; let x2 := y 1 * y 1; let x3 := y 2 * y 2
      let x6 := y 5 * y 5; let p126 := x1 + x2 - x6
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 2) * Real.sqrt (4 * x1 * x2 - p126 * p126))
    (hok : evalScoutTaumAJ cTan cTau sig sq (mkSBox56 b) = some R) :
    AEncl b (scoutTaumVal (qrToQ cTan : ℝ) (qrToQ cTau : ℝ)) R := by
  match sq with
  | [u0, u1, u2, u3, v0, v1, v2, v3, p0, p1, p2, p3, q0, q1, q2, q3] =>
    unfold evalScoutTaumAJ at hok; dsimp only at hok
    obtain ⟨s126, hs126_ok, hok⟩ := opt_some_lp hok
    obtain ⟨s135, hs135_ok, hok⟩ := opt_some_lp hok
    obtain ⟨scp1, hscp1_ok, hok⟩ := opt_some_lp hok
    obtain ⟨sc, hsc_ok, hok⟩ := opt_some_lp hok
    obtain ⟨dih2, hdih2_ok, hok⟩ := opt_some_lp hok
    obtain ⟨dih3, hdih3_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have hy1 := mkCoordAJ_encl_w hv 0
    have hy2 := mkCoordAJ_encl_w hv 1
    have hy3 := mkCoordAJ_encl_w hv 2
    have hx1 := mkSqCoordAJ_encl_w hv 0
    have hx2 := mkSqCoordAJ_encl_w hv 1
    have hx3 := mkSqCoordAJ_encl_w hv 2
    have hx5 := mkSqCoordAJ_encl_w hv 4
    have hx6 := mkSqCoordAJ_encl_w hv 5
    have hp135 := aSubL_encl (aAddL_encl hx1 hx3) hx5
    have hp126 := aSubL_encl (aAddL_encl hx1 hx2) hx6
    have hu126 := aSubL_encl (aMulKL_encl (aMulExt_encl_w hx1 hx2) eFour_mem_w) (aMulExt_encl_w
      hp126 hp126)
    have hu135 := aSubL_encl (aMulKL_encl (aMulExt_encl_w hx1 hx3) eFour_mem_w) (aMulExt_encl_w
      hp135 hp135)
    obtain ⟨_, hs126⟩ := aSqrtL_encl hu126 hs126_ok
    obtain ⟨_, hs135⟩ := aSqrtL_encl hu135 hs135_ok
    have hc1q : (qrToQ (cTan.add ⟨1, 0⟩) : ℝ) = 1 + (qrToQ cTan : ℝ) := by
      have h := Kepler.Nli.Engines.OxCompact.qrVal_add cTan ⟨1, 0⟩
      simp only [Kepler.Nli.Engines.OxCompact.qrVal] at h
      have h1 : (((1 : Int) : ℚ) / (((0 : Nat) : ℚ) + 1)) = 1 := by norm_num
      have hq : V2Sound.qrToQ (cTan.add ⟨1, 0⟩) = 1 + V2Sound.qrToQ cTan := by
        unfold V2Sound.qrToQ; linarith
      exact_mod_cast hq
    have hscp1_c : AEncl b (fun _ => 1 + (qrToQ cTan : ℝ)) (aConst (siPackQR56K (cTan.add ⟨1, 0⟩)))
      :=
      hc1q ▸ aConst_encl_w hv (Kepler.Nli.Engines.AnalyticBase56.siMem_packQR56K (cTan.add ⟨1, 0⟩))
    obtain ⟨_, hscp1⟩ := aSqrtL_encl hscp1_c hscp1_ok
    obtain ⟨_, hsc⟩ := aSqrtL_encl (aConst_encl_w hv
      (Kepler.Nli.Engines.AnalyticBase56.siMem_packQR56K cTan)) hsc_ok
    have htwoSc := aDblL_encl hsc
    have hq2 := aMulExt_encl_w hscp1 (aMulExt_encl_w hp135 hs126)
    have hq3 := aMulExt_encl_w hscp1 (aMulExt_encl_w hp126 hs135)
    have hnum2 := aSubL_encl hq2 (aMulExt_encl_w hp126 hs135)
    have hden2 := aMulExt_encl_w (aMulExt_encl_w htwoSc (aMulExt_encl_w hy1 hy2)) hs135
    have hnum3 := aSubL_encl hq3 (aMulExt_encl_w hp135 hs126)
    have hden3 := aMulExt_encl_w (aMulExt_encl_w htwoSc (aMulExt_encl_w hy1 hy3)) hs126
    have hnorm126 : ∀ y : Fin 6 → ℝ,
        y 0 * y 0 * (y 1 * y 1) * 4 - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0 * y 0 + y 1 * y 1 -
          y 5 * y 5) =
          4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0 * y 0 + y 1 * y
            1 - y 5 * y 5) :=
      fun _ => by ring
    have hnorm135 : ∀ y : Fin 6 → ℝ,
        y 0 * y 0 * (y 2 * y 2) * 4 - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0 * y 0 + y 2 * y 2 -
          y 4 * y 4) =
          4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0 * y 0 + y 2 * y
            2 - y 4 * y 4) :=
      fun _ => by ring
    have hnum2' : AEncl b (fun y =>
        Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((y 0 * y 0 + y 2 * y 2 - y 4 * y 4) *
          Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0 * y
            0 + y 1 * y 1 - y 5 * y 5))) -
        (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) *
          Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0 * y
            0 + y 2 * y 2 - y 4 * y 4))) _ :=
      aEncl_of_ev hnum2 (fun _ _ => Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [hnorm126 y, hnorm135 y])
    have hden2' : AEncl b (fun y =>
        2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 1) *
          Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0 * y
            0 + y 2 * y 2 - y 4 * y 4))) _ :=
      aEncl_of_ev hden2 (fun _ _ => Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [hnorm135 y]
        ring)
    have hnum3' : AEncl b (fun y =>
        Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((y 0 * y 0 + y 1 * y 1 - y 5 * y 5) *
          Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0 * y
            0 + y 2 * y 2 - y 4 * y 4))) -
        (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) *
          Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0 * y
            0 + y 1 * y 1 - y 5 * y 5))) _ :=
      aEncl_of_ev hnum3 (fun _ _ => Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [hnorm126 y, hnorm135 y])
    have hden3' : AEncl b (fun y =>
        2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 2) *
          Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0 * y
            0 + y 1 * y 1 - y 5 * y 5))) _ :=
      aEncl_of_ev hden3 (fun _ _ => Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [hnorm126 y]
        ring)
    have hdih1 := aAtanL_encl hsc
    have hdih2 := ofBaseAEncl_w <| evalDihMobiusFromDen_encl lPi2_mem lPi4_mem (toBaseAEncl_w
      hden2') (toBaseAEncl_w hnum2')
      (fun x hx => hden2_pos x hx)
      (by fun_prop)
      (fun x hx => by
        filter_upwards [hopen_d2 x hx] with y hy
        dsimp only at hy ⊢
        refine ⟨hy, ?_⟩
        rw [show -(Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((y 0 * y 0 + y 2 * y 2 - y 4 * y 4) *
              Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0
                * y 0 + y 1 * y 1 - y 5 * y 5))) -
              (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) *
              Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0
                * y 0 + y 2 * y 2 - y 4 * y 4))) *
              (2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 1) *
              Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0
                * y 0 + y 2 * y 2 - y 4 * y 4)))⁻¹ =
            -((Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((y 0 * y 0 + y 2 * y 2 - y 4 * y 4) *
              Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0
                * y 0 + y 1 * y 1 - y 5 * y 5))) -
              (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) *
              Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0
                * y 0 + y 2 * y 2 - y 4 * y 4))) /
              (2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 1) *
              Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0
                * y 0 + y 2 * y 2 - y 4 * y 4)))) by ring,
            Real.arctan_neg])
      hdih2_ok
    have hdih3 := ofBaseAEncl_w <| evalDihMobiusFromDen_encl lPi2_mem lPi4_mem (toBaseAEncl_w
      hden3') (toBaseAEncl_w hnum3')
      (fun x hx => hden3_pos x hx)
      (by fun_prop)
      (fun x hx => by
        filter_upwards [hopen_d3 x hx] with y hy
        dsimp only at hy ⊢
        refine ⟨hy, ?_⟩
        rw [show -(Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((y 0 * y 0 + y 1 * y 1 - y 5 * y 5) *
              Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0
                * y 0 + y 2 * y 2 - y 4 * y 4))) -
              (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) *
              Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0
                * y 0 + y 1 * y 1 - y 5 * y 5))) *
              (2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 2) *
              Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0
                * y 0 + y 1 * y 1 - y 5 * y 5)))⁻¹ =
            -((Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((y 0 * y 0 + y 1 * y 1 - y 5 * y 5) *
              Real.sqrt (4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0
                * y 0 + y 2 * y 2 - y 4 * y 4))) -
              (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) *
              Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0
                * y 0 + y 1 * y 1 - y 5 * y 5))) /
              (2 * Real.sqrt (qrToQ cTan : ℝ) * (y 0 * y 2) *
              Real.sqrt (4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0
                * y 0 + y 1 * y 1 - y 5 * y 5)))) by ring,
            Real.arctan_neg])
      hdih3_ok
    have hr1 := mkRho0AJ_encl_w hv 0
    have hr2 := mkRho0AJ_encl_w hv 1
    have hr3 := mkRho0AJ_encl_w hv 2
    have hs := aAddL_encl (aAddL_encl (aMulExt_encl_w hr1 hdih1) (aMulExt_encl_w hr2 hdih2))
      (aMulExt_encl_w hr3 hdih3)
    have hcSub : siMem (siNegK (siAddK (siAddK (siDblK lPi2) lSol0) (siPackQR56K cTau)))
        (-(Real.pi + sol0 + (qrToQ cTau : ℝ))) := by
      have h := siMem_negK (siMem_addK (siMem_addK (siMem_dblK lPi2_mem) lSol0_mem)
        (Kepler.Nli.Engines.AnalyticBase56.siMem_packQR56K cTau))
      rwa [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h
    exact aEncl_of_ev (aAddConst_encl_w hs hcSub) (fun _ _ => Filter.Eventually.of_forall fun _ =>
      by unfold scoutTaumVal; dsimp only; ring)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [evalScoutTaumAJ] at hok

/-! ## 3. `W5bSpecSound` & `checkSimTreeW5b` Soundness -/

def W5bSpecSound (sp : W5bSpec) (root : CBox6) (F : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ (tags : Nat) (sqrts : List QR) (b : CBox6) (out : SJet56),
    (∀ x, (tBox b).mem x → (tBox root).mem x) →
    boxValidB b.lo b.hi = true →
    sp.eval tags sqrts (mkSBox56 b) = some out →
    SActiveEncl (mkSBox56 b) b F out

theorem specW5b_ext {sp : ExtAnalyticSpec} {root : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (h : ExtSpecSound sp root F) : W5bSpecSound (.ext sp) root F := h

private theorem lift_w5b {b : CBox6} {F : (Fin 6 → ℝ) → ℝ} {o : Option AJ} {out : SJet56}
    (ho : Option.map (ajToSJet (mkSBox56 b)) o = some out)
    (h : ∀ A, o = some A → AEncl b F A) : SActiveEncl (mkSBox56 b) b F out := by
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp ho
  exact (h A hA).toSActiveEncl

theorem specW5b_x4StarGt (inv1pCtan lbSq : QR) (root : CBox6) :
    W5bSpecSound (.x4StarGt inv1pCtan lbSq) root (x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq :
      ℝ)) :=
  fun _ _ _ _ _ hv ho => by
    simp only [W5bSpec.eval] at ho
    exact lift_w5b ho fun _ hr => evalX4StarGtAJ_encl inv1pCtan lbSq hv hr

theorem specW5b_x4StarLt (inv1pCtan ubSq : QR) (root : CBox6) :
    W5bSpecSound (.x4StarLt inv1pCtan ubSq) root (fun x => -x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ
      ubSq : ℝ) x) :=
  fun _ _ _ _ _ hv ho => by
    simp only [W5bSpec.eval] at ho
    exact lift_w5b ho fun _ hr => evalX4StarLtAJ_encl inv1pCtan ubSq hv hr

theorem specW5b_scoutTaum (cTan cTau : QR) (root : CBox6)
    (hc : 0 < (qrToQ cTan : ℝ))
    (hroot_pos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu126 : ∀ x, (tBox root).mem x →
      let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x6 := x 5 * x 5; let p126 := x1 + x2 - x6
      0 < 4 * x1 * x2 - p126 * p126)
    (hu135 : ∀ x, (tBox root).mem x →
      let x1 := x 0 * x 0; let x3 := x 2 * x 2; let x5 := x 4 * x 4; let p135 := x1 + x3 - x5
      0 < 4 * x1 * x3 - p135 * p135)
    (hopen_u126 : ∀ x, (tBox root).mem x → ∀ᶠ y in 𝓝 x,
      let x1 := y 0 * y 0; let x2 := y 1 * y 1; let x6 := y 5 * y 5; let p126 := x1 + x2 - x6
      0 < y 0 ∧ 0 < y 2 ∧ 0 < 4 * x1 * x2 - p126 * p126)
    (hopen_u135 : ∀ x, (tBox root).mem x → ∀ᶠ y in 𝓝 x,
      let x1 := y 0 * y 0; let x3 := y 2 * y 2; let x5 := y 4 * y 4; let p135 := x1 + x3 - x5
      0 < y 0 ∧ 0 < y 1 ∧ 0 < 4 * x1 * x3 - p135 * p135) :
    W5bSpecSound (.scoutTaum cTan cTau) root (scoutTaumVal (qrToQ cTan : ℝ) (qrToQ cTau : ℝ)) :=
  fun sig _ b _ hsub hv ho => by
    simp only [W5bSpec.eval] at ho
    have hsc : 0 < Real.sqrt (qrToQ cTan : ℝ) := Real.sqrt_pos.mpr hc
    exact lift_w5b ho fun _ hr => evalScoutTaumAJ_encl cTan cTau sig hv
      (fun x hx => by
        have hxr := hsub x hx
        have ⟨h0, h1, _⟩ := hroot_pos x hxr
        have hu := hu135 x hxr
        have hs := Real.sqrt_pos.mpr hu
        positivity)
      (fun x hx => by
        have hxr := hsub x hx
        have ⟨h0, _, h2⟩ := hroot_pos x hxr
        have hu := hu126 x hxr
        have hs := Real.sqrt_pos.mpr hu
        positivity)
      (fun x hx => by
        filter_upwards [hopen_u135 x (hsub x hx)] with y ⟨h0, h1, hu⟩
        have hs := Real.sqrt_pos.mpr hu
        positivity)
      (fun x hx => by
        filter_upwards [hopen_u126 x (hsub x hx)] with y ⟨h0, h2, hu⟩
        have hs := Real.sqrt_pos.mpr hu
        positivity)
      hr

private theorem checkLeafW5b_sound {sp : W5bSpec} {root cur : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (hspec : W5bSpecSound sp root F) (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (leaf : LpTreeL2Plus) (hchk : checkLeafW5b sp cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLeafW5b at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false =>
      rw [hv] at hchk
      cases hchk
    | true =>
      rw [hv] at hchk
      dsimp only at hchk
      cases ho : sp.eval tags sqrts (mkSBox56 cur) with
      | none =>
        rw [ho] at hchk
        cases hchk
      | some out =>
        rw [ho] at hchk
        exact sSlackOk56_pos (mkSBox56_ok hv) (hspec tags sqrts cur out hsub hv ho) hchk
  | quad tags sqrts =>
    unfold checkLeafW5b at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false =>
      rw [hv] at hchk
      cases hchk
    | true =>
      rw [hv] at hchk
      dsimp only at hchk
      cases ho : sp.eval tags sqrts (mkSBox56 cur) with
      | none =>
        rw [ho] at hchk
        cases hchk
      | some out =>
        rw [ho] at hchk
        exact sCheckQuadCert56_pos hv (hspec tags sqrts cur out hsub hv ho) hchk
  | dualChol tags sqrts lam =>
    unfold checkLeafW5b at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false =>
      rw [hv] at hchk
      cases hchk
    | true =>
      rw [hv] at hchk
      dsimp only at hchk
      cases ho : sp.eval tags sqrts (mkSBox56 cur) with
      | none =>
        rw [ho] at hchk
        cases hchk
      | some out =>
        rw [ho] at hchk
        exact sCheckDualChol56_pos hv (hspec tags sqrts cur out hsub hv ho) lam hchk
  | _ => unfold checkLeafW5b at hchk; cases hchk

private theorem w5b_boxSplit_sub_l (cur : CBox6) (dim : Fin 6) (cut : QR)
    (hhi : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ)) :
    ∀ x, (tBox (boxSplitLeft cur dim cut)).mem x → (tBox cur).mem x := fun x hx i => by
  by_cases h : i = dim
  · subst h; have hi := hx i; simp only [boxSplitLeft, tBox, ↓reduceIte] at hi ⊢; exact ⟨hi.1,
    le_trans hi.2 hhi⟩
  · simpa [boxSplitLeft, tBox, h] using hx i

private theorem w5b_boxSplit_sub_r (cur : CBox6) (dim : Fin 6) (cut : QR)
    (hlo : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ)) :
    ∀ x, (tBox (boxSplitRight cur dim cut)).mem x → (tBox cur).mem x := fun x hx i => by
  by_cases h : i = dim
  · subst h; have hi := hx i; simp only [boxSplitRight, tBox, ↓reduceIte] at hi ⊢; exact ⟨le_trans
    hlo hi.1, hi.2⟩
  · simpa [boxSplitRight, tBox, h] using hx i

private theorem w5b_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; by_cases h : i = d
  · subst h; cases toHi <;> simp only [boxPinFace, tBox, ↓reduceIte, Bool.false_eq_true,
    Function.update_self] <;> exact ⟨le_rfl, le_rfl⟩
  · simpa [boxPinFace, tBox, h] using hx i

private theorem w5b_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (d : Fin 6) (toHi : Bool) : ∀ y, (tBox (boxPinFace b d toHi)).mem y → (tBox b).mem y := by
  intro y hy i; have hyi := hy i
  by_cases h : i = d
  · subst h
    have hle : (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) :=
      qrToQ_le_R ((List.all_eq_true.mp hv) i (List.mem_finRange i))
    have hlo_eq : (Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ (b.lo i) : ℝ) = (qrToQ (b.lo i) : ℝ) :=
      rfl
    have hhi_eq : (Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ (b.hi i) : ℝ) = (qrToQ (b.hi i) : ℝ) :=
      rfl
    cases toHi <;> simp only [boxPinFace, tBox, ↓reduceIte, Bool.false_eq_true] at hyi ⊢ <;>
      simp only [hlo_eq, hhi_eq] at hyi ⊢ <;> constructor <;> linarith
  · simpa [boxPinFace, tBox, h] using hyi

private theorem checkMonoStepW5b_sound {sp : W5bSpec} {root cur : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (hspec : W5bSpecSound sp root F) (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    {dim : Fin 6} {toHi : Bool} {tags : Nat} {sqrts : List QR}
    (hchk : checkMonoStepW5b sp cur dim toHi tags sqrts = true) :
    boxValidB cur.lo cur.hi = true ∧
    ∀ x, (tBox cur).mem x →
      F (Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) :
        ℝ))) ≤ F x := by
  unfold checkMonoStepW5b at hchk
  cases hv : boxValidB cur.lo cur.hi with | false => rw [hv] at hchk; cases hchk | true =>
  rw [hv] at hchk; dsimp only at hchk
  cases ho : sp.eval tags sqrts (mkSBox56 cur) with | none => rw [ho] at hchk; cases hchk | some out
    =>
  rw [ho] at hchk
  exact ⟨rfl, fun x hx => sCheckMonoDir56_sound hv (hspec tags sqrts cur out hsub hv ho) dim toHi
    hchk x hx⟩

private theorem checkSimMonoAllW5b_sound {root cur : CBox6}
    {dim : Fin 6} {toHi : Bool} :
    ∀ (specs : List W5bSpec) (Fs : List ((Fin 6 → ℝ) → ℝ)) (tags : List Nat) (sqrts : List (List
      QR)),
      specs.length = Fs.length →
      (∀ (idx : Nat) (sp : W5bSpec) (F : (Fin 6 → ℝ) → ℝ), specs[idx]? = some sp → Fs[idx]? = some F
        → W5bSpecSound sp root F) →
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      specs ≠ [] →
      checkSimMonoAllW5b specs tags sqrts cur dim toHi = true →
      boxValidB cur.lo cur.hi = true ∧
      ∀ F ∈ Fs, ∀ x, (tBox cur).mem x →
        F (Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) :
          ℝ))) ≤ F x
  | [], _, _, _, _, _, _, hne, _ => absurd rfl hne
  | sp :: sps, F :: Fs, t :: ts, sq :: sqs, hlen, hspec, hsub, _, hchk => by
    simp only [checkSimMonoAllW5b, Bool.and_eq_true] at hchk
    have ⟨hv, hhead⟩ := checkMonoStepW5b_sound (hspec 0 sp F rfl rfl) hsub hchk.1
    cases sps with
    | nil =>
      cases Fs with
      | nil =>
        exact ⟨hv, fun G hG x hx => by
          simp only [List.mem_singleton] at hG
          subst hG
          exact hhead x hx⟩
      | cons _ _ => simp at hlen
    | cons _ _ =>
      cases Fs with
      | nil => simp at hlen
      | cons _ _ =>
        have ⟨_, htail⟩ := checkSimMonoAllW5b_sound (_ :: _) (_ :: _) ts sqs
          (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen)
          (fun idx s g hs hg => hspec (idx + 1) s g hs hg) hsub (List.cons_ne_nil _ _) hchk.2
        refine ⟨hv, fun G hG x hx => ?_⟩
        cases List.mem_cons.mp hG with
        | inl heq => subst heq; exact hhead x hx
        | inr hm => exact htail G hm x hx
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, _, hchk => by simp [checkSimMonoAllW5b] at hchk
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, hchk => by simp [checkSimMonoAllW5b] at hchk

private theorem checkConcaveStepW5b_sound {sp : W5bSpec} {root cur : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (hspec : W5bSpecSound sp root F) (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    {dim : Fin 6} {tags : Nat} {sqrts : List QR}
    (hchk : checkConcaveStepW5b sp cur dim tags sqrts = true) :
    boxValidB cur.lo cur.hi = true ∧
    ∀ x, (tBox cur).mem x →
      F (Function.update x dim (qrToQ (cur.lo dim) : ℝ)) ≤ F x ∨
      F (Function.update x dim (qrToQ (cur.hi dim) : ℝ)) ≤ F x := by
  unfold checkConcaveStepW5b at hchk
  cases hv : boxValidB cur.lo cur.hi with | false => rw [hv] at hchk; cases hchk | true =>
  rw [hv] at hchk; dsimp only at hchk
  cases ho : sp.eval tags sqrts (mkSBox56 cur) with | none => rw [ho] at hchk; cases hchk | some out
    =>
  rw [ho] at hchk
  exact ⟨rfl, fun x hx => min_le_iff.mp (sCheckConcave56_sound (hspec tags sqrts cur out hsub hv ho)
    dim hchk x hx)⟩

private theorem checkSimTreeW5b_sound_aux
    (specs : List W5bSpec) (Fs : List ((Fin 6 → ℝ) → ℝ)) (root : CBox6)
    (hne_sp : specs ≠ [])
    (hlen : specs.length = Fs.length)
    (hspec : ∀ (idx : Nat) sp F, specs[idx]? = some sp → Fs[idx]? = some F → W5bSpecSound sp root F)
    (tree : SimTreeL2Plus) :
    ∀ (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkSimTreeW5b specs none [] cur tree = true →
      ∀ x, (tBox cur).mem x → ∃ F ∈ Fs, 0 < F x := by
  have hlookup : ∀ (idx : Nat) sp, specs[idx]? = some sp → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx sp hsp
    have hlt : idx < specs.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsp; cases hsp
    have hltF : idx < Fs.length := by omega
    exact ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  induction tree with
  | k2t tags sqrts =>
    intro cur hsub hchk x hx
    unfold checkSimTreeW5b at hchk
    cases h0 : specs[0]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup 0 sp h0
    exact ⟨F, hFm, checkLeafW5b_sound (hspec 0 sp F h0 hF0) hsub (.k2t tags sqrts) hchk x hx⟩
  | quad tags sqrts =>
    intro cur hsub hchk x hx
    unfold checkSimTreeW5b at hchk
    cases h0 : specs[0]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup 0 sp h0
    exact ⟨F, hFm, checkLeafW5b_sound (hspec 0 sp F h0 hF0) hsub (.quad tags sqrts) hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro cur hsub hchk x hx
    unfold checkSimTreeW5b at hchk
    cases h0 : specs[0]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup 0 sp h0
    exact ⟨F, hFm, checkLeafW5b_sound (hspec 0 sp F h0 hF0) hsub (.dualChol tags sqrts lam) hchk x
      hx⟩
  | disj dagIdx leaf =>
    intro cur hsub hchk x hx
    unfold checkSimTreeW5b at hchk
    cases h0 : specs[dagIdx]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup dagIdx sp h0
    exact ⟨F, hFm, checkLeafW5b_sound (hspec dagIdx sp F h0 hF0) hsub leaf hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro cur hsub hchk x hx
    simp only [checkSimTreeW5b, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    have hloR := qrToQ_le_R hlo; have hhiR := qrToQ_le_R hhi
    by_cases hxc : x dim ≤ (qrToQ cut : ℝ)
    · exact ihl (boxSplitLeft cur dim cut) (fun y hy => hsub y (w5b_boxSplit_sub_l cur dim cut hhiR
      y hy)) hl x
        fun i => by
          by_cases hi : i = dim
          · subst hi; simp only [boxSplitLeft, tBox, ↓reduceIte]; exact ⟨(hx i).1, hxc⟩
          · simpa [boxSplitLeft, tBox, hi] using hx i
    · exact ihr (boxSplitRight cur dim cut) (fun y hy => hsub y (w5b_boxSplit_sub_r cur dim cut hloR
      y hy)) hr x
        fun i => by
          by_cases hi : i = dim
          · subst hi; simp only [boxSplitRight, tBox, ↓reduceIte]; exact ⟨le_of_not_ge hxc, (hx
            i).2⟩
          · simpa [boxSplitRight, tBox, hi] using hx i
  | monoPin dim toHi tags sqrts ch ih =>
    intro cur hsub hchk x hx
    unfold checkSimTreeW5b at hchk
    cases specs with
    | nil => cases hchk
    | cons s0 srest =>
      cases srest with
      | cons _ _ => cases hchk
      | nil =>
        cases Fs with
        | nil => simp at hlen
        | cons F0 frest =>
          cases frest with
          | cons _ _ => simp at hlen
          | nil =>
            dsimp only at hchk
            by_cases hst : (guardMonoSafeB none cur dim toHi && checkMonoStepW5b s0 cur dim toHi
              tags sqrts) = true
            · rw [ite_eq_left hst] at hchk
              simp only [List.filter_nil] at hchk
              rw [Bool.and_eq_true] at hst
              obtain ⟨hv, hmono⟩ := checkMonoStepW5b_sound (hspec 0 s0 F0 rfl rfl) hsub hst.2
              obtain ⟨G, hGm, hGp⟩ := ih (boxPinFace cur dim toHi) (fun y hy => hsub y
                (w5b_boxPinFace_sub hv dim toHi y hy))
                (by simpa [List.filter_nil] using hchk) _ (w5b_boxPinFace_mem hx dim toHi)
              simp only [List.mem_singleton] at hGm; subst hGm
              exact ⟨G, List.mem_singleton_self G, lt_of_lt_of_le hGp (hmono x hx)⟩
            · rw [ite_eq_right hst] at hchk; cases hchk
  | simMonoPin dim toHi tags sqrts ch ih =>
    intro cur hsub hchk x hx
    unfold checkSimTreeW5b at hchk
    by_cases hst : (guardMonoSafeB none cur dim toHi && checkSimMonoAllW5b specs tags sqrts cur dim
      toHi) = true
    · rw [ite_eq_left hst] at hchk
      rw [Bool.and_eq_true] at hst
      obtain ⟨hv, hmono⟩ := checkSimMonoAllW5b_sound specs Fs tags sqrts hlen hspec hsub hne_sp
        hst.2
      obtain ⟨G, hGm, hGp⟩ := ih (boxPinFace cur dim toHi) (fun y hy => hsub y (w5b_boxPinFace_sub
        hv dim toHi y hy))
        (by simpa [List.filter_nil] using hchk) _ (w5b_boxPinFace_mem hx dim toHi)
      exact ⟨G, hGm, lt_of_lt_of_le hGp (hmono G hGm x hx)⟩
    · rw [ite_eq_right hst] at hchk; cases hchk
  | concaveSplit dim tags sqrts loCh hiCh ihlo ihhi =>
    intro cur hsub hchk x hx
    unfold checkSimTreeW5b at hchk
    cases specs with
    | nil => cases hchk
    | cons s0 srest =>
      cases srest with
      | cons _ _ => cases hchk
      | nil =>
        cases Fs with
        | nil => simp at hlen
        | cons F0 frest =>
          cases frest with
          | cons _ _ => simp at hlen
          | nil =>
            dsimp only at hchk
            by_cases hst : (guardConcSafeB none cur dim && checkConcaveStepW5b s0 cur dim tags
              sqrts) = true
            · rw [ite_eq_left hst, Bool.and_eq_true] at hchk
              rw [Bool.and_eq_true] at hst
              obtain ⟨hv, hconc⟩ := checkConcaveStepW5b_sound (hspec 0 s0 F0 rfl rfl) hsub hst.2
              rcases hconc x hx with hle | hle
              · obtain ⟨G, hGm, hGp⟩ := ihlo (boxPinFace cur dim false) (fun y hy => hsub y
                (w5b_boxPinFace_sub hv dim false y hy))
                  (by simpa [List.filter_nil] using hchk.1) _ (w5b_boxPinFace_mem hx dim false)
                simp only [List.mem_singleton] at hGm; subst hGm
                exact ⟨G, List.mem_singleton_self G, lt_of_lt_of_le hGp hle⟩
              · obtain ⟨G, hGm, hGp⟩ := ihhi (boxPinFace cur dim true) (fun y hy => hsub y
                (w5b_boxPinFace_sub hv dim true y hy))
                  (by simpa [List.filter_nil] using hchk.2) _ (w5b_boxPinFace_mem hx dim true)
                simp only [List.mem_singleton] at hGm; subst hGm
                exact ⟨G, List.mem_singleton_self G, lt_of_lt_of_le hGp hle⟩
            · rw [ite_eq_right hst] at hchk; cases hchk
  | symPrune _ _ => intro _ _ hchk _ _; simp [checkSimTreeW5b, memSymPair] at hchk
  | guardPrune => intro _ _ hchk _ _; simp [checkSimTreeW5b] at hchk

theorem checkSimTreeW5b_1_sound (sp : W5bSpec) (F : (Fin 6 → ℝ) → ℝ) (root : CBox6)
    (hspec : W5bSpecSound sp root F) (tree : SimTreeL2Plus)
    (hchk : checkSimTreeW5b [sp] none [] root tree = true) :
    ∀ x, (tBox root).mem x → 0 < F x := by
  intro x hx
  obtain ⟨G, hGm, hGp⟩ := checkSimTreeW5b_sound_aux [sp] [F] root (List.cons_ne_nil _ _) rfl
    (fun idx s g hs hg => by match idx with | 0 => cases hs; cases hg; exact hspec | _ + 1 => cases
      hs)
    tree root (fun _ h => h) hchk x hx
  simp only [List.mem_singleton] at hGm; rwa [hGm] at hGp

theorem checkSimTreeW5b_2_sound (sp0 sp1 : W5bSpec) (F0 F1 : (Fin 6 → ℝ) → ℝ) (root : CBox6)
    (h0 : W5bSpecSound sp0 root F0) (h1 : W5bSpecSound sp1 root F1) (tree : SimTreeL2Plus)
    (hchk : checkSimTreeW5b [sp0, sp1] none [] root tree = true) :
    ∀ x, (tBox root).mem x → 0 < F0 x ∨ 0 < F1 x := by
  intro x hx
  obtain ⟨G, hGm, hGp⟩ := checkSimTreeW5b_sound_aux [sp0, sp1] [F0, F1] root (List.cons_ne_nil _ _)
    rfl
    (fun idx s g hs hg => by
      match idx with
      | 0 => cases hs; cases hg; exact h0
      | 1 => cases hs; cases hg; exact h1
      | _ + 2 => cases hs)
    tree root (fun _ h => h) hchk x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hGm
  rcases hGm with rfl | rfl <;> [exact Or.inl hGp; exact Or.inr hGp]

end Kepler.Nli.Tier1Diet.W64b5b.W5bAnalytic
