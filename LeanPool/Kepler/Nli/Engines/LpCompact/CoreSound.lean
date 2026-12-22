/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.Core
public import LeanPool.Kepler.Nli.Engines.OxCompact.CoreSound
public import LeanPool.Kepler.Nli.Engines.OxCompact.ShapeBank

/-!
# Core Sound

Kepler.Nli.Engines.LpCompact.CoreSound — Zero-`TaylorSecond` / Zero-`TaylorCert` Soundness
for `LpCompact.Core` (lane `kepler2-taylor-extinct-final-zero-w1`).

Directly powered by `OxCompact.PJet96Sound` (`JetEncl96` + `pFuseNodesSymK2S_sound`):
1. `lit7Sound_lpLit7P`: direct `2^-96` `pqiMem` bounds for all 7 tag-7 LP constants
   (`pi/2`, `pi/4`, `pi`, `sol0`, `const1`, `25*const1/13`, `sqrt 8`).
2. `pEvalRoot_sound`: running `Core.pEvalRoot` on any valid `CBox6` yields
   `Nonempty (JetEncl96 (boxMidR b) (boxRadR b) ff root)` for `FoldI evalLpFunI`.
3. Soundness of ALL 4 root evaluators directly on `JetEncl96`:
   - `pSlackOk_pos` (standard K2T terminal)
   - `pCheckQuadCert_pos` (pure-`Int` completing-the-square signed-Hessian terminal)
   - `pCheckMonoDir_sound` (`pPB` whole-box monotonicity pinning)
   - `pCheckConcave_sound` (diagonal Hessian concavity splitting)
4. Master recursive `checkLpTree_sound`.
5. Minimal 30-line namespace-compat block ONLY for DO-NOT-TOUCH
   `Kepler/Text/Local/QuadDirect/{CertSound,CertSoundAnalytic,CertSoundFolds}.lean`
   (ZERO imports from `TaylorSecond`/`TaylorCert`/`OxIsland.{Bridge,Simulate,Fuse}`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

/-! ## 0. Minimal Zero-Import Compat Types for DO-NOT-TOUCH `Text/Local/QuadDirect/*` -/

namespace Kepler.Text.TaylorSecond

/-- Rational interval with lower and upper endpoints. -/
structure QInterval where
  /-- Lower endpoint of the interval. -/
  lo : ℚ
  /-- Upper endpoint of the interval. -/
  hi : ℚ

/-- Membership between the two rational endpoints. -/
def QInterval.mem (I : QInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

namespace Wt0Jet

/-- Rational stored as an integer numerator and encoded natural denominator. -/
abbrev QR := OxI.QR

/-- Decode the stored rational as a Lean rational. -/
def QR.toQ (q : QR) : ℚ := (q.n : ℚ) / ((q.d : ℚ) + 1)

/-- Interval of rational endpoints in the encoded arithmetic representation. -/
structure QI where
  /-- Lower endpoint of the interval. -/
  lo : QR
  /-- Upper endpoint of the interval. -/
  hi : QR

/-- Translate an encoded rational interval into a rational interval. -/
def QI.toQI (I : QI) : QInterval := ⟨I.lo.toQ, I.hi.toQ⟩

end Wt0Jet

namespace NLI6

export OxI (nthOptG idxGetG)

/-- Rational coordinate intervals for the six edge lengths. -/
structure Box6 where
  /-- Lower endpoint of the interval. -/
  lo : Fin 6 → Wt0Jet.QR
  /-- Upper endpoint of the interval. -/
  hi : Fin 6 → Wt0Jet.QR

/-- Check all six coordinates against the rational box. -/
def Box6.mem (b : Box6) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, ((b.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((b.hi i).toQ : ℝ)

end NLI6

end Kepler.Text.TaylorSecond

namespace Kepler.OxIslandBridge

/-- Translate the arithmetic checker's rational into the Taylor specification. -/
abbrev tQR (q : OxI.QR) : Kepler.Text.TaylorSecond.Wt0Jet.QR := q

/-- Translate an arithmetic DAG node into the Taylor specification. -/
abbrev tNNode {n : Nat} (nd : OxI.NNode n) : OxI.NNode n := nd

end Kepler.OxIslandBridge

namespace Kepler.Text.OxAtanBridge

theorem dihY_eq_atn {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hΔ : 0 < Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Kepler.Text.dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan
        ((-(Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) *
          (Real.sqrt (4 * (y1 * y1) *
            Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹) :=
  Kepler.Nli.Engines.OxCompact.dihY_eq_atn h1 hΔ

end Kepler.Text.OxAtanBridge

/-! ## 1. `OxCompact` Compatibility & Box Helpers (Zero Legacy Imports) -/

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text

/-- Rational value of `OxI.QR` (`rfl`-equal to `qrVal` and `(tQR q).toQ`). -/
abbrev qrToQ (q : OxI.QR) : ℚ := (Kepler.OxIslandBridge.tQR q).toQ

theorem qrToQ_def (q : OxI.QR) : qrToQ q = (q.n : ℚ) / ((q.d : ℚ) + 1) := rfl

/-- Box view compatible with both `CBox6.mem` (`rfl`-equal) and `Text/Local/QuadDirect`. -/
def tBox (b : CBox6) : Kepler.Text.TaylorSecond.NLI6.Box6 := ⟨b.lo, b.hi⟩

theorem tBox_mem_iff_cbox (b : CBox6) (x : Fin 6 → ℝ) : (tBox b).mem x ↔ b.mem x := Iff.rfl

theorem qrMid_toQ (a b : OxI.QR) : qrToQ (qrMid a b) = (qrToQ a + qrToQ b) / 2 :=
  qrMid_val a b

theorem qrRad_toQ (a b : OxI.QR) : qrToQ (qrRad a b) = (qrToQ b - qrToQ a) / 2 :=
  qrRad_val a b

theorem boxSubB_mem {bSub bSup : CBox6} (h : boxSubB bSub bSup = true)
    {x : Fin 6 → ℝ} (hx : (tBox bSub).mem x) : (tBox bSup).mem x :=
  boxSubB_mem_cbox h hx

theorem idxGetG_append {β : Type} (more acc : List β) (a : Nat) (ha : a < acc.length) :
    OxI.idxGetG (more ++ acc) a = OxI.idxGetG acc a :=
  idxGetI_append more acc a ha

theorem idxGetG_cons_old {β : Type} (x : β) (acc : List β) (a : Nat) (ha : a < acc.length) :
    OxI.idxGetG (x :: acc) a = OxI.idxGetG acc a :=
  idxGetI_cons_old x acc a ha

theorem idxGetG_cons_top {β : Type} (x : β) (acc : List β) :
    OxI.idxGetG (x :: acc) acc.length = some x :=
  idxGetI_cons_top x acc

/-- Direct 6D Ox real-function step (`rfl`-equal to `evalOxFun6I`). -/
noncomputable def evalOxFun (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrToQ nd.p0 : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => 8 * mm1)
         | 3 => some (fun _ => 4 * mm1 / Real.pi)
         | 4 => some (fun _ => gchi0R)
         | 5 => some (fun _ => gchi1R)
         | _ => none
  | 11 => match OxI.idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- Evaluate an OX arithmetic node as a real function over six edge lengths. -/
noncomputable def evalOxFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  evalOxFun prev nd

theorem evalOxFunI_eq_evalOxFun6I : evalOxFunI = evalOxFun6I := by
  funext prev nd
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  match op with
  | 0 | 1 => rfl
  | 2 | 3 | 4 =>
    simp only [evalOxFunI, evalOxFun, evalOxFun6I, evalNodeFunI]
    cases OxI.idxGetG prev a <;> cases OxI.idxGetG prev b <;> rfl
  | 5 | 6 | 11 =>
    simp only [evalOxFunI, evalOxFun, evalOxFun6I, evalNodeFunI]
    cases OxI.idxGetG prev a <;> rfl
  | 7 => match a with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  | 8 | 9 | 10 | _ + 12 => rfl

-- Retained Ox tag-7 rational intervals used by `TskCell3`
/-- Rational interval enclosure of the Flyspeck constant 4 m₁ divided by pi. -/
def q4Mm1Pi : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨12886213371, 9999999999⟩, ⟨2577242829, 1999999999⟩⟩
/-- Rational enclosure of the slope in the affine gamma weight. -/
def qGchi1 : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨80896879, 649999999⟩, ⟨632007, 5078124⟩⟩

theorem mem_q4Mm1Pi : q4Mm1Pi.toQI.mem (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    q4Mm1Pi, qrToQ_def]
  push_cast; constructor
  · rw [le_div_iff₀ hpi]; nlinarith
  · rw [div_le_iff₀ hpi]; nlinarith

theorem mem_qGchi1 : qGchi1.toQI.mem gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have hm2pa : (80896879 / 10000000000 : ℝ) ≤ mm2 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (632007 / 78125000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qGchi1, qrToQ_def]
  push_cast; unfold gchi1R; constructor <;> linarith

end Kepler.Nli.Engines.OxCompact

/-! ## 2. `LpCompact` Tag-7 Constants, `evalLpFunI`, and `pEvalRoot_sound` -/

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.PJet96


/-- Rational enclosure of the circle constant pi. -/
def qPi : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨157079632679489661923, 49999999999999999999⟩, ⟨314159265358979323847, 99999999999999999999⟩⟩
/-- Rational enclosure of the reference solid angle. -/
def qSol0 : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨137821399, 249999999⟩, ⟨689107, 1249999⟩⟩
/-- Rational enclosure of the constant in the LP scoring expression. -/
def qConst1 : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨35095931, 199999999⟩, ⟨175479657, 999999999⟩⟩
/-- Rational enclosure of the slope in the edge-length weight rho. -/
def qRhoSlope : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨2699687, 7999999⟩, ⟨175479657, 519999999⟩⟩
/-- Rational enclosure of the square root of eight. -/
def qSqrt8 : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨1414213562373, 499999999999⟩, ⟨2828427124747, 999999999999⟩⟩

private theorem const1_eq_sol0_div_pi : const1 = sol0 / Real.pi := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]
    norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      have e1 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / (2 * Real.sqrt 2) ^ 2 := by rw [one_div_pow]
      have e2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hsq2]; norm_num
      rw [e1, e2]; norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]; norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]; field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]
    obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]
      calc (16 : ℝ) = 16 * 1 := by ring
        _ < 16 * (2 * Real.sqrt 2) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 32 * Real.sqrt 2 := by ring
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by
      field_simp; ring
    simp only [atn2, hbr, ite_true, hconv, Real.arctan_neg, ← hθ]
  have hd222 : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
    rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]; ring
  have hsol : solY 2 2 2 2 2 2 = 3 * Real.arccos (1 / 3) - Real.pi := by
    change dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi = _
    rw [hd222]; ring
  change solY 2 2 2 2 2 2 / Real.pi = sol0 / Real.pi
  rw [hsol]; rfl

theorem mem_qPi : qPi.toQI.mem Real.pi := by
  obtain ⟨h1, h2⟩ := pi_bounds_real
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qPi, qrToQ_def]
  push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

theorem mem_qSol0 : qSol0.toQI.mem sol0 := by
  obtain ⟨h1, h2⟩ := sol0_bounds_real
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qSol0, qrToQ_def]
  push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

theorem mem_qConst1 : qConst1.toQI.mem const1 := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  obtain ⟨hs1, hs2⟩ := sol0_bounds_real
  push_cast at hp1 hp2 hs1 hs2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qConst1, qrToQ_def, const1_eq_sol0_div_pi]
  push_cast
  constructor
  · rw [le_div_iff₀ hpi]; nlinarith
  · rw [div_le_iff₀ hpi]; nlinarith

theorem mem_qRhoSlope : qRhoSlope.toQI.mem ((25 / 13 : ℝ) * const1) := by
  have hm := mem_qConst1
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qConst1, qRhoSlope, qrToQ_def] at hm ⊢
  push_cast at hm ⊢; constructor <;> linarith

theorem mem_qSqrt8 : qSqrt8.toQI.mem (Real.sqrt 8) := by
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qSqrt8, qrToQ_def]
  push_cast
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem pqiMem_of_rat_lp {I : OxI.PQI} {lo hi : ℚ} {v : ℝ}
    (hlo_v : (lo : ℝ) ≤ v) (hv_hi : v ≤ (hi : ℝ))
    (hlo : (I.lo.n : ℚ) / (OxI.pS : ℚ) ≤ lo)
    (hhi : hi ≤ (I.hi.n : ℚ) / (OxI.pS : ℚ)) : pqiMem I v := by
  have h1 : (I.lo.n : ℝ) / (OxI.pS : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have h2 : (hi : ℝ) ≤ (I.hi.n : ℝ) / (OxI.pS : ℝ) := by exact_mod_cast hhi
  exact ⟨le_trans h1 hlo_v, le_trans hv_hi h2⟩

theorem pqiMem_pPi : pqiMem pPi Real.pi := by
  obtain ⟨h1, h2⟩ := pi_bounds_real
  exact pqiMem_of_rat_lp h1 h2 (by norm_num [pPi, OxI.pS]) (by norm_num [pPi, OxI.pS])

theorem pqiMem_pSol0 : pqiMem pSol0 sol0 := by
  obtain ⟨h1, h2⟩ := sol0_bounds_real
  exact pqiMem_of_rat_lp h1 h2 (by norm_num [pSol0, OxI.pS]) (by norm_num [pSol0, OxI.pS])

theorem pqiMem_pConst1 : pqiMem pConst1 const1 := by
  have hm := mem_qConst1
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qConst1, qrToQ_def] at hm
  refine pqiMem_of_rat_lp (lo := 35095931 / 200000000) (hi := 175479657 / 1000000000)
    ?_ ?_ (by norm_num [pConst1, OxI.pS]) (by norm_num [pConst1, OxI.pS])
  · push_cast at hm ⊢; linarith [hm.1]
  · push_cast at hm ⊢; linarith [hm.2]

theorem pqiMem_pRhoSlope : pqiMem pRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm := mem_qRhoSlope
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qRhoSlope, qrToQ_def] at hm
  refine pqiMem_of_rat_lp (lo := 2699687 / 8000000) (hi := 175479657 / 520000000)
    ?_ ?_ (by norm_num [pRhoSlope, OxI.pS]) (by norm_num [pRhoSlope, OxI.pS])
  · push_cast at hm ⊢; linarith [hm.1]
  · push_cast at hm ⊢; linarith [hm.2]

theorem pqiMem_pSqrt8 : pqiMem pSqrt8 (Real.sqrt 8) := by
  have hm := mem_qSqrt8
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qSqrt8, qrToQ_def] at hm
  refine pqiMem_of_rat_lp (lo := 1414213562373 / 500000000000) (hi := 2828427124747 / 1000000000000)
    ?_ ?_ (by norm_num [pSqrt8, OxI.pS]) (by norm_num [pSqrt8, OxI.pS])
  · push_cast at hm ⊢; linarith [hm.1]
  · push_cast at hm ⊢; linarith [hm.2]

/-- The 7 LP tag-7 real constants. -/
noncomputable def lpLit7R : Nat → Option ℝ
  | 0 => some (Real.pi / 2)
  | 1 => some (Real.pi / 4)
  | 2 => some Real.pi
  | 3 => some sol0
  | 4 => some const1
  | 5 => some ((25 / 13 : ℝ) * const1)
  | 6 => some (Real.sqrt 8)
  | _ => none

theorem lit7Sound_lpLit7P : Lit7Sound lpLit7P lpLit7R := by
  intro nd R _ hR
  unfold lpLit7P at hR
  have h0g : ∀ (v : OxI.PQI) (i : Fin 6), pqiMem ((pCst6 v).g i) 0 := fun _ _ => pqiMem_zero
  have h0e : ∀ (v : OxI.PQI) (i j : Fin 6), pqiMem ((pCst6 v).eL i j) 0 := fun _ _ _ => by
    unfold OxI.PJet.eL pCst6; split_ifs <;> exact pqiMem_zero
  match h : nd.a with
  | 0 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.pi / 2, rfl, pqiMem_pPi2, h0g _, h0e _⟩
  | 1 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.pi / 4, rfl, pqiMem_pPi4, h0g _, h0e _⟩
  | 2 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.pi, rfl, pqiMem_pPi, h0g _, h0e _⟩
  | 3 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨sol0, rfl, pqiMem_pSol0, h0g _, h0e _⟩
  | 4 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨const1, rfl, pqiMem_pConst1, h0g _, h0e _⟩
  | 5 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨(25 / 13 : ℝ) * const1, rfl, pqiMem_pRhoSlope, h0g _, h0e _⟩
  | 6 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.sqrt 8, rfl, pqiMem_pSqrt8, h0g _, h0e _⟩
  | _ + 7 => simp only [h, reduceCtorEq] at hR

/-- Real-function evaluator for LP DAGs on tags `{0..7, 11}`. -/
noncomputable def evalLpFun (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrToQ nd.p0 : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => Real.pi)
         | 3 => some (fun _ => sol0)
         | 4 => some (fun _ => const1)
         | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
         | 6 => some (fun _ => Real.sqrt 8)
         | _ => none
  | 11 => match OxI.idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- `OxI.NNode 6`-indexed real-function step (`rfl`-equal to `evalNodeFunI lpLit7R`). -/
noncomputable def evalLpFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  evalLpFun prev nd

theorem evalLpFunI_eq_evalNodeFunI : evalLpFunI = evalNodeFunI lpLit7R := by
  funext prev nd
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  match op with
  | 0 | 1 => rfl
  | 2 | 3 | 4 =>
    simp only [evalLpFunI, evalLpFun, evalNodeFunI]
    cases OxI.idxGetG prev a <;> cases OxI.idxGetG prev b <;> rfl
  | 5 | 6 | 11 =>
    simp only [evalLpFunI, evalLpFun, evalNodeFunI]
    cases OxI.idxGetG prev a <;> rfl
  | 7 => match a with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  | 8 | 9 | 10 | _ + 12 => rfl

/-! ## 3. Box Center / Radius Helpers & Unified `pEvalRoot_sound` -/

/-- Real midpoint of a rational box coordinate. -/
noncomputable def boxMidR (b : CBox6) : Fin 6 → ℝ :=
  fun i => (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ)

/-- Real radius of a rational box coordinate. -/
noncomputable def boxRadR (b : CBox6) : Fin 6 → ℝ :=
  fun i => (qrVal (qrRad (b.lo i) (b.hi i)) : ℝ)

theorem boxRadR_nonneg {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    0 ≤ boxRadR b i := by
  have hle : qrVal (b.lo i) ≤ qrVal (b.hi i) :=
    (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))
  change (0 : ℝ) ≤ (qrVal (qrRad (b.lo i) (b.hi i)) : ℝ)
  rw [qrRad_val]; push_cast
  have hR : (qrVal (b.lo i) : ℝ) ≤ (qrVal (b.hi i) : ℝ) := by exact_mod_cast hle
  linarith

theorem boxRadR_le_wp (b : CBox6) (i : Fin 6) :
    boxRadR b i ≤ pintR (wpOfBox b i) :=
  qrVal_le_packQRup (qrRad (b.lo i) (b.hi i))

theorem inBox_iff_tBox_mem {b : CBox6} {x : Fin 6 → ℝ} :
    InBox (boxMidR b) (boxRadR b) x ↔ (tBox b).mem x := by
  rw [tBox_mem_iff_cbox]
  constructor
  · intro hx i
    have h := hx i
    simp only [boxMidR, boxRadR, qrMid_val, qrRad_val] at h
    push_cast at h
    rw [abs_le] at h
    exact ⟨by linarith, by linarith⟩
  · intro hx i
    have h := hx i
    change |x i - (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ)| ≤ (qrVal (qrRad (b.lo i) (b.hi i)) : ℝ)
    rw [qrMid_val, qrRad_val]; push_cast; rw [abs_le]
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- **Unified root soundness**: if `pEvalRoot` returns `some root` on a valid box, then
the real function `ff` has a certified `JetEncl96` matching `root` on `b`. -/
theorem pEvalRoot_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hvocab : ∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalLpFunI nodes [] = some (ff :: fs))
    (heval : pEvalRoot (wpOfBox b) (mkLpCert b nodes) = some root) :
    Nonempty (JetEncl96 (boxMidR b) (boxRadR b) ff root) := by
  unfold pEvalRoot at heval
  cases hwalk : OxCompact.SymK2.pFuseNodesSymK2S lpLit7P (wpOfBox b) (mkLpCert b nodes)
      (mkLpCert b nodes).nodes [] with
  | none => rw [hwalk] at heval; cases heval
  | some outP =>
    rw [hwalk] at heval
    cases outP with
    | nil => cases heval
    | cons r0 restP =>
      injection heval with heq; subst heq
      have hS0 : StackEncl (boxMidR b) (boxRadR b) [] [] :=
        ⟨rfl, fun _ _ _ hf => by simp [OxI.idxGetG, OxI.nthOptG] at hf⟩
      obtain ⟨outF, hfold', hSout⟩ := pFuseNodesSymK2S_sound
        (c := boxMidR b) (wR := boxRadR b) (wp := wpOfBox b)
        (boxRadR_nonneg hv) (boxRadR_le_wp b) lit7Sound_lpLit7P
        (fun i => rfl) nodes (fun nd hnd => isOxTag_of_le7_or_11 (hvocab nd hnd))
        hS0 hwalk
      rw [← evalLpFunI_eq_evalNodeFunI, hfoldF] at hfold'
      cases hfold'
      have hlen : fs.length = restP.length := by
        exact Nat.succ.inj hSout.1
      have htopF : OxI.idxGetG (ff :: fs) fs.length = some ff := idxGetG_cons_top ff fs
      have htopP : OxI.idxGetG (r0 :: restP) fs.length = some r0 := by
        rw [hlen]; exact idxGetG_cons_top r0 restP
      exact hSout.2 fs.length ff r0 htopF htopP

/-! ## 4. Soundness of All 4 Root Evaluators Directly on `JetEncl96` -/

/-- Soundness of Evaluator 1: standard `pSlackOk`. -/
theorem pSlackOk_pos {b : CBox6} {root : OxI.PJet 6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true)
    (hE : JetEncl96 (boxMidR b) (boxRadR b) ff root)
    (hok : OxI.pSlackOk (wpOfBox b) root = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := fun _ hx =>
  PJet96.pSlackOk_pos (boxRadR_nonneg hv) (boxRadR_le_wp b) hE hok (inBox_iff_tBox_mem.mpr hx)

/-! ### Helper arithmetic for `pCheckQuadCert_pos` -/

private theorem pS_pos_I : (0 : Int) < (OxI.pS : Int) := by decide
private theorem pS_pos_R : (0 : ℝ) < (OxI.pS : ℝ) := by norm_num [OxI.pS]

private theorem pFloorDiv_le_div (a b : Int) (hb : 0 < b) :
    ((pFloorDiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold pFloorDiv
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : ((b : ℝ) * (a.ediv b : ℝ)) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

private theorem div_le_pCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((pCeilDiv a b : Int) : ℝ) := by
  unfold pCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hlt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmulR : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1).ediv b : Int) : ℝ) := by exact_mod_cast hmul
  linarith

private theorem foldl_int_add_eq_sum {n : Nat} (f : Fin n → Int) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)) (init : Int),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hgen, zero_add, Fin.sum_univ_def]

private theorem pIabsN_bound {I : OxI.PQI} {v : ℝ} (hv : pqiMem I v) :
    |v| ≤ (pIabsN I : ℝ) / (OxI.pS : ℝ) := by
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := pS_pos_R
  have hm1 : (-I.lo.n : ℝ) ≤ (pIabsN I : ℝ) := by
    unfold pIabsN; exact_mod_cast le_max_left (-I.lo.n) I.hi.n
  have hm2 : (I.hi.n : ℝ) ≤ (pIabsN I : ℝ) := by
    unfold pIabsN; exact_mod_cast le_max_right (-I.lo.n) I.hi.n
  rw [abs_le]
  constructor
  · have : -((pIabsN I : ℝ) / (OxI.pS : ℝ)) ≤ (I.lo.n : ℝ) / (OxI.pS : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpS)
    linarith [hv.1]
  · exact le_trans hv.2 (div_le_div_of_nonneg_right hm2 (le_of_lt hpS))

private theorem pSymE_eq_eL (root : OxI.PJet 6) (i j : Fin 6) :
    pSymE root i j = root.eL i j := by
  unfold pSymE OxI.PJet.eL; rfl

private noncomputable def quadOffDiagonal (wp : Fin 6 → OxI.PInt) (root : OxI.PJet 6)
    (i : Fin 6) : ℝ :=
  if (wp i).n ≤ 0 then 0 else
    ∑ j : Fin 6, if j = i then (0 : ℝ) else
      if (wp j).n ≤ 0 then (0 : ℝ) else
        ((pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ))

private theorem pQuadCostCoord_lower {b : CBox6} {root : OxI.PJet 6} {ff : (Fin 6 → ℝ) → ℝ}
    (hE : JetEncl96 (boxMidR b) (boxRadR b) ff root) {δ : Fin 6 → ℝ}
    (hδ0 : ∀ i : Fin 6, ((wpOfBox b) i).n ≤ 0 → δ i = 0)
    (hwp_bound : ∀ i : Fin 6, |δ i| ≤ (((wpOfBox b) i).n : ℝ) / (OxI.pS : ℝ)) :
    let wp := wpOfBox b
    let offR := quadOffDiagonal wp root
    ∀ i : Fin 6,
      -((pQuadCostCoord wp root i : ℝ) / (OxI.pS : ℝ)) ≤
        δ i * hE.g (boxMidR b) i +
        (1 / 2 : ℝ) * ((((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) - offR i) * (δ i) ^ 2 := by
  intro wp offR
  have hpS_pos_I : (0 : Int) < (OxI.pS : Int) := pS_pos_I
  have hpS_pos : (0 : ℝ) < (OxI.pS : ℝ) := pS_pos_R
  intro i
  unfold pQuadCostCoord
  by_cases hi : (wp i).n ≤ 0
  · simp only [hi, ↓reduceIte, Int.cast_zero, zero_div, neg_zero, hδ0 i hi, zero_mul,
      show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, add_zero, le_refl]
  · simp only [hi, ↓reduceIte]
    have hwi_pos_I : (0 : Int) < (wp i).n := lt_of_not_ge hi
    set Gi := pIabsN (root.g i)
    set offI := (List.finRange 6).foldl (fun acc j =>
      if j = i then acc
      else
        let wj := (wp j).n
        if wj ≤ 0 then acc
        else
          let Mij := pIabsN (pSymE root i j)
          acc + pCeilDiv (Mij * wj) (wp i).n) 0
    set diI := (root.e i i).lo.n - offI
    have hoff_le : offR i ≤ (offI : ℝ) / (OxI.pS : ℝ) := by
      have hoff_eq : offI = ∑ j : Fin 6,
          (if j = i then (0 : Int) else if (wp j).n ≤ 0 then 0 else
            pCeilDiv (pIabsN (pSymE root i j) * (wp j).n) (wp i).n) := by
        have h1 := foldl_int_add_eq_sum (fun j : Fin 6 =>
          if j = i then (0 : Int) else if (wp j).n ≤ 0 then 0 else
            pCeilDiv (pIabsN (pSymE root i j) * (wp j).n) (wp i).n)
        rw [← h1]
        dsimp only [offI]
        congr 1; funext acc j
        by_cases hji : j = i
        · simp [hji]
        · by_cases hj : (wp j).n ≤ 0 <;> simp [hji, hj]
      rw [hoff_eq, Int.cast_sum, Finset.sum_div]
      simp only [offR, quadOffDiagonal, hi, ↓reduceIte]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · simp [hji]
      · by_cases hj : (wp j).n ≤ 0
        · simp [hji, hj]
        · simp only [hji, hj, ↓reduceIte]
          have hc := div_le_pCeilDiv (pIabsN (pSymE root i j) * (wp j).n) (wp i).n hwi_pos_I
          push_cast at hc
          have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hpS_pos)
          have hrw : ((pIabsN (pSymE root i j) : ℝ) * ((wp j).n : ℝ) / ((wp i).n : ℝ)) / (OxI.pS :
            ℝ) =
              ((pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ))
                := by ring
          linarith
    have hdi_le : (diI : ℝ) / (OxI.pS : ℝ) ≤ (((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) - offR i :=
      by
      have : (diI : ℝ) / (OxI.pS : ℝ) = ((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ) - (offI : ℝ) /
        (OxI.pS : ℝ) := by
        simp only [diI, Int.cast_sub, sub_div]
      linarith
    have hg_bound : |hE.g (boxMidR b) i| ≤ (Gi : ℝ) / (OxI.pS : ℝ) :=
      pIabsN_bound (hE.hgc i)
    have hlin_i : -((Gi : ℝ) / (OxI.pS : ℝ)) * |δ i| ≤ δ i * hE.g (boxMidR b) i := by
      have habs : |δ i * hE.g (boxMidR b) i| ≤ |δ i| * ((Gi : ℝ) / (OxI.pS : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg_bound (abs_nonneg _)
      have := (abs_le.mp habs).1; linarith
    set u : ℝ := |δ i|
    have hu_nn : 0 ≤ u := abs_nonneg _
    have hu_le : u ≤ ((wp i).n : ℝ) / (OxI.pS : ℝ) := hwp_bound i
    have hu_sq : u ^ 2 = (δ i) ^ 2 := sq_abs _
    have hphi_le : -((Gi : ℝ) / (OxI.pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * u ^
      2 ≤
        δ i * hE.g (boxMidR b) i +
        (1 / 2 : ℝ) * ((((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) - offR i) * (δ i) ^ 2 := by
      rw [hu_sq]; nlinarith [sq_nonneg (δ i)]
    split
    · rename_i hbr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
      obtain ⟨hdi_pos_I, _⟩ := hbr
      have hdi_pos : (0 : ℝ) < (diI : ℝ) := by exact_mod_cast hdi_pos_I
      have h2di_pos_I : (0 : Int) < 2 * diI := by omega
      have hceil := div_le_pCeilDiv (Gi * Gi) (2 * diI) h2di_pos_I
      push_cast at hceil
      have hsq : 0 ≤ (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * (u - (Gi : ℝ) / (diI : ℝ)) ^ 2 :=
        by
        have : (0 : ℝ) < (diI : ℝ) / (OxI.pS : ℝ) := div_pos hdi_pos hpS_pos
        positivity
      have hcomp : -((Gi : ℝ) / (OxI.pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * u ^
        2 =
          (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * (u - (Gi : ℝ) / (diI : ℝ)) ^ 2 -
          ((Gi : ℝ) * (Gi : ℝ) / (2 * (diI : ℝ))) / (OxI.pS : ℝ) := by
        field_simp [ne_of_gt hdi_pos, ne_of_gt hpS_pos]; ring
      have hdiv := div_le_div_of_nonneg_right hceil (le_of_lt hpS_pos)
      linarith
    · rename_i hbr
      have h2pS2_pos_I : (0 : Int) < 2 * (OxI.pS : Int) * (OxI.pS : Int) := by positivity
      have hc1 := div_le_pCeilDiv (Gi * (wp i).n) (OxI.pS : Int) hpS_pos_I
      have hf1 := pFloorDiv_le_div (diI * (wp i).n * (wp i).n) (2 * (OxI.pS : Int) * (OxI.pS :
        Int)) h2pS2_pos_I
      push_cast at hc1 hf1
      set wR : ℝ := ((wp i).n : ℝ) / (OxI.pS : ℝ)
      have hphi_w : -((Gi : ℝ) / (OxI.pS : ℝ)) * wR + (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) *
        wR ^ 2 ≤
          -((Gi : ℝ) / (OxI.pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * u ^ 2 := by
        by_cases hdp : (0 : Int) < diI
        · have hnot : ¬ (Gi * (OxI.pS : Int) ≤ diI * (wp i).n) := by
            intro hle; apply hbr; simp [hdp, hle]
          have hgtI : diI * (wp i).n < Gi * (OxI.pS : Int) := lt_of_not_ge hnot
          have hgtR : (diI : ℝ) * ((wp i).n : ℝ) < (Gi : ℝ) * (OxI.pS : ℝ) := by exact_mod_cast
            hgtI
          have hdw : ((diI : ℝ) / (OxI.pS : ℝ)) * wR < (Gi : ℝ) / (OxI.pS : ℝ) := by
            simp only [wR]
            rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hpS_pos hpS_pos) hpS_pos]
            nlinarith
          have hdiR : (0 : ℝ) < (diI : ℝ) / (OxI.pS : ℝ) := div_pos (by exact_mod_cast hdp)
            hpS_pos
          have hfac : (-((Gi : ℝ) / (OxI.pS : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) *
            u ^ 2) -
              (-((Gi : ℝ) / (OxI.pS : ℝ)) * wR + (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * wR ^
                2) =
              (wR - u) * ((Gi : ℝ) / (OxI.pS : ℝ) - (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * (wR
                + u)) := by ring
          have hpos1 : 0 ≤ wR - u := by linarith
          have hpos2 : 0 ≤ (Gi : ℝ) / (OxI.pS : ℝ) - (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) *
            (wR + u) := by
            nlinarith
          have := mul_nonneg hpos1 hpos2; linarith
        · have hdi_np : (diI : ℝ) / (OxI.pS : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hdp) (le_of_lt hpS_pos)
          have hGi_nn : (0 : ℝ) ≤ (Gi : ℝ) / (OxI.pS : ℝ) := le_trans (abs_nonneg _) hg_bound
          have hu2_le : u ^ 2 ≤ wR ^ 2 := by nlinarith
          nlinarith
      have hcost_eq :
          (((pCeilDiv (Gi * (wp i).n) (OxI.pS : Int) -
             pFloorDiv (diI * (wp i).n * (wp i).n) (2 * (OxI.pS : Int) * (OxI.pS : Int)) : Int) :
               ℝ) / (OxI.pS : ℝ))
          ≥ ((Gi : ℝ) / (OxI.pS : ℝ)) * wR - (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * wR ^ 2 :=
            by
        have hr1 : ((Gi : ℝ) / (OxI.pS : ℝ)) * wR = ((Gi : ℝ) * ((wp i).n : ℝ) / (OxI.pS : ℝ)) /
          (OxI.pS : ℝ) := by
          simp only [wR]; ring
        have hr2 : (1 / 2 : ℝ) * ((diI : ℝ) / (OxI.pS : ℝ)) * wR ^ 2 =
            ((diI : ℝ) * ((wp i).n : ℝ) * ((wp i).n : ℝ) / (2 * (OxI.pS : ℝ) * (OxI.pS : ℝ))) /
              (OxI.pS : ℝ) := by
          simp only [wR]; ring
        rw [hr1, hr2, Int.cast_sub, sub_div]
        have hd1 := div_le_div_of_nonneg_right hc1 (le_of_lt hpS_pos)
        have hd2 := div_le_div_of_nonneg_right hf1 (le_of_lt hpS_pos)
        linarith
      linarith

/-- Soundness of Evaluator 2: pure-`Int` completing-the-square `pCheckQuadCert`. -/
theorem pCheckQuadCert_pos {b : CBox6} {root : OxI.PJet 6} {ff : (Fin 6 → ℝ) → ℝ}
    (_hv : boxValidB b.lo b.hi = true)
    (hE : JetEncl96 (boxMidR b) (boxRadR b) ff root)
    (hok : pCheckQuadCert (wpOfBox b) root = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  set wp := wpOfBox b
  have hpS_pos : (0 : ℝ) < (OxI.pS : ℝ) := pS_pos_R
  have hwp_bound : ∀ x, InBox (boxMidR b) (boxRadR b) x → ∀ i : Fin 6,
      |x i - boxMidR b i| ≤ ((wp i).n : ℝ) / (OxI.pS : ℝ) := fun x hx i =>
    le_trans (hx i) (boxRadR_le_wp b i)
  intro x hxT
  have hx : InBox (boxMidR b) (boxRadR b) x := inBox_iff_tBox_mem.mpr hxT
  obtain ⟨ξ, hξ, hTay⟩ := taylor2_exact hE hx
  set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
  have hδ0 : ∀ i : Fin 6, (wp i).n ≤ 0 → δ i = 0 := by
    intro i hi
    have hle := hwp_bound x hx i
    have h0 : ((wp i).n : ℝ) / (OxI.pS : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) (le_of_lt hpS_pos)
    exact abs_eq_zero.mp (le_antisymm (le_trans hle h0) (abs_nonneg _))
  have hH_sym : ∀ i j : Fin 6,
      |hE.h ξ i j| ≤ (pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ) := fun i j => by
    rw [pSymE_eq_eL]; exact pIabsN_bound (hE.hh ξ hξ i j)
  have hM_comm : ∀ i j : Fin 6, pIabsN (pSymE root i j) = pIabsN (pSymE root j i) := by
    intro i j; unfold pSymE
    by_cases h1 : j ≤ i
    · by_cases h2 : i ≤ j
      · have : i = j := le_antisymm h2 h1; subst this; rfl
      · simp [h1, h2]
    · have h2 : i ≤ j := le_of_lt (lt_of_not_ge h1); simp [h1, h2]
  have hoff_term : ∀ i j : Fin 6, i ≠ j →
      (if (wp i).n ≤ 0 then (0 : ℝ) else
        if (wp j).n ≤ 0 then (0 : ℝ) else
          -((1 / 2 : ℝ) * ((pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ)) *
            ((((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
             (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2)))
      ≤ δ i * δ j * hE.h ξ i j := by
    intro i j _
    by_cases hi : (wp i).n ≤ 0
    · simp only [hi, ↓reduceIte, hδ0 i hi, zero_mul, le_refl]
    · simp only [hi, ↓reduceIte]
      by_cases hj : (wp j).n ≤ 0
      · simp only [hj, ↓reduceIte, hδ0 j hj, mul_zero, zero_mul, le_refl]
      · simp only [hj, ↓reduceIte]
        have hwi : (0 : ℝ) < ((wp i).n : ℝ) := by exact_mod_cast lt_of_not_ge hi
        have hwj : (0 : ℝ) < ((wp j).n : ℝ) := by exact_mod_cast lt_of_not_ge hj
        have hM : (0 : ℝ) ≤ (pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ) :=
          le_trans (abs_nonneg _) (hH_sym i j)
        have hamgm : 2 * |δ i| * |δ j| ≤
            (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
            (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) * |δ i| -
              Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ)) * |δ j|) ^ 2 := sq_nonneg _
          have hs1 : (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ))) ^ 2 =
              ((wp j).n : ℝ) / ((wp i).n : ℝ) := Real.sq_sqrt (le_of_lt (div_pos hwj hwi))
          have hs2 : (Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ))) ^ 2 =
              ((wp i).n : ℝ) / ((wp j).n : ℝ) := Real.sq_sqrt (le_of_lt (div_pos hwi hwj))
          have hprod : Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) *
              Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (le_of_lt (div_pos hwj hwi))]
            have h1 : (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (((wp i).n : ℝ) / ((wp j).n : ℝ)) = 1 :=
              by
              field_simp [ne_of_gt hwi, ne_of_gt hwj]
            rw [h1, Real.sqrt_one]
          have hexp : (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) * |δ i| -
              Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ)) * |δ j|) ^ 2 =
              (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
              (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2 - 2 * |δ i| * |δ j| := by
            calc _ = (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ))) ^ 2 * |δ i| ^ 2 +
                     (Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ))) ^ 2 * |δ j| ^ 2 -
                     2 * (Real.sqrt (((wp j).n : ℝ) / ((wp i).n : ℝ)) *
                          Real.sqrt (((wp i).n : ℝ) / ((wp j).n : ℝ))) * |δ i| * |δ j| := by ring
              _ = _ := by rw [hs1, hs2, hprod, sq_abs, sq_abs]; ring
          linarith
        have habs : |δ i * δ j * hE.h ξ i j| ≤
            ((pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ)) * (|δ i| * |δ j|) := by
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_left (hH_sym i j) (mul_nonneg (abs_nonneg (δ i)) (abs_nonneg
            (δ j)))
          linarith
        have hneg := (abs_le.mp habs).1
        nlinarith
  set offR := quadOffDiagonal wp root
  have hquad_lb :
      ∑ i : Fin 6, ((((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) - offR i) * (δ i) ^ 2
        ≤ ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * hE.h ξ i j := by
    have hsplit : ∀ i : Fin 6,
        ∑ j : Fin 6, δ i * δ j * hE.h ξ i j =
          (δ i) ^ 2 * hE.h ξ i i +
          ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * hE.h ξ i j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [Finset.mem_erase, Finset.mem_filter]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin 6, (((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) * (δ i) ^ 2 ≤
        ∑ i : Fin 6, (δ i) ^ 2 * hE.h ξ i i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hlo : (((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) ≤ hE.h ξ i i := by
        have hm := (hE.hh ξ hξ i i).1
        simpa [OxI.PJet.eL] using hm
      nlinarith [sq_nonneg (δ i)]
    have hoff_sum : -(∑ i : Fin 6, offR i * (δ i) ^ 2) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * hE.h ξ i j := by
      set A : Fin 6 → Fin 6 → ℝ := fun i j =>
        if j = i then 0 else if (wp i).n ≤ 0 then 0 else if (wp j).n ≤ 0 then 0 else
          ((pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i)
            ^ 2
      have hsym_eq : ∑ i : Fin 6, ∑ j : Fin 6, A i j = ∑ i : Fin 6, offR i * (δ i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold offR quadOffDiagonal A
        by_cases hi : (wp i).n ≤ 0
        · simp [hi]
        · simp only [hi, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · simp [hji]
          · by_cases hj : (wp j).n ≤ 0 <;> simp [hji, hj]
      have hswap : ∑ i : Fin 6, ∑ j : Fin 6, A j i = ∑ i : Fin 6, ∑ j : Fin 6, A i j :=
        Finset.sum_comm
      have hcomb : -(∑ i : Fin 6, offR i * (δ i) ^ 2) =
          ∑ i : Fin 6, ∑ j : Fin 6, (-(1 / 2 : ℝ) * (A i j + A j i)) := by
        rw [← hsym_eq]
        have h1 : ∑ i : Fin 6, ∑ j : Fin 6, (-(1 / 2 : ℝ) * (A i j + A j i)) =
            -(1 / 2 : ℝ) * ((∑ i : Fin 6, ∑ j : Fin 6, A i j) + (∑ i : Fin 6, ∑ j : Fin 6, A j i))
              := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hswap]; ring
      rw [hcomb]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [A]
      · have hij : i ≠ j := Ne.symm hji
        have ht := hoff_term i j hij
        simp only [hji, ↓reduceIte]
        have hAeq : -(1 / 2 : ℝ) * (A i j + A j i) =
            (if (wp i).n ≤ 0 then (0 : ℝ) else
              if (wp j).n ≤ 0 then (0 : ℝ) else
                -((1 / 2 : ℝ) * ((pIabsN (pSymE root i j) : ℝ) / (OxI.pS : ℝ)) *
                  ((((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2 +
                   (((wp i).n : ℝ) / ((wp j).n : ℝ)) * (δ j) ^ 2))) := by
          unfold A
          simp only [hji, hij, ↓reduceIte, hM_comm j i]
          by_cases hi : (wp i).n ≤ 0
          · simp [hi]
          · by_cases hj : (wp j).n ≤ 0
            · simp [hi, hj]
            · simp [hi, hj]; ring
        rw [hAeq]; exact ht
    have hsub : ∑ i : Fin 6, ((((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) - offR i) * (δ i) ^ 2 =
        (∑ i : Fin 6, (((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) * (δ i) ^ 2) -
        (∑ i : Fin 6, offR i * (δ i) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hcoord := pQuadCostCoord_lower hE hδ0 (hwp_bound x hx)
  unfold pCheckQuadCert at hok
  simp only [decide_eq_true_eq] at hok
  rw [foldl_int_add_eq_sum] at hok
  have hokR : (∑ i : Fin 6, (pQuadCostCoord wp root i : ℝ) / (OxI.pS : ℝ)) < ((root.v.lo.n : ℝ) /
    (OxI.pS : ℝ)) := by
    rw [← Finset.sum_div, ← Int.cast_sum]
    exact div_lt_div_of_pos_right (by exact_mod_cast hok) hpS_pos
  have hv_lo : ((root.v.lo.n : ℝ) / (OxI.pS : ℝ)) ≤ ff (boxMidR b) := hE.hval.1
  have hsum_coords := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hsum_eq : ∑ i : Fin 6, (δ i * hE.g (boxMidR b) i +
      (1 / 2 : ℝ) * ((((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) - offR i) * (δ i) ^ 2) =
      (∑ i : Fin 6, δ i * hE.g (boxMidR b) i) +
      (1 / 2 : ℝ) * ∑ i : Fin 6, ((((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ)) - offR i) * (δ i) ^ 2 :=
        by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_neg_distrib, hsum_eq] at hsum_coords
  change ff x = ff (boxMidR b) + (∑ i, δ i * hE.g (boxMidR b) i) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * hE.h ξ i j at hTay
  linarith

/-! ### Soundness of Evaluators 3 & 4 (`pCheckMonoDir` and `pCheckConcave`) via `JetEncl96` -/

private theorem update_mem_tBox {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (k : Fin 6) {t : ℝ} (ht : t ∈ Set.Icc (qrToQ (b.lo k) : ℝ) (qrToQ (b.hi k) : ℝ)) :
    (tBox b).mem (Function.update x k t) := by
  intro i
  by_cases h : i = k
  · subst h; simp only [Function.update_self]; exact ht
  · simp only [Function.update_of_ne h]; exact hx i

private theorem coord_seg_eq (x : Fin 6 → ℝ) (dim : Fin 6) (a c_hi s : ℝ) :
    (fun k => Function.update x dim a k + s * (Function.update x dim c_hi k - Function.update x dim
      a k)) =
      Function.update x dim (a + s * (c_hi - a)) := by
  funext k
  by_cases h : k = dim
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem sum_coord_diff (v : Fin 6 → ℝ) (x : Fin 6 → ℝ) (dim : Fin 6) (a c_hi : ℝ) :
    (∑ i : Fin 6, v i * (Function.update x dim c_hi i - Function.update x dim a i)) =
      (c_hi - a) * v dim := by
  rw [Finset.sum_eq_single dim]
  · simp [mul_comm]
  · intro i _ hne; simp [Function.update_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ dim) h

/-- Soundness of Evaluator 3: `pCheckMonoDir` reduces `b` to its pinned face `boxPinFace b dim
toHi`. -/
theorem pCheckMonoDir_sound {b : CBox6} {root : OxI.PJet 6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true)
    (hE : JetEncl96 (boxMidR b) (boxRadR b) ff root)
    (dim : Fin 6) (toHi : Bool)
    (hok : pCheckMonoDir (wpOfBox b) root dim toHi = true) :
    ∀ x, (tBox b).mem x →
      ff (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) ≤
        ff x := by
  intro x hx
  set a : ℝ := (qrToQ (b.lo dim) : ℝ)
  set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
  have hx_mem : a ≤ x dim ∧ x dim ≤ c_hi := hx dim
  have hle_ac : a ≤ c_hi := le_trans hx_mem.1 hx_mem.2
  rcases eq_or_lt_of_le hle_ac with heq | hlt
  · have hxeq : x dim = a := le_antisymm (heq ▸ hx_mem.2) hx_mem.1
    cases toHi <;> simp [← heq, ← hxeq, Function.update_eq_self]
  · have hdiff_pos : 0 < c_hi - a := by linarith
    set p0 : Fin 6 → ℝ := Function.update x dim a
    set p1 : Fin 6 → ℝ := Function.update x dim c_hi
    have hp0 : InBox (boxMidR b) (boxRadR b) p0 :=
      inBox_iff_tBox_mem.mpr (update_mem_tBox hx dim ⟨le_rfl, hle_ac⟩)
    have hp1 : InBox (boxMidR b) (boxRadR b) p1 :=
      inBox_iff_tBox_mem.mpr (update_mem_tBox hx dim ⟨hle_ac, le_rfl⟩)
    set φ : ℝ → ℝ := fun s => ff (fun k => p0 k + s * (p1 k - p0 k))
    have hφd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((c_hi - a) * hE.g (fun k => p0 k + t * (p1 k - p0 k)) dim) t := by
      intro t ht
      have hd := hE.hd1 p0 p1 hp0 hp1 t ht
      rwa [sum_coord_diff _ x dim a c_hi] at hd
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t ht => (hφd t ht).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo 0 1) :=
      fun t ht => (hφd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    set s0 : ℝ := (x dim - a) / (c_hi - a)
    have hs0_mem : s0 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hx_mem.1]) (le_of_lt hdiff_pos)
      · rw [div_le_one hdiff_pos]; linarith [hx_mem.2]
    have hφs0 : φ s0 = ff x := by
      dsimp only [φ, p0, p1]
      rw [coord_seg_eq]
      have hval : a + s0 * (c_hi - a) = x dim := by
        simp only [s0]; field_simp [ne_of_gt hdiff_pos]; ring
      rw [hval, Function.update_eq_self]
    have hφ0 : φ 0 = ff p0 := by simp [φ]
    have hφ1 : φ 1 = ff p1 := by simp [φ]
    unfold pCheckMonoDir at hok
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok ⊢
      have hderiv_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv φ t := by
        intro t ht
        rw [(hφd t (Set.Ioo_subset_Icc_self ht)).deriv]
        have hpb := (pPB_mem (boxRadR_nonneg hv) (boxRadR_le_wp b) hE
          (inBox_seg2 hp0 hp1 (Set.Ioo_subset_Icc_self ht)) dim).1
        have h0 : (0 : ℝ) ≤ ((OxI.pPB (wpOfBox b) root dim).lo.n : ℝ) / (OxI.pS : ℝ) :=
          div_nonneg (by exact_mod_cast hok) (le_of_lt pS_pos_R)
        exact mul_nonneg (le_of_lt hdiff_pos) (le_trans h0 hpb)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hφ_cont
        (by simpa only [interior_Icc] using hφ_diff)
        (by simpa only [interior_Icc] using hderiv_nn)
      have hle := hmono ⟨le_rfl, by norm_num⟩ hs0_mem hs0_mem.1
      rw [hφ0, hφs0] at hle; exact hle
    · simp only [↓reduceIte, decide_eq_true_eq] at hok ⊢
      have hderiv_np : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv φ t ≤ 0 := by
        intro t ht
        rw [(hφd t (Set.Ioo_subset_Icc_self ht)).deriv]
        have hpb := (pPB_mem (boxRadR_nonneg hv) (boxRadR_le_wp b) hE
          (inBox_seg2 hp0 hp1 (Set.Ioo_subset_Icc_self ht)) dim).2
        have h0 : ((OxI.pPB (wpOfBox b) root dim).hi.n : ℝ) / (OxI.pS : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok) (le_of_lt pS_pos_R)
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdiff_pos) (le_trans hpb h0)
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hφ_cont
        (by simpa only [interior_Icc] using hφ_diff)
        (by simpa only [interior_Icc] using hderiv_np)
      have hle := hanti hs0_mem ⟨by norm_num, le_rfl⟩ hs0_mem.2
      rw [hφ1, hφs0] at hle; exact hle

private theorem min_endpoints_of_antitone_deriv {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hanti : AntitoneOn g' (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (g a) (g b) ≤ g t := by
  by_contra hlt
  push Not at hlt
  have hta : g t < g a := lt_of_lt_of_le hlt (min_le_left _ _)
  have htb : g t < g b := lt_of_lt_of_le hlt (min_le_right _ _)
  have hat : a < t := lt_of_le_of_ne ht.1 (fun h => by subst h; linarith)
  have htb_lt : t < b := lt_of_le_of_ne ht.2 (fun h => by subst h; linarith)
  have hcont : ContinuousOn g (Set.Icc a b) :=
    fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Icc a b) :=
    fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hslope1⟩ := exists_deriv_eq_slope g hat
    (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_right ht.2)))
  obtain ⟨c2, hc2, hslope2⟩ := exists_deriv_eq_slope g htb_lt
    (hcont.mono (Set.Icc_subset_Icc_left ht.1))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_left ht.1)))
  have hc1_mem : c1 ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) ht.2⟩
  have hc2_mem : c2 ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  rw [(hg c1 hc1_mem).deriv] at hslope1
  rw [(hg c2 hc2_mem).deriv] at hslope2
  have hg1_neg : g' c1 < 0 := by rw [hslope1]; exact div_neg_of_neg_of_pos (by linarith) (by
    linarith)
  have hg2_pos : 0 < g' c2 := by rw [hslope2]; exact div_pos (by linarith) (by linarith)
  have hle : g' c2 ≤ g' c1 := hanti hc1_mem hc2_mem (le_of_lt (lt_trans hc1.2 hc2.1))
  linarith

/-- Soundness of Evaluator 4: `pCheckConcave` reduces `b` to its two pinned faces `lo` and `hi`. -/
theorem pCheckConcave_sound {b : CBox6} {root : OxI.PJet 6} {ff : (Fin 6 → ℝ) → ℝ}
    (_hv : boxValidB b.lo b.hi = true)
    (hE : JetEncl96 (boxMidR b) (boxRadR b) ff root)
    (dim : Fin 6) (hok : pCheckConcave root dim = true) :
    ∀ x, (tBox b).mem x →
      min (ff (Function.update x dim (qrToQ (b.lo dim) : ℝ)))
          (ff (Function.update x dim (qrToQ (b.hi dim) : ℝ))) ≤ ff x := by
  unfold pCheckConcave at hok
  simp only [decide_eq_true_eq] at hok
  intro x hx
  set a : ℝ := (qrToQ (b.lo dim) : ℝ)
  set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
  have hx_mem : a ≤ x dim ∧ x dim ≤ c_hi := hx dim
  have hle_ac : a ≤ c_hi := le_trans hx_mem.1 hx_mem.2
  rcases eq_or_lt_of_le hle_ac with heq | hlt
  · have hxeq : x dim = a := le_antisymm (heq ▸ hx_mem.2) hx_mem.1
    simp [← heq, ← hxeq, Function.update_eq_self]
  · have hdiff_pos : 0 < c_hi - a := by linarith
    set p0 : Fin 6 → ℝ := Function.update x dim a
    set p1 : Fin 6 → ℝ := Function.update x dim c_hi
    have hp0 : InBox (boxMidR b) (boxRadR b) p0 :=
      inBox_iff_tBox_mem.mpr (update_mem_tBox hx dim ⟨le_rfl, hle_ac⟩)
    have hp1 : InBox (boxMidR b) (boxRadR b) p1 :=
      inBox_iff_tBox_mem.mpr (update_mem_tBox hx dim ⟨hle_ac, le_rfl⟩)
    set φ : ℝ → ℝ := fun s => ff (fun k => p0 k + s * (p1 k - p0 k))
    set φ' : ℝ → ℝ := fun s => (c_hi - a) * hE.g (fun k => p0 k + s * (p1 k - p0 k)) dim
    have hφd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have hd := hE.hd1 p0 p1 hp0 hp1 t ht
      rwa [sum_coord_diff _ x dim a c_hi] at hd
    have hφ'd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ' ((c_hi - a) * ((c_hi - a) * hE.h (fun k => p0 k + t * (p1 k - p0 k)) dim dim))
          t := by
      intro t ht
      have hd := (hE.hd2 p0 p1 hp0 hp1 t ht dim).const_mul (c_hi - a)
      rwa [sum_coord_diff _ x dim a c_hi] at hd
    have hφ'_cont : ContinuousOn φ' (Set.Icc 0 1) :=
      fun t ht => (hφ'd t ht).continuousAt.continuousWithinAt
    have hφ'_diff : DifferentiableOn ℝ φ' (Set.Ioo 0 1) :=
      fun t ht => (hφ'd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hφ'_np : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv φ' t ≤ 0 := by
      intro t ht
      rw [(hφ'd t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hm := (hE.hh _ (inBox_seg2 hp0 hp1 (Set.Ioo_subset_Icc_self ht)) dim dim).2
      simp only [OxI.PJet.eL, le_refl] at hm
      have h0 : ((root.e dim dim).hi.n : ℝ) / (OxI.pS : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok) (le_of_lt pS_pos_R)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdiff_pos)
        (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdiff_pos) (le_trans hm h0))
    have hanti : AntitoneOn φ' (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hφ'_cont
        (by simpa only [interior_Icc] using hφ'_diff)
        (by simpa only [interior_Icc] using hφ'_np)
    set s0 : ℝ := (x dim - a) / (c_hi - a)
    have hs0_mem : s0 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hx_mem.1]) (le_of_lt hdiff_pos)
      · rw [div_le_one hdiff_pos]; linarith [hx_mem.2]
    have hφs0 : φ s0 = ff x := by
      dsimp only [φ, p0, p1]
      rw [coord_seg_eq]
      have hval : a + s0 * (c_hi - a) = x dim := by
        simp only [s0]; field_simp [ne_of_gt hdiff_pos]; ring
      rw [hval, Function.update_eq_self]
    have hφ0 : φ 0 = ff p0 := by simp [φ]
    have hφ1 : φ 1 = ff p1 := by simp [φ]
    have hmin := min_endpoints_of_antitone_deriv hφd hanti hs0_mem
    rw [hφ0, hφ1, hφs0] at hmin; exact hmin

end Kepler.Nli.Engines.LpCompact
