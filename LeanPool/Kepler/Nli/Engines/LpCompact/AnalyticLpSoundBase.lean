/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpCore
public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.GeomSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus

/-!
# Analytic Lp Sound Base

Kepler.Nli.Engines.LpCompact.AnalyticLpSoundBase — Mathlib Soundness Base for `AnalyticLpCore`.

Re-exports shared definitions and soundness theorems from `AnalyticBase56.{SoundBase,GeomSound}`
while preserving all public `LpCompact` names, syntactic `afgGet`/`afhGet` field types, and
signatures verbatim.
Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB tBox qrToQ qrToQ_def)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators


/-! ## 1. `AEncl` Invariant & `SActiveEncl` Bridge (delegating to `AnalyticBase56`) -/

/-- Keeps syntactic `afgGet` / `afhGet` so callers using `simpa [afgGet]` / `simp only [afhGet]`
match directly. -/
structure AEncl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (A : AJ) : Prop where
  valid : boxValidB b.lo b.hi = true
  diff2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x
  v_mem : siMem A.v (f (boxMidV2 b))
  g_mem : ∀ i : Fin 6, siMem (afgGet A.g i) (partial1 i f (boxMidV2 b))
  e_mem : ∀ i j : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (afhGet A.h i j) (partial2 j i f ξ)

theorem AEncl.toBase {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    AnalyticBase56.AEncl b f A :=
  ⟨h.valid, h.diff2, h.v_mem, h.g_mem, h.e_mem⟩

theorem AEncl.ofBase {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AnalyticBase56.AEncl b f A) :
    AEncl b f A :=
  ⟨h.valid, h.diff2, h.v_mem, h.g_mem, h.e_mem⟩

theorem afhGet_comm (h : AFH) (i j : Fin 6) : afhGet h j i = afhGet h i j :=
  AnalyticBase56.fhGet_comm h i j

theorem AEncl.mid_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    boxMemV2 b (boxMidV2 b) :=
  AnalyticBase56.AEncl.mid_mem h.toBase

theorem AEncl.toSActiveEncl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    SActiveEncl (mkSBox56 b) b f (ajToSJet (mkSBox56 b) A) :=
  AnalyticBase56.AEncl.toSActiveEncl h.toBase

/-! ## 2. Exact `SI` Constants & Kernel Bridges -/

theorem lPi2_mem : siMem lPi2 (Real.pi / 2) := AnalyticBase56.siPi2_mem
theorem lPi4_mem : siMem lPi4 (Real.pi / 4) := AnalyticBase56.siPi4_mem
theorem lSol0_mem : siMem lSol0 sol0 := AnalyticBase56.siSol0_mem
theorem lRhoSlope_mem : siMem lRhoSlope ((25 / 13 : ℝ) * const1) := AnalyticBase56.siRhoSlope_mem
theorem lOne_mem : siMem lOne 1 := AnalyticBase56.siOne_mem
theorem lTwo_mem : siMem lTwo 2 := AnalyticBase56.siTwo_mem

/-- Reuse the shared analytic operation `AnalyticBase56.siMem_addK` in the certificate checker. -/
abbrev siMem_addK := @AnalyticBase56.siMem_addK
/-- Reuse the shared analytic operation `AnalyticBase56.siMem_subK` in the certificate checker. -/
abbrev siMem_subK := @AnalyticBase56.siMem_subK
/-- Reuse the shared analytic operation `AnalyticBase56.siMem_negK` in the certificate checker. -/
abbrev siMem_negK := @AnalyticBase56.siMem_negK
/-- Reuse the shared analytic operation `AnalyticBase56.siMem_dblK` in the certificate checker. -/
abbrev siMem_dblK := @AnalyticBase56.siMem_dblK
/-- Reuse the shared analytic operation `AnalyticBase56.siMem_mul56K` in the certificate
checker. -/
abbrev siMem_mul56K := @AnalyticBase56.siMem_mul56K

theorem siMem_packQR56K (q : QR) : siMem (siPackQR56K q) (OxCompact.qrToQ q : ℝ) := by
  have hq : (OxCompact.qrToQ q : ℝ) = (V2Sound.qrToQ q : ℝ) := by
    rw [OxCompact.qrToQ_def]; unfold V2Sound.qrToQ; push_cast; rfl
  rw [hq]; exact AnalyticBase56.siMem_packQR56K q

theorem lInv2_mem : siMem lInv2 (1 / 2 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 1⟩; rwa [show (OxCompact.qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 by norm_num
    [qrToQ_def]] at h
theorem lInv3_mem : siMem lInv3 (1 / 6 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 5⟩; rwa [show (OxCompact.qrToQ ⟨1, 5⟩ : ℝ) = 1 / 6 by norm_num
    [qrToQ_def]] at h
theorem lInv4_mem : siMem lInv4 (1 / 24 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 23⟩; rwa [show (OxCompact.qrToQ ⟨1, 23⟩ : ℝ) = 1 / 24 by norm_num
    [qrToQ_def]] at h
theorem lInv5_mem : siMem lInv5 (1 / 120 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 119⟩; rwa [show (OxCompact.qrToQ ⟨1, 119⟩ : ℝ) = 1 / 120 by norm_num
    [qrToQ_def]] at h
theorem lInv6_mem : siMem lInv6 (1 / 720 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 719⟩; rwa [show (OxCompact.qrToQ ⟨1, 719⟩ : ℝ) = 1 / 720 by norm_num
    [qrToQ_def]] at h
theorem lInv7_mem : siMem lInv7 (1 / 5040 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 5039⟩; rwa [show (OxCompact.qrToQ ⟨1, 5039⟩ : ℝ) = 1 / 5040 by
    norm_num [qrToQ_def]] at h
theorem lInv8_mem : siMem lInv8 (1 / 40320 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 40319⟩; rwa [show (OxCompact.qrToQ ⟨1, 40319⟩ : ℝ) = 1 / 40320 by
    norm_num [qrToQ_def]] at h
theorem lInv9_mem : siMem lInv9 (1 / 362880 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 362879⟩; rwa [show (OxCompact.qrToQ ⟨1, 362879⟩ : ℝ) = 1 / 362880 by
    norm_num [qrToQ_def]] at h
theorem lInv10_mem : siMem lInv10 (1 / 3628800 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 3628799⟩; rwa [show (OxCompact.qrToQ ⟨1, 3628799⟩ : ℝ) = 1 / 3628800
    by norm_num [qrToQ_def]] at h
theorem lInv11_mem : siMem lInv11 (1 / 39916800 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 39916799⟩; rwa [show (OxCompact.qrToQ ⟨1, 39916799⟩ : ℝ) = 1 /
    39916800 by norm_num [qrToQ_def]] at h

/-- Reuse the shared analytic operation `AnalyticBase56.siAtanValue56K_eq` in the certificate
checker. -/
abbrev siAtanValue56K_eq_lp := @AnalyticBase56.siAtanValue56K_eq
/-- Reuse the shared analytic operation `AnalyticBase56.siAtanFirst56K_eq` in the certificate
checker. -/
abbrev siAtanFirst56K_eq_lp := @AnalyticBase56.siAtanFirst56K_eq
/-- Reuse the shared analytic operation `AnalyticBase56.siCapTight56K_eq` in the certificate
checker. -/
abbrev siCapTight56K_eq_lp := @AnalyticBase56.siCapTight56K_eq
theorem ziAbsL_eq (a : SI) : ziAbsL a = siAbs a := AnalyticBase56.ziAbs_eq a
theorem ziInfL_eq (v : SI) (r : Nat) : ziInfL v r = siInflate v r := AnalyticBase56.ziInf_eq v r
theorem siMem_ziInfL {I : SI} {c v : ℝ} {r : Nat}
    (hc : siMem I c) (hbd : |v - c| ≤ (r : ℝ) / (pSNat56 : ℝ)) :
    siMem (ziInfL I r) v := AnalyticBase56.siMem_ziInf hc hbd
/-- Reuse the shared analytic operation `AnalyticBase56.ztMul_ge` in the certificate checker. -/
abbrev ztMulL_ge := @AnalyticBase56.ztMul_ge
/-- Reuse the shared analytic operation `AnalyticBase56.shiftRight1_add1_ge` in the certificate
checker. -/
abbrev shiftRight1_add1_ge_lp := @AnalyticBase56.shiftRight1_add1_ge
/-- Reuse the shared analytic operation `AnalyticBase56.ztSum6_bound` in the certificate
checker. -/
abbrev ztSum6_bound_lp := @AnalyticBase56.ztSum6_bound

theorem aCalcVBPBL_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (aCalcVBPBL (mkSBox56 b) A).1 (f x) ∧
    (∀ i : Fin 6, siMem (afgGet (aCalcVBPBL (mkSBox56 b) A).2 i) (partial1 i f x)) :=
  AnalyticBase56.aCalcVBPB_mem hA.toBase hx

/-! ## 3. Core `AJ` Combinator Soundness (forwarded from `AnalyticBase56.SoundBase`) -/

theorem aEncl_of_ev {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hf : AEncl b f A) (hev : ∀ x, boxMemV2 b x → f =ᶠ[𝓝 x] g) : AEncl b g A :=
  .ofBase (AnalyticBase56.aEncl_of_ev hf.toBase hev)

theorem aEncl_const_add {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {cI : SI} {cR : ℝ} (hc : siMem cI cR) :
    AEncl b (fun x => cR + f x) ⟨siAddK cI A.v, A.g, A.h⟩ :=
  .ofBase (AnalyticBase56.aEncl_const_add hA.toBase hc)

theorem aNegL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => -f x) (aNegL A) :=
  .ofBase (AnalyticBase56.aNeg_encl hA.toBase)

theorem aAddL_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x + g x) (aAddL A B) :=
  .ofBase (AnalyticBase56.aAdd_encl hA.toBase hB.toBase)

theorem aSubL_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x - g x) (aSubL A B) :=
  .ofBase (AnalyticBase56.aSub_encl hA.toBase hB.toBase)

theorem aMulKL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {kI : SI} {kR : ℝ} (hk : siMem kI kR) :
    AEncl b (fun x => f x * kR) (aMulKL A kI) :=
  .ofBase (AnalyticBase56.aMulK_encl hA.toBase hk)

theorem aDblL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => f x + f x) (aDblL A) :=
  .ofBase (AnalyticBase56.aDbl_encl hA.toBase)

theorem aMulWithL_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : AFG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (afgGet PB i) (partial1 i g x)) :
    AEncl b (fun x => f x * g x) (aMulWithL A B VA PA VB PB) :=
  .ofBase (AnalyticBase56.aMulWith_encl hA.toBase hB.toBase hVA hPA hVB hPB)

theorem aMulWithNo3_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : AFG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (afgGet PB i) (partial1 i g x))
    (hg3 : ∀ x, boxMemV2 b x → partial1 3 g x = 0)
    (hh3 : ∀ i, ∀ x, boxMemV2 b x → partial2 i 3 g x = 0) :
    AEncl b (fun x => f x * g x) (aMulWithNo3 A B VA PA VB PB) :=
  .ofBase (AnalyticBase56.aMulWithNo3_encl hA.toBase hB.toBase hVA hPA hVB hPB hg3 hh3)

theorem aUnaryL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {u : ℝ → ℝ} {A : AJ}
    {PA : AFG} {uV uFv uFb uSb : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hu : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (f x))
    (huV : siMem uV (u (f (boxMidV2 b))))
    (huFv : siMem uFv (deriv u (f (boxMidV2 b))))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (f x)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (f x))) :
    AEncl b (fun x => u (f x)) (aUnaryL A PA uV uFv uFb uSb) :=
  .ofBase (AnalyticBase56.aUnary_encl hA.toBase hPA hu huV huFv huFb huSb)

theorem aInvPosL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A R : AJ}
    (hA : AEncl b f A) (hok : aInvPosL (mkSBox56 b) A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => (f x)⁻¹) R :=
  let ⟨hp, hr⟩ := AnalyticBase56.aInvPos_encl hA.toBase hok; ⟨hp, .ofBase hr⟩

theorem aSqrtL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {p0 p1 p2 p3 : QR} {A R : AJ}
    (hA : AEncl b f A) (hok : aSqrtL (mkSBox56 b) p0 p1 p2 p3 A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => Real.sqrt (f x)) R :=
  let ⟨hp, hr⟩ := AnalyticBase56.aSqrt_encl hA.toBase hok; ⟨hp, .ofBase hr⟩

theorem aAtanL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => Real.arctan (f x)) (aAtanL (mkSBox56 b) A) :=
  .ofBase (AnalyticBase56.aAtan_encl hA.toBase)

theorem aMulByLin1_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    {VA : SI} {PA : AFG} (k : Fin 6) {c0 c1 : ℝ} {bv bg bVB : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b k))
    (hbg : siMem bg c1)
    (hbVB : ∀ x, boxMemV2 b x → siMem bVB (c0 + c1 * x k)) :
    AEncl b (fun x => f x * (c0 + c1 * x k)) (aMulByLin1 A VA PA k.val bv bg bVB) :=
  .ofBase (AnalyticBase56.aMulByLin1_encl k hA.toBase hPA hbv hbg hbVB)

theorem aEncl_comp_equiv (p : Fin 6 ≃ Fin 6) {b bp : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A Ap : AJ}
    (hvalid : boxValidB b.lo b.hi = true)
    (hbp_lo : ∀ k, bp.lo k = b.lo (p k)) (hbp_hi : ∀ k, bp.hi k = b.hi (p k))
    (hA : AEncl bp f A)
    (hv : Ap.v = A.v)
    (hg : ∀ i, afgGet Ap.g i = afgGet A.g (p.symm i))
    (hh : ∀ i j, afhGet Ap.h i j = afhGet A.h (p.symm i) (p.symm j)) :
    AEncl b (fun x => f (fun k => x (p k))) Ap :=
  .ofBase (AnalyticBase56.aEncl_comp_equiv p hvalid hbp_lo hbp_hi hA.toBase hv hg hh)

end Kepler.Nli.Engines.LpCompact
