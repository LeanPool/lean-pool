/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Core
public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.GeomSound
public import LeanPool.Kepler.Nli.Engines.RestCompact.Flat56SoundBase

/-!
# Analytic56Sound Base

Kepler.Nli.Engines.RestCompact.Analytic56SoundBase — Soundness Base for `Analytic56Core`.

Proves:
1. `AEncl` flat jet enclosure invariant + `AEncl.toSActiveEncl` bridge to `SActiveEncl`.
2. Exact zero-skipping `ziAbsA` / `ziInfA` / `ztMulA` / `aCalcVBPB_mem` bounds.
3. Combinators: `aNeg_encl`, `aAdd_encl`, `aSub_encl`, `aMulK_encl`, `aDbl_encl`,
   `aMulWith_encl`, `aUnary_encl`, `aInvPos_encl`, `aSqrt_encl`, `aAtan_encl`.
4. Analytic `dx0A_encl .. dx5A_encl` and `deltaA_encl` (matching `dXPartY` and `deltaXY`).
5. Branch-free `invUps3_encl`, `mulAJ3_*_encl`, `mulAJ2_*_encl`, `mulAJ1_*_encl`, `mulByYk_encl`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB tBox gchi0R gchi1R deltaXY dXPartY
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Flat56SoundAux
open Filter
open scoped Topology BigOperators


/-! ## 1. `AEncl` Invariant & `SActiveEncl` Bridge (re-exported from `AnalyticBase56`) -/

/-- Second-order interval enclosure of a smooth six-coordinate function over the certificate
box. -/
abbrev AEncl := AnalyticBase56.AEncl
theorem fhGet_comm (h : FH) (i j : Fin 6) : fhGet h j i = fhGet h i j := AnalyticBase56.fhGet_comm h
  i j

theorem AEncl.mid_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    boxMemV2 b (boxMidV2 b) :=
  AnalyticBase56.AEncl.mid_mem h

theorem AEncl.toSActiveEncl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    SActiveEncl (mkSBox56 b) b f (ajToSJet (mkSBox56 b) A) :=
  AnalyticBase56.AEncl.toSActiveEncl h

/-! ## 2. Exact `SI` Kernel Bridges & Zero-Skipping `aCalcVBPB_mem` -/

theorem qrToQ_eq_ox (q : QR) : V2Sound.qrToQ q = OxCompact.qrToQ q := rfl

theorem boxMemV2_iff_tBox (b : CBox6) (x : Fin 6 → ℝ) :
    boxMemV2 b x ↔ (tBox b).mem x := Iff.rfl

theorem aPi2_mem : siMem aPi2 (Real.pi / 2) := AnalyticBase56.siPi2_mem
theorem aPi4_mem : siMem aPi4 (Real.pi / 4) := AnalyticBase56.siPi4_mem
theorem a8Mm1_mem : siMem a8Mm1 (8 * mm1) := AnalyticBase56.si8Mm1_mem
theorem a4Mm1Pi_mem : siMem a4Mm1Pi (4 * mm1 / Real.pi) := AnalyticBase56.si4Mm1Pi_mem
theorem aGchi0_mem : siMem aGchi0 gchi0R := AnalyticBase56.siGchi0_mem
theorem aGchi1_mem : siMem aGchi1 gchi1R := AnalyticBase56.siGchi1_mem
theorem aOne_mem : siMem aOne 1 := AnalyticBase56.siOne_mem
theorem aCTwo_mem : siMem aCTwo 2 := AnalyticBase56.siTwo_mem

theorem aC63_25_mem : siMem aC63_25 (63 / 25 : ℝ) := by
  have h := siMem_packQR56 ⟨63, 24⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 by norm_num [V2Sound.qrToQ]] at h

theorem aCHalf_mem : siMem aCHalf (1 / 2 : ℝ) := by
  have h := siMem_packQR56 ⟨1, 1⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 by norm_num [V2Sound.qrToQ]] at h

theorem aC63_50_mem : siMem aC63_50 (63 / 50 : ℝ) := by
  have h := siMem_packQR56 ⟨63, 49⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨63, 49⟩ : ℝ) = 63 / 50 by norm_num [V2Sound.qrToQ]] at h

theorem aCBump_mem : siMem aCBump (125000 / 106929 : ℝ) := by
  have h := siMem_packQR56 ⟨125000, 106928⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨125000, 106928⟩ : ℝ) = 125000 / 106929 by norm_num [V2Sound.qrToQ]] at h

theorem aC2hP_mem : siMem aC2hP (6627 / 2500 : ℝ) := by
  have h := siMem_packQR56 ⟨6627, 2499⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨6627, 2499⟩ : ℝ) = 6627 / 2500 by norm_num [V2Sound.qrToQ]] at h

theorem aC2hMHi_mem : siMem aC2hMHi (15397 / 6250 : ℝ) := by
  have h := siMem_packQR56 ⟨15397, 6249⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨15397, 6249⟩ : ℝ) = 15397 / 6250 by norm_num [V2Sound.qrToQ]] at h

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
  have hq : (OxCompact.qrToQ q : ℝ) = (V2Sound.qrToQ q : ℝ) := rfl
  rw [hq]; exact AnalyticBase56.siMem_packQR56K q
/-- Reuse the shared analytic operation `AnalyticBase56.siAtanValue56K_eq` in the certificate
checker. -/
abbrev siAtanValue56K_eq_pub := @AnalyticBase56.siAtanValue56K_eq
/-- Reuse the shared analytic operation `AnalyticBase56.siAtanFirst56K_eq` in the certificate
checker. -/
abbrev siAtanFirst56K_eq_pub := @AnalyticBase56.siAtanFirst56K_eq
/-- Reuse the shared analytic operation `AnalyticBase56.siCapTight56K_eq` in the certificate
checker. -/
abbrev siCapTight56K_eq_pub := @AnalyticBase56.siCapTight56K_eq
theorem ziAbsA_eq (a : SI) : ziAbsA a = siAbs a := AnalyticBase56.ziAbs_eq a
/-- Reuse the shared analytic operation `AnalyticBase56.ziInf_eq` in the certificate checker. -/
abbrev ziInfA_eq := @AnalyticBase56.ziInf_eq
/-- Reuse the shared analytic operation `AnalyticBase56.siMem_ziInf` in the certificate checker. -/
abbrev siMem_ziInfA := @AnalyticBase56.siMem_ziInf
/-- Reuse the shared analytic operation `AnalyticBase56.ztMul_ge` in the certificate checker. -/
abbrev ztMulA_ge := @AnalyticBase56.ztMul_ge
/-- Reuse the shared analytic operation `AnalyticBase56.shiftRight1_add1_ge` in the certificate
checker. -/
abbrev shiftRight1_add1_ge := @AnalyticBase56.shiftRight1_add1_ge
/-- Reuse the shared analytic operation `AnalyticBase56.ztSum6_bound` in the certificate
checker. -/
abbrev ztSum6_bound := @AnalyticBase56.ztSum6_bound
/-- Reuse the shared analytic operation `AnalyticBase56.aCalcVBPB_mem` in the certificate
checker. -/
abbrev aCalcVBPB_mem := @AnalyticBase56.aCalcVBPB_mem

/-! ## 3. Core `AJ` Combinator Soundness (forwarded from `AnalyticBase56.SoundBase`) -/

/-- Reuse the shared analytic operation `AnalyticBase56.aNeg_encl` in the certificate checker. -/
abbrev aNeg_encl := @AnalyticBase56.aNeg_encl
/-- Reuse the shared analytic operation `AnalyticBase56.aAdd_encl` in the certificate checker. -/
abbrev aAdd_encl := @AnalyticBase56.aAdd_encl
/-- Reuse the shared analytic operation `AnalyticBase56.aSub_encl` in the certificate checker. -/
abbrev aSub_encl := @AnalyticBase56.aSub_encl
/-- Reuse the shared analytic operation `AnalyticBase56.aMulK_encl` in the certificate checker. -/
abbrev aMulK_encl := @AnalyticBase56.aMulK_encl
/-- Reuse the shared analytic operation `AnalyticBase56.aDbl_encl` in the certificate checker. -/
abbrev aDbl_encl := @AnalyticBase56.aDbl_encl

theorem aMulWith_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B)
    {VA VB : SI} {PA PB : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hPB : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PB i) (partial1 i g x)) :
    AEncl b (fun x => f x * g x) (aMulWith A B VA PA VB PB) :=
  AnalyticBase56.aMulWith_encl hA hB hVA (fun i x hx => hPA x hx i) hVB (fun i x hx => hPB x hx i)

theorem aUnary_encl {b : CBox6} (u : ℝ → ℝ) {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {PA : FG} {uV uFv uFb uSb : SI}
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (huC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (f x))
    (huV : siMem uV (u (f (boxMidV2 b))))
    (huFv : siMem uFv (deriv u (f (boxMidV2 b))))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (f x)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (f x))) :
    AEncl b (fun x => u (f x)) (aUnary A PA uV uFv uFb uSb) :=
  AnalyticBase56.aUnary_encl hA (fun i x hx => hPA x hx i) huC2 huV huFv huFb huSb

/-- Reuse the shared analytic operation `AnalyticBase56.aInvPos_encl` in the certificate
checker. -/
abbrev aInvPos_encl := @AnalyticBase56.aInvPos_encl
/-- Reuse the shared analytic operation `AnalyticBase56.aSqrt_encl` in the certificate checker. -/
abbrev aSqrt_encl := @AnalyticBase56.aSqrt_encl
/-- Reuse the shared analytic operation `AnalyticBase56.aAtan_encl` in the certificate checker. -/
abbrev aAtan_encl := @AnalyticBase56.aAtan_encl

/-! ## 4. Analytic `dx_0..dx_5` and `Delta` Soundness -/

private theorem deriv_inv_a {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ => s⁻¹) t = -(t⁻¹ * t⁻¹) := by
  rw [(hasDerivAt_inv ht).deriv]; field_simp [ht]

private theorem deriv2_inv_a {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (fun s : ℝ => s⁻¹)) t = (t⁻¹ * t⁻¹ * t⁻¹) + (t⁻¹ * t⁻¹ * t⁻¹) := by
  have hev : deriv (fun s : ℝ => s⁻¹) =ᶠ[𝓝 t] fun s : ℝ => -(s ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs; exact (hasDerivAt_inv hs).deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) _ t := (h1.inv (pow_ne_zero 2 ht)).neg
  rw [h2.deriv]; field_simp [ht]; ring

/-- Reuse the shared analytic operation `AnalyticBase56.partial1_eq_of_hd` in the certificate
checker. -/
abbrev partial1_eq_of_hd := @AnalyticBase56.partial1_eq_of_hd
/-- Reuse the shared analytic operation `AnalyticBase56.contDiff_coord6` in the certificate
checker. -/
abbrev contDiff_coord6 := @AnalyticBase56.contDiff_coord6
/-- Reuse the shared analytic operation `AnalyticBase56.contDiff_sq6` in the certificate
checker. -/
abbrev contDiff_sq6 := @AnalyticBase56.contDiff_sq6
/-- Reuse the shared analytic operation `AnalyticBase56.contDiff_dXPartY` in the certificate
checker. -/
abbrev contDiff_dXPartY := @AnalyticBase56.contDiff_dXPartY
/-- Reuse the shared analytic operation `AnalyticBase56.contDiff_deltaXY` in the certificate
checker. -/
abbrev contDiff_deltaXY := @AnalyticBase56.contDiff_deltaXY
/-- Reuse the shared analytic operation `AnalyticBase56.hd_upd_sq` in the certificate checker. -/
abbrev hd_upd_sq := @AnalyticBase56.hd_upd_sq
/-- Reuse the shared analytic operation `AnalyticBase56.hd_upd_y` in the certificate checker. -/
abbrev hd_upd_y := @AnalyticBase56.hd_upd_y

private theorem val3_a : (3 : Fin 6).val = 3 := rfl
private theorem val4_a : (4 : Fin 6).val = 4 := rfl
private theorem val5_a : (5 : Fin 6).val = 5 := rfl
private theorem fin6_a (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i
  <;> simp

theorem partial1_2y_lin (i : Fin 6) (c0 c1 c2 c3 c4 c5 : ℝ) (x : Fin 6 → ℝ) (j : Fin 6) :
    partial1 j (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2) + c3*(y 3*y 3) +
      c4*(y 4*y 4) + c5*(y 5*y 5))) x =
      (if j = i then (c0*(x 0*x 0) + c1*(x 1*x 1) + c2*(x 2*x 2) + c3*(x 3*x 3) + c4*(x 4*x 4) +
        c5*(x 5*x 5)) +
                     (c0*(x 0*x 0) + c1*(x 1*x 1) + c2*(x 2*x 2) + c3*(x 3*x 3) + c4*(x 4*x 4) +
                       c5*(x 5*x 5)) else 0) +
      ((x i * x j) + (x i * x j) + ((x i * x j) + (x i * x j))) *
        (match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) := by
  have hC1 : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y
    2*y 2) + c3*(y 3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) x := by
    have := contDiff_coord6; have := contDiff_sq6; fun_prop
  apply partial1_eq_of_hd hC1 j
  have hL := ((((((hd_upd_sq x j 0).const_mul c0).add ((hd_upd_sq x j 1).const_mul c1)).add
    ((hd_upd_sq x j 2).const_mul c2)).add ((hd_upd_sq x j 3).const_mul c3)).add
    ((hd_upd_sq x j 4).const_mul c4)).add ((hd_upd_sq x j 5).const_mul c5)
  have hY := (hd_upd_y x j i).add (hd_upd_y x j i)
  refine (hY.mul hL).congr_deriv ?_
  by_cases hji : j = i
  · subst hji
    rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Pi.add_apply, Function.update_self,
        Function.update_eq_self, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, mul_zero,
        add_zero, zero_add] <;> ring
  · have hne : i ≠ j := Ne.symm hji
    rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Pi.add_apply, Function.update_self,
        Function.update_eq_self, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, mul_zero, zero_mul,
        add_zero, zero_add, hji, hne] <;> ring

private theorem mkDxV_mem {x1 x2 x3 x4 x5 x6 S : SI} {r1 r2 r3 r4 r5 r6 rS : ℝ}
    (h1 : siMem x1 r1) (h2 : siMem x2 r2) (h3 : siMem x3 r3)
    (h4 : siMem x4 r4) (h5 : siMem x5 r5) (h6 : siMem x6 r6) (hS : siMem S rS) :
    siMem (mkDxV x1 x2 x3 x4 x5 x6 S)
      ((r5 - r3) * (r2 - r6) + r1 * (rS - (r1 + r1) - ((r4 + r4) + r4))) := by
  unfold mkDxV
  exact siMem_addK (siMem_mul56K (siMem_subK h5 h3) (siMem_subK h2 h6))
    (siMem_mul56K h1 (siMem_subK (siMem_subK hS (siMem_dblK h1)) (siMem_addK (siMem_dblK h4) h4)))


theorem aEncl_of_lower {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hd : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x)
    (hv_m : siMem A.v (f (boxMidV2 b)))
    (hg0 : siMem A.g.g0 (partial1 0 f (boxMidV2 b)))
    (hg1 : siMem A.g.g1 (partial1 1 f (boxMidV2 b)))
    (hg2 : siMem A.g.g2 (partial1 2 f (boxMidV2 b)))
    (hg3 : siMem A.g.g3 (partial1 3 f (boxMidV2 b)))
    (hg4 : siMem A.g.g4 (partial1 4 f (boxMidV2 b)))
    (hg5 : siMem A.g.g5 (partial1 5 f (boxMidV2 b)))
    (he00 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h00 (partial2 0 0 f ξ))
    (he10 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h10 (partial2 0 1 f ξ))
    (he11 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h11 (partial2 1 1 f ξ))
    (he20 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h20 (partial2 0 2 f ξ))
    (he21 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h21 (partial2 1 2 f ξ))
    (he22 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h22 (partial2 2 2 f ξ))
    (he30 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h30 (partial2 0 3 f ξ))
    (he31 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h31 (partial2 1 3 f ξ))
    (he32 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h32 (partial2 2 3 f ξ))
    (he33 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h33 (partial2 3 3 f ξ))
    (he40 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h40 (partial2 0 4 f ξ))
    (he41 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h41 (partial2 1 4 f ξ))
    (he42 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h42 (partial2 2 4 f ξ))
    (he43 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h43 (partial2 3 4 f ξ))
    (he44 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h44 (partial2 4 4 f ξ))
    (he50 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h50 (partial2 0 5 f ξ))
    (he51 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h51 (partial2 1 5 f ξ))
    (he52 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h52 (partial2 2 5 f ξ))
    (he53 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h53 (partial2 3 5 f ξ))
    (he54 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h54 (partial2 4 5 f ξ))
    (he55 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h55 (partial2 5 5 f ξ)) :
    AEncl b f A where
  valid := hv
  diff2 := hd
  v_mem := hv_m
  g_mem := fun i => by
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
  e_mem := fun i j ξ hξ => by
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact he00 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 1 0]; exact he10 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 2 0]; exact he20 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 0]; exact he30 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 0]; exact he40 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 0]; exact he50 ξ hξ
    · exact he10 ξ hξ
    · exact he11 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 2 1]; exact he21 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 1]; exact he31 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 1]; exact he41 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 1]; exact he51 ξ hξ
    · exact he20 ξ hξ
    · exact he21 ξ hξ
    · exact he22 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 2]; exact he32 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 2]; exact he42 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 2]; exact he52 ξ hξ
    · exact he30 ξ hξ
    · exact he31 ξ hξ
    · exact he32 ξ hξ
    · exact he33 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 3]; exact he43 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 3]; exact he53 ξ hξ
    · exact he40 ξ hξ
    · exact he41 ξ hξ
    · exact he42 ξ hξ
    · exact he43 ξ hξ
    · exact he44 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 4]; exact he54 ξ hξ
    · exact he50 ξ hξ
    · exact he51 ξ hξ
    · exact he52 ξ hξ
    · exact he53 ξ hξ
    · exact he54 ξ hξ
    · exact he55 ξ hξ

private theorem siMem_cast_a {I : SI} {a b : ℝ} (ha : siMem I a) (heq : a = b) : siMem I b :=
  heq ▸ ha

private theorem p2_lin_off_0 {i j : Fin 6} (hne : j ≠ i) {c0 c1 c2 c3 c4 c5 : ℝ} (ξ : Fin 6 → ℝ)
    (hcj : (match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) = 0) :
    siMem .zero (partial1 j (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2) +
      c3*(y 3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) ξ) := by
  rw [partial1_2y_lin, ite_eq_right hne, hcj, mul_zero, zero_add]; exact siMem_zero

private theorem p2_lin_off_1 {i j : Fin 6} (hne : j ≠ i) {c0 c1 c2 c3 c4 c5 : ℝ} {I : SI} (ξ : Fin 6
  → ℝ)
    (hcj : (match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) = 1)
    (hY : siMem I ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    siMem I (partial1 j (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2) + c3*(y
      3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) ξ) := by
  rw [partial1_2y_lin, ite_eq_right hne, hcj, mul_one, zero_add]; exact hY

private theorem p2_lin_off_m1 {i j : Fin 6} (hne : j ≠ i) {c0 c1 c2 c3 c4 c5 : ℝ} {I : SI} (ξ : Fin
  6 → ℝ)
    (hcj : (match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) = -1)
    (hY : siMem I ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    siMem (siNegK I) (partial1 j (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2)
      + c3*(y 3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) ξ) := by
  rw [partial1_2y_lin, ite_eq_right hne, hcj, zero_add, mul_neg_one]; exact siMem_negK hY

private theorem p2_lin_off_m2 {i j : Fin 6} (hne : j ≠ i) {c0 c1 c2 c3 c4 c5 : ℝ} {I : SI} (ξ : Fin
  6 → ℝ)
    (hcj : (match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) = -2)
    (hY : siMem I ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    siMem (siNegK (siDblK I)) (partial1 j (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) +
      c2*(y 2*y 2) + c3*(y 3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) ξ) := by
  rw [partial1_2y_lin, ite_eq_right hne, hcj, zero_add]
  exact siMem_cast_a (siMem_negK (siMem_dblK hY)) (by ring)

private theorem p2_lin_diag_0 {i : Fin 6} {c0 c1 c2 c3 c4 c5 : ℝ} {I : SI} (ξ : Fin 6 → ℝ)
    (hci : (match i.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) = 0)
    (hD : siMem I (c0 * (ξ 0 * ξ 0) + c1 * (ξ 1 * ξ 1) + c2 * (ξ 2 * ξ 2) +
      c3 * (ξ 3 * ξ 3) + c4 * (ξ 4 * ξ 4) + c5 * (ξ 5 * ξ 5))) :
    siMem (siDblK I) (partial1 i (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2)
      + c3*(y 3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) ξ) := by
  rw [partial1_2y_lin, ite_eq_left rfl, hci, mul_zero, add_zero]; exact siMem_dblK hD

private theorem p2_lin_diag_m2 {i : Fin 6} {c0 c1 c2 c3 c4 c5 : ℝ} {I X : SI} (ξ : Fin 6 → ℝ)
    (hci : (match i.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) = -2)
    (hD : siMem I (c0 * (ξ 0 * ξ 0) + c1 * (ξ 1 * ξ 1) + c2 * (ξ 2 * ξ 2) +
      c3 * (ξ 3 * ξ 3) + c4 * (ξ 4 * ξ 4) + c5 * (ξ 5 * ξ 5)))
    (hX : siMem X (ξ i * ξ i)) :
    siMem (siSubK (siDblK I) (siDblK (siDblK (siDblK X))))
      (partial1 i (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2) + c3*(y 3*y 3)
        + c4*(y 4*y 4) + c5*(y 5*y 5))) ξ) := by
  rw [partial1_2y_lin, ite_eq_left rfl, hci]
  exact siMem_cast_a (siMem_subK (siMem_dblK hD) (siMem_dblK (siMem_dblK (siMem_dblK hX)))) (by
    ring)

private theorem p1_2y_mem {yI dI : SI} {y d : ℝ}
    (hy : siMem yI y) (hd : siMem dI d) :
    siMem (siDblK (siMul56K yI dI)) ((y + y) * d) :=
  siMem_cast_a (siMem_dblK (siMem_mul56K hy hd)) (by ring)

private theorem p1_2y_mem_eq {yI dI : SI} {y d d' : ℝ}
    (hy : siMem yI y) (hd : siMem dI d) (heq : d = d') :
    siMem (siDblK (siMul56K yI dI)) ((y + y) * d') :=
  heq ▸ p1_2y_mem hy hd

private theorem dx_sum_term_p1 {i : Fin 6} {c0 c1 c2 c3 c4 c5 : ℝ} (f : (Fin 6 → ℝ) → ℝ)
    (hfp1 : ∀ y, partial1 i f y = (y i + y i) * (c0 * (y 0 * y 0) + c1 * (y 1 * y 1) +
      c2 * (y 2 * y 2) + c3 * (y 3 * y 3) + c4 * (y 4 * y 4) + c5 * (y 5 * y 5)))
    (j : Fin 6) (ξ : Fin 6 → ℝ) :
    partial2 j i f ξ = partial1 j (fun y => (y i + y i) * (c0 * (y 0 * y 0) +
      c1 * (y 1 * y 1) + c2 * (y 2 * y 2) + c3 * (y 3 * y 3) + c4 * (y 4 * y 4) +
      c5 * (y 5 * y 5))) ξ := by
  unfold partial2
  rw [show (fun y => partial1 i f y) = _ from funext hfp1]
  rfl

theorem dXPartY_0_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 0) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (-2 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 1 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 2 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (-2 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-2 : ℝ)*(x 3*x 3) + (1 :
    ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 4 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 5 => (0 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 0 = fun y => ((y 5*y 5 - y 4*y 4) * (y 2*y 2 - y 1*y 1) + (y 3*y 3) * ((y 0*y
    0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 3*y 3) - 3*(y 0*y 0))) := by
    funext y; rw [← dXPartY_eq_dX4_0]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 0).contDiffAt.of_le (by
    norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i
    3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 5).sub (hd_upd_sq x i 4)).mul ((hd_upd_sq x i 2).sub (hd_upd_sq x i
    1))).add ((hd_upd_sq x i 3).mul ((hS.sub ((hd_upd_sq x i 3).const_mul 2)).sub ((hd_upd_sq x i
    0).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Pi.add_apply, Pi.sub_apply,
    Function.update_self, Function.update_eq_self, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]; ring)

theorem mkDx0A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2
      | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2
      | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2
      | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 *
      boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 *
      boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 0) (mkDx0A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21
      y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  unfold mkDx0A; dsimp only
  exact aEncl_of_lower hv (fun x _ => (contDiff_dXPartY 0).contDiffAt)
    (siMem_cast_a (mkDxV_mem (hx 3) (hx 2) (hx 4) (hx 0) (hx 5) (hx 1) hS)
      (by
        rw [← dXPartY_eq_dX4_0]
        unfold deltaX4
        ring))
    (by
      rw [dXPartY_0_p1]
      exact p1_2y_mem_eq (hy 0) (siMem_negK (siMem_dblK (hx 3)))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (-2 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_0_p1]
      exact p1_2y_mem_eq (hy 1) (siMem_subK (siMem_addK (hx 3) (hx 4)) (hx 5))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (-1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_0_p1]
      exact p1_2y_mem_eq (hy 2) (siMem_subK (siMem_addK (hx 3) (hx 5)) (hx 4))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (-1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_0_p1]
      exact p1_2y_mem_eq (hy 3) (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hx 1) (hx 2)) (hx
        4)) (hx 5)) (siMem_addK (siMem_dblK (hx 0)) (siMem_dblK (hx 3))))
        (by
          change _ = (-2 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (-2 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_0_p1]
      exact p1_2y_mem_eq (hy 4) (siMem_subK (siMem_addK (hx 1) (hx 3)) (hx 2))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (-1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_0_p1]
      exact p1_2y_mem_eq (hy 5) (siMem_subK (siMem_addK (hx 2) (hx 3)) (hx 1))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (-1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 0)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_negK (siMem_dblK (hX ξ hξ 3))) (by ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 1)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 1)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 3) (hX ξ hξ 4)) (hX ξ hξ 5)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 2)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 2)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 2)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 3) (hX ξ hξ 5)) (hX ξ hξ 4)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 3)]
      exact p2_lin_off_m2
        (by decide) ξ rfl (hY ξ hξ 3 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 2 (by decide)))
    (fun ξ hξ => by rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 3)]; exact
      p2_lin_diag_m2 ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 1)
      (hX ξ hξ 2)) (hX ξ hξ 4)) (hX ξ hξ 5)) (siMem_addK (siMem_dblK (hX ξ hξ 0)) (siMem_dblK (hX ξ
      hξ 3)))) (by ring)) (hX ξ hξ 3))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 4)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 4 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 3 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 4)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1) (hX ξ hξ 3)) (hX ξ hξ 2)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 5)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 5 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 3 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 0) (fun y => dXPartY_0_p1 y 5)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 2) (hX ξ hξ 3)) (hX ξ hξ 1)) (by
          ring)))

theorem dXPartY_1_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 1) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 1 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (-2 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 2 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 4 => (1 : ℝ)*(x 0*x 0) + (-2 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-2 :
    ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 5 => (-1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 1 = fun y => ((y 3*y 3 - y 5*y 5) * (y 0*y 0 - y 2*y 2) + (y 4*y 4) * ((y 0*y
    0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 4*y 4) - 3*(y 1*y 1))) := by
    funext y; rw [← dXPartY_eq_dX4_1]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 1).contDiffAt.of_le (by
    norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i
    3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 3).sub (hd_upd_sq x i 5)).mul ((hd_upd_sq x i 0).sub (hd_upd_sq x i
    2))).add ((hd_upd_sq x i 4).mul ((hS.sub ((hd_upd_sq x i 4).const_mul 2)).sub ((hd_upd_sq x i
    1).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Pi.add_apply, Pi.sub_apply,
    Function.update_self, Function.update_eq_self, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]; ring)

theorem mkDx1A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2
      | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2
      | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2
      | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 *
      boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 *
      boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 1) (mkDx1A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21
      y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  unfold mkDx1A; dsimp only
  exact aEncl_of_lower hv (fun x _ => (contDiff_dXPartY 1).contDiffAt)
    (siMem_cast_a (mkDxV_mem (hx 4) (hx 0) (hx 5) (hx 1) (hx 3) (hx 2) hS)
      (by
        rw [← dXPartY_eq_dX4_1]
        unfold deltaX4
        ring))
    (by
      rw [dXPartY_1_p1]
      exact p1_2y_mem_eq (hy 0) (siMem_subK (siMem_addK (hx 3) (hx 4)) (hx 5))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (-1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_1_p1]
      exact p1_2y_mem_eq (hy 1) (siMem_negK (siMem_dblK (hx 4)))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (-2 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_1_p1]
      exact p1_2y_mem_eq (hy 2) (siMem_subK (siMem_addK (hx 4) (hx 5)) (hx 3))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (-1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_1_p1]
      exact p1_2y_mem_eq (hy 3) (siMem_subK (siMem_addK (hx 0) (hx 4)) (hx 2))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (-1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_1_p1]
      exact p1_2y_mem_eq (hy 4) (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hx 0) (hx 2)) (hx
        3)) (hx 5)) (siMem_addK (siMem_dblK (hx 1)) (siMem_dblK (hx 4))))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (-2 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (-2 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_1_p1]
      exact p1_2y_mem_eq (hy 5) (siMem_subK (siMem_addK (hx 2) (hx 4)) (hx 0))
        (by
          change _ = (-1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 0)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 3) (hX ξ hξ 4)) (hX ξ hξ 5)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 1)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 1)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_negK (siMem_dblK (hX ξ hξ 4))) (by ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 2)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 2)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 2)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 4) (hX ξ hξ 5)) (hX ξ hξ 3)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 3)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 3)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 3 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 3)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 4)) (hX ξ hξ 2)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 4)]
      exact p2_lin_off_m2
        (by decide) ξ rfl (hY ξ hξ 4 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 3 (by decide)))
    (fun ξ hξ => by rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 4)]; exact
      p2_lin_diag_m2 ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 2)) (hX ξ hξ 3)) (hX ξ hξ 5)) (siMem_addK (siMem_dblK (hX ξ hξ 1)) (siMem_dblK (hX ξ
      hξ 4)))) (by ring)) (hX ξ hξ 4))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 5)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 5 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 4 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 1) (fun y => dXPartY_1_p1 y 5)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 2) (hX ξ hξ 4)) (hX ξ hξ 0)) (by
          ring)))

theorem dXPartY_2_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 2) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 1 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 2 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (-2 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 4 => (-1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 5 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-2 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (-2 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 2 = fun y => ((y 3*y 3 - y 4*y 4) * (y 0*y 0 - y 1*y 1) + (y 5*y 5) * ((y 0*y
    0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 5*y 5) - 3*(y 2*y 2))) := by
    funext y; rw [← dXPartY_eq_dX4_2]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 2).contDiffAt.of_le (by
    norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i
    3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 3).sub (hd_upd_sq x i 4)).mul ((hd_upd_sq x i 0).sub (hd_upd_sq x i
    1))).add ((hd_upd_sq x i 5).mul ((hS.sub ((hd_upd_sq x i 5).const_mul 2)).sub ((hd_upd_sq x i
    2).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Pi.add_apply, Pi.sub_apply,
    Function.update_self, Function.update_eq_self, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]; ring)

theorem mkDx2A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2
      | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2
      | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2
      | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 *
      boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 *
      boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 2) (mkDx2A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21
      y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  unfold mkDx2A; dsimp only
  exact aEncl_of_lower hv (fun x _ => (contDiff_dXPartY 2).contDiffAt)
    (siMem_cast_a (mkDxV_mem (hx 5) (hx 0) (hx 4) (hx 2) (hx 3) (hx 1) hS)
      (by
        rw [← dXPartY_eq_dX4_2]
        unfold deltaX4
        ring))
    (by
      rw [dXPartY_2_p1]
      exact p1_2y_mem_eq (hy 0) (siMem_subK (siMem_addK (hx 3) (hx 5)) (hx 4))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (-1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_2_p1]
      exact p1_2y_mem_eq (hy 1) (siMem_subK (siMem_addK (hx 4) (hx 5)) (hx 3))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (-1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_2_p1]
      exact p1_2y_mem_eq (hy 2) (siMem_negK (siMem_dblK (hx 5)))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (-2 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_2_p1]
      exact p1_2y_mem_eq (hy 3) (siMem_subK (siMem_addK (hx 0) (hx 5)) (hx 1))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (-1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_2_p1]
      exact p1_2y_mem_eq (hy 4) (siMem_subK (siMem_addK (hx 1) (hx 5)) (hx 0))
        (by
          change _ = (-1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_2_p1]
      exact p1_2y_mem_eq (hy 5) (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hx 0) (hx 1)) (hx
        3)) (hx 4)) (siMem_addK (siMem_dblK (hx 2)) (siMem_dblK (hx 5))))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (-2 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (-2 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 0)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 3) (hX ξ hξ 5)) (hX ξ hξ 4)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 1)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 1)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 4) (hX ξ hξ 5)) (hX ξ hξ 3)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 2)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 2)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 2)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_negK (siMem_dblK (hX ξ hξ 5))) (by ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 3)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 3 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 3)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 3)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 5)) (hX ξ hξ 1)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 4)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 4 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 4)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1) (hX ξ hξ 5)) (hX ξ hξ 0)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 5)]
      exact p2_lin_off_m2
        (by decide) ξ rfl (hY ξ hξ 5 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 3 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 4 (by decide)))
    (fun ξ hξ => by rw [dx_sum_term_p1 (dXPartY 2) (fun y => dXPartY_2_p1 y 5)]; exact
      p2_lin_diag_m2 ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 1)) (hX ξ hξ 3)) (hX ξ hξ 4)) (siMem_addK (siMem_dblK (hX ξ hξ 2)) (siMem_dblK (hX ξ
      hξ 5)))) (by ring)) (hX ξ hξ 5))

theorem dXPartY_3_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 3) x = (x i + x i) * (match i.val with
  | 0 => (-2 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-2 : ℝ)*(x 3*x 3) + (1 :
    ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 1 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 2 => (1 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (-2 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 4 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 5 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 3 = fun y => ((y 4*y 4 - y 2*y 2) * (y 1*y 1 - y 5*y 5) + (y 0*y 0) * ((y 0*y
    0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 0*y 0) - 3*(y 3*y 3))) := by
    funext y; rw [← dXPartY_eq_dX4_3]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 3).contDiffAt.of_le (by
    norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i
    3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 4).sub (hd_upd_sq x i 2)).mul ((hd_upd_sq x i 1).sub (hd_upd_sq x i
    5))).add ((hd_upd_sq x i 0).mul ((hS.sub ((hd_upd_sq x i 0).const_mul 2)).sub ((hd_upd_sq x i
    3).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Pi.add_apply, Pi.sub_apply,
    Function.update_self, Function.update_eq_self, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]; ring)

theorem mkDx3A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2
      | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2
      | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2
      | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 *
      boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 *
      boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 3) (mkDx3A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21
      y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  unfold mkDx3A; dsimp only
  exact aEncl_of_lower hv (fun x _ => (contDiff_dXPartY 3).contDiffAt)
    (siMem_cast_a (mkDxV_mem (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) hS)
      (by
        rw [← dXPartY_eq_dX4_3]
        unfold deltaX4
        ring))
    (by
      rw [dXPartY_3_p1]
      exact p1_2y_mem_eq (hy 0) (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hx 1) (hx 2)) (hx
        4)) (hx 5)) (siMem_addK (siMem_dblK (hx 0)) (siMem_dblK (hx 3))))
        (by
          change _ = (-2 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (-2 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_3_p1]
      exact p1_2y_mem_eq (hy 1) (siMem_subK (siMem_addK (hx 0) (hx 4)) (hx 2))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (-1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_3_p1]
      exact p1_2y_mem_eq (hy 2) (siMem_subK (siMem_addK (hx 0) (hx 5)) (hx 1))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (-1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_3_p1]
      exact p1_2y_mem_eq (hy 3) (siMem_negK (siMem_dblK (hx 0)))
        (by
          change _ = (-2 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_3_p1]
      exact p1_2y_mem_eq (hy 4) (siMem_subK (siMem_addK (hx 0) (hx 1)) (hx 5))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (-1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_3_p1]
      exact p1_2y_mem_eq (hy 5) (siMem_subK (siMem_addK (hx 0) (hx 2)) (hx 4))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (-1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (fun ξ hξ => by rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 0)]; exact
      p2_lin_diag_m2 ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 1)
      (hX ξ hξ 2)) (hX ξ hξ 4)) (hX ξ hξ 5)) (siMem_addK (siMem_dblK (hX ξ hξ 0)) (siMem_dblK (hX ξ
      hξ 3)))) (by ring)) (hX ξ hξ 0))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 1)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 1 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 1)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 4)) (hX ξ hξ 2)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 2)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 2 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 2)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 2 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 2)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 5)) (hX ξ hξ 1)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 3)]
      exact p2_lin_off_m2
        (by decide) ξ rfl (hY ξ hξ 3 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 3)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 3)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 3)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_negK (siMem_dblK (hX ξ hξ 0))) (by ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 4)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 1)) (hX ξ hξ 5)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 5)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 5 4 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 3) (fun y => dXPartY_3_p1 y 5)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 2)) (hX ξ hξ 4)) (by
          ring)))

theorem dXPartY_4_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 4) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 1 => (1 : ℝ)*(x 0*x 0) + (-2 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-2 :
    ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 2 => (-1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 4 => (0 : ℝ)*(x 0*x 0) + (-2 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 5 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 4 = fun y => ((y 5*y 5 - y 0*y 0) * (y 2*y 2 - y 3*y 3) + (y 1*y 1) * ((y 0*y
    0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 1*y 1) - 3*(y 4*y 4))) := by
    funext y; rw [← dXPartY_eq_dX4_4]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 4).contDiffAt.of_le (by
    norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i
    3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 5).sub (hd_upd_sq x i 0)).mul ((hd_upd_sq x i 2).sub (hd_upd_sq x i
    3))).add ((hd_upd_sq x i 1).mul ((hS.sub ((hd_upd_sq x i 1).const_mul 2)).sub ((hd_upd_sq x i
    4).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Pi.add_apply, Pi.sub_apply,
    Function.update_self, Function.update_eq_self, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]; ring)

theorem mkDx4A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2
      | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2
      | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2
      | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 *
      boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 *
      boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 4) (mkDx4A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21
      y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  unfold mkDx4A; dsimp only
  exact aEncl_of_lower hv (fun x _ => (contDiff_dXPartY 4).contDiffAt)
    (siMem_cast_a (mkDxV_mem (hx 1) (hx 2) (hx 0) (hx 4) (hx 5) (hx 3) hS)
      (by
        rw [← dXPartY_eq_dX4_4]
        unfold deltaX4
        ring))
    (by
      rw [dXPartY_4_p1]
      exact p1_2y_mem_eq (hy 0) (siMem_subK (siMem_addK (hx 1) (hx 3)) (hx 2))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (-1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_4_p1]
      exact p1_2y_mem_eq (hy 1) (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hx 0) (hx 2)) (hx
        3)) (hx 5)) (siMem_addK (siMem_dblK (hx 1)) (siMem_dblK (hx 4))))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (-2 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (-2 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_4_p1]
      exact p1_2y_mem_eq (hy 2) (siMem_subK (siMem_addK (hx 1) (hx 5)) (hx 0))
        (by
          change _ = (-1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_4_p1]
      exact p1_2y_mem_eq (hy 3) (siMem_subK (siMem_addK (hx 0) (hx 1)) (hx 5))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (-1 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_4_p1]
      exact p1_2y_mem_eq (hy 4) (siMem_negK (siMem_dblK (hx 1)))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (-2 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (0 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_4_p1]
      exact p1_2y_mem_eq (hy 5) (siMem_subK (siMem_addK (hx 1) (hx 2)) (hx 3))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (-1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 0)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1) (hX ξ hξ 3)) (hX ξ hξ 2)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 1)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 1 0 (by decide)))
    (fun ξ hξ => by rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 1)]; exact
      p2_lin_diag_m2 ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 2)) (hX ξ hξ 3)) (hX ξ hξ 5)) (siMem_addK (siMem_dblK (hX ξ hξ 1)) (siMem_dblK (hX ξ
      hξ 4)))) (by ring)) (hX ξ hξ 1))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 2)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 2 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 2)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 2 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 2)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1) (hX ξ hξ 5)) (hX ξ hξ 0)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 3)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 3)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 1)) (hX ξ hξ 5)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 4)]
      exact p2_lin_off_m2
        (by decide) ξ rfl (hY ξ hξ 4 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 4)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_negK (siMem_dblK (hX ξ hξ 1))) (by ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 5)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 5 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 5)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 5 3 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 4) (fun y => dXPartY_4_p1 y 5)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1) (hX ξ hξ 2)) (hX ξ hξ 3)) (by
          ring)))

theorem dXPartY_5_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 5) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 1 => (-1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 2 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-2 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x
    4*x 4) + (-2 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 4 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 5 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (-2 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x
    4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 5 = fun y => ((y 3*y 3 - y 1*y 1) * (y 0*y 0 - y 4*y 4) + (y 2*y 2) * ((y 0*y
    0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 2*y 2) - 3*(y 5*y 5))) := by
    funext y; rw [← dXPartY_eq_dX4_5]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 5).contDiffAt.of_le (by
    norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i
    3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 3).sub (hd_upd_sq x i 1)).mul ((hd_upd_sq x i 0).sub (hd_upd_sq x i
    4))).add ((hd_upd_sq x i 2).mul ((hS.sub ((hd_upd_sq x i 2).const_mul 2)).sub ((hd_upd_sq x i
    5).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Pi.add_apply, Pi.sub_apply,
    Function.update_self, Function.update_eq_self, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]; ring)

theorem mkDx5A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2
      | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2
      | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2
      | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 *
      boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 *
      boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 5) (mkDx5A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21
      y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  unfold mkDx5A; dsimp only
  exact aEncl_of_lower hv (fun x _ => (contDiff_dXPartY 5).contDiffAt)
    (siMem_cast_a (mkDxV_mem (hx 2) (hx 0) (hx 1) (hx 5) (hx 3) (hx 4) hS)
      (by
        rw [← dXPartY_eq_dX4_5]
        unfold deltaX4
        ring))
    (by
      rw [dXPartY_5_p1]
      exact p1_2y_mem_eq (hy 0) (siMem_subK (siMem_addK (hx 2) (hx 3)) (hx 1))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (-1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_5_p1]
      exact p1_2y_mem_eq (hy 1) (siMem_subK (siMem_addK (hx 2) (hx 4)) (hx 0))
        (by
          change _ = (-1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_5_p1]
      exact p1_2y_mem_eq (hy 2) (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hx 0) (hx 1)) (hx
        3)) (hx 4)) (siMem_addK (siMem_dblK (hx 2)) (siMem_dblK (hx 5))))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (-2 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (-2 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_5_p1]
      exact p1_2y_mem_eq (hy 3) (siMem_subK (siMem_addK (hx 0) (hx 2)) (hx 4))
        (by
          change _ = (1 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (-1 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b
            5)
          ring))
    (by
      rw [dXPartY_5_p1]
      exact p1_2y_mem_eq (hy 4) (siMem_subK (siMem_addK (hx 1) (hx 2)) (hx 3))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (1 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (1 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (-1 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (by
      rw [dXPartY_5_p1]
      exact p1_2y_mem_eq (hy 5) (siMem_negK (siMem_dblK (hx 2)))
        (by
          change _ = (0 : ℝ) * (boxMidV2 b 0 * boxMidV2 b 0) + (0 : ℝ) * (boxMidV2 b 1 * boxMidV2
            b 1) + (-2 : ℝ) * (boxMidV2 b 2 * boxMidV2 b 2) + (0 : ℝ) * (boxMidV2 b 3 * boxMidV2 b
            3) + (0 : ℝ) * (boxMidV2 b 4 * boxMidV2 b 4) + (0 : ℝ) * (boxMidV2 b 5 * boxMidV2 b 5)
          ring))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 0)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 2) (hX ξ hξ 3)) (hX ξ hξ 1)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 1)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 1 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 1)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 2) (hX ξ hξ 4)) (hX ξ hξ 0)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 2)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 2 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 2)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 2 1 (by decide)))
    (fun ξ hξ => by rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 2)]; exact
      p2_lin_diag_m2 ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 1)) (hX ξ hξ 3)) (hX ξ hξ 4)) (siMem_addK (siMem_dblK (hX ξ hξ 2)) (siMem_dblK (hX ξ
      hξ 5)))) (by ring)) (hX ξ hξ 2))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 0 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 3)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 3)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 3 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 3)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 2)) (hX ξ hξ 4)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 4)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 1 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 4)]
      exact p2_lin_off_1
        (by decide) ξ rfl (hY ξ hξ 4 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 4)]
      exact p2_lin_off_m1
        (by decide) ξ rfl (hY ξ hξ 4 3 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 4)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1) (hX ξ hξ 2)) (hX ξ hξ 3)) (by
          ring)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 5)]
      exact p2_lin_off_m2
        (by decide) ξ rfl (hY ξ hξ 5 2 (by decide)))
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 5)]
      exact p2_lin_off_0
        (by decide) ξ rfl)
    (fun ξ hξ => by
      rw [dx_sum_term_p1 (dXPartY 5) (fun y => dXPartY_5_p1 y 5)]
      exact p2_lin_diag_0
        ξ rfl (siMem_cast_a (siMem_negK (siMem_dblK (hX ξ hξ 2))) (by ring)))

theorem deltaXY_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i deltaXY x = (x i + x i) * dXPartY i.val x := by
  apply partial1_eq_of_hd (contDiff_deltaXY.contDiffAt.of_le (by norm_num)) i
  have ha1 := ((hd_upd_sq x i 1).add (hd_upd_sq x i 2)).sub (hd_upd_sq x i 3)
  have ha2 := ((hd_upd_sq x i 0).add (hd_upd_sq x i 2)).sub (hd_upd_sq x i 4)
  have ha3 := ((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).sub (hd_upd_sq x i 5)
  have ht0 := ((hd_upd_sq x i 0).const_mul 4).mul ((hd_upd_sq x i 1).mul (hd_upd_sq x i 2))
  have ht1 := (hd_upd_sq x i 0).mul (ha1.mul ha1)
  have ht2 := (hd_upd_sq x i 1).mul (ha2.mul ha2)
  have ht3 := (hd_upd_sq x i 2).mul (ha3.mul ha3)
  have ht4 := (ha1.mul ha2).mul ha3
  have hfull := (((ht0.sub ht1).sub ht2).sub ht3).add ht4
  have heq : (fun t => deltaXY (Function.update x i t)) =
      fun t => 4 * (Function.update x i t 0 * Function.update x i t 0) * ((Function.update x i t 1 *
        Function.update x i t 1) * (Function.update x i t 2 * Function.update x i t 2))
        - (Function.update x i t 0 * Function.update x i t 0) * (((Function.update x i t 1 *
          Function.update x i t 1) + (Function.update x i t 2 * Function.update x i t 2) -
          (Function.update x i t 3 * Function.update x i t 3)) * ((Function.update x i t 1 *
          Function.update x i t 1) + (Function.update x i t 2 * Function.update x i t 2) -
          (Function.update x i t 3 * Function.update x i t 3)))
        - (Function.update x i t 1 * Function.update x i t 1) * (((Function.update x i t 0 *
          Function.update x i t 0) + (Function.update x i t 2 * Function.update x i t 2) -
          (Function.update x i t 4 * Function.update x i t 4)) * ((Function.update x i t 0 *
          Function.update x i t 0) + (Function.update x i t 2 * Function.update x i t 2) -
          (Function.update x i t 4 * Function.update x i t 4)))
        - (Function.update x i t 2 * Function.update x i t 2) * (((Function.update x i t 0 *
          Function.update x i t 0) + (Function.update x i t 1 * Function.update x i t 1) -
          (Function.update x i t 5 * Function.update x i t 5)) * ((Function.update x i t 0 *
          Function.update x i t 0) + (Function.update x i t 1 * Function.update x i t 1) -
          (Function.update x i t 5 * Function.update x i t 5)))
        + (((Function.update x i t 1 * Function.update x i t 1) + (Function.update x i t 2 *
          Function.update x i t 2) - (Function.update x i t 3 * Function.update x i t 3)) *
          ((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 2 *
          Function.update x i t 2) - (Function.update x i t 4 * Function.update x i t 4))) *
          ((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 1 *
          Function.update x i t 1) - (Function.update x i t 5 * Function.update x i t 5)) :=
    funext fun t => by unfold deltaXY deltaX; ring
  rw [heq]; refine hfull.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [dXPartY, g4dDX1, g4dDX2,
    g4dDX3, deltaX4, deltaX5, g4dDX6, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Function.update_self, Function.update_eq_self, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero] <;> ring

private theorem deltaXY_p2_eq (i j : Fin 6) (ξ : Fin 6 → ℝ) :
    partial2 j i deltaXY ξ =
      (if j = i then dXPartY i.val ξ + dXPartY i.val ξ else 0) + (ξ i + ξ i) * partial1 j (dXPartY
        i.val) ξ := by
  unfold partial2
  have hp1 : (fun y => partial1 i deltaXY y) = fun y => (y i + y i) * dXPartY i.val y :=
    funext fun y => deltaXY_p1 y i
  rw [hp1]
  change partial1 j (fun y => (y i + y i) * dXPartY i.val y) ξ = _
  rw [partial1_mul (by have := contDiff_coord6 i; fun_prop) ((contDiff_dXPartY
    i.val).contDiffAt.of_le (by norm_num)) j]
  have hy1 : partial1 j (fun y : Fin 6 → ℝ => y i + y i) ξ = if j = i then 2 else 0 := by
    apply partial1_eq_of_hd (by have := contDiff_coord6 i; fun_prop) j
    by_cases h : j = i
    · subst h; simp only [↓reduceIte]; exact ((hd_upd_y ξ j j).add (hd_upd_y ξ j j)).congr_deriv (by
      simp; norm_num)
    · simp only [h, ↓reduceIte]; exact ((hd_upd_y ξ j i).add (hd_upd_y ξ j i)).congr_deriv (by simp
      [Ne.symm h])
  rw [hy1]; split_ifs <;> ring

private theorem deltaXY_p2_off_mem {i j : Fin 6} (hne : j ≠ i) {ξ : Fin 6 → ℝ} {I J : SI} {lin : ℝ}
    (hp1 : partial1 j (dXPartY i.val) ξ = (ξ j + ξ j) * lin)
    (hY : siMem I ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j)))
    (hL : siMem J lin) :
    siMem (siMul56K I J) (partial2 j i deltaXY ξ) := by
  rw [deltaXY_p2_eq, ite_eq_right hne, zero_add, hp1]
  exact siMem_cast_a (siMem_mul56K hY hL) (by ring)

private theorem deltaXY_p2_diag_mem (i : Fin 6) (opp : Fin 6) {ξ : Fin 6 → ℝ} {dvI Xi Xo : SI}
    (hdv : siMem dvI (dXPartY i.val ξ))
    (hXi : siMem Xi (ξ i * ξ i)) (hXo : siMem Xo (ξ opp * ξ opp))
    (hp1 : partial1 i (dXPartY i.val) ξ = (ξ i + ξ i) * (-(ξ opp * ξ opp) - ξ opp * ξ opp)) :
    siMem (siSubK (siDblK dvI) (siDblK (siDblK (siDblK (siMul56K Xi Xo))))) (partial2 i i deltaXY ξ)
      := by
  rw [deltaXY_p2_eq, ite_eq_left rfl, hp1]
  exact siMem_cast_a (siMem_subK (siMem_dblK hdv) (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K
    hXi hXo))))) (by ring)

private theorem mkDeltaA_value_mem {b : CBox6} {x0 x1 x2 x3 x4 x5 : SI}
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5)
        (boxMidV2 b i * boxMidV2 b i)) :
    let a1 := siSubK (siAddK x1 x2) x3
    let a2 := siSubK (siAddK x0 x2) x4
    let a3 := siSubK (siAddK x0 x1) x5
    siMem (siAddK (siSubK (siSubK (siSubK (siDblK (siDblK (siMul56K x0 (siMul56K x1 x2))))
      (siMul56K x0 (siMul56K a1 a1))) (siMul56K x1 (siMul56K a2 a2)))
      (siMul56K x2 (siMul56K a3 a3))) (siMul56K (siMul56K a1 a2) a3)) (deltaXY (boxMidV2 b)) := by
  have ha1 := siMem_subK (siMem_addK (hx 1) (hx 2)) (hx 3)
  have ha2 := siMem_subK (siMem_addK (hx 0) (hx 2)) (hx 4)
  have ha3 := siMem_subK (siMem_addK (hx 0) (hx 1)) (hx 5)
  exact siMem_cast_a (siMem_addK (siMem_subK (siMem_subK
    (siMem_subK
    (siMem_dblK (siMem_dblK (siMem_mul56K (hx 0) (siMem_mul56K (hx 1) (hx 2)))))
    (siMem_mul56K (hx 0) (siMem_mul56K ha1 ha1)))
    (siMem_mul56K (hx 1) (siMem_mul56K ha2 ha2)))
    (siMem_mul56K (hx 2) (siMem_mul56K ha3 ha3)))
    (siMem_mul56K (siMem_mul56K ha1 ha2) ha3)) (by unfold deltaXY deltaX; ring)

private theorem deltaXY_diag_derivative (i : Fin 6) (ξ : Fin 6 → ℝ) :
    partial1 i (dXPartY i.val) ξ = (ξ i + ξ i) *
      (-(ξ (i + 3) * ξ (i + 3)) - ξ (i + 3) * ξ (i + 3)) := by
  fin_cases i
  · change partial1 0 (dXPartY 0) ξ = (ξ 0 + ξ 0) * (-(ξ 3 * ξ 3) - ξ 3 * ξ 3)
    rw [dXPartY_0_p1]
    simp only [Fin.val_zero]
    ring
  · change partial1 1 (dXPartY 1) ξ = (ξ 1 + ξ 1) * (-(ξ 4 * ξ 4) - ξ 4 * ξ 4)
    rw [dXPartY_1_p1]
    simp only [Fin.val_one]
    ring
  · change partial1 2 (dXPartY 2) ξ = (ξ 2 + ξ 2) * (-(ξ 5 * ξ 5) - ξ 5 * ξ 5)
    rw [dXPartY_2_p1]
    simp only [Fin.val_two]
    ring
  · change partial1 3 (dXPartY 3) ξ = (ξ 3 + ξ 3) * (-(ξ 0 * ξ 0) - ξ 0 * ξ 0)
    rw [dXPartY_3_p1]
    simp only [val3_a]
    ring
  · change partial1 4 (dXPartY 4) ξ = (ξ 4 + ξ 4) * (-(ξ 1 * ξ 1) - ξ 1 * ξ 1)
    rw [dXPartY_4_p1]
    simp only [val4_a]
    ring
  · change partial1 5 (dXPartY 5) ξ = (ξ 5 + ξ 5) * (-(ξ 2 * ξ 2) - ξ 2 * ξ 2)
    rw [dXPartY_5_p1]
    simp only [val5_a]
    ring

theorem mkDeltaA_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI}
    {dx0v dx1v dx2v dx3v dx4v dx5v : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with
      | 0 => y0 | 1 => y1 | 2 => y2
      | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2
      | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
      | 0 => X0 | 1 => X1 | 2 => X2
      | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hdx : ∀ i : Fin 6, siMem (match i.val with
      | 0 => dx0v | 1 => dx1v | 2 => dx2v
      | 3 => dx3v | 4 => dx4v | _ => dx5v) (dXPartY i.val (boxMidV2 b)))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b deltaXY (mkDeltaA y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
      dx0v dx1v dx2v dx3v dx4v dx5v y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) :=
        by
  unfold mkDeltaA; dsimp only
  have hdv := mkDeltaA_value_mem hx
  have hSX : ∀ ξ, boxMemV2 b ξ →
      siMem _ (ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 + ξ 3 * ξ 3 + ξ 4 * ξ 4 + ξ 5 * ξ 5) :=
    fun ξ hξ =>
    siMem_cast_a (siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 1)) (hX ξ hξ 2))
      (siMem_addK (siMem_addK (hX ξ hξ 3) (hX ξ hξ 4)) (hX ξ hξ 5))) (by ring)
  exact aEncl_of_lower hv (fun x _ => contDiff_deltaXY.contDiffAt) hdv
    (by rw [deltaXY_p1]; exact p1_2y_mem (hy 0) (hdx 0))
    (by rw [deltaXY_p1]; exact p1_2y_mem (hy 1) (hdx 1))
    (by rw [deltaXY_p1]; exact p1_2y_mem (hy 2) (hdx 2))
    (by rw [deltaXY_p1]; exact p1_2y_mem (hy 3) (hdx 3))
    (by rw [deltaXY_p1]; exact p1_2y_mem (hy 4) (hdx 4))
    (by rw [deltaXY_p1]; exact p1_2y_mem (hy 5) (hdx 5))
    (fun ξ hξ => deltaXY_p2_diag_mem 0 3 (siMem_cast_a (mkDxV_mem (hX ξ hξ 3) (hX ξ hξ 2) (hX ξ hξ
      4) (hX ξ hξ 0) (hX ξ hξ 5) (hX ξ hξ 1) (hSX ξ hξ)) (by
        change _ = dXPartY 0 ξ
        rw [← dXPartY_eq_dX4_0]
        unfold deltaX4
        ring)) (hX ξ hξ 0) (hX ξ hξ 3) (deltaXY_diag_derivative 0 ξ))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 0 (dXPartY 1) ξ = _
        exact dXPartY_1_p1 ξ 0) (hY ξ hξ 1 0 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 3)
      (hX ξ hξ 4)) (hX ξ hξ 5)) (by
        change _ = (0 : ℝ) * (ξ 0 * ξ 0) + (0 : ℝ) * (ξ 1 * ξ 1) + (0 : ℝ) * (ξ 2 * ξ 2) + (1 :
          ℝ) * (ξ 3 * ξ 3) + (1 : ℝ) * (ξ 4 * ξ 4) + (-1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_diag_mem 1 4 (siMem_cast_a (mkDxV_mem (hX ξ hξ 4) (hX ξ hξ 0) (hX ξ hξ
      5) (hX ξ hξ 1) (hX ξ hξ 3) (hX ξ hξ 2) (hSX ξ hξ)) (by
        change _ = dXPartY 1 ξ
        rw [← dXPartY_eq_dX4_1]
        unfold deltaX4
        ring)) (hX ξ hξ 1) (hX ξ hξ 4) (deltaXY_diag_derivative 1 ξ))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 0 (dXPartY 2) ξ = _
        exact dXPartY_2_p1 ξ 0) (hY ξ hξ 2 0 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 3)
      (hX ξ hξ 5)) (hX ξ hξ 4)) (by
        change _ = (0 : ℝ) * (ξ 0 * ξ 0) + (0 : ℝ) * (ξ 1 * ξ 1) + (0 : ℝ) * (ξ 2 * ξ 2) + (1 :
          ℝ) * (ξ 3 * ξ 3) + (-1 : ℝ) * (ξ 4 * ξ 4) + (1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 1 (dXPartY 2) ξ = _
        exact dXPartY_2_p1 ξ 1) (hY ξ hξ 2 1 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 4)
      (hX ξ hξ 5)) (hX ξ hξ 3)) (by
        change _ = (0 : ℝ) * (ξ 0 * ξ 0) + (0 : ℝ) * (ξ 1 * ξ 1) + (0 : ℝ) * (ξ 2 * ξ 2) + (-1 :
          ℝ) * (ξ 3 * ξ 3) + (1 : ℝ) * (ξ 4 * ξ 4) + (1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_diag_mem 2 5 (siMem_cast_a (mkDxV_mem (hX ξ hξ 5) (hX ξ hξ 0) (hX ξ hξ
      4) (hX ξ hξ 2) (hX ξ hξ 3) (hX ξ hξ 1) (hSX ξ hξ)) (by
        change _ = dXPartY 2 ξ
        rw [← dXPartY_eq_dX4_2]
        unfold deltaX4
        ring)) (hX ξ hξ 2) (hX ξ hξ 5) (deltaXY_diag_derivative 2 ξ))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 0 (dXPartY 3) ξ = _
        exact dXPartY_3_p1 ξ 0) (hY ξ hξ 3 0 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK
      (siMem_addK (hX ξ hξ 1) (hX ξ hξ 2)) (hX ξ hξ 4)) (hX ξ hξ 5)) (siMem_addK (siMem_dblK (hX ξ
      hξ 0)) (siMem_dblK (hX ξ hξ 3)))) (by
        change _ = (-2 : ℝ) * (ξ 0 * ξ 0) + (1 : ℝ) * (ξ 1 * ξ 1) + (1 : ℝ) * (ξ 2 * ξ 2) + (-2
          : ℝ) * (ξ 3 * ξ 3) + (1 : ℝ) * (ξ 4 * ξ 4) + (1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 1 (dXPartY 3) ξ = _
        exact dXPartY_3_p1 ξ 1) (hY ξ hξ 3 1 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 4)) (hX ξ hξ 2)) (by
        change _ = (1 : ℝ) * (ξ 0 * ξ 0) + (0 : ℝ) * (ξ 1 * ξ 1) + (-1 : ℝ) * (ξ 2 * ξ 2) + (0 :
          ℝ) * (ξ 3 * ξ 3) + (1 : ℝ) * (ξ 4 * ξ 4) + (0 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 2 (dXPartY 3) ξ = _
        exact dXPartY_3_p1 ξ 2) (hY ξ hξ 3 2 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 5)) (hX ξ hξ 1)) (by
        change _ = (1 : ℝ) * (ξ 0 * ξ 0) + (-1 : ℝ) * (ξ 1 * ξ 1) + (0 : ℝ) * (ξ 2 * ξ 2) + (0 :
          ℝ) * (ξ 3 * ξ 3) + (0 : ℝ) * (ξ 4 * ξ 4) + (1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_diag_mem 3 0 (siMem_cast_a (mkDxV_mem (hX ξ hξ 0) (hX ξ hξ 1) (hX ξ hξ
      2) (hX ξ hξ 3) (hX ξ hξ 4) (hX ξ hξ 5) (hSX ξ hξ)) (by
        change _ = dXPartY 3 ξ
        rw [← dXPartY_eq_dX4_3]
        unfold deltaX4
        ring)) (hX ξ hξ 3) (hX ξ hξ 0) (deltaXY_diag_derivative 3 ξ))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 0 (dXPartY 4) ξ = _
        exact dXPartY_4_p1 ξ 0) (hY ξ hξ 4 0 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1)
      (hX ξ hξ 3)) (hX ξ hξ 2)) (by
        change _ = (0 : ℝ) * (ξ 0 * ξ 0) + (1 : ℝ) * (ξ 1 * ξ 1) + (-1 : ℝ) * (ξ 2 * ξ 2) + (1 :
          ℝ) * (ξ 3 * ξ 3) + (0 : ℝ) * (ξ 4 * ξ 4) + (0 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 1 (dXPartY 4) ξ = _
        exact dXPartY_4_p1 ξ 1) (hY ξ hξ 4 1 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK
      (siMem_addK (hX ξ hξ 0) (hX ξ hξ 2)) (hX ξ hξ 3)) (hX ξ hξ 5)) (siMem_addK (siMem_dblK (hX ξ
      hξ 1)) (siMem_dblK (hX ξ hξ 4)))) (by
        change _ = (1 : ℝ) * (ξ 0 * ξ 0) + (-2 : ℝ) * (ξ 1 * ξ 1) + (1 : ℝ) * (ξ 2 * ξ 2) + (1 :
          ℝ) * (ξ 3 * ξ 3) + (-2 : ℝ) * (ξ 4 * ξ 4) + (1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 2 (dXPartY 4) ξ = _
        exact dXPartY_4_p1 ξ 2) (hY ξ hξ 4 2 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1)
      (hX ξ hξ 5)) (hX ξ hξ 0)) (by
        change _ = (-1 : ℝ) * (ξ 0 * ξ 0) + (1 : ℝ) * (ξ 1 * ξ 1) + (0 : ℝ) * (ξ 2 * ξ 2) + (0 :
          ℝ) * (ξ 3 * ξ 3) + (0 : ℝ) * (ξ 4 * ξ 4) + (1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 3 (dXPartY 4) ξ = _
        exact dXPartY_4_p1 ξ 3) (hY ξ hξ 4 3 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 1)) (hX ξ hξ 5)) (by
        change _ = (1 : ℝ) * (ξ 0 * ξ 0) + (1 : ℝ) * (ξ 1 * ξ 1) + (0 : ℝ) * (ξ 2 * ξ 2) + (0 :
          ℝ) * (ξ 3 * ξ 3) + (0 : ℝ) * (ξ 4 * ξ 4) + (-1 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_diag_mem 4 1 (siMem_cast_a (mkDxV_mem (hX ξ hξ 1) (hX ξ hξ 2) (hX ξ hξ
      0) (hX ξ hξ 4) (hX ξ hξ 5) (hX ξ hξ 3) (hSX ξ hξ)) (by
        change _ = dXPartY 4 ξ
        rw [← dXPartY_eq_dX4_4]
        unfold deltaX4
        ring)) (hX ξ hξ 4) (hX ξ hξ 1) (deltaXY_diag_derivative 4 ξ))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 0 (dXPartY 5) ξ = _
        exact dXPartY_5_p1 ξ 0) (hY ξ hξ 5 0 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 2)
      (hX ξ hξ 3)) (hX ξ hξ 1)) (by
        change _ = (0 : ℝ) * (ξ 0 * ξ 0) + (-1 : ℝ) * (ξ 1 * ξ 1) + (1 : ℝ) * (ξ 2 * ξ 2) + (1 :
          ℝ) * (ξ 3 * ξ 3) + (0 : ℝ) * (ξ 4 * ξ 4) + (0 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 1 (dXPartY 5) ξ = _
        exact dXPartY_5_p1 ξ 1) (hY ξ hξ 5 1 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 2)
      (hX ξ hξ 4)) (hX ξ hξ 0)) (by
        change _ = (-1 : ℝ) * (ξ 0 * ξ 0) + (0 : ℝ) * (ξ 1 * ξ 1) + (1 : ℝ) * (ξ 2 * ξ 2) + (0 :
          ℝ) * (ξ 3 * ξ 3) + (1 : ℝ) * (ξ 4 * ξ 4) + (0 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 2 (dXPartY 5) ξ = _
        exact dXPartY_5_p1 ξ 2) (hY ξ hξ 5 2 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (siMem_addK
      (siMem_addK (hX ξ hξ 0) (hX ξ hξ 1)) (hX ξ hξ 3)) (hX ξ hξ 4)) (siMem_addK (siMem_dblK (hX ξ
      hξ 2)) (siMem_dblK (hX ξ hξ 5)))) (by
        change _ = (1 : ℝ) * (ξ 0 * ξ 0) + (1 : ℝ) * (ξ 1 * ξ 1) + (-2 : ℝ) * (ξ 2 * ξ 2) + (1 :
          ℝ) * (ξ 3 * ξ 3) + (1 : ℝ) * (ξ 4 * ξ 4) + (-2 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 3 (dXPartY 5) ξ = _
        exact dXPartY_5_p1 ξ 3) (hY ξ hξ 5 3 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 0)
      (hX ξ hξ 2)) (hX ξ hξ 4)) (by
        change _ = (1 : ℝ) * (ξ 0 * ξ 0) + (0 : ℝ) * (ξ 1 * ξ 1) + (1 : ℝ) * (ξ 2 * ξ 2) + (0 :
          ℝ) * (ξ 3 * ξ 3) + (-1 : ℝ) * (ξ 4 * ξ 4) + (0 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_off_mem (by decide) (by
        change partial1 4 (dXPartY 5) ξ = _
        exact dXPartY_5_p1 ξ 4) (hY ξ hξ 5 4 (by decide))
      (siMem_cast_a (siMem_subK (siMem_addK (hX ξ hξ 1)
      (hX ξ hξ 2)) (hX ξ hξ 3)) (by
        change _ = (0 : ℝ) * (ξ 0 * ξ 0) + (1 : ℝ) * (ξ 1 * ξ 1) + (1 : ℝ) * (ξ 2 * ξ 2) + (-1 :
          ℝ) * (ξ 3 * ξ 3) + (0 : ℝ) * (ξ 4 * ξ 4) + (0 : ℝ) * (ξ 5 * ξ 5)
        ring)))
    (fun ξ hξ => deltaXY_p2_diag_mem 5 2 (siMem_cast_a (mkDxV_mem (hX ξ hξ 2) (hX ξ hξ 0) (hX ξ hξ
      1) (hX ξ hξ 5) (hX ξ hξ 3) (hX ξ hξ 4) (hSX ξ hξ)) (by
        change _ = dXPartY 5 ξ
        rw [← dXPartY_eq_dX4_5]
        unfold deltaX4
        ring)) (hX ξ hξ 5) (hX ξ hξ 2) (deltaXY_diag_derivative 5 ξ))

/-! ## 5. `invUps3_encl` and Branch-Free `mulAJ3` / `mulAJ2` / `mulAJ1` / `mulByYk` -/

/-- Triangular discriminant on the squares of the three selected edge coordinates. -/
noncomputable def ups3Fun (i0 i1 i2 : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2)

theorem contDiff_ups3Fun (i0 i1 i2 : Fin 6) : ContDiff ℝ 2 (ups3Fun i0 i1 i2) := by
  have := contDiff_sq6; unfold ups3Fun upsX; fun_prop

private theorem hd_upd_sq_at (x : Fin 6 → ℝ) (k i : Fin 6) :
    HasDerivAt (fun t : ℝ => Function.update x k t i * Function.update x k t i)
      (if k = i then 2 * x i else 0) (x k) := by
  by_cases h : k = i
  · subst h
    have heq : (fun t : ℝ => Function.update x k t k * Function.update x k t k) = fun t => t * t :=
      by
      funext t; rw [Function.update_self]
    rw [heq, ite_eq_left rfl]
    exact ((hasDerivAt_id (x k)).mul (hasDerivAt_id (x k))).congr_deriv (by dsimp only [id]; ring)
  · have heq : (fun t : ℝ => Function.update x k t i * Function.update x k t i) = fun _ => x i * x i
    := by
      funext t; rw [Function.update_of_ne (Ne.symm h)]
    rw [heq, ite_eq_right h]; exact hasDerivAt_const _ _

private theorem hd_upd_y_at (x : Fin 6 → ℝ) (k i : Fin 6) :
    HasDerivAt (fun t : ℝ => Function.update x k t i) (if k = i then 1 else 0) (x k) := by
  by_cases h : k = i
  · subst h
    rw [show (fun t : ℝ => Function.update x k t k) = id from funext fun t => Function.update_self
      .., ite_eq_left rfl]
    exact hasDerivAt_id _
  · rw [show (fun t : ℝ => Function.update x k t i) = fun _ => x i from funext fun t =>
    Function.update_of_ne (Ne.symm h) t x, ite_eq_right h]
    exact hasDerivAt_const _ _

theorem ups3Fun_p1 (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (x : Fin 6 → ℝ) (k : Fin 6) :
    partial1 k (ups3Fun i0 i1 i2) x =
      if k = i0 then 2 * x i0 * (2 * (x i1*x i1 + x i2*x i2 - x i0*x i0))
      else if k = i1 then 2 * x i1 * (2 * (x i0*x i0 + x i2*x i2 - x i1*x i1))
      else if k = i2 then 2 * x i2 * (2 * (x i0*x i0 + x i1*x i1 - x i2*x i2))
      else 0 := by
  apply partial1_eq_of_hd ((contDiff_ups3Fun i0 i1 i2).contDiffAt.of_le (by norm_num)) k
  have h0 := hd_upd_sq_at x k i0; have h1 := hd_upd_sq_at x k i1; have h2 := hd_upd_sq_at x k i2
  have hd := (((h0.mul h1).const_mul 4).sub (((h0.add h1).sub h2).mul ((h0.add h1).sub h2)))
  have heq : (fun t => ups3Fun i0 i1 i2 (Function.update x k t)) =
      fun t => 4 * ((Function.update x k t i0 * Function.update x k t i0) * (Function.update x k t
        i1 * Function.update x k t i1))
        - ((Function.update x k t i0 * Function.update x k t i0) + (Function.update x k t i1 *
          Function.update x k t i1) - (Function.update x k t i2 * Function.update x k t i2))
          * ((Function.update x k t i0 * Function.update x k t i0) + (Function.update x k t i1 *
            Function.update x k t i1) - (Function.update x k t i2 * Function.update x k t i2)) :=
    funext fun t => by unfold ups3Fun upsX; ring
  rw [heq]; refine hd.congr_deriv ?_
  by_cases hk0 : k = i0
  · subst hk0
    simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, h01, h02,
      ↓reduceIte]; ring
  · by_cases hk1 : k = i1
    · subst hk1
      simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, hk0, h12,
        ↓reduceIte]; ring
    · by_cases hk2 : k = i2
      · subst hk2
        simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, hk0, hk1,
          ↓reduceIte]; ring
      · simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, hk0, hk1, hk2,
        ↓reduceIte]; ring

theorem ups3Fun_p2 (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (x : Fin 6 → ℝ) (i j : Fin 6) :
    partial2 j i (ups3Fun i0 i1 i2) x =
      if i = i0 then
        if j = i0 then 4 * (x i1*x i1 + x i2*x i2 - 3*(x i0*x i0))
        else if j = i1 then 8 * x i0 * x i1
        else if j = i2 then 8 * x i0 * x i2 else 0
      else if i = i1 then
        if j = i0 then 8 * x i0 * x i1
        else if j = i1 then 4 * (x i0*x i0 + x i2*x i2 - 3*(x i1*x i1))
        else if j = i2 then 8 * x i1 * x i2 else 0
      else if i = i2 then
        if j = i0 then 8 * x i0 * x i2
        else if j = i1 then 8 * x i1 * x i2
        else if j = i2 then 4 * (x i0*x i0 + x i1*x i1 - 3*(x i2*x i2)) else 0
      else 0 := by
  unfold partial2
  have hp1 : (fun y => partial1 i (ups3Fun i0 i1 i2) y) = _ := funext fun y => ups3Fun_p1 i0 i1 i2
    h01 h02 h12 y i
  rw [hp1]
  have go_diag : ∀ (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      partial1 j (fun y : Fin 6 → ℝ => 2 * y a * (2 * (y b*y b + y c*y c - y a*y a))) x =
        if j = a then 4 * (x b*x b + x c*x c - 3*(x a*x a))
        else if j = b then 8 * x a * x b
        else if j = c then 8 * x a * x c else 0 := by
    intro a b c hab hac hbc
    apply partial1_eq_of_hd (by have := contDiff_coord6; have := contDiff_sq6; fun_prop) j
    have ha := (hd_upd_y_at x j a).const_mul 2
    have hb := hd_upd_sq_at x j b; have hc := hd_upd_sq_at x j c; have ha2 := hd_upd_sq_at x j a
    refine (ha.mul (((hb.add hc).sub ha2).const_mul 2)).congr_deriv ?_
    by_cases hja : j = a
    · subst hja
      simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, hab, hac,
        ↓reduceIte]; ring
    · by_cases hjb : j = b
      · subst hjb
        simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, hja, hbc,
          ↓reduceIte]; ring
      · by_cases hjc : j = c
        · subst hjc
          simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, hja, hjb,
            ↓reduceIte]; ring
        · simp only [Pi.add_apply, Pi.sub_apply, Function.update_eq_self, hja, hjb,
          hjc, ↓reduceIte]; ring
  by_cases hi0 : i = i0
  · subst i; simp only [↓reduceIte]; exact go_diag i0 i1 i2 h01 h02 h12
  · by_cases hi1 : i = i1
    · subst i; simp only [hi0, ↓reduceIte]
      change partial1 j _ x = _; rw [go_diag i1 i0 i2 h01.symm h12 h02]
      by_cases hj0 : j = i0
      · subst hj0; simp only [h01, ↓reduceIte]; ring
      · by_cases hj1 : j = i1
        · subst hj1; simp only [hj0, ↓reduceIte]
        · by_cases hj2 : j = i2
          · subst hj2; simp only [hj0, hj1, ↓reduceIte]
          · simp only [hj0, hj1, hj2, ↓reduceIte]
    · by_cases hi2 : i = i2
      · subst i; simp only [hi0, hi1, ↓reduceIte]
        change partial1 j _ x = _; rw [go_diag i2 i0 i1 h02.symm h12.symm h01]
        by_cases hj0 : j = i0
        · subst hj0; simp only [h02, ↓reduceIte]; ring
        · by_cases hj1 : j = i1
          · subst hj1; simp only [hj0, h12, ↓reduceIte]; ring
          · by_cases hj2 : j = i2
            · subst hj2; simp only [hj0, hj1, ↓reduceIte]
            · simp only [hj0, hj1, hj2, ↓reduceIte]
      · simp only [hi0, hi1, hi2, ↓reduceIte]; simp []

private theorem ztSum3_bound (wa wb wc : Nat) (aa ab ac : Nat) (da db dc ha hb hc : ℝ)
    (hda : |da| ≤ (wa : ℝ) / (pSNat56 : ℝ)) (hdb : |db| ≤ (wb : ℝ) / (pSNat56 : ℝ)) (hdc : |dc| ≤
      (wc : ℝ) / (pSNat56 : ℝ))
    (hha : |ha| ≤ (aa : ℝ) / (pSNat56 : ℝ)) (hhb : |hb| ≤ (ab : ℝ) / (pSNat56 : ℝ)) (hhc : |hc| ≤
      (ac : ℝ) / (pSNat56 : ℝ)) :
    |da * ha + db * hb + dc * hc| ≤
      ((Nat.add (Nat.add (ztMulA aa wa) (ztMulA ab wb)) (ztMulA ac wc) : Nat) : ℝ) / (pSNat56 : ℝ)
        := by
  have hpS := pSNat56_pos_R
  have one : ∀ (w a : Nat) (d h : ℝ), |d| ≤ (w : ℝ) / (pSNat56 : ℝ) → |h| ≤ (a : ℝ) / (pSNat56 : ℝ)
    →
      |d * h| ≤ (ztMulA a w : ℝ) / (pSNat56 : ℝ) := fun w a d h hd hh => by
    rw [abs_mul]
    have hm := mul_le_mul hd hh (abs_nonneg _) (by positivity)
    have h3 := div_le_div_of_nonneg_right (ztMulA_ge a w) hpS.le
    have hrw : (w : ℝ) / (pSNat56 : ℝ) * ((a : ℝ) / (pSNat56 : ℝ)) =
        (a : ℝ) * (w : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
    linarith
  have h1 := one wa aa da ha hda hha
  have h2 := one wb ab db hb hdb hhb
  have h3 := one wc ac dc hc hdc hhc
  have ht1 := abs_add_le (da * ha + db * hb) (dc * hc)
  have ht2 := abs_add_le (da * ha) (db * hb)
  simp only [Nat.add_eq, Nat.cast_add, add_div]; linarith

/-- Enclosure invariant for a 3-variable jet `J3` depending only on `(i0, i1, i2)`. -/
structure J3Encl (b : CBox6) (i0 i1 i2 : Fin 6) (f : (Fin 6 → ℝ) → ℝ) (J : J3) : Prop where
  diff2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x
  dep3 : ∀ x, boxMemV2 b x → ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → partial1 k f x = 0
  dep3_2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) →
    partial2 j i f x = 0
  v_mem : siMem J.v (f (boxMidV2 b))
  ga_mem : siMem J.ga (partial1 i0 f (boxMidV2 b))
  gb_mem : siMem J.gb (partial1 i1 f (boxMidV2 b))
  gc_mem : siMem J.gc (partial1 i2 f (boxMidV2 b))
  haa_mem : ∀ ξ, boxMemV2 b ξ → siMem J.haa (partial2 i0 i0 f ξ)
  hba_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hba (partial2 i0 i1 f ξ)
  hbb_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hbb (partial2 i1 i1 f ξ)
  hca_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hca (partial2 i0 i2 f ξ)
  hcb_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hcb (partial2 i1 i2 f ξ)
  hcc_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hcc (partial2 i2 i2 f ξ)

private theorem threeCoordinateBounds {b : CBox6} {box : SBox56} (hb : SBoxOk box b)
    (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    ∀ {g : (Fin 6 → ℝ) → ℝ} {Gv Ga Gb Gc Haa Hab Hac Hbb Hbc Hcc : SI},
      (∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x) →
      (∀ x, boxMemV2 b x → ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → partial1 k g x = 0) →
      (∀ x, boxMemV2 b x → ∀ i j, (i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) → partial2
        j i g x = 0) →
      siMem Gv (g (boxMidV2 b)) →
      siMem Ga (partial1 i0 g (boxMidV2 b)) → siMem Gb (partial1 i1 g (boxMidV2 b)) → siMem Gc
        (partial1 i2 g (boxMidV2 b)) →
      (∀ ξ, boxMemV2 b ξ → siMem Haa (partial2 i0 i0 g ξ)) → (∀ ξ, boxMemV2 b ξ → siMem Hab
        (partial2 i0 i1 g ξ)) →
      (∀ ξ, boxMemV2 b ξ → siMem Hac (partial2 i0 i2 g ξ)) → (∀ ξ, boxMemV2 b ξ → siMem Hbb
        (partial2 i1 i1 g ξ)) →
      (∀ ξ, boxMemV2 b ξ → siMem Hbc (partial2 i1 i2 g ξ)) → (∀ ξ, boxMemV2 b ξ → siMem Hcc
        (partial2 i2 i2 g ξ)) →
      let wa := box.w.get i0; let wb := box.w.get i1; let wc := box.w.get i2
      let ra := Nat.add (Nat.add (ztMulA (ziAbsA Haa) wa) (ztMulA (ziAbsA Hab) wb)) (ztMulA (ziAbsA
        Hac) wc)
      let rb := Nat.add (Nat.add (ztMulA (ziAbsA Hab) wa) (ztMulA (ziAbsA Hbb) wb)) (ztMulA (ziAbsA
        Hbc) wc)
      let rc := Nat.add (Nat.add (ztMulA (ziAbsA Hac) wa) (ztMulA (ziAbsA Hbc) wb)) (ztMulA (ziAbsA
        Hcc) wc)
      let gl := Nat.add (Nat.add (ztMulA (ziAbsA Ga) wa) (ztMulA (ziAbsA Gb) wb)) (ztMulA (ziAbsA
        Gc) wc)
      let q := Nat.add (Nat.add (ztMulA ra wa) (ztMulA rb wb)) (ztMulA rc wc)
      (∀ x, boxMemV2 b x → siMem (ziInfA Gv (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1))) (g x)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfA Ga ra) (partial1 i0 g x)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfA Gb rb) (partial1 i1 g x)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfA Gc rc) (partial1 i2 g x)) := by
  have hm := sBoxOk_mid_mem hb
  have hδ (x : Fin 6 → ℝ) (hx : boxMemV2 b x) (k : Fin 6) :
      |x k - boxMidV2 b k| ≤ (box.w.get k : ℝ) / (pSNat56 : ℝ) :=
    sBoxOk_delta_bound hb hx k
  intro g Gv Ga Gb Gc Haa Hab Hac Hbb Hbc Hcc hd2 hdep1 hdep2 hGv hGa hGb hGc hHaa hHab hHac hHbb
    hHbc hHcc
  dsimp only
  have hpS := pSNat56_pos_R
  have hsum3 : ∀ (x : Fin 6 → ℝ) (F : Fin 6 → ℝ),
      (∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → F k = 0) →
      ∑ k : Fin 6, (x k - boxMidV2 b k) * F k =
        (x i0 - boxMidV2 b i0) * F i0 + (x i1 - boxMidV2 b i1) * F i1 + (x i2 - boxMidV2 b i2) * F
          i2 := by
    intro x F hF
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr
      ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
    have hrest : ∑ k ∈ ((Finset.univ.erase i0).erase i1).erase i2, (x k - boxMidV2 b k) * F k = 0
      :=
      Finset.sum_eq_zero fun k hk => by
        have h2' := (Finset.mem_erase.mp hk).1
        have h1' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have h0' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
        rw [hF k h0' h1' h2', mul_zero]
    rw [hrest, add_zero, add_assoc]
  have hrow : ∀ x ξ, boxMemV2 b x → boxMemV2 b ξ →
      |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i0 g ξ| ≤
        ((Nat.add (Nat.add (ztMulA (ziAbsA Haa) (box.w.get i0)) (ztMulA (ziAbsA Hab) (box.w.get
          i1))) (ztMulA (ziAbsA Hac) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) ∧
      |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i1 g ξ| ≤
        ((Nat.add (Nat.add (ztMulA (ziAbsA Hab) (box.w.get i0)) (ztMulA (ziAbsA Hbb) (box.w.get
          i1))) (ztMulA (ziAbsA Hbc) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) ∧
      |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i2 g ξ| ≤
        ((Nat.add (Nat.add (ztMulA (ziAbsA Hac) (box.w.get i0)) (ztMulA (ziAbsA Hbc) (box.w.get
          i1))) (ztMulA (ziAbsA Hcc) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) := by
    intro x ξ hx hξ
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum3 x _ fun k h0 h1 h2 => hdep2 ξ hξ i0 k (Or.inr ⟨h0, h1, h2⟩)]
      rw [partial2_comm (hd2 ξ hξ) i1 i0, partial2_comm (hd2 ξ hξ) i2 i0]
      exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
        (by rw [ziAbsA_eq]; exact siMem_abs (hHaa ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHab
          ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHac ξ hξ))
    · rw [hsum3 x _ fun k h0 h1 h2 => hdep2 ξ hξ i1 k (Or.inr ⟨h0, h1, h2⟩)]
      rw [partial2_comm (hd2 ξ hξ) i2 i1]
      exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
        (by rw [ziAbsA_eq]; exact siMem_abs (hHab ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHbb
          ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHbc ξ hξ))
    · rw [hsum3 x _ fun k h0 h1 h2 => hdep2 ξ hξ i2 k (Or.inr ⟨h0, h1, h2⟩)]
      exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
        (by rw [ziAbsA_eq]; exact siMem_abs (hHac ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHbc
          ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHcc ξ hξ))
  have hmvt : ∀ (x : Fin 6 → ℝ) (hx : boxMemV2 b x) (i : Fin 6),
      ∃ ξ, boxMemV2 b ξ ∧ partial1 i g x - partial1 i g (boxMidV2 b) = ∑ k : Fin 6, (x k -
        boxMidV2 b k) * partial2 k i g ξ := by
    intro x hx i
    set c := boxMidV2 b; set δ : Fin 6 → ℝ := fun k => x k - c k; set γ : ℝ → (Fin 6 → ℝ) := fun t
      k => c k + t * δ k
    have hγm : ∀ t ∈ Set.Icc (0 : ℝ) 1, boxMemV2 b (γ t) := fun t ht => sBoxOk_convex hb hx t ht
    have hγd : ∀ t, HasDerivAt γ δ t := fun t => by
      rw [show γ = fun s => c + s • δ by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]]
      exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
    have hGd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => partial1 i g (γ s)) (∑ k : Fin 6, δ k
      * partial2 k i g (γ t)) t := fun t ht => by
      have h1 := (differentiableAt_partial1 (hd2 (γ t) (hγm t ht)) i).hasFDerivAt.comp_hasDerivAt
        t (hγd t)
      rwa [clm_apply_eq_sum_coordN] at h1
    obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope (fun s => partial1 i g (γ s)) (by norm_num : (0
      : ℝ) < 1)
      (fun t ht => (hGd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hGd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    refine ⟨γ τ, hγm τ (Set.Ioo_subset_Icc_self hτ), ?_⟩
    have h0 : partial1 i g (γ 0) = partial1 i g c := by simp [γ]
    have h1 : partial1 i g (γ 1) = partial1 i g x := by rw [show γ 1 = x by funext k; simp [γ, δ]]
    rw [← h1, ← h0, ← (hGd τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ξ, hξ, hT⟩ := taylorN_exact_point (D := {y | boxMemV2 b y}) hm (fun y hy t ht =>
    sBoxOk_convex hb hy t ht) hd2 hx
    have hgl : |∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k g (boxMidV2 b)| ≤
        ((Nat.add (Nat.add (ztMulA (ziAbsA Ga) (box.w.get i0)) (ztMulA (ziAbsA Gb) (box.w.get
          i1))) (ztMulA (ziAbsA Gc) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) := by
      rw [hsum3 x _ fun k h0 h1 h2 => hdep1 _ hm k h0 h1 h2]
      exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
        (by rw [ziAbsA_eq]; exact siMem_abs hGa)
        (by rw [ziAbsA_eq]; exact siMem_abs hGb)
        (by rw [ziAbsA_eq]; exact siMem_abs hGc)
    obtain ⟨hr0, hr1, hr2⟩ := hrow x ξ hx hξ
    set ra := Nat.add (Nat.add (ztMulA (ziAbsA Haa) (box.w.get i0)) (ztMulA (ziAbsA Hab)
      (box.w.get i1))) (ztMulA (ziAbsA Hac) (box.w.get i2))
    set rb := Nat.add (Nat.add (ztMulA (ziAbsA Hab) (box.w.get i0)) (ztMulA (ziAbsA Hbb)
      (box.w.get i1))) (ztMulA (ziAbsA Hbc) (box.w.get i2))
    set rc := Nat.add (Nat.add (ztMulA (ziAbsA Hac) (box.w.get i0)) (ztMulA (ziAbsA Hbc)
      (box.w.get i1))) (ztMulA (ziAbsA Hcc) (box.w.get i2))
    set mN := Nat.add (Nat.add (ztMulA ra (box.w.get i0)) (ztMulA rb (box.w.get i1))) (ztMulA rc
      (box.w.get i2))
    have hq : |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j)
      * partial2 j i g ξ| ≤
        ((Nat.shiftRight (Nat.add mN 1) 1) : ℝ) / (pSNat56 : ℝ) := by
      have hsum_i : ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
        partial2 j i g ξ =
          (x i0 - boxMidV2 b i0) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i0 g ξ +
          (x i1 - boxMidV2 b i1) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i1 g ξ +
          (x i2 - boxMidV2 b i2) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i2 g ξ := by
        rw [← hsum3 x (fun i => ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i g ξ) fun i h0 h1
          h2 =>
          Finset.sum_eq_zero fun j _ => by rw [hdep2 ξ hξ i j (Or.inl ⟨h0, h1, h2⟩), mul_zero]]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr
          rfl fun j _ => by ring
      rw [hsum_i]
      have h3 := ztSum3_bound (box.w.get i0) (box.w.get i1) (box.w.get i2) ra rb rc _ _ _ _ _ _
        (hδ x hx i0) (hδ x hx i1) (hδ x hx i2) hr0 hr1 hr2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hhalf := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hsr := div_le_div_of_nonneg_right (shiftRight1_add1_ge mN) hpS.le
      have h12 : (1 / 2 : ℝ) * ((mN : ℝ) / (pSNat56 : ℝ)) = ((mN : ℝ) / 2) / (pSNat56 : ℝ) := by
        ring
      linarith
    apply siMem_ziInfA hGv
    have hdiff : g x - g (boxMidV2 b) = (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k g
      (boxMidV2 b)) +
        (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
          partial2 j i g ξ := by linarith
    rw [hdiff, Nat.add_eq, Nat.cast_add, add_div]
    linarith [abs_add_le (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k g (boxMidV2 b))
      ((1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
        partial2 j i g ξ)]
  · obtain ⟨ξ, hξ, hd⟩ := hmvt x hx i0; exact siMem_ziInfA hGa (hd ▸ (hrow x ξ hx hξ).1)
  · obtain ⟨ξ, hξ, hd⟩ := hmvt x hx i1; exact siMem_ziInfA hGb (hd ▸ (hrow x ξ hx hξ).2.1)
  · obtain ⟨ξ, hξ, hd⟩ := hmvt x hx i2; exact siMem_ziInfA hGc (hd ▸ (hrow x ξ hx hξ).2.2)

private theorem invUps3_enclosure_from_jet {b : CBox6} {box : SBox56} (hb : SBoxOk box b)
    (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hposAll : ∀ x, boxMemV2 b x → 0 < ups3Fun i0 i1 i2 x) :
    ∀ (jO : J3), J3Encl b i0 i1 i2 (fun x => (ups3Fun i0 i1 i2 x)⁻¹) jO →
      let wa := box.w.get i0; let wb := box.w.get i1; let wc := box.w.get i2
      let ra := Nat.add (Nat.add (ztMulA (ziAbsA jO.haa) wa) (ztMulA (ziAbsA jO.hba) wb)) (ztMulA
        (ziAbsA jO.hca) wc)
      let rb := Nat.add (Nat.add (ztMulA (ziAbsA jO.hba) wa) (ztMulA (ziAbsA jO.hbb) wb)) (ztMulA
        (ziAbsA jO.hcb) wc)
      let rc := Nat.add (Nat.add (ztMulA (ziAbsA jO.hca) wa) (ztMulA (ziAbsA jO.hcb) wb)) (ztMulA
        (ziAbsA jO.hcc) wc)
      let gl := Nat.add (Nat.add (ztMulA (ziAbsA jO.ga) wa) (ztMulA (ziAbsA jO.gb) wb)) (ztMulA
        (ziAbsA jO.gc) wc)
      let q := Nat.add (Nat.add (ztMulA ra wa) (ztMulA rb wb)) (ztMulA rc wc)
      ∀ (j' : J3) (ivb' p0' p1' p2' : SI),
      (jO, ziInfA jO.v (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1)), ziInfA jO.ga ra, ziInfA jO.gb
        rb, ziInfA jO.gc rc) = (j', ivb', p0', p1', p2') →
      (∀ x, boxMemV2 b x → 0 < ups3Fun i0 i1 i2 x) ∧
      J3Encl b i0 i1 i2 (fun x => (ups3Fun i0 i1 i2 x)⁻¹) j' ∧
      (∀ x, boxMemV2 b x → siMem ivb' ((ups3Fun i0 i1 i2 x)⁻¹)) ∧
      (∀ x, boxMemV2 b x → siMem p0' (partial1 i0 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) ∧
      (∀ x, boxMemV2 b x → siMem p1' (partial1 i1 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) ∧
      (∀ x, boxMemV2 b x → siMem p2' (partial1 i2 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) := by
  intro jO hJO _ _ _ _ _ _ _ _ j' ivb' p0' p1' p2' ht
  cases ht
  let hbnd := threeCoordinateBounds hb i0 i1 i2 h01 h02 h12 hJO.diff2 hJO.dep3 hJO.dep3_2
    hJO.v_mem hJO.ga_mem hJO.gb_mem hJO.gc_mem hJO.haa_mem hJO.hba_mem hJO.hca_mem
    hJO.hbb_mem hJO.hcb_mem hJO.hcc_mem
  exact ⟨hposAll, hJO, hbnd.1, hbnd.2.1, hbnd.2.2.1, hbnd.2.2.2⟩

theorem invUps3_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    {j : J3} {ivb p0 p1 p2 : SI}
    (hres : invUps3 ((mkSBox56 b).w.get i0) ((mkSBox56 b).w.get i1) ((mkSBox56 b).w.get i2)
      ((mkSBox56 b).c.get i0) ((mkSBox56 b).c.get i1) ((mkSBox56 b).c.get i2)
      (ziInfA ((mkSBox56 b).c.get i0) ((mkSBox56 b).w.get i0))
      (ziInfA ((mkSBox56 b).c.get i1) ((mkSBox56 b).w.get i1))
      (ziInfA ((mkSBox56 b).c.get i2) ((mkSBox56 b).w.get i2))
      (siMul56K ((mkSBox56 b).c.get i0) ((mkSBox56 b).c.get i0))
      (siMul56K ((mkSBox56 b).c.get i1) ((mkSBox56 b).c.get i1))
      (siMul56K ((mkSBox56 b).c.get i2) ((mkSBox56 b).c.get i2))
      (siMul56K (ziInfA ((mkSBox56 b).c.get i0) ((mkSBox56 b).w.get i0)) (ziInfA ((mkSBox56 b).c.get
        i0) ((mkSBox56 b).w.get i0)))
      (siMul56K (ziInfA ((mkSBox56 b).c.get i1) ((mkSBox56 b).w.get i1)) (ziInfA ((mkSBox56 b).c.get
        i1) ((mkSBox56 b).w.get i1)))
      (siMul56K (ziInfA ((mkSBox56 b).c.get i2) ((mkSBox56 b).w.get i2)) (ziInfA ((mkSBox56 b).c.get
        i2) ((mkSBox56 b).w.get i2)))
      = some (j, ivb, p0, p1, p2)) :
    (∀ x, boxMemV2 b x → 0 < ups3Fun i0 i1 i2 x) ∧
    J3Encl b i0 i1 i2 (fun x => (ups3Fun i0 i1 i2 x)⁻¹) j ∧
    (∀ x, boxMemV2 b x → siMem ivb ((ups3Fun i0 i1 i2 x)⁻¹)) ∧
    (∀ x, boxMemV2 b x → siMem p0 (partial1 i0 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) ∧
    (∀ x, boxMemV2 b x → siMem p1 (partial1 i1 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) ∧
    (∀ x, boxMemV2 b x → siMem p2 (partial1 i2 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) := by
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hv
  have hm := sBoxOk_mid_mem hb
  have hδ : ∀ x, boxMemV2 b x → ∀ k : Fin 6, |x k - boxMidV2 b k| ≤ (box.w.get k : ℝ) / (pSNat56 :
    ℝ) :=
    fun x hx => sBoxOk_delta_bound hb hx
  have hY : ∀ x, boxMemV2 b x → ∀ k : Fin 6, siMem (ziInfA (box.c.get k) (box.w.get k)) (x k) :=
    fun x hx k => siMem_ziInfA (hb.c_mem k) (hδ x hx k)
  have hX : ∀ x, boxMemV2 b x → ∀ k : Fin 6, siMem (siMul56K (ziInfA (box.c.get k) (box.w.get k))
    (ziInfA (box.c.get k) (box.w.get k))) (x k * x k) :=
    fun x hx k => siMem_mul56K (hY x hx k) (hY x hx k)
  have hup_d2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (ups3Fun i0 i1 i2) x := fun x _ =>
    (contDiff_ups3Fun i0 i1 i2).contDiffAt
  have hup_dep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → partial1 k (ups3Fun i0 i1 i2)
    x = 0 := fun x _ k h0 h1 h2 => by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp [h0, h1, h2]
  have hup_dep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2)
    → partial2 j i (ups3Fun i0 i1 i2) x = 0 := fun x _ i j h => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    · split_ifs <;> rfl
  have hxa := siMem_mul56K (hb.c_mem i0) (hb.c_mem i0)
  have hxb := siMem_mul56K (hb.c_mem i1) (hb.c_mem i1)
  have hxc := siMem_mul56K (hb.c_mem i2) (hb.c_mem i2)
  let ya := box.c.get i0; let yb := box.c.get i1; let yc := box.c.get i2
  let Ya := ziInfA ya (box.w.get i0); let Yb := ziInfA yb (box.w.get i1); let Yc := ziInfA yc
    (box.w.get i2)
  let xa := siMul56K ya ya; let xb := siMul56K yb yb; let xc := siMul56K yc yc
  let Xa := siMul56K Ya Ya; let Xb := siMul56K Yb Yb; let Xc := siMul56K Yc Yc
  have hup_v : siMem (siSubK (siDblK (siDblK (siMul56K xa xb))) (siMul56K (siSubK (siAddK xa xb) xc)
    (siSubK (siAddK xa xb) xc))) (ups3Fun i0 i1 i2 (boxMidV2 b)) := by
    convert siMem_subK (siMem_dblK (siMem_dblK (siMem_mul56K hxa hxb)))
      (siMem_mul56K (siMem_subK (siMem_addK hxa hxb) hxc) (siMem_subK (siMem_addK hxa hxb) hxc))
        using 1
    unfold ups3Fun upsX; ring
  have hup_ga : siMem (siDblK (siDblK (siMul56K ya (siSubK (siAddK xb xc) xa)))) (partial1 i0
    (ups3Fun i0 i1 i2) (boxMidV2 b)) := by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp only [↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i0) (siMem_subK (siMem_addK hxb hxc)
      hxa))) using 1; ring
  have hup_gb : siMem (siDblK (siDblK (siMul56K yb (siSubK (siAddK xa xc) xb)))) (partial1 i1
    (ups3Fun i0 i1 i2) (boxMidV2 b)) := by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp only [h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i1) (siMem_subK (siMem_addK hxa hxc)
      hxb))) using 1; ring
  have hup_gc : siMem (siDblK (siDblK (siMul56K yc (siSubK (siAddK xa xb) xc)))) (partial1 i2
    (ups3Fun i0 i1 i2) (boxMidV2 b)) := by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i2) (siMem_subK (siMem_addK hxa hxb)
      hxc))) using 1; ring
  have hup_haa : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siSubK (siAddK Xb Xc) (siAddK (siDblK
    Xa) Xa)))) (partial2 i0 i0 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX ξ hξ i1) (hX ξ hξ i2)) (siMem_addK
      (siMem_dblK (hX ξ hξ i0)) (hX ξ hξ i0)))) using 1; ring
  have hup_hbb : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siSubK (siAddK Xa Xc) (siAddK (siDblK
    Xb) Xb)))) (partial2 i1 i1 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX ξ hξ i0) (hX ξ hξ i2)) (siMem_addK
      (siMem_dblK (hX ξ hξ i1)) (hX ξ hξ i1)))) using 1; ring
  have hup_hcc : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siSubK (siAddK Xa Xb) (siAddK (siDblK
    Xc) Xc)))) (partial2 i2 i2 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX ξ hξ i0) (hX ξ hξ i1)) (siMem_addK
      (siMem_dblK (hX ξ hξ i2)) (hX ξ hξ i2)))) using 1; ring
  have hup_hab : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siDblK (siMul56K Ya Yb)))) (partial2 i0
    i1 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ i0) (hY ξ hξ i1)))) using 1;
      ring
  have hup_hac : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siDblK (siMul56K Ya Yc)))) (partial2 i0
    i2 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ i0) (hY ξ hξ i2)))) using 1;
      ring
  have hup_hbc : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siDblK (siMul56K Yb Yc)))) (partial2 i1
    i2 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ i1) (hY ξ hξ i2)))) using 1;
      ring
  obtain ⟨hvb, hpa, hpb, hpc⟩ :=
    threeCoordinateBounds hb i0 i1 i2 h01 h02 h12 hup_d2 hup_dep1 hup_dep2
      hup_v hup_ga hup_gb hup_gc hup_haa hup_hab hup_hac hup_hbb hup_hbc hup_hcc
  have hopt_some : ∀ {α β : Type} {o : Option α} {f : α → Option β} {y : β},
      Option.rec none f o = some y → ∃ x, o = some x ∧ f x = some y := fun {α β o f y} h => by
    cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩
  unfold invUps3 at hres
  obtain ⟨iv, hV_eq, hres2⟩ := hopt_some hres
  obtain ⟨ib, hB_eq, hres3⟩ := hopt_some hres2
  have htuple := Option.some.inj hres3
  rw [siInvPos56K_eq] at hV_eq hB_eq
  obtain ⟨hposM, hiv⟩ := siMem_invPos56 hV_eq hup_v
  have hposAll : ∀ x, boxMemV2 b x → 0 < ups3Fun i0 i1 i2 x := fun x hx => (siMem_invPos56 hB_eq
    (hvb x hx)).1
  have hinv_d2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x := fun x hx
    =>
    (contDiffAt_inv ℝ (ne_of_gt (hposAll x hx))).comp x (hup_d2 x hx)
  have hp1_eq : ∀ x, boxMemV2 b x → ∀ k,
      partial1 k (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x =
        partial1 k (ups3Fun i0 i1 i2) x * -((ups3Fun i0 i1 i2 x)⁻¹ * (ups3Fun i0 i1 i2 x)⁻¹) := fun
          x hx k => by
    change partial1 k ((fun s : ℝ => s⁻¹) ∘ ups3Fun i0 i1 i2) x = _
    rw [partial1_comp (contDiffAt_inv (n := 1) ℝ (ne_of_gt (hposAll x hx)))
      ((hup_d2 x hx).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)) k, deriv_inv_a (ne_of_gt
        (hposAll x hx)), mul_comm]
  have hp2_eq : ∀ ξ, boxMemV2 b ξ → ∀ i j',
      partial2 j' i (fun y => (ups3Fun i0 i1 i2 y)⁻¹) ξ =
        (partial1 j' (ups3Fun i0 i1 i2) ξ * (((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹ *
          (ups3Fun i0 i1 i2 ξ)⁻¹) +
          ((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹))) * partial1 i
            (ups3Fun i0 i1 i2) ξ +
        partial2 j' i (ups3Fun i0 i1 i2) ξ * -((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹) :=
          fun ξ hξ i j' => by
    change partial2 j' i ((fun s : ℝ => s⁻¹) ∘ ups3Fun i0 i1 i2) ξ = _
    rw [partial2_comp (contDiffAt_inv (n := 2) ℝ (ne_of_gt (hposAll ξ hξ))) (hup_d2 ξ hξ) j' i,
        deriv_inv_a (ne_of_gt (hposAll ξ hξ)), deriv2_inv_a (ne_of_gt (hposAll ξ hξ))]; ring
  let ga := siDblK (siDblK (siMul56K ya (siSubK (siAddK xb xc) xa)))
  let gb := siDblK (siDblK (siMul56K yb (siSubK (siAddK xa xc) xb)))
  let gc := siDblK (siDblK (siMul56K yc (siSubK (siAddK xa xb) xc)))
  let haa := siDblK (siDblK (siSubK (siAddK Xb Xc) (siAddK (siDblK Xa) Xa)))
  let hbb := siDblK (siDblK (siSubK (siAddK Xa Xc) (siAddK (siDblK Xb) Xb)))
  let hcc := siDblK (siDblK (siSubK (siAddK Xa Xb) (siAddK (siDblK Xc) Xc)))
  let hab := siDblK (siDblK (siDblK (siMul56K Ya Yb)))
  let hac := siDblK (siDblK (siDblK (siMul56K Ya Yc)))
  let hbc := siDblK (siDblK (siDblK (siMul56K Yb Yc)))
  let ra := Nat.add (Nat.add (ztMulA (ziAbsA haa) (box.w.get i0)) (ztMulA (ziAbsA hab) (box.w.get
    i1))) (ztMulA (ziAbsA hac) (box.w.get i2))
  let rb := Nat.add (Nat.add (ztMulA (ziAbsA hab) (box.w.get i0)) (ztMulA (ziAbsA hbb) (box.w.get
    i1))) (ztMulA (ziAbsA hbc) (box.w.get i2))
  let rc := Nat.add (Nat.add (ztMulA (ziAbsA hac) (box.w.get i0)) (ztMulA (ziAbsA hbc) (box.w.get
    i1))) (ztMulA (ziAbsA hcc) (box.w.get i2))
  let pa := ziInfA ga ra; let pb := ziInfA gb rb; let pc := ziInfA gc rc
  let ib2 := siMul56K ib ib; let uFv := siNegK (siMul56K iv iv)
  let uFb := siNegK ib2; let uSb := siDblK (siMul56K ib2 ib)
  let sa := siMul56K pa uSb; let sb := siMul56K pb uSb; let sc := siMul56K pc uSb
  let jOut : J3 := ⟨iv, siMul56K ga uFv, siMul56K gb uFv, siMul56K gc uFv,
    siAddK (siMul56K sa pa) (siMul56K haa uFb), siAddK (siMul56K sa pb) (siMul56K hab uFb),
    siAddK (siMul56K sb pb) (siMul56K hbb uFb), siAddK (siMul56K sa pc) (siMul56K hac uFb),
    siAddK (siMul56K sb pc) (siMul56K hbc uFb), siAddK (siMul56K sc pc) (siMul56K hcc uFb)⟩
  have huFv_m : siMem uFv (-((ups3Fun i0 i1 i2 (boxMidV2 b))⁻¹ * (ups3Fun i0 i1 i2 (boxMidV2 b))⁻¹))
    :=
    siMem_negK (siMem_mul56K hiv hiv)
  have hbm_all : ∀ ξ, boxMemV2 b ξ → siMem ib (ups3Fun i0 i1 i2 ξ)⁻¹ := fun ξ hξ =>
    (siMem_invPos56 hB_eq (hvb ξ hξ)).2
  have hh_mk : ∀ {a b' : Fin 6} {p1a p1b hij : SI},
      (∀ ξ, boxMemV2 b ξ → siMem p1a (partial1 a (ups3Fun i0 i1 i2) ξ)) →
      (∀ ξ, boxMemV2 b ξ → siMem p1b (partial1 b' (ups3Fun i0 i1 i2) ξ)) →
      (∀ ξ, boxMemV2 b ξ → siMem hij (partial2 a b' (ups3Fun i0 i1 i2) ξ)) →
      ∀ ξ, boxMemV2 b ξ →
        siMem (siAddK (siMul56K (siMul56K p1a uSb) p1b) (siMul56K hij uFb))
              (partial2 a b' (fun y => (ups3Fun i0 i1 i2 y)⁻¹) ξ) := by
    intro a b' p1a p1b hij hpa' hpb' hhij ξ hξ
    have hbm := hbm_all ξ hξ
    have hbm2 : siMem ib2 ((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹) := siMem_mul56K hbm hbm
    have huSb_m : siMem uSb (((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2
      ξ)⁻¹) +
        ((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹)) :=
      siMem_dblK (siMem_mul56K hbm2 hbm)
    have huFb_m : siMem uFb (-((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹)) := siMem_negK hbm2
    rw [hp2_eq ξ hξ b' a]
    exact siMem_addK (siMem_mul56K (siMem_mul56K (hpa' ξ hξ) huSb_m) (hpb' ξ hξ))
      (siMem_mul56K (hhij ξ hξ) huFb_m)
  have hJ : J3Encl b i0 i1 i2 (fun x => (ups3Fun i0 i1 i2 x)⁻¹) jOut := {
    diff2 := hinv_d2
    dep3 := fun x hx k h0 h1 h2 => by rw [hp1_eq x hx k, hup_dep1 x hx k h0 h1 h2, zero_mul]
    dep3_2 := fun x hx i j' h => by
      rw [hp2_eq x hx i j']
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [hup_dep1 x hx i h0 h1 h2, hup_dep2 x hx i j' (Or.inl ⟨h0, h1, h2⟩)]; ring
      · rw [hup_dep1 x hx j' h0 h1 h2, hup_dep2 x hx i j' (Or.inr ⟨h0, h1, h2⟩)]; ring
    v_mem := hiv
    ga_mem := by rw [hp1_eq _ hm]; exact siMem_mul56K hup_ga huFv_m
    gb_mem := by rw [hp1_eq _ hm]; exact siMem_mul56K hup_gb huFv_m
    gc_mem := by rw [hp1_eq _ hm]; exact siMem_mul56K hup_gc huFv_m
    haa_mem := hh_mk hpa hpa hup_haa
    hba_mem := hh_mk hpa hpb hup_hab
    hbb_mem := hh_mk hpb hpb hup_hbb
    hca_mem := hh_mk hpa hpc hup_hac
    hcb_mem := hh_mk hpb hpc hup_hbc
    hcc_mem := hh_mk hpc hpc hup_hcc
  }
  exact invUps3_enclosure_from_jet hb i0 i1 i2 h01 h02 h12 hposAll jOut hJ j ivb p0 p1 p2 htuple

end Kepler.Nli.Engines.RestCompact
