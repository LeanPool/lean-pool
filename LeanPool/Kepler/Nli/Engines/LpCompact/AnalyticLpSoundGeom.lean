/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSoundBase
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import LeanPool.Kepler.Nli.Engines.OxCompact.Y4MonoBase

/-!
# Analytic Lp Sound Geom

Kepler.Nli.Engines.LpCompact.AnalyticLpSoundGeom — Analytic Geometry & Trig Soundness
for `AnalyticLpCore` (polynomials, `sqrtUps3`, `mulSu126_135`, `mkD4AJ`, `mkDeltaAJ`,
`mkTwoEulerAAJ`, `evalDihMobiusL`).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB tBox qrToQ qrToQ_def
  deltaXY dXPartY dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5 dihYPerm)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators


/-! ## 1. Elementary Helpers & Linear / Polynomial Enclosures -/

/-- Reuse the shared analytic operation `AnalyticBase56.opt_some` in the certificate checker. -/
abbrev optSomeLp := @AnalyticBase56.opt_some

theorem qrToQ_real_lp (q : QR) : (OxCompact.qrToQ q : ℝ) = (q.n : ℝ) / ((q.d + 1 : Nat) : ℝ) := by
  rw [OxCompact.qrToQ_def]; push_cast; rfl

/-- Reuse the shared analytic operation `AnalyticBase56.fin6_cases` in the certificate checker. -/
abbrev fin6CasesLp := @AnalyticBase56.fin6_cases
/-- Reuse the shared analytic operation `AnalyticBase56.hasFDerivAt_coord6` in the certificate
checker. -/
abbrev hasFDerivAtCoord6 := @AnalyticBase56.hasFDerivAtCoord6
/-- Reuse the shared analytic operation `AnalyticBase56.hasFDerivAt_sq6` in the certificate
checker. -/
abbrev hasFDerivAtSq6 := @AnalyticBase56.hasFDerivAtSq6
/-- Reuse the shared analytic operation `AnalyticBase56.partial1_coord6` in the certificate
checker. -/
abbrev partial1Coord6 := @AnalyticBase56.partial1Coord6
/-- Reuse the shared analytic operation `AnalyticBase56.partial2_coord6` in the certificate
checker. -/
abbrev partial2Coord6 := @AnalyticBase56.partial2Coord6
/-- Reuse the shared analytic operation `AnalyticBase56.contDiff_coord6` in the certificate
checker. -/
abbrev contDiffCoord6Lp := @AnalyticBase56.contDiffCoord6
/-- Reuse the shared analytic operation `AnalyticBase56.partial1_const6` in the certificate
checker. -/
abbrev partial1ConstLp := @AnalyticBase56.partial1_const6
/-- Reuse the shared analytic operation `AnalyticBase56.partial2_const6` in the certificate
checker. -/
abbrev partial2ConstLp := @AnalyticBase56.partial2_const6
/-- Reuse the shared analytic operation `AnalyticBase56.partial1_sq_coord6` in the certificate
checker. -/
abbrev partial1SqCoord6 := @AnalyticBase56.partial1SqCoord6
/-- Reuse the shared analytic operation `AnalyticBase56.partial2_sq_coord6` in the certificate
checker. -/
abbrev partial2SqCoord6 := @AnalyticBase56.partial2SqCoord6

theorem siMem_sum6_lin {b : CBox6} (c0 : ℝ) (g : Fin 6 → ℝ) {c0I : SI} {gI : Fin 6 → SI}
    (hc0 : siMem c0I c0) (hg : ∀ k, siMem (gI k) (g k)) (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let c := box.c; let w := box.w
    let uv := siAddK c0I
      (siAddK (siAddK (siAddK (siMul56K c.c0 (gI 0)) (siMul56K c.c1 (gI 1))) (siMul56K c.c2 (gI 2)))
              (siAddK (siAddK (siMul56K c.c3 (gI 3)) (siMul56K c.c4 (gI 4))) (siMul56K c.c5 (gI
                5))))
    let ur := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL (gI 0)) w.w0) (ztMulL (ziAbsL (gI 1)) w.w1))
                               (Nat.add (ztMulL (ziAbsL (gI 2)) w.w2) (ztMulL (ziAbsL (gI 3))
                                 w.w3)))
                      (Nat.add (ztMulL (ziAbsL (gI 4)) w.w4) (ztMulL (ziAbsL (gI 5)) w.w5))
    siMem uv (c0 + ∑ k : Fin 6, boxMidV2 b k * g k) ∧
    (∀ x, boxMemV2 b x → siMem (ziInfL uv ur) (c0 + ∑ k : Fin 6, x k * g k)) := by
  intro box c w uv ur
  have hb : SBoxOk box b := mkSBox56_ok hv
  have huv : siMem uv (c0 + ∑ k : Fin 6, boxMidV2 b k * g k) := by
    have hsum : (∑ k : Fin 6, boxMidV2 b k * g k) =
        ((boxMidV2 b 0 * g 0 + boxMidV2 b 1 * g 1) + boxMidV2 b 2 * g 2) +
        ((boxMidV2 b 3 * g 3 + boxMidV2 b 4 * g 4) + boxMidV2 b 5 * g 5) := by
      rw [Fin.sum_univ_six]; ring
    rw [hsum]
    exact siMemAddK hc0
      (siMemAddK (siMemAddK (siMemAddK (siMemMul56K (hb.c_mem 0) (hg 0)) (siMemMul56K (hb.c_mem
        1) (hg 1)))
                              (siMemMul56K (hb.c_mem 2) (hg 2)))
                  (siMemAddK (siMemAddK (siMemMul56K (hb.c_mem 3) (hg 3)) (siMemMul56K (hb.c_mem
                    4) (hg 4)))
                              (siMemMul56K (hb.c_mem 5) (hg 5))))
  refine ⟨huv, fun x hx => siMem_ziInfL huv ?_⟩
  have hdiff : (c0 + ∑ k : Fin 6, x k * g k) - (c0 + ∑ k : Fin 6, boxMidV2 b k * g k) =
      ∑ k : Fin 6, (x k - boxMidV2 b k) * g k := by
    rw [show (c0 + ∑ k : Fin 6, x k * g k) - (c0 + ∑ k : Fin 6, boxMidV2 b k * g k) =
        ∑ k : Fin 6, (x k * g k - boxMidV2 b k * g k) by
      rw [Finset.sum_sub_distrib]; ring]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  have hbd := ztSum6BoundLp (fun k => box.w.get k) (fun k => ziAbsL (gI k))
    (fun k => x k - boxMidV2 b k) g (sBoxOk_delta_bound hb hx)
    (fun k => by rw [ziAbsL_eq]; exact siMem_abs (hg k))
  simpa [ur, SBoxW.get] using hbd

theorem aEncl_lin6_comp {b : CBox6} (c0 : ℝ) (g : Fin 6 → ℝ) (u : ℝ → ℝ)
    {c0I : SI} {gI : Fin 6 → SI} {uV uFv uFb uSb : SI}
    (hv : boxValidB b.lo b.hi = true)
    (hc0 : siMem c0I c0) (hg : ∀ k, siMem (gI k) (g k))
    (hu : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (c0 + ∑ k : Fin 6, x k * g k))
    (huV : siMem uV (u (c0 + ∑ k : Fin 6, boxMidV2 b k * g k)))
    (huFv : siMem uFv (deriv u (c0 + ∑ k : Fin 6, boxMidV2 b k * g k)))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (c0 + ∑ k : Fin 6, x k * g k)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (c0 + ∑ k : Fin 6, x k * g k))) :
    let s0 := siMul56K uSb (gI 0); let s1 := siMul56K uSb (gI 1); let s2 := siMul56K uSb (gI 2)
    let s3 := siMul56K uSb (gI 3); let s4 := siMul56K uSb (gI 4); let s5 := siMul56K uSb (gI 5)
    AEncl b (fun x => u (c0 + ∑ k : Fin 6, x k * g k))
      ⟨uV,
       ⟨siMul56K uFv (gI 0), siMul56K uFv (gI 1), siMul56K uFv (gI 2),
        siMul56K uFv (gI 3), siMul56K uFv (gI 4), siMul56K uFv (gI 5)⟩,
       ⟨siMul56K s0 (gI 0), siMul56K s0 (gI 1), siMul56K s1 (gI 1),
        siMul56K s0 (gI 2), siMul56K s1 (gI 2), siMul56K s2 (gI 2),
        siMul56K s0 (gI 3), siMul56K s1 (gI 3), siMul56K s2 (gI 3), siMul56K s3 (gI 3),
        siMul56K s0 (gI 4), siMul56K s1 (gI 4), siMul56K s2 (gI 4), siMul56K s3 (gI 4), siMul56K s4
          (gI 4),
        siMul56K s0 (gI 5), siMul56K s1 (gI 5), siMul56K s2 (gI 5), siMul56K s3 (gI 5), siMul56K s4
          (gI 5), siMul56K s5 (gI 5)⟩⟩ := by
  have _ := hc0; have _ := huFb
  set L : (Fin 6 → ℝ) → ℝ := fun x => c0 + ∑ k : Fin 6, x k * g k
  have hL_cd : ∀ x, ContDiffAt ℝ 2 L x := fun x =>
    contDiffAt_const.add (ContDiffAt.sum fun k _ => (contDiffCoord6Lp k).contDiffAt.mul
      contDiffAt_const)
  have hL_p1 : ∀ i x, partial1 i L x = g i := fun i x => by
    have hf : HasFDerivAt L (∑ k : Fin 6, g k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin
      6 => ℝ) k) x := by
      have h0 : HasFDerivAt (fun _ : Fin 6 → ℝ => c0) (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) x :=
        hasFDerivAt_const c0 x
      have hs : HasFDerivAt (fun y : Fin 6 → ℝ => ∑ k : Fin 6, y k * g k)
          (∑ k : Fin 6, g k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x := by
        refine HasFDerivAt.fun_sum fun k _ => ?_
        exact ((hasFDerivAtCoord6 k x).mul_const (g k)).congr_fderiv (by ext v; simp)
      exact (h0.add hs).congr_fderiv (by simp)
    unfold partial1; rw [hf.fderiv]
    have happ : ∀ (s : Finset (Fin 6)) (v : Fin 6 → ℝ),
        (∑ k ∈ s, g k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) v = ∑ k ∈ s,
          g k * v k := fun s v => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    rw [happ, Finset.sum_eq_single i]
    · simp [coord]
    · intro k _ hki; simp [coord, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hL_p2 : ∀ j i x, partial2 j i L x = 0 := fun j i x => by
    unfold partial2; rw [show (fun y => partial1 i L y) = fun _ => g i from funext (hL_p1 i)]; simp
  refine ⟨hv, fun x hx => (hu x hx).comp x (hL_cd x), huV, ?_, ?_⟩
  · intro i
    have hm : boxMemV2 b (boxMidV2 b) := sBoxOk_mid_mem (mkSBox56_ok hv)
    change siMem _ (partial1 i (u ∘ L) (boxMidV2 b))
    rw [partial1_comp ((hu _ hm).of_le (by norm_num)) ((hL_cd _).of_le (by norm_num)) i, hL_p1]
    have h := siMemMul56K huFv (hg i)
    fin_cases i <;> exact h
  · intro i j ξ hξ
    change siMem _ (partial2 j i (u ∘ L) ξ)
    rw [partial2_comp (hu ξ hξ) (hL_cd ξ) j i, hL_p1, hL_p1, hL_p2, mul_zero, add_zero]
    have hs := huSb ξ hξ
    have hpair : ∀ (a b' : Fin 6), siMem (siMul56K (siMul56K uSb (gI a)) (gI b')) (deriv (deriv u)
      (L ξ) * g a * g b') :=
      fun a b' => siMemMul56K (siMemMul56K hs (hg a)) (hg b')
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hpair 0 0
    | ⟨1, _⟩, ⟨0, _⟩ => exact hpair 0 1
    | ⟨0, _⟩, ⟨1, _⟩ => rw [mul_right_comm]; exact hpair 0 1
    | ⟨1, _⟩, ⟨1, _⟩ => exact hpair 1 1
    | ⟨2, _⟩, ⟨0, _⟩ => exact hpair 0 2
    | ⟨0, _⟩, ⟨2, _⟩ => rw [mul_right_comm]; exact hpair 0 2
    | ⟨2, _⟩, ⟨1, _⟩ => exact hpair 1 2
    | ⟨1, _⟩, ⟨2, _⟩ => rw [mul_right_comm]; exact hpair 1 2
    | ⟨2, _⟩, ⟨2, _⟩ => exact hpair 2 2
    | ⟨3, _⟩, ⟨0, _⟩ => exact hpair 0 3
    | ⟨0, _⟩, ⟨3, _⟩ => rw [mul_right_comm]; exact hpair 0 3
    | ⟨3, _⟩, ⟨1, _⟩ => exact hpair 1 3
    | ⟨1, _⟩, ⟨3, _⟩ => rw [mul_right_comm]; exact hpair 1 3
    | ⟨3, _⟩, ⟨2, _⟩ => exact hpair 2 3
    | ⟨2, _⟩, ⟨3, _⟩ => rw [mul_right_comm]; exact hpair 2 3
    | ⟨3, _⟩, ⟨3, _⟩ => exact hpair 3 3
    | ⟨4, _⟩, ⟨0, _⟩ => exact hpair 0 4
    | ⟨0, _⟩, ⟨4, _⟩ => rw [mul_right_comm]; exact hpair 0 4
    | ⟨4, _⟩, ⟨1, _⟩ => exact hpair 1 4
    | ⟨1, _⟩, ⟨4, _⟩ => rw [mul_right_comm]; exact hpair 1 4
    | ⟨4, _⟩, ⟨2, _⟩ => exact hpair 2 4
    | ⟨2, _⟩, ⟨4, _⟩ => rw [mul_right_comm]; exact hpair 2 4
    | ⟨4, _⟩, ⟨3, _⟩ => exact hpair 3 4
    | ⟨3, _⟩, ⟨4, _⟩ => rw [mul_right_comm]; exact hpair 3 4
    | ⟨4, _⟩, ⟨4, _⟩ => exact hpair 4 4
    | ⟨5, _⟩, ⟨0, _⟩ => exact hpair 0 5
    | ⟨0, _⟩, ⟨5, _⟩ => rw [mul_right_comm]; exact hpair 0 5
    | ⟨5, _⟩, ⟨1, _⟩ => exact hpair 1 5
    | ⟨1, _⟩, ⟨5, _⟩ => rw [mul_right_comm]; exact hpair 1 5
    | ⟨5, _⟩, ⟨2, _⟩ => exact hpair 2 5
    | ⟨2, _⟩, ⟨5, _⟩ => rw [mul_right_comm]; exact hpair 2 5
    | ⟨5, _⟩, ⟨3, _⟩ => exact hpair 3 5
    | ⟨3, _⟩, ⟨5, _⟩ => rw [mul_right_comm]; exact hpair 3 5
    | ⟨5, _⟩, ⟨4, _⟩ => exact hpair 4 5
    | ⟨4, _⟩, ⟨5, _⟩ => rw [mul_right_comm]; exact hpair 4 5
    | ⟨5, _⟩, ⟨5, _⟩ => exact hpair 5 5

/-! ## 2. Trig Polynomial Derivatives & Enclosures -/

private noncomputable def negSin11D1 (t : ℝ) : ℝ :=
  -1 + t * t * (1 / 2 + t * t * (-1 / 24 + t * t * (1 / 720 + t * t * (-1 / 40320 + t * t * (1 /
    3628800)))))

private noncomputable def negSin11D2R (t : ℝ) : ℝ :=
  t * (1 + t * t * (-1 / 6 + t * t * (1 / 120 + t * t * (-1 / 5040 + t * t * (1 / 362880)))))

private theorem hasDerivAt_negSinPoly11 (t : ℝ) :
    HasDerivAt negSinPoly11 (negSin11D1 t) t := by
  have heq : negSinPoly11 = fun s =>
      -s + s ^ 3 / 6 - s ^ 5 / 120 + s ^ 7 / 5040 - s ^ 9 / 362880 + s ^ 11 / 39916800 := by
    funext s; unfold negSinPoly11; ring
  rw [heq]
  have hp := ((((((hasDerivAt_id t).neg.add ((hasDerivAt_pow 3 t).div_const 6)).sub
    ((hasDerivAt_pow 5 t).div_const 120)).add ((hasDerivAt_pow 7 t).div_const 5040)).sub
    ((hasDerivAt_pow 9 t).div_const 362880)).add ((hasDerivAt_pow 11 t).div_const 39916800))
  exact hp.congr_deriv (by unfold negSin11D1; ring)

private theorem hasDerivAt_negSin11D1 (t : ℝ) :
    HasDerivAt negSin11D1 (negSin11D2R t) t := by
  have heq : negSin11D1 = fun s =>
      -1 + s ^ 2 / 2 - s ^ 4 / 24 + s ^ 6 / 720 - s ^ 8 / 40320 + s ^ 10 / 3628800 := by
    funext s; unfold negSin11D1; ring
  rw [heq]
  have hp := ((((((hasDerivAt_const t (-1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 2)).sub
    ((hasDerivAt_pow 4 t).div_const 24)).add ((hasDerivAt_pow 6 t).div_const 720)).sub
    ((hasDerivAt_pow 8 t).div_const 40320)).add ((hasDerivAt_pow 10 t).div_const 3628800))
  exact hp.congr_deriv (by unfold negSin11D2R; ring)

private theorem contDiff_negSinPoly11 : ContDiff ℝ 2 negSinPoly11 := by
  have heq : negSinPoly11 = fun s =>
      -s + s ^ 3 / 6 - s ^ 5 / 120 + s ^ 7 / 5040 - s ^ 9 / 362880 + s ^ 11 / 39916800 := by
    funext s; unfold negSinPoly11; ring
  rw [heq]; fun_prop

private theorem siMem_negSin11VP {tI : SI} {t : ℝ} (ht : siMem tI t) :
    siMem (negSin11VP tI).1 (negSinPoly11 t) ∧ siMem (negSin11VP tI).2 (negSin11D1 t) := by
  have t2 := siMemMul56K ht ht
  refine ⟨?_, ?_⟩
  · unfold negSin11VP negSinPoly11; dsimp only
    exact siMemMul56K ht (siMemAddK (siMemNegK lOne_mem) (siMemMul56K t2 (siMemAddK lInv3_mem
      (siMemMul56K t2 (siMemAddK (by convert siMemNegK lInv5_mem using 1; ring) (siMemMul56K t2
        (siMemAddK lInv7_mem
        (siMemMul56K t2 (siMemAddK (by convert siMemNegK lInv9_mem using 1; ring) (siMemMul56K
          t2 lInv11_mem))))))))))
  · unfold negSin11VP negSin11D1; dsimp only
    exact siMemAddK (siMemNegK lOne_mem) (siMemMul56K t2 (siMemAddK lInv2_mem
      (siMemMul56K t2 (siMemAddK (by convert siMemNegK lInv4_mem using 1; ring) (siMemMul56K t2
        (siMemAddK lInv6_mem
        (siMemMul56K t2 (siMemAddK (by convert siMemNegK lInv8_mem using 1; ring) (siMemMul56K
          t2 lInv10_mem)))))))))

private theorem siMem_negSin11D2 {tI : SI} {t : ℝ} (ht : siMem tI t) :
    siMem (negSin11D2 tI) (negSin11D2R t) := by
  have t2 := siMemMul56K ht ht
  unfold negSin11D2 negSin11D2R
  exact siMemMul56K ht (siMemAddK lOne_mem (siMemMul56K t2 (siMemAddK (by
    convert siMemNegK lInv3_mem using 1
    ring)
    (siMemMul56K t2 (siMemAddK lInv5_mem (siMemMul56K t2 (siMemAddK (by
      convert siMemNegK lInv7_mem using 1
      ring)
      (siMemMul56K t2 lInv9_mem))))))))

private theorem siMem_negSin11D12 {tI : SI} {t : ℝ} (ht : siMem tI t) :
    siMem (negSin11D12 tI).1 (negSin11D1 t) ∧ siMem (negSin11D12 tI).2 (negSin11D2R t) := by
  exact ⟨(siMem_negSin11VP ht).2, siMem_negSin11D2 ht⟩

private noncomputable def cosPoly10D2R (u : ℝ) : ℝ :=
  -1 + u * u * (1 / 2 + u * u * (-1 / 24 + u * u * (1 / 720 + u * u * (-1 / 40320))))

private noncomputable def sinPoly9D1R (u : ℝ) : ℝ :=
  1 + u * u * (-1 / 2 + u * u * (1 / 24 + u * u * (-1 / 720 + u * u * (1 / 40320))))

private noncomputable def sinPoly9D2R (u : ℝ) : ℝ :=
  u * (-1 + u * u * (1 / 6 + u * u * (-1 / 120 + u * u * (1 / 5040))))

private theorem hasDerivAt_cosPoly10 (u : ℝ) : HasDerivAt cosPoly10 (-sinPoly9 u) u := by
  have heq : cosPoly10 = fun s =>
      1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800 := by
    funext s; unfold cosPoly10; ring
  rw [heq]
  exact ((((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
    ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
    ((hasDerivAt_pow 8 u).div_const 40320)).sub ((hasDerivAt_pow 10 u).div_const
      3628800)).congr_deriv
    (by unfold sinPoly9; ring)

private theorem hasDerivAt_sinPoly9 (u : ℝ) : HasDerivAt sinPoly9 (sinPoly9D1R u) u := by
  have heq : sinPoly9 = fun s =>
      s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 := by
    funext s; unfold sinPoly9; ring
  rw [heq]
  exact (((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
    ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)).add
    ((hasDerivAt_pow 9 u).div_const 362880)).congr_deriv (by unfold sinPoly9D1R; ring)

private theorem hasDerivAt_sinPoly9D1 (u : ℝ) : HasDerivAt sinPoly9D1R (sinPoly9D2R u) u := by
  have heq : sinPoly9D1R = fun s =>
      1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 := by
    funext s; unfold sinPoly9D1R; ring
  rw [heq]
  exact (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
    ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
    ((hasDerivAt_pow 8 u).div_const 40320)).congr_deriv (by unfold sinPoly9D2R; ring)

private theorem contDiff_cosPoly10 : ContDiff ℝ 2 cosPoly10 := by
  have heq : cosPoly10 = fun s =>
      1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800 := by
    funext s; unfold cosPoly10; ring
  rw [heq]; fun_prop

private theorem contDiff_sinPoly9 : ContDiff ℝ 2 sinPoly9 := by
  have heq : sinPoly9 = fun s =>
      s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 := by
    funext s; unfold sinPoly9; ring
  rw [heq]; fun_prop

theorem evalNegSin11Lin_encl {b : CBox6} (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (hv : boxValidB b.lo b.hi = true) :
    let res := evalNegSin11Lin (mkSBox56 b) negSign Lc0 Ly remQ
    let f : (Fin 6 → ℝ) → ℝ := fun x =>
      let t := (OxCompact.qrToQ Lc0 : ℝ) + (∑ k : Fin 6, x k * (OxCompact.qrToQ (Ly k) : ℝ)) -
        Real.pi / 2
      if negSign then negSinPoly11 t + (OxCompact.qrToQ remQ : ℝ) else negSinPoly11 t -
        (OxCompact.qrToQ remQ : ℝ)
    AEncl b f res.1 ∧
    (∀ x, boxMemV2 b x → siMem res.2.1 (f x)) ∧
    (∀ i x, boxMemV2 b x → siMem (afgGet res.2.2 i) (partial1 i f x)) := by
  intro res f
  let gR : Fin 6 → ℝ := fun k => (OxCompact.qrToQ (Ly k) : ℝ)
  let gI : Fin 6 → SI := fun k => siPackQR56K (Ly k)
  let c0R : ℝ := (OxCompact.qrToQ Lc0 : ℝ) - Real.pi / 2
  have hg : ∀ k, siMem (gI k) (gR k) := fun k => siMem_packQR56K (Ly k)
  have hlin := siMem_sum6_lin (OxCompact.qrToQ Lc0 : ℝ) gR (siMem_packQR56K Lc0) hg hv
  have htv : siMem (siSubK (siAddK (siPackQR56K Lc0)
      (siAddK (siAddK (siAddK (siMul56K (mkSBox56 b).c.c0 (gI 0)) (siMul56K (mkSBox56 b).c.c1 (gI
        1)))
                      (siMul56K (mkSBox56 b).c.c2 (gI 2)))
              (siAddK (siAddK (siMul56K (mkSBox56 b).c.c3 (gI 3)) (siMul56K (mkSBox56 b).c.c4 (gI
                4)))
                      (siMul56K (mkSBox56 b).c.c5 (gI 5))))) lPi2)
      (c0R + ∑ k : Fin 6, boxMidV2 b k * gR k) := by
    have h := siMemSubK hlin.1 lPi2_mem
    rwa [show (OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, boxMidV2 b k * gR k - Real.pi / 2 =
        c0R + ∑ k : Fin 6, boxMidV2 b k * gR k by dsimp [c0R]; ring] at h
  have htB : ∀ x, boxMemV2 b x →
      siMem (ziInfL (siSubK (siAddK (siPackQR56K Lc0)
        (siAddK (siAddK (siAddK (siMul56K (mkSBox56 b).c.c0 (gI 0)) (siMul56K (mkSBox56 b).c.c1 (gI
          1)))
                        (siMul56K (mkSBox56 b).c.c2 (gI 2)))
                (siAddK (siAddK (siMul56K (mkSBox56 b).c.c3 (gI 3)) (siMul56K (mkSBox56 b).c.c4 (gI
                  4)))
                        (siMul56K (mkSBox56 b).c.c5 (gI 5))))) lPi2)
        (Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL (gI 0)) (mkSBox56 b).w.w0) (ztMulL (ziAbsL (gI
          1)) (mkSBox56 b).w.w1))
                          (Nat.add (ztMulL (ziAbsL (gI 2)) (mkSBox56 b).w.w2) (ztMulL (ziAbsL (gI
                            3)) (mkSBox56 b).w.w3)))
                 (Nat.add (ztMulL (ziAbsL (gI 4)) (mkSBox56 b).w.w4) (ztMulL (ziAbsL (gI 5))
                   (mkSBox56 b).w.w5))))
        (c0R + ∑ k : Fin 6, x k * gR k) := fun x hx =>
    siMem_ziInfL htv (by
      have hbd := ztSum6BoundLp (fun k => (mkSBox56 b).w.get k) (fun k => ziAbsL (gI k))
        (fun k => x k - boxMidV2 b k) gR (sBoxOk_delta_bound (mkSBox56_ok hv) hx)
        (fun k => by rw [ziAbsL_eq]; exact siMem_abs (hg k))
      have hdiff : (c0R + ∑ k : Fin 6, x k * gR k) - (c0R + ∑ k : Fin 6, boxMidV2 b k * gR k) =
          ∑ k : Fin 6, (x k - boxMidV2 b k) * gR k := by
        rw [show (c0R + ∑ k : Fin 6, x k * gR k) - (c0R + ∑ k : Fin 6, boxMidV2 b k * gR k) =
            ∑ k : Fin 6, (x k * gR k - boxMidV2 b k * gR k) by rw [Finset.sum_sub_distrib]; ring]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hdiff]; dsimp only [SBoxW.get] at hbd; exact hbd)
  have hpv := siMem_negSin11VP htv
  let u : ℝ → ℝ := fun t => if negSign then negSinPoly11 t + (OxCompact.qrToQ remQ : ℝ) else
    negSinPoly11 t - (OxCompact.qrToQ remQ : ℝ)
  have hdu : ∀ t, deriv u t = negSin11D1 t := fun t => by
    cases negSign <;> simp only [u, Bool.false_eq_true, ↓reduceIte]
    · exact ((hasDerivAt_negSinPoly11 t).sub_const _).deriv
    · exact ((hasDerivAt_negSinPoly11 t).add_const _).deriv
  have hd2u : ∀ t, deriv (deriv u) t = negSin11D2R t := fun t => by
    rw [show deriv u = negSin11D1 from funext hdu]; exact (hasDerivAt_negSin11D1 t).deriv
  have hA : AEncl b f res.1 := by
    have hcomp : AEncl b (fun x => u (c0R + ∑ k : Fin 6, x k * gR k)) res.1 := by
      cases negSign
      · refine aEncl_lin6_comp c0R gR u hv (siMemSubK (siMem_packQR56K Lc0) lPi2_mem) hg
          (fun _ _ => by simp only [u, Bool.false_eq_true, ↓reduceIte]; exact
            (contDiff_negSinPoly11.sub contDiff_const).contDiffAt)
          (by simp only [u, Bool.false_eq_true, ↓reduceIte]; exact siMemSubK hpv.1 (siMem_packQR56K
            remQ))
          (by rw [hdu]; exact hpv.2)
          (fun x hx => by rw [hdu]; exact (siMem_negSin11VP (htB x hx)).2)
          (fun x hx => by rw [hd2u]; exact siMem_negSin11D2 (htB x hx))
      · refine aEncl_lin6_comp c0R gR u hv (siMemSubK (siMem_packQR56K Lc0) lPi2_mem) hg
          (fun _ _ => by simp only [u, ↓reduceIte]; exact (contDiff_negSinPoly11.add
            contDiff_const).contDiffAt)
          (by simp only [u, ↓reduceIte]; exact siMemAddK hpv.1 (siMem_packQR56K remQ))
          (by rw [hdu]; exact hpv.2)
          (fun x hx => by rw [hdu]; exact (siMem_negSin11VP (htB x hx)).2)
          (fun x hx => by rw [hd2u]; exact siMem_negSin11D2 (htB x hx))
    have hfeq : (fun x => u (c0R + ∑ k : Fin 6, x k * gR k)) = f := by
      funext x; dsimp only [u, f, c0R, gR]
      rw [show (OxCompact.qrToQ Lc0 : ℝ) - Real.pi / 2 + ∑ k : Fin 6, x k * (OxCompact.qrToQ (Ly k)
        : ℝ) =
          (OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, x k * (OxCompact.qrToQ (Ly k) : ℝ) - Real.pi / 2
            by ring]
    rwa [← hfeq]
  refine ⟨hA, fun x hx => (aCalcVBPBL_mem hA hx).1, fun i x hx => (aCalcVBPBL_mem hA hx).2 i⟩

theorem evalCosSinLin_encl {b : CBox6} (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR)
    (hv : boxValidB b.lo b.hi = true) :
    let res := evalCosSinLin (mkSBox56 b) uc0 uy remQ
    let fc : (Fin 6 → ℝ) → ℝ := fun x => cosPoly10 ((OxCompact.qrToQ uc0 : ℝ) + ∑ k : Fin 6, x k *
      (OxCompact.qrToQ (uy k) : ℝ)) - (OxCompact.qrToQ remQ : ℝ)
    let fs : (Fin 6 → ℝ) → ℝ := fun x => sinPoly9 ((OxCompact.qrToQ uc0 : ℝ) + ∑ k : Fin 6, x k *
      (OxCompact.qrToQ (uy k) : ℝ)) + (OxCompact.qrToQ remQ : ℝ)
    (AEncl b fc res.1.1 ∧ (∀ x, boxMemV2 b x → siMem res.1.2.1 (fc x)) ∧ (∀ i x, boxMemV2 b x →
      siMem (afgGet res.1.2.2 i) (partial1 i fc x))) ∧
    (AEncl b fs res.2.1 ∧ (∀ x, boxMemV2 b x → siMem res.2.2.1 (fs x)) ∧ (∀ i x, boxMemV2 b x →
      siMem (afgGet res.2.2.2 i) (partial1 i fs x))) := by
  intro res fc fs
  let gR : Fin 6 → ℝ := fun k => (OxCompact.qrToQ (uy k) : ℝ)
  let gI : Fin 6 → SI := fun k => siPackQR56K (uy k)
  have hg : ∀ k, siMem (gI k) (gR k) := fun k => siMem_packQR56K (uy k)
  have hlin := siMem_sum6_lin (OxCompact.qrToQ uc0 : ℝ) gR (siMem_packQR56K uc0) hg hv
  have hcu := hlin.1; have huB := hlin.2
  have u2 := siMemMul56K hcu hcu
  have uB2 := fun x hx => siMemMul56K (huB x hx) (huB x hx)
  have hcV := siMemAddK lOne_mem (siMemMul56K u2 (siMemAddK (by
        convert siMemNegK lInv2_mem using 1) (siMemMul56K u2
    (siMemAddK lInv4_mem (siMemMul56K u2 (siMemAddK (by convert siMemNegK lInv6_mem using 1)
      (siMemMul56K u2 (siMemAddK lInv8_mem (siMemMul56K u2 (by
        convert siMemNegK lInv10_mem using 1))))))))))
  have hsV := siMemMul56K hcu (siMemAddK lOne_mem (siMemMul56K u2 (siMemAddK (by
    convert siMemNegK lInv3_mem using 1)
    (siMemMul56K u2 (siMemAddK lInv5_mem (siMemMul56K u2 (siMemAddK (by
      convert siMemNegK lInv7_mem using 1)
      (siMemMul56K u2 lInv9_mem))))))))
  have hsdV := siMemAddK lOne_mem (siMemMul56K u2 (siMemAddK (by
        convert siMemNegK lInv2_mem using 1) (siMemMul56K u2
    (siMemAddK lInv4_mem (siMemMul56K u2 (siMemAddK (by convert siMemNegK lInv6_mem using 1)
      (siMemMul56K u2 lInv8_mem)))))))
  have hsdB : ∀ x, boxMemV2 b x → siMem _ (sinPoly9D1R ((OxCompact.qrToQ uc0 : ℝ) + ∑ k : Fin 6, x k
    * gR k)) := fun x hx => by
    unfold sinPoly9D1R
    exact siMemAddK lOne_mem (siMemMul56K (uB2 x hx) (siMemAddK (by
        convert siMemNegK lInv2_mem using 1
        ring) (siMemMul56K (uB2 x hx)
      (siMemAddK lInv4_mem (siMemMul56K (uB2 x hx) (siMemAddK (by
        convert siMemNegK lInv6_mem using 1
        ring)
        (siMemMul56K (uB2 x hx) lInv8_mem)))))))
  have hcd2B : ∀ x, boxMemV2 b x → siMem _ (cosPoly10D2R ((OxCompact.qrToQ uc0 : ℝ) + ∑ k : Fin 6, x
    k * gR k)) := fun x hx => by
    unfold cosPoly10D2R
    exact siMemAddK (siMemNegK lOne_mem) (siMemMul56K (uB2 x hx) (siMemAddK lInv2_mem
      (siMemMul56K (uB2 x hx)
      (siMemAddK (by convert siMemNegK lInv4_mem using 1; ring) (siMemMul56K (uB2 x hx)
        (siMemAddK lInv6_mem
        (siMemMul56K (uB2 x hx) (by convert siMemNegK lInv8_mem using 1; ring))))))))
  have hsd2B : ∀ x, boxMemV2 b x → siMem _ (sinPoly9D2R ((OxCompact.qrToQ uc0 : ℝ) + ∑ k : Fin 6, x
    k * gR k)) := fun x hx => by
    unfold sinPoly9D2R
    exact siMemMul56K (huB x hx) (siMemAddK (siMemNegK lOne_mem) (siMemMul56K (uB2 x hx)
      (siMemAddK lInv3_mem (siMemMul56K (uB2 x hx) (siMemAddK (by
        convert siMemNegK lInv5_mem using 1
        ring)
        (siMemMul56K (uB2 x hx) lInv7_mem))))))
  have hcd1 : ∀ t, deriv (fun s => cosPoly10 s - (OxCompact.qrToQ remQ : ℝ)) t = -sinPoly9 t :=
    fun t => ((hasDerivAt_cosPoly10 t).sub_const _).deriv
  have hcd2 : ∀ t, deriv (deriv (fun s => cosPoly10 s - (OxCompact.qrToQ remQ : ℝ))) t =
    cosPoly10D2R t := fun t => by
    rw [show deriv (fun s => cosPoly10 s - (OxCompact.qrToQ remQ : ℝ)) = fun s => -sinPoly9 s from
      funext hcd1]
    exact ((hasDerivAt_sinPoly9 t).neg.congr_deriv (by unfold sinPoly9D1R cosPoly10D2R; ring)).deriv
  have hsd1 : ∀ t, deriv (fun s => sinPoly9 s + (OxCompact.qrToQ remQ : ℝ)) t = sinPoly9D1R t :=
    fun t => ((hasDerivAt_sinPoly9 t).add_const _).deriv
  have hsd2 : ∀ t, deriv (deriv (fun s => sinPoly9 s + (OxCompact.qrToQ remQ : ℝ))) t = sinPoly9D2R
    t := fun t => by
    rw [show deriv (fun s => sinPoly9 s + (OxCompact.qrToQ remQ : ℝ)) = sinPoly9D1R from funext
      hsd1]
    exact (hasDerivAt_sinPoly9D1 t).deriv
  have hAc : AEncl b fc res.1.1 := by
    have hcomp := aEncl_lin6_comp (OxCompact.qrToQ uc0 : ℝ) gR (fun s => cosPoly10 s -
      (OxCompact.qrToQ remQ : ℝ))
      hv (siMem_packQR56K uc0) hg
      (fun _ _ => (contDiff_cosPoly10.sub contDiff_const).contDiffAt)
      (siMemSubK (by convert hcV using 1; unfold cosPoly10; ring) (siMem_packQR56K remQ))
      (by rw [hcd1]; exact siMemNegK (by convert hsV using 1; unfold sinPoly9; ring))
      (fun x hx => by
        rw [hcd1]; unfold sinPoly9
        exact siMemNegK (siMemMul56K (huB x hx) (siMemAddK lOne_mem (siMemMul56K (uB2 x hx)
          (siMemAddK (by convert siMemNegK lInv3_mem using 1; ring) (siMemMul56K (uB2 x hx)
            (siMemAddK lInv5_mem
            (siMemMul56K (uB2 x hx) (siMemAddK (by convert siMemNegK lInv7_mem using 1; ring)
              (siMemMul56K (uB2 x hx) lInv9_mem))))))))))
      (fun x hx => by rw [hcd2]; exact hcd2B x hx)
    exact hcomp
  have hAs : AEncl b fs res.2.1 := by
    have hcomp := aEncl_lin6_comp (OxCompact.qrToQ uc0 : ℝ) gR (fun s => sinPoly9 s +
      (OxCompact.qrToQ remQ : ℝ))
      hv (siMem_packQR56K uc0) hg
      (fun _ _ => (contDiff_sinPoly9.add contDiff_const).contDiffAt)
      (siMemAddK (by convert hsV using 1; unfold sinPoly9; ring) (siMem_packQR56K remQ))
      (by rw [hsd1]; convert hsdV using 1; unfold sinPoly9D1R; ring)
      (fun x hx => by rw [hsd1]; exact hsdB x hx)
      (fun x hx => by rw [hsd2]; exact hsd2B x hx)
    exact hcomp
  exact ⟨⟨hAc, fun x hx => (aCalcVBPBL_mem hAc hx).1, fun i x hx => (aCalcVBPBL_mem hAc hx).2 i⟩,
         ⟨hAs, fun x hx => (aCalcVBPBL_mem hAs hx).1, fun i x hx => (aCalcVBPBL_mem hAs hx).2 i⟩⟩

private theorem negSin11_rhazim_enclosure {b : CBox6} (remQ : QR)
    {tF f : (Fin 6 → ℝ) → ℝ} (hv : boxValidB b.lo b.hi = true)
    (hfeq : (fun x => -(OxCompact.qrToQ remQ : ℝ) + negSinPoly11 (tF x)) = f)
    (hzero : ∀ j i, i ≠ 0 → j ≠ 0 → ∀ x, boxMemV2 b x → partial2 j i tF x = 0) :
    let box := mkSBox56 b
    ∀ (tAO : AJ) (tVB : SI) (pO : AFG),
      AEncl b tF tAO →
      (∀ i x, boxMemV2 b x → siMem (afgGet pO i) (partial1 i tF x)) →
      (∀ x, boxMemV2 b x → siMem (negSin11D12 tVB).1 (negSin11D1 (tF x)) ∧ siMem (negSin11D12 tVB).2
        (negSin11D2R (tF x))) →
      let d1B := (negSin11D12 tVB).1; let d2B := (negSin11D12 tVB).2
      let s0 := siMul56K d2B pO.g0; let s1 := siMul56K d2B pO.g1; let s2 := siMul56K d2B pO.g2
      let s3 := siMul56K d2B pO.g3; let s4 := siMul56K d2B pO.g4; let s5 := siMul56K d2B pO.g5
      let H : AFH :=
        ⟨siAddK (siMul56K s0 pO.g0) (siMul56K tAO.h.h00 d1B), siAddK (siMul56K s0 pO.g1) (siMul56K
          tAO.h.h10 d1B), siMul56K s1 pO.g1, siAddK (siMul56K s0 pO.g2) (siMul56K tAO.h.h20 d1B),
          siMul56K s1 pO.g2, siMul56K s2 pO.g2, siAddK (siMul56K s0 pO.g3) (siMul56K tAO.h.h30 d1B),
          siMul56K s1 pO.g3, siMul56K s2 pO.g3, siMul56K s3 pO.g3, siAddK (siMul56K s0 pO.g4)
          (siMul56K tAO.h.h40 d1B), siMul56K s1 pO.g4, siMul56K s2 pO.g4, siMul56K s3 pO.g4,
          siMul56K s4 pO.g4, siAddK (siMul56K s0 pO.g5) (siMul56K tAO.h.h50 d1B), siMul56K s1 pO.g5,
          siMul56K s2 pO.g5, siMul56K s3 pO.g5, siMul56K s4 pO.g5, siMul56K s5 pO.g5⟩
      let A : AJ := ⟨siSubK (negSin11VP tAO.v).1 (siPackQR56K remQ),
        let dv := (negSin11VP tAO.v).2
        ⟨siMul56K dv tAO.g.g0, siMul56K dv tAO.g.g1, siMul56K dv tAO.g.g2, siMul56K dv tAO.g.g3,
          siMul56K dv tAO.g.g4, siMul56K dv tAO.g.g5⟩, H⟩
      AEncl b f A ∧
      (∀ x, boxMemV2 b x → siMem (aCalcVBPBL box A).1 (f x)) ∧
      (∀ i x, boxMemV2 b x → siMem (afgGet (aCalcVBPBL box A).2 i) (partial1 i f x)) := by
  intro box tAO tVB pO htAO hpO hD12O d1B d2B s0 s1 s2 s3 s4 s5 H A
  have hpvO := siMem_negSin11VP htAO.v_mem
  have hA : AEncl b f A := by
    rw [← hfeq]
    refine ⟨hv, fun x hx => contDiffAt_const.add (contDiff_negSinPoly11.contDiffAt.comp x
      (htAO.diff2 x hx)), ?_, ?_, ?_⟩
    · rw [show -(OxCompact.qrToQ remQ : ℝ) + negSinPoly11 (tF (boxMidV2 b)) = negSinPoly11 (tF
      (boxMidV2 b)) - (OxCompact.qrToQ remQ : ℝ) by ring]
      exact siMemSubK hpvO.1 (siMem_packQR56K remQ)
    · intro i
      have hgm : siMem (siMul56K (negSin11VP tAO.v).2 (afgGet tAO.g i)) (partial1 i (fun x =>
        -(OxCompact.qrToQ remQ : ℝ) + negSinPoly11 (tF x)) (boxMidV2 b)) := by
        change siMem _ (partial1 i (fun y => -(OxCompact.qrToQ remQ : ℝ) + (negSinPoly11 ∘ tF) y)
          (boxMidV2 b))
        rw [partial1_add contDiffAt_const ((contDiff_negSinPoly11.contDiffAt.comp _ (htAO.diff2 _
          htAO.mid_mem)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i, partial1ConstLp,
          zero_add]
        rw [partial1_comp (contDiff_negSinPoly11.contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞)
          ≤ 2)) ((htAO.diff2 _ htAO.mid_mem).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i,
          (hasDerivAt_negSinPoly11 _).deriv]
        exact siMemMul56K hpvO.2 (htAO.g_mem i)
      fin_cases i <;> exact hgm
    · intro i j ξ hξ
      have hcomp : partial2 j i (fun x => -(OxCompact.qrToQ remQ : ℝ) + negSinPoly11 (tF x)) ξ =
          (negSin11D2R (tF ξ) * partial1 i tF ξ) * partial1 j tF ξ + partial2 j i tF ξ *
            negSin11D1 (tF ξ) := by
        change partial2 j i (fun x => -(OxCompact.qrToQ remQ : ℝ) + (negSinPoly11 ∘ tF) x) ξ = _
        have hcompDiff := contDiff_negSinPoly11.contDiffAt.comp ξ (htAO.diff2 ξ hξ)
        rw [partial2_add contDiffAt_const hcompDiff j i, partial2ConstLp, zero_add,
            partial2_comp contDiff_negSinPoly11.contDiffAt (htAO.diff2 ξ hξ) j i,
            show deriv negSinPoly11 = negSin11D1 from funext fun s => (hasDerivAt_negSinPoly11
              s).deriv, (hasDerivAt_negSin11D1 _).deriv]; ring
      rw [hcomp]
      have h1d := (hD12O ξ hξ).1; have h2d := (hD12O ξ hξ).2
      have ha : ∀ a b' : Fin 6, siMem (siAddK (siMul56K (siMul56K d2B (afgGet pO a)) (afgGet pO
        b')) (siMul56K (afhGet tAO.h a b') d1B))
            ((negSin11D2R (tF ξ) * partial1 a tF ξ) * partial1 b' tF ξ + partial2 b' a tF ξ *
              negSin11D1 (tF ξ)) := fun a b' =>
        siMemAddK (siMemMul56K (siMemMul56K h2d (hpO a ξ hξ)) (hpO b' ξ hξ)) (siMemMul56K
          (htAO.e_mem a b' ξ hξ) h1d)
      have hb' : ∀ a b' : Fin 6, a ≠ 0 → b' ≠ 0 → siMem (siMul56K (siMul56K d2B (afgGet pO a))
        (afgGet pO b'))
            ((negSin11D2R (tF ξ) * partial1 a tF ξ) * partial1 b' tF ξ + partial2 b' a tF ξ *
              negSin11D1 (tF ξ)) := fun a b' ha0 hb0 => by
        rw [hzero b' a ha0 hb0 ξ hξ, zero_mul, add_zero]
        exact siMemMul56K (siMemMul56K h2d (hpO a ξ hξ)) (hpO b' ξ hξ)
      have hsw : ∀ a b' : Fin 6, (negSin11D2R (tF ξ) * partial1 a tF ξ) * partial1 b' tF ξ +
        partial2 b' a tF ξ * negSin11D1 (tF ξ) =
          (negSin11D2R (tF ξ) * partial1 b' tF ξ) * partial1 a tF ξ + partial2 a b' tF ξ *
            negSin11D1 (tF ξ) := fun a b' => by
        rw [partial2_comm (htAO.diff2 ξ hξ) b' a]; ring
      by_cases hi0 : i = 0
      · subst hi0; have hE : afhGet H 0 j = siAddK (siMul56K (siMul56K d2B (afgGet pO 0)) (afgGet
        pO j)) (siMul56K (afhGet tAO.h 0 j) d1B) := by fin_cases j <;> rfl
        rw [hE]; exact ha 0 j
      · by_cases hj0 : j = 0
        · subst hj0; have hE : afhGet H i 0 = siAddK (siMul56K (siMul56K d2B (afgGet pO 0))
          (afgGet pO i)) (siMul56K (afhGet tAO.h 0 i) d1B) := by fin_cases i <;> rfl
          rw [hE, hsw i 0]; exact ha 0 i
        · by_cases hle : i ≤ j
          · have hE : afhGet H i j = siMul56K (siMul56K d2B (afgGet pO i)) (afgGet pO j) := by
              match i, j with
              | 0, _ => exact absurd rfl hi0
              | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 5, 0 => exact absurd rfl hj0
              | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
              | 2, 2 | 2, 3 | 2, 4 | 2, 5
              | 3, 3 | 3, 4 | 3, 5
              | 4, 4 | 4, 5 | 5, 5 => rfl
              | 2, 1 | 3, 1 | 3, 2 | 4, 1 | 4, 2 | 4, 3 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
                exact absurd hle (by decide)
            rw [hE]; exact hb' i j hi0 hj0
          · have hE : afhGet H i j = siMul56K (siMul56K d2B (afgGet pO j)) (afgGet pO i) := by
              match i, j with
              | 0, _ => exact absurd rfl hi0
              | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 5, 0 => exact absurd rfl hj0
              | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
              | 2, 2 | 2, 3 | 2, 4 | 2, 5
              | 3, 3 | 3, 4 | 3, 5
              | 4, 4 | 4, 5 | 5, 5 => exact absurd (by decide) hle
              | 2, 1 | 3, 1 | 3, 2 | 4, 1 | 4, 2 | 4, 3 | 5, 1 | 5, 2 | 5, 3 | 5, 4 => rfl
            rw [hE, hsw i j]; exact hb' j i hj0 hi0
  exact ⟨hA, fun x hx => (aCalcVBPBL_mem hA hx).1, fun i x hx => (aCalcVBPBL_mem hA hx).2 i⟩

private theorem affine_partial1 (c : ℝ) (gR : Fin 6 → ℝ) :
    let L : (Fin 6 → ℝ) → ℝ := fun x => c + ∑ k : Fin 6, x k * gR k
    ∀ i x, partial1 i L x = gR i := by
  intro L i x
  have hf : HasFDerivAt L (∑ k : Fin 6, gR k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin
    6 => ℝ) k) x := by
    have hs : HasFDerivAt (fun y : Fin 6 → ℝ => ∑ k : Fin 6, y k * gR k)
        (∑ k : Fin 6, gR k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x :=
      HasFDerivAt.fun_sum fun k _ => ((hasFDerivAtCoord6 k x).mul_const (gR k)).congr_fderiv (by
        ext v; simp [])
    exact ((hasFDerivAt_const _ x).add hs).congr_fderiv (by simp)
  unfold partial1; rw [hf.fderiv]
  have happ : ∀ (s : Finset (Fin 6)) (v : Fin 6 → ℝ),
      (∑ k ∈ s, gR k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) v = ∑ k ∈ s,
        gR k * v k := fun s v => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  rw [happ, Finset.sum_eq_single i]
  · simp [coord]
  · intro k _ hki; simp [coord, Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem affine_partial2 (c : ℝ) (gR : Fin 6 → ℝ) :
    let L : (Fin 6 → ℝ) → ℝ := fun x => c + ∑ k : Fin 6, x k * gR k
    ∀ j i x, partial2 j i L x = 0 := by
  intro L j i x
  unfold partial2
  rw [show (fun y => partial1 i L y) = fun _ => gR i from funext (affine_partial1 c gR i)]
  simp

private theorem rho_inverse_partial2 {b : CBox6} (sR : ℝ)
    (hrho_eq : ∀ y : ℝ, rho y = 1 + (y - 2) * sR)
    (hrho_cd : ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => rho (y 0)) x)
    (hrho_pos : ∀ x, boxMemV2 b x → 0 < rho (x 0))
    (hr1_all : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => rho (y 0)) x = if i = 0 then sR else 0) :
    ∀ j i x, boxMemV2 b x →
    partial2 j i (fun y : Fin 6 → ℝ => (rho (y 0))⁻¹) x =
      if i = 0 ∧ j = 0 then (sR * sR) * (((rho (x 0))⁻¹ * (rho (x 0))⁻¹) * (rho (x 0))⁻¹) +
        (sR * sR) * (((rho (x 0))⁻¹ * (rho (x 0))⁻¹) * (rho (x 0))⁻¹) else 0 := fun j i x hx => by
  by_cases hi : i = 0
  · subst hi
    have hev : (fun y => partial1 0 (fun z : Fin 6 → ℝ => (rho (z 0))⁻¹) y) =ᶠ[𝓝 x]
        (fun y => -(sR * (((rho (y 0)) ^ 2)⁻¹))) := by
      have ho : ∀ᶠ y in 𝓝 x, 0 < rho (y 0) := (hrho_cd x).continuousAt.eventually (Ioi_mem_nhds
        (hrho_pos x hx))
      filter_upwards [ho] with y hy
      change partial1 0 (Inv.inv ∘ fun z : Fin 6 → ℝ => rho (z 0)) y = _
      rw [partial1_comp (contDiffAt_inv ℝ (n := 1) (ne_of_gt hy))
            ((hrho_cd y).of_le (by norm_num)) 0, hr1_all 0 y, (hasDerivAt_inv (ne_of_gt
              hy)).deriv]
      simp only [↓reduceIte]; field_simp [ne_of_gt hy]
    unfold partial2; rw [hev.fderiv_eq]
    have hrho_f : HasFDerivAt (fun y : Fin 6 → ℝ => rho (y 0)) (sR • ContinuousLinearMap.proj (R
      := ℝ) (φ := fun _ : Fin 6 => ℝ) 0) x := by
      rw [show (fun y : Fin 6 → ℝ => rho (y 0)) = fun y => 1 + (y 0 - 2) * sR from funext fun y =>
        hrho_eq (y 0)]
      exact ((hasFDerivAt_const 1 x).add (((hasFDerivAtCoord6 0 x).sub (hasFDerivAt_const 2
        x)).mul_const sR)).congr_fderiv
        (by ext v; simp)
    have hpow :=
      (show HasDerivAt (fun r : ℝ => -(sR * ((r ^ 2)⁻¹))) (2 * sR / (rho (x 0)) ^ 3) (rho (x 0))
        from by
        have hd := (((hasDerivAt_pow 2 (rho (x 0))).inv (pow_ne_zero 2 (ne_of_gt (hrho_pos x
          hx)))).const_mul sR).neg
        exact hd.congr_deriv (by field_simp [ne_of_gt (hrho_pos x hx)]; ring)).comp_hasFDerivAt x
          hrho_f
    change (fderiv ℝ ((fun r : ℝ => -(sR * (r ^ 2)⁻¹)) ∘ fun y => rho (y 0)) x) (coord j) = _
    rw [hpow.fderiv]
    by_cases hj : j = 0
    · subst hj
      simp only [and_self, ↓reduceIte, coord]
      change (2 * sR / (rho (x 0)) ^ 3) * (sR * 1) = _
      field_simp [ne_of_gt (hrho_pos x hx)]; ring
    · simp [hj, coord]
  · have hev : (fun y => partial1 i (fun z : Fin 6 → ℝ => (rho (z 0))⁻¹) y) =ᶠ[𝓝 x] (fun _ => 0)
    := by
      have ho : ∀ᶠ y in 𝓝 x, 0 < rho (y 0) := (hrho_cd x).continuousAt.eventually (Ioi_mem_nhds
        (hrho_pos x hx))
      filter_upwards [ho] with y hy
      change partial1 i (Inv.inv ∘ fun z : Fin 6 → ℝ => rho (z 0)) y = 0
      rw [partial1_comp (contDiffAt_inv ℝ (n := 1) (ne_of_gt hy))
            ((hrho_cd y).of_le (by norm_num)) i, hr1_all i y, ite_eq_right hi, mul_zero]
    unfold partial2; rw [hev.fderiv_eq]; simp [hi]

private theorem rho_partial1 (sR : ℝ) (hrho_eq : ∀ y : ℝ, rho y = 1 + (y - 2) * sR) :
    ∀ i x, partial1 i (fun y : Fin 6 → ℝ => rho (y 0)) x = if i = 0 then sR else 0 :=
  fun i x => by
  rw [show (fun y : Fin 6 → ℝ => rho (y 0)) = fun y => 1 + (y 0 - 2) * sR from funext fun y =>
    hrho_eq (y 0)]
  rw [partial1_add contDiffAt_const ((((contDiffCoord6Lp 0).contDiffAt.sub contDiffAt_const).mul
    contDiffAt_const).of_le (by norm_num)) i,
      partial1ConstLp, zero_add,
      partial1_mul ((contDiffCoord6Lp 0).contDiffAt.of_le (by norm_num) |>.sub contDiffAt_const)
        contDiffAt_const i,
      partial1ConstLp, mul_zero, zero_add,
      partial1_sub ((contDiffCoord6Lp 0).contDiffAt.of_le (by norm_num)) contDiffAt_const i,
      partial1ConstLp, sub_zero, partial1Coord6]
  by_cases hi : i = 0 <;> simp [hi]

theorem evalNegSin11Rhazim0_encl {b : CBox6} (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    {out : AJ × SI × AFG} (hv : boxValidB b.lo b.hi = true)
    (hok : evalNegSin11Rhazim0 (mkSBox56 b) Lc0 Ly remQ = some out) :
    let f : (Fin 6 → ℝ) → ℝ := fun x =>
      negSinPoly11 (((OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, x k * (OxCompact.qrToQ (Ly k) : ℝ)) *
        (rho (x 0))⁻¹ - Real.pi / 2) - (OxCompact.qrToQ remQ : ℝ)
    AEncl b f out.1 ∧
    (∀ x, boxMemV2 b x → siMem out.2.1 (f x)) ∧
    (∀ i x, boxMemV2 b x → siMem (afgGet out.2.2 i) (partial1 i f x)) := by
  intro f
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hv
  let gR : Fin 6 → ℝ := fun k => (OxCompact.qrToQ (Ly k) : ℝ)
  let gI : Fin 6 → SI := fun k => siPackQR56K (Ly k)
  have hg : ∀ k, siMem (gI k) (gR k) := fun k => siMem_packQR56K (Ly k)
  unfold evalNegSin11Rhazim0 at hok; dsimp only at hok
  obtain ⟨irV, hirV, hok⟩ := optSomeLp hok
  obtain ⟨irB, hirB, hok⟩ := optSomeLp hok
  injection hok with hout; subst hout
  rw [siInvPos56K_eq] at hirV hirB
  have hlin := siMem_sum6_lin (OxCompact.qrToQ Lc0 : ℝ) gR (siMem_packQR56K Lc0) hg hv
  have hLv : siMem _ ((OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, boxMidV2 b k * gR k) := hlin.1
  have hLB : ∀ x, boxMemV2 b x → siMem _ ((OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, x k * gR k) :=
    hlin.2
  have hsol0_lp : solY 2 2 2 2 2 2 = sol0 := AnalyticBase56.solY_222222_eq_sol0
  have hrho_eq : ∀ y : ℝ, rho y = 1 + (y - 2) * ((25 / 13 : ℝ) * const1) := fun y => by
    unfold rho const1 h0; rw [hsol0_lp]; unfold sol0; norm_num; ring
  have hY0 : ∀ x, boxMemV2 b x → siMem (ziInfL box.c.c0 box.w.w0) (x 0) := fun x hx =>
    siMem_ziInfL (hb.c_mem 0) (sBoxOk_delta_bound hb hx 0)
  have hrhoV : siMem (siAddK lOne (siMul56K (siSubK box.c.c0 lTwo) lRhoSlope)) (rho (boxMidV2 b 0))
    := by
    rw [hrho_eq]; exact siMemAddK lOne_mem (siMemMul56K (siMemSubK (hb.c_mem 0) lTwo_mem)
      lRhoSlope_mem)
  have hrhoB : ∀ x, boxMemV2 b x → siMem (siAddK lOne (siMul56K (siSubK (ziInfL box.c.c0 box.w.w0)
    lTwo) lRhoSlope)) (rho (x 0)) := fun x hx => by
    rw [hrho_eq]; exact siMemAddK lOne_mem (siMemMul56K (siMemSubK (hY0 x hx) lTwo_mem)
      lRhoSlope_mem)
  have hrho_pos : ∀ x, boxMemV2 b x → 0 < rho (x 0) := fun x hx => (siMem_invPos56 hirB (hrhoB x
    hx)).1
  have hirV_m : siMem irV (rho (boxMidV2 b 0))⁻¹ := (siMem_invPos56 hirV hrhoV).2
  have hirB_m : ∀ x, boxMemV2 b x → siMem irB (rho (x 0))⁻¹ := fun x hx => (siMem_invPos56 hirB
    (hrhoB x hx)).2
  set L : (Fin 6 → ℝ) → ℝ := fun x => (OxCompact.qrToQ Lc0 : ℝ) + ∑ k : Fin 6, x k * gR k
  set tF : (Fin 6 → ℝ) → ℝ := fun x => L x * (rho (x 0))⁻¹ - Real.pi / 2
  have hL_cd : ∀ x, ContDiffAt ℝ 2 L x := fun x =>
    contDiffAt_const.add (ContDiffAt.sum fun k _ => (contDiffCoord6Lp k).contDiffAt.mul
      contDiffAt_const)
  have hL_p1 := affine_partial1 (OxCompact.qrToQ Lc0 : ℝ) gR
  have hL_p2 := affine_partial2 (OxCompact.qrToQ Lc0 : ℝ) gR
  set sR : ℝ := (25 / 13 : ℝ) * const1
  have hrho_cd : ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => rho (y 0)) x := fun x => by
    rw [show (fun y : Fin 6 → ℝ => rho (y 0)) = fun y => 1 + (y 0 - 2) * sR from funext fun y =>
      hrho_eq (y 0)]
    exact contDiffAt_const.add (((contDiffCoord6Lp 0).contDiffAt.sub contDiffAt_const).mul
      contDiffAt_const)
  have hir_cd : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => (rho (y 0))⁻¹) x := fun x
    hx =>
    (contDiffAt_inv ℝ (ne_of_gt (hrho_pos x hx))).comp x (hrho_cd x)
  have ht_cd : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 tF x := fun x hx =>
    ((hL_cd x).mul (hir_cd x hx)).sub contDiffAt_const
  have hr1_all := rho_partial1 sR hrho_eq
  have hir_p1 : ∀ i x, boxMemV2 b x →
      partial1 i (fun y : Fin 6 → ℝ => (rho (y 0))⁻¹) x = if i = 0 then -(sR * ((rho (x 0))⁻¹ * (rho
        (x 0))⁻¹)) else 0 := fun i x hx => by
    change partial1 i (Inv.inv ∘ fun y : Fin 6 → ℝ => rho (y 0)) x = _
    rw [partial1_comp (contDiffAt_inv ℝ (n := 1) (ne_of_gt (hrho_pos x hx)))
          ((hrho_cd x).of_le (by norm_num)) i, hr1_all i x, (hasDerivAt_inv (ne_of_gt (hrho_pos x
            hx))).deriv]
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; field_simp [ne_of_gt (hrho_pos x hx)]
    · simp [hi]
  have hir_p2 := rho_inverse_partial2 sR hrho_eq hrho_cd hrho_pos hr1_all
  have ht_p1 : ∀ i x, boxMemV2 b x →
      partial1 i tF x = gR i * (rho (x 0))⁻¹ + (if i = 0 then L x * (-(sR * ((rho (x 0))⁻¹ * (rho (x
        0))⁻¹))) else 0) := fun i x hx => by
    rw [show tF = fun y => L y * (rho (y 0))⁻¹ - Real.pi / 2 from rfl,
        partial1_sub (((hL_cd x).mul (hir_cd x hx)).of_le (by norm_num)) contDiffAt_const i,
        partial1ConstLp, sub_zero,
        partial1_mul ((hL_cd x).of_le (by norm_num)) ((hir_cd x hx).of_le (by norm_num)) i,
        hL_p1, hir_p1 i x hx]
    by_cases hi : i = 0 <;> simp [hi] <;> ring
  have ht_p2 : ∀ j i x, boxMemV2 b x → partial2 j i tF x =
        (if i = 0 ∧ j = 0 then L x * ((sR * sR) * (((rho (x 0))⁻¹ * (rho (x 0))⁻¹) * (rho (x 0))⁻¹)
          + (sR * sR) * (((rho (x 0))⁻¹ * (rho (x 0))⁻¹) * (rho (x 0))⁻¹)) +
          (gR 0 * (-(sR * ((rho (x 0))⁻¹ * (rho (x 0))⁻¹))) + gR 0 * (-(sR * ((rho (x 0))⁻¹ * (rho
            (x 0))⁻¹))))
         else if j = 0 then gR i * (-(sR * ((rho (x 0))⁻¹ * (rho (x 0))⁻¹)))
         else if i = 0 then gR j * (-(sR * ((rho (x 0))⁻¹ * (rho (x 0))⁻¹)))
         else 0) := fun j i x hx => by
    rw [show tF = fun y => L y * (rho (y 0))⁻¹ - Real.pi / 2 from rfl,
        partial2_sub ((hL_cd x).mul (hir_cd x hx)) contDiffAt_const j i,
        partial2ConstLp, sub_zero, partial2_mul (hL_cd x) (hir_cd x hx) j i,
        hL_p1, hL_p1, hL_p2, hir_p1 i x hx, hir_p1 j x hx, hir_p2 j i x hx]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] <;> ring
  set irB2 := siMul56K irB irB
  set ir1V := siNegK (siMul56K lRhoSlope (siMul56K irV irV))
  set ir1B := siNegK (siMul56K lRhoSlope irB2)
  set ir2B := siDblK (siMul56K (siMul56K lRhoSlope lRhoSlope) (siMul56K irB2 irB))
  have hir1V_m : siMem ir1V (-(sR * ((rho (boxMidV2 b 0))⁻¹ * (rho (boxMidV2 b 0))⁻¹))) :=
    siMemNegK (siMemMul56K lRhoSlope_mem (siMemMul56K hirV_m hirV_m))
  have hir1B_m : ∀ x, boxMemV2 b x → siMem ir1B (-(sR * ((rho (x 0))⁻¹ * (rho (x 0))⁻¹))) := fun x
    hx =>
    siMemNegK (siMemMul56K lRhoSlope_mem (siMemMul56K (hirB_m x hx) (hirB_m x hx)))
  have hir2B_m : ∀ x, boxMemV2 b x → siMem ir2B ((sR * sR) * (((rho (x 0))⁻¹ * (rho (x 0))⁻¹) * (rho
    (x 0))⁻¹) + (sR * sR) * (((rho (x 0))⁻¹ * (rho (x 0))⁻¹) * (rho (x 0))⁻¹)) := fun x hx =>
    siMemDblK (siMemMul56K (siMemMul56K lRhoSlope_mem lRhoSlope_mem)
      (siMemMul56K (siMemMul56K (hirB_m x hx) (hirB_m x hx)) (hirB_m x hx)))
  let gLv := siAddK (siPackQR56K Lc0)
    (siAddK (siAddK (siAddK (siMul56K box.c.c0 (gI 0)) (siMul56K box.c.c1 (gI 1))) (siMul56K
      box.c.c2 (gI 2)))
            (siAddK (siAddK (siMul56K box.c.c3 (gI 3)) (siMul56K box.c.c4 (gI 4))) (siMul56K
              box.c.c5 (gI 5))))
  let gLr := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL (gI 0)) box.w.w0) (ztMulL (ziAbsL (gI 1))
    box.w.w1)) (Nat.add (ztMulL (ziAbsL (gI 2)) box.w.w2) (ztMulL (ziAbsL (gI 3)) box.w.w3)))
                    (Nat.add (ztMulL (ziAbsL (gI 4)) box.w.w4) (ztMulL (ziAbsL (gI 5)) box.w.w5))
  let gLB := ziInfL gLv gLr
  let tA : AJ := ⟨siSubK (siMul56K gLv irV) lPi2,
     ⟨siAddK (siMul56K (gI 0) irV) (siMul56K gLv ir1V), siMul56K (gI 1) irV, siMul56K (gI 2) irV,
      siMul56K (gI 3) irV, siMul56K (gI 4) irV, siMul56K (gI 5) irV⟩,
     ⟨siAddK (siMul56K gLB ir2B) (siDblK (siMul56K (gI 0) ir1B)),
      siMul56K (gI 1) ir1B, .zero, siMul56K (gI 2) ir1B, .zero, .zero,
      siMul56K (gI 3) ir1B, .zero, .zero, .zero, siMul56K (gI 4) ir1B, .zero, .zero, .zero, .zero,
      siMul56K (gI 5) ir1B, .zero, .zero, .zero, .zero, .zero⟩⟩
  have hm := sBoxOk_mid_mem hb
  have htA : AEncl b tF tA := by
    refine ⟨hv, ht_cd, siMemSubK (siMemMul56K hLv hirV_m) lPi2_mem, ?_, ?_⟩
    · intro i; rw [ht_p1 i _ hm]
      fin_cases i
      · simpa [tA, afgGet, L, gLv] using siMemAddK (siMemMul56K (hg 0) hirV_m) (siMemMul56K hLv
        hir1V_m)
      · simpa [tA, afgGet] using siMemMul56K (hg 1) hirV_m
      · simpa [tA, afgGet] using siMemMul56K (hg 2) hirV_m
      · simpa [tA, afgGet] using siMemMul56K (hg 3) hirV_m
      · simpa [tA, afgGet] using siMemMul56K (hg 4) hirV_m
      · simpa [tA, afgGet] using siMemMul56K (hg 5) hirV_m
    · intro i j ξ hξ; rw [ht_p2 j i ξ hξ]
      by_cases hi0 : i = 0
      · subst hi0; by_cases hj0 : j = 0
        · subst hj0; simp only [tA, afhGet, and_self, ↓reduceIte]
          convert siMemAddK (siMemMul56K (hLB ξ hξ) (hir2B_m ξ hξ)) (siMemDblK (siMemMul56K (hg
            0) (hir1B_m ξ hξ))) using 1
        · have hE : afhGet tA.h 0 j = siMul56K (gI j) ir1B := by
            fin_cases j <;> first | exact absurd rfl hj0 | rfl
          rw [hE]; simp only [hj0, ↓reduceIte, true_and]; exact siMemMul56K (hg j) (hir1B_m ξ hξ)
      · by_cases hj0 : j = 0
        · subst hj0
          have hE : afhGet tA.h i 0 = siMul56K (gI i) ir1B := by
            fin_cases i <;> first | exact absurd rfl hi0 | rfl
          rw [hE]; simp only [hi0, ↓reduceIte]; exact siMemMul56K (hg i) (hir1B_m ξ hξ)
        · have hE : afhGet tA.h i j = .zero := by
            fin_cases i <;> fin_cases j <;>
              first | exact absurd rfl hi0 | exact absurd rfl hj0 | rfl
          rw [hE]; simp only [hi0, hj0, and_false, ↓reduceIte]; exact siMem_zero
  have htVB_eq : (aCalcVBPBL box tA).1 = ziInfL tA.v (Nat.add (Nat.add (Nat.add
      (Nat.add (ztMulL (ziAbsL tA.g.g0) box.w.w0) (ztMulL (ziAbsL tA.g.g1) box.w.w1))
      (Nat.add (ztMulL (ziAbsL tA.g.g2) box.w.w2) (ztMulL (ziAbsL tA.g.g3) box.w.w3)))
      (Nat.add (ztMulL (ziAbsL tA.g.g4) box.w.w4) (ztMulL (ziAbsL tA.g.g5) box.w.w5)))
      (Nat.shiftRight (Nat.add (Nat.add (Nat.add (Nat.add (ztMulL (Nat.add (Nat.add
      (Nat.add (ztMulL (ziAbsL tA.h.h00) box.w.w0) (ztMulL (ziAbsL tA.h.h10) box.w.w1))
      (Nat.add (ztMulL (ziAbsL tA.h.h20) box.w.w2) (ztMulL (ziAbsL tA.h.h30) box.w.w3)))
      (Nat.add (ztMulL (ziAbsL tA.h.h40) box.w.w4) (ztMulL (ziAbsL tA.h.h50) box.w.w5))) box.w.w0)
      (ztMulL (ztMulL (ziAbsL tA.h.h10) box.w.w0) box.w.w1)) (Nat.add
      (ztMulL (ztMulL (ziAbsL tA.h.h20) box.w.w0) box.w.w2)
      (ztMulL (ztMulL (ziAbsL tA.h.h30) box.w.w0) box.w.w3))) (Nat.add
      (ztMulL (ztMulL (ziAbsL tA.h.h40) box.w.w0) box.w.w4)
      (ztMulL (ztMulL (ziAbsL tA.h.h50) box.w.w0) box.w.w5))) 1) 1)) := by
    let z0 : SI := .zero
    have hz : ziAbsL z0 = 0 := rfl
    have hm0 : ∀ w, ztMulL 0 w = 0 := fun w => rfl
    change ziInfL tA.v (Nat.add _ (Nat.shiftRight (Nat.add _ 1) 1)) = _
    congr 1
  let tpP : AFG :=
    ⟨siAddK (siMul56K (gI 0) irB) (siMul56K gLB ir1B), siMul56K (gI 1) irB, siMul56K (gI 2) irB,
     siMul56K (gI 3) irB, siMul56K (gI 4) irB, siMul56K (gI 5) irB⟩
  have htpP_m : ∀ i x, boxMemV2 b x → siMem (afgGet tpP i) (partial1 i tF x) := fun i x hx => by
    rw [ht_p1 i x hx]
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl]
      exact siMemAddK (siMemMul56K (hg 0) (hirB_m x hx)) (siMemMul56K (hLB x hx) (hir1B_m x hx))
    · simp only [hi0, ↓reduceIte, add_zero]
      have hget : afgGet tpP i = siMul56K (gI i) irB := by
        fin_cases i <;> first | exact absurd rfl hi0 | rfl
      rw [hget]; exact siMemMul56K (hg i) (hirB_m x hx)
  have htB_m : ∀ x, boxMemV2 b x → siMem (aCalcVBPBL box tA).1 (tF x) := fun x hx => (aCalcVBPBL_mem
    htA hx).1
  have hD12 : ∀ x, boxMemV2 b x → siMem (negSin11D12 (aCalcVBPBL box tA).1).1 (negSin11D1 (tF x)) ∧
    siMem (negSin11D12 (aCalcVBPBL box tA).1).2 (negSin11D2R (tF x)) := fun x hx =>
    siMem_negSin11D12 (htB_m x hx)
  have hfeq : (fun x => -(OxCompact.qrToQ remQ : ℝ) + negSinPoly11 (tF x)) = f := by
    funext x
    dsimp only [f, tF, L, gR]
    ring
  refine negSin11_rhazim_enclosure remQ hv hfeq ?_ tA _ tpP htA htpP_m (htVB_eq ▸ hD12)
  intro j i hi hj x hx
  simp only [ht_p2 j i x hx, hi, hj, false_and, ↓reduceIte]

/-! ## 3. Analytic `sqrtUps3`, `mulSu126_135`, `mkD4AJ`, `mkDeltaAJ`, `mkTwoEulerAAJ` -/

/-- Exact 3-variable helper embedding for `sqrtUps3`. -/
private noncomputable def ups3F (a b c : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  upsX (x a * x a) (x b * x b) (x c * x c)

private theorem ups3F_expansion (i0 i1 i2 : Fin 6) :
    ∀ x, ups3F i0 i1 i2 x = 4 * ((x i0 * x i0) * (x i1 * x i1)) -
      ((x i0 * x i0 + x i1 * x i1) - x i2 * x i2) * ((x i0 * x i0 + x i1 * x i1) - x i2 * x i2) :=
  fun x => by unfold ups3F upsX; ring

private theorem ups3F_partial1 (i0 i1 i2 : Fin 6)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    ∀ k x, partial1 k (ups3F i0 i1 i2) x =
    if k = i0 then 4 * (x i0 * (x i1 * x i1 + x i2 * x i2 - x i0 * x i0))
    else if k = i1 then 4 * (x i1 * (x i0 * x i0 + x i2 * x i2 - x i1 * x i1))
    else if k = i2 then 4 * (x i2 * (x i0 * x i0 + x i1 * x i1 - x i2 * x i2))
    else 0 := fun k x => by
  have f0 := hasFDerivAtSq6 i0 x
  have f1 := hasFDerivAtSq6 i1 x
  have f2 := hasFDerivAtSq6 i2 x
  have heq_f : (ups3F i0 i1 i2) = (fun y : Fin 6 → ℝ => 4 * ((y i0 * y i0) * (y i1 * y i1))) -
      ((fun y : Fin 6 → ℝ => y i0 * y i0 + y i1 * y i1 - y i2 * y i2) *
       (fun y : Fin 6 → ℝ => y i0 * y i0 + y i1 * y i1 - y i2 * y i2)) := by
    funext y; simp only [ups3F_expansion, Pi.sub_apply, Pi.mul_apply]
  have h4 : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * ((y i0 * y i0) * (y i1 * y i1))) _ x := (f0.mul
    f1).const_mul 4
  have hg1 : HasFDerivAt (fun y : Fin 6 → ℝ => y i0 * y i0 + y i1 * y i1 - y i2 * y i2) _ x :=
    (f0.add f1).sub f2
  have htot := h4.sub (hg1.mul hg1)
  unfold partial1; rw [heq_f, htot.fderiv]
  have c_add : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f + g) v = f v + g v := fun _ _ _ => rfl
  have c_sub : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f - g) v = f v - g v := fun _ _ _ => rfl
  have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ => rfl
  have c_proj : ∀ (m : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) m v = v m := fun
    _ _ => rfl
  by_cases h0 : k = i0
  · subst k; simp only [h01.symm, h02.symm, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj,
    Pi.single_apply, mul_one, mul_zero, add_zero, zero_add, sub_zero];
    ring
  · by_cases h1 : k = i1
    · subst k; simp only [h0, h12.symm, h01, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj,
      Pi.single_apply, mul_one, mul_zero, add_zero, zero_add,
      sub_zero]; ring
    · by_cases h2 : k = i2
      · subst k; simp only [h0, h1, h02, h12, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj,
        Pi.single_apply, mul_one, mul_zero, add_zero,
        zero_sub]; ring
      · simp only [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2, ↓reduceIte, coord, c_sub,
        c_add, c_smul, c_proj, Pi.single_apply, mul_zero,
        add_zero, sub_zero]

private theorem ups3F_partial2 (i0 i1 i2 : Fin 6)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    ∀ j k x, partial2 j k (ups3F i0 i1 i2) x =
    if k = i0 ∧ j = i0 then 4 * (x i1 * x i1 + x i2 * x i2 - (x i0 * x i0 + x i0 * x i0 + x i0 * x
      i0))
    else if k = i1 ∧ j = i1 then 4 * (x i0 * x i0 + x i2 * x i2 - (x i1 * x i1 + x i1 * x i1 + x
      i1 * x i1))
    else if k = i2 ∧ j = i2 then 4 * (x i0 * x i0 + x i1 * x i1 - (x i2 * x i2 + x i2 * x i2 + x
      i2 * x i2))
    else if (k = i0 ∧ j = i1) ∨ (k = i1 ∧ j = i0) then 8 * (x i0 * x i1)
    else if (k = i0 ∧ j = i2) ∨ (k = i2 ∧ j = i0) then 8 * (x i0 * x i2)
    else if (k = i1 ∧ j = i2) ∨ (k = i2 ∧ j = i1) then 8 * (x i1 * x i2)
    else 0 := fun j k x => by
  unfold partial2
  rw [show (fun y => partial1 k (ups3F i0 i1 i2) y) = _ from
    funext (ups3F_partial1 i0 i1 i2 h01 h02 h12 k)]
  have c_add : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f + g) v = f v + g v := fun _ _ _ => rfl
  have c_sub : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f - g) v = f v - g v := fun _ _ _ => rfl
  have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ => rfl
  have c_proj : ∀ (m : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) m v = v m := fun
    _ _ => rfl
  have f0 := hasFDerivAtSq6 i0 x
  have f1 := hasFDerivAtSq6 i1 x
  have f2 := hasFDerivAtSq6 i2 x
  by_cases h0 : k = i0
  · simp only [h0, ↓reduceIte]
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y i0 * (y i1 * y i1 + y i2 * y i2 - y i0 * y
      i0))) _ x :=
      ((hasFDerivAtCoord6 i0 x).mul ((f1.add f2).sub f0)).const_mul 4
    rw [hd.fderiv]
    by_cases hj0 : j = i0
    · subst j; simp only [h01.symm, h02.symm, ↓reduceIte, and_self,
      coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply, Pi.sub_apply,
      Pi.single_apply, mul_one, mul_zero, add_zero, zero_sub]; ring
    · by_cases hj1 : j = i1
      · subst j; simp only [hj0, h12, h12.symm, h01, h02, ↓reduceIte,
        and_self, and_false, false_and, true_or, coord, c_sub, c_add, c_smul, c_proj,
        Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero, add_zero,
        sub_zero]; ring
      · by_cases hj2 : j = i2
        · subst j; simp only [hj0, hj1, h02, h12, h01,
          ↓reduceIte, and_self, and_false, false_and, true_or, or_self, coord, c_sub,
          c_add, c_smul, c_proj, Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero,
          add_zero, zero_add, sub_zero]; ring
        · simp only [hj0, hj1, hj2, Ne.symm hj0, Ne.symm hj1, Ne.symm hj2, ↓reduceIte,
          and_false, or_self, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
          Pi.sub_apply, Pi.single_apply, mul_zero, add_zero, sub_zero]
  · by_cases h1 : k = i1
    · simp only [h1, h01.symm, ↓reduceIte]
      have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y i1 * (y i0 * y i0 + y i2 * y i2 - y i1 *
        y i1))) _ x :=
        ((hasFDerivAtCoord6 i1 x).mul ((f0.add f2).sub f1)).const_mul 4
      rw [hd.fderiv]
      by_cases hj0 : j = i0
      · subst j; simp only [h01, h02, h12, h01.symm, h02.symm, ↓reduceIte,
        and_self, and_false, false_and, or_true, coord, c_sub, c_add, c_smul, c_proj,
        Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero, add_zero,
        sub_zero]; ring
      · by_cases hj1 : j = i1
        · subst j; simp only [hj0, h01, h12.symm,
          ↓reduceIte, and_self, coord, c_sub, c_add, c_smul,
          c_proj, Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero, add_zero,
          zero_sub]; ring
        · by_cases hj2 : j = i2
          · subst j; simp only [hj0, hj1, h02, h12,
            ↓reduceIte, and_self, and_false, false_and, true_or, or_self, coord, c_sub,
            c_add, c_smul, c_proj, Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero,
            add_zero, zero_add, sub_zero]; ring
          · simp only [hj0, hj1, hj2, Ne.symm hj0, Ne.symm hj1, Ne.symm hj2, ↓reduceIte,
            and_false, or_self, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
            Pi.sub_apply, Pi.single_apply, mul_zero, add_zero, sub_zero]
    · by_cases h2 : k = i2
      · simp only [h2, h02.symm, h12.symm, ↓reduceIte]
        have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y i2 * (y i0 * y i0 + y i1 * y i1 - y i2
          * y i2))) _ x :=
          ((hasFDerivAtCoord6 i2 x).mul ((f0.add f1).sub f2)).const_mul 4
        rw [hd.fderiv]
        by_cases hj0 : j = i0
        · subst j; simp only [h01, h02, h01.symm, h02.symm, ↓reduceIte,
          and_self, and_false, false_and, or_true, or_self, coord, c_sub, c_add, c_smul,
          c_proj, Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero, add_zero,
          sub_zero]; ring
        · by_cases hj1 : j = i1
          · subst j; simp only [hj0, h01, h12, h12.symm,
            ↓reduceIte, and_self, and_false, false_and, or_true, or_self, coord, c_sub,
            c_add, c_smul, c_proj, Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero,
            add_zero, zero_add, sub_zero]; ring
          · by_cases hj2 : j = i2
            · subst j; simp only [hj0, hj1, h02, h12,
              ↓reduceIte, and_self, coord, c_sub, c_add,
              c_smul, c_proj, Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_one, mul_zero,
              add_zero, zero_sub]; ring
            · simp only [hj0, hj1, hj2, Ne.symm hj0, Ne.symm hj1, Ne.symm hj2,
              ↓reduceIte, and_false, or_self, coord, c_sub, c_add, c_smul, c_proj,
              Pi.add_apply, Pi.sub_apply, Pi.single_apply, mul_zero, add_zero,
              sub_zero]
      · simp only [h0, h1, h2, ↓reduceIte, false_and, or_self, fderiv_const_apply]
        rfl

private theorem ups3_input_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    let box := mkSBox56 b
    let y0 := box.c.get i0; let y1 := box.c.get i1; let y2 := box.c.get i2
    let w0 := box.w.get i0; let w1 := box.w.get i1; let w2 := box.w.get i2
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let uG : Fin 6 → SI := fun k =>
      if k = i0 then siDblK (siDblK (siMul56K y0 (siSubK (siAddK x1 x2) x0)))
      else if k = i1 then siDblK (siDblK (siMul56K y1 (siSubK (siAddK x0 x2) x1)))
      else if k = i2 then siDblK (siDblK (siMul56K y2 (siSubK (siAddK x0 x1) x2)))
      else .zero
    let uH : Fin 6 → Fin 6 → SI := fun j k =>
      if j = i0 ∧ k = i0 then siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X0) X0)))
      else if j = i1 ∧ k = i1 then siDblK (siDblK (siSubK (siAddK X0 X2) (siAddK (siDblK X1) X1)))
      else if j = i2 ∧ k = i2 then siDblK (siDblK (siSubK (siAddK X0 X1) (siAddK (siDblK X2) X2)))
      else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then siDblK (siDblK (siDblK (siMul56K Y0 Y1)))
      else if (j = i0 ∧ k = i2) ∨ (j = i2 ∧ k = i0) then siDblK (siDblK (siDblK (siMul56K Y0 Y2)))
      else if (j = i1 ∧ k = i2) ∨ (j = i2 ∧ k = i1) then siDblK (siDblK (siDblK (siMul56K Y1 Y2)))
      else .zero
    let uf := ups3F i0 i1 i2
    let uG' : AFG := ⟨uG 0, uG 1, uG 2, uG 3, uG 4, uG 5⟩
    let uH' : AFH := ⟨uH 0 0, uH 1 0, uH 1 1, uH 2 0, uH 2 1, uH 2 2,
      uH 3 0, uH 3 1, uH 3 2, uH 3 3, uH 4 0, uH 4 1, uH 4 2, uH 4 3, uH 4 4,
      uH 5 0, uH 5 1, uH 5 2, uH 5 3, uH 5 4, uH 5 5⟩
    let uAJ : AJ := ⟨siSubK (siDblK (siDblK (siMul56K x0 x1))) (let s := siSubK (siAddK x0 x1) x2;
      siMul56K s s), uG', uH'⟩
    AEncl b uf uAJ := by
  intro box y0 y1 y2 w0 w1 w2 Y0 Y1 Y2 x0 x1 x2 X0 X1 X2 uG uH uf uG' uH' uAJ
  let c := boxMidV2 b
  have hb : SBoxOk box b := mkSBox56_ok hv
  have hY : ∀ (k : Fin 6) x, boxMemV2 b x → siMem (ziInfL (box.c.get k) (box.w.get k)) (x k) :=
    fun k x hx => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
  -- Direct 3-var Taylor bound (reuses `taylorN_exact_point` on the 3 active coordinates via
  -- `AEncl`!).
  have huf_cd : ∀ x, ContDiffAt ℝ 2 uf x := fun x => by
    unfold uf ups3F upsX; fun_prop
  have huf_eq := ups3F_expansion i0 i1 i2
  have huf_p1 := ups3F_partial1 i0 i1 i2 h01 h02 h12
  have huf_p2 := ups3F_partial2 i0 i1 i2 h01 h02 h12
  have huf_v : siMem (siSubK (siDblK (siDblK (siMul56K x0 x1))) (let s := siSubK (siAddK x0 x1) x2;
    siMul56K s s)) (uf c) := by
    dsimp only [uf]
    rw [huf_eq]
    have hx0 := siMemMul56K (hb.c_mem i0) (hb.c_mem i0)
    have hx1 := siMemMul56K (hb.c_mem i1) (hb.c_mem i1)
    have hx2 := siMemMul56K (hb.c_mem i2) (hb.c_mem i2)
    have hs := siMemSubK (siMemAddK hx0 hx1) hx2
    have h4 := siMemDblK (siMemDblK (siMemMul56K hx0 hx1))
    rw [show (c i0 * c i0) * (c i1 * c i1) + (c i0 * c i0) * (c i1 * c i1) + ((c i0 * c i0) * (c i1
      * c i1) + (c i0 * c i0) * (c i1 * c i1)) =
        4 * ((c i0 * c i0) * (c i1 * c i1)) by ring] at h4
    exact siMemSubK h4 (siMemMul56K hs hs)
  have huf_gm : ∀ k, siMem (uG k) (partial1 k uf c) := fun k => by
    dsimp only [uf]
    rw [huf_p1]
    have hy0 := hb.c_mem i0; have hy1 := hb.c_mem i1; have hy2 := hb.c_mem i2
    have hx0 := siMemMul56K hy0 hy0; have hx1 := siMemMul56K hy1 hy1; have hx2 := siMemMul56K hy2
      hy2
    by_cases h0 : k = i0
    · subst k; simp only [uG, ↓reduceIte]
      have h := siMemDblK (siMemDblK (siMemMul56K hy0 (siMemSubK (siMemAddK hx1 hx2) hx0)))
      convert h using 1; ring
    · by_cases h1 : k = i1
      · subst k; simp only [uG, h0, ↓reduceIte]
        have h := siMemDblK (siMemDblK (siMemMul56K hy1 (siMemSubK (siMemAddK hx0 hx2) hx1)))
        convert h using 1; ring
      · by_cases h2 : k = i2
        · subst k; simp only [uG, h0, h1, ↓reduceIte]
          have h := siMemDblK (siMemDblK (siMemMul56K hy2 (siMemSubK (siMemAddK hx0 hx1) hx2)))
          convert h using 1; ring
        · simp only [uG, h0, h1, h2, ↓reduceIte]; exact siMem_zero
  have huf_hm : ∀ j k ξ, boxMemV2 b ξ → siMem (uH j k) (partial2 j k uf ξ) := fun j k ξ hξ => by
    dsimp only [uf]
    rw [huf_p2]
    have m0 := hY i0 ξ hξ; have m1 := hY i1 ξ hξ; have m2 := hY i2 ξ hξ
    have X0m := siMemMul56K m0 m0; have X1m := siMemMul56K m1 m1; have X2m := siMemMul56K m2 m2
    by_cases h00 : k = i0 ∧ j = i0
    · rcases h00 with ⟨rfl, rfl⟩
      simp only [uH, and_self, ↓reduceIte]
      have h := siMemDblK (siMemDblK (siMemSubK (siMemAddK X1m X2m) (siMemAddK (siMemDblK X0m)
        X0m)))
      convert h using 1; ring
    · by_cases h11 : k = i1 ∧ j = i1
      · rcases h11 with ⟨rfl, rfl⟩
        simp only [uH, h01.symm, and_self, ↓reduceIte]
        have h := siMemDblK (siMemDblK (siMemSubK (siMemAddK X0m X2m) (siMemAddK (siMemDblK
          X1m) X1m)))
        convert h using 1; ring
      · by_cases h22 : k = i2 ∧ j = i2
        · rcases h22 with ⟨rfl, rfl⟩
          simp only [uH, h02.symm, h12.symm, and_self, ↓reduceIte]
          have h := siMemDblK (siMemDblK (siMemSubK (siMemAddK X0m X1m) (siMemAddK (siMemDblK
            X2m) X2m)))
          convert h using 1; ring
        · by_cases h01c : (k = i0 ∧ j = i1) ∨ (k = i1 ∧ j = i0)
          · rcases h01c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [uH, h01, h01.symm, h02, h12, and_self, and_false,
              false_and, or_true, true_or, ↓reduceIte]
              convert siMemDblK (siMemDblK (siMemDblK (siMemMul56K m0 m1))) using 1; ring
            · simp only [uH, h01, h01.symm, h02, h12, and_self, and_false,
              false_and, or_true, true_or, ↓reduceIte]
              convert siMemDblK (siMemDblK (siMemDblK (siMemMul56K m0 m1))) using 1; ring
          · by_cases h02c : (k = i0 ∧ j = i2) ∨ (k = i2 ∧ j = i0)
            · rcases h02c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp only [uH, h01, h02, h02.symm, h12.symm, and_self, and_false,
                false_and, or_self, or_true, true_or, ↓reduceIte]
                convert siMemDblK (siMemDblK (siMemDblK (siMemMul56K m0 m2))) using 1; ring
              · simp only [uH, h01, h02, h02.symm, h12.symm, and_self, and_false,
                false_and, or_self, or_true, true_or, ↓reduceIte]
                convert siMemDblK (siMemDblK (siMemDblK (siMemMul56K m0 m2))) using 1; ring
            · by_cases h12c : (k = i1 ∧ j = i2) ∨ (k = i2 ∧ j = i1)
              · rcases h12c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [uH, h01.symm, h02.symm, h12, h12.symm, and_self, and_false,
                  false_and, or_self, or_true, true_or, ↓reduceIte]
                  convert siMemDblK (siMemDblK (siMemDblK (siMemMul56K m1 m2))) using 1; ring
                · simp only [uH, h01.symm, h02.symm, h12, h12.symm, and_self, and_false,
                  false_and, or_self, or_true, true_or, ↓reduceIte]
                  convert siMemDblK (siMemDblK (siMemDblK (siMemMul56K m1 m2))) using 1; ring
              · rw [ite_eq_right h00, ite_eq_right h11, ite_eq_right h22, ite_eq_right h01c,
                ite_eq_right h02c, ite_eq_right h12c]; dsimp only [uH]
                rw [ite_eq_right (fun h => h00 ⟨h.2, h.1⟩), ite_eq_right (fun h => h11 ⟨h.2, h.1⟩),
                  ite_eq_right (fun h => h22 ⟨h.2, h.1⟩),
                  ite_eq_right (fun h => h01c (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ =>
                    Or.inl ⟨b, a⟩))),
                  ite_eq_right (fun h => h02c (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ =>
                    Or.inl ⟨b, a⟩))),
                  ite_eq_right (fun h => h12c (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ =>
                    Or.inl ⟨b, a⟩)))]
                exact siMem_zero
  -- Build a minimal `AEncl` for `uf` and apply `aSqrtL_encl` / `aCalcVBPBL_mem`!
  exact ⟨hv, fun x _ => huf_cd x, huf_v,
    fun i => by fin_cases i <;> exact huf_gm _,
    fun i j ξ hξ => by
      have hh := huf_hm j i ξ hξ
      fin_cases i <;> fin_cases j <;>
        first | exact hh | (rw [partial2_comm (huf_cd ξ) _ _]; exact huf_hm _ _ ξ hξ)⟩
  -- Note `ztMulL 0 w = 0` so the 6-dim `aCalcVBPBL` equals the 3-dim `ra, rb, rc, vb` identically!

private theorem sum_six_sparse_three (i0 i1 i2 : Fin 6)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    ∀ (f : Fin 6 → Nat) (_hf : ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → f k = 0),
    Nat.add (Nat.add (Nat.add (f 0) (f 1)) (Nat.add (f 2) (f 3))) (Nat.add (f 4) (f 5)) =
    Nat.add (Nat.add (f i0) (f i1)) (f i2) := by
  intro f hf
  have hs : (∑ k : Fin 6, f k) = f i0 + f i1 + f i2 := by
    have hsub : ({i0, i1, i2} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun k _ hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hf k hk.1 hk.2.1 hk.2.2)]
    simp [h01, h02, h12]; omega
  rw [Fin.sum_univ_six] at hs
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = f i0 + f i1 + f i2 at hs
  change ((f 0 + f 1) + (f 2 + f 3)) + (f 4 + f 5) = (f i0 + f i1) + f i2
  omega

private theorem inflate_sparse_three (box : SBox56) (i0 i1 i2 : Fin 6)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (S : J3) (sAJ : AJ)
    (hS_v : S.v = sAJ.v)
    (hS_ga : S.ga = afgGet sAJ.g i0) (hS_gb : S.gb = afgGet sAJ.g i1)
    (hS_gc : S.gc = afgGet sAJ.g i2)
    (hS_h : ∀ a b' : Fin 6,
      (a = i0 ∧ b' = i0 → S.haa = afhGet sAJ.h a b') ∧
      (a = i1 ∧ b' = i0 → S.hba = afhGet sAJ.h a b') ∧
      (a = i1 ∧ b' = i1 → S.hbb = afhGet sAJ.h a b') ∧
      (a = i2 ∧ b' = i0 → S.hca = afhGet sAJ.h a b') ∧
      (a = i2 ∧ b' = i1 → S.hcb = afhGet sAJ.h a b') ∧
      (a = i2 ∧ b' = i2 → S.hcc = afhGet sAJ.h a b'))
    (hs_g_eq : ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → afgGet sAJ.g k = .zero)
    (hs_h_eq : ∀ j k, (k ≠ i0 ∧ k ≠ i1 ∧ k ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) →
      afhGet sAJ.h j k = .zero) :
    let w0 := box.w.get i0
    let w1 := box.w.get i1
    let w2 := box.w.get i2
    aCalcVBPBL box sAJ =
      let ria := Nat.add (Nat.add (ztMulL (ziAbsL S.haa) w0) (ztMulL (ziAbsL S.hba) w1)) (ztMulL
        (ziAbsL S.hca) w2)
      let rib := Nat.add (Nat.add (ztMulL (ziAbsL S.hba) w0) (ztMulL (ziAbsL S.hbb) w1)) (ztMulL
        (ziAbsL S.hcb) w2)
      let ric := Nat.add (Nat.add (ztMulL (ziAbsL S.hca) w0) (ztMulL (ziAbsL S.hcb) w1)) (ztMulL
        (ziAbsL S.hcc) w2)
      let gl2 := Nat.add (Nat.add (ztMulL (ziAbsL S.ga) w0) (ztMulL (ziAbsL S.gb) w1)) (ztMulL
        (ziAbsL S.gc) w2)
      let q2 := Nat.add (Nat.add (ztMulL ria w0) (ztMulL rib w1)) (ztMulL ric w2)
      (ziInfL S.v (Nat.add gl2 (Nat.shiftRight (Nat.add q2 1) 1)),
       ⟨ziInfL (afgGet sAJ.g 0) (if 0 = i0 then ria else if 0 = i1 then rib else if 0 = i2 then ric
           else 0),
        ziInfL (afgGet sAJ.g 1) (if 1 = i0 then ria else if 1 = i1 then rib else if 1 = i2 then ric
          else 0),
        ziInfL (afgGet sAJ.g 2) (if 2 = i0 then ria else if 2 = i1 then rib else if 2 = i2 then ric
          else 0),
        ziInfL (afgGet sAJ.g 3) (if 3 = i0 then ria else if 3 = i1 then rib else if 3 = i2 then ric
          else 0),
        ziInfL (afgGet sAJ.g 4) (if 4 = i0 then ria else if 4 = i1 then rib else if 4 = i2 then ric
          else 0),
        ziInfL (afgGet sAJ.g 5) (if 5 = i0 then ria else if 5 = i1 then rib else if 5 = i2 then ric
          else 0)⟩) := by
  intro w0 w1 w2
  have hzt0 : ∀ w, ztMulL 0 w = 0 := fun _ => rfl
  have hsum3 := sum_six_sparse_three i0 i1 i2 h01 h02 h12
  have hrow : ∀ r : Fin 6,
      Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL (afhGet sAJ.h r 0)) box.w.w0) (ztMulL (ziAbsL
        (afhGet sAJ.h r 1)) box.w.w1))
                       (Nat.add (ztMulL (ziAbsL (afhGet sAJ.h r 2)) box.w.w2) (ztMulL (ziAbsL
                         (afhGet sAJ.h r 3)) box.w.w3)))
              (Nat.add (ztMulL (ziAbsL (afhGet sAJ.h r 4)) box.w.w4) (ztMulL (ziAbsL (afhGet sAJ.h
                r 5)) box.w.w5)) =
      if r = i0 then Nat.add (Nat.add (ztMulL (ziAbsL S.haa) w0) (ztMulL (ziAbsL S.hba) w1))
        (ztMulL (ziAbsL S.hca) w2)
      else if r = i1 then Nat.add (Nat.add (ztMulL (ziAbsL S.hba) w0) (ztMulL (ziAbsL S.hbb) w1))
        (ztMulL (ziAbsL S.hcb) w2)
      else if r = i2 then Nat.add (Nat.add (ztMulL (ziAbsL S.hca) w0) (ztMulL (ziAbsL S.hcb) w1))
        (ztMulL (ziAbsL S.hcc) w2)
      else 0 := fun r => by
    have hs := hsum3 (fun k => ztMulL (ziAbsL (afhGet sAJ.h r k)) (box.w.get k)) (fun k h0 h1 h2
      => by
      rw [hs_h_eq r k (Or.inl ⟨h0, h1, h2⟩)]; rfl)
    rw [show box.w.w0 = box.w.get 0 from rfl, show box.w.w1 = box.w.get 1 from rfl, show box.w.w2
      = box.w.get 2 from rfl,
        show box.w.w3 = box.w.get 3 from rfl, show box.w.w4 = box.w.get 4 from rfl, show box.w.w5
          = box.w.get 5 from rfl, hs]
    by_cases r0 : r = i0
    · rw [r0, ite_eq_left rfl, (hS_h i0 i0).1 ⟨rfl, rfl⟩, afhGet_comm sAJ.h i1 i0, (hS_h i1
      i0).2.1 ⟨rfl, rfl⟩, afhGet_comm sAJ.h i2 i0, (hS_h i2 i0).2.2.2.1 ⟨rfl, rfl⟩]
    · by_cases r1 : r = i1
      · rw [r1, ite_eq_right h01.symm, ite_eq_left rfl, (hS_h i1 i0).2.1 ⟨rfl, rfl⟩, (hS_h i1
        i1).2.2.1 ⟨rfl, rfl⟩, afhGet_comm sAJ.h i2 i1, (hS_h i2 i1).2.2.2.2.1 ⟨rfl, rfl⟩]
      · by_cases r2 : r = i2
        · rw [r2, ite_eq_right h02.symm, ite_eq_right h12.symm, ite_eq_left rfl, (hS_h i2
          i0).2.2.2.1 ⟨rfl, rfl⟩, (hS_h i2 i1).2.2.2.2.1 ⟨rfl, rfl⟩, (hS_h i2 i2).2.2.2.2.2 ⟨rfl,
          rfl⟩]
        · rw [ite_eq_right r0, ite_eq_right r1, ite_eq_right r2, hs_h_eq r i0 (Or.inr ⟨r0, r1,
          r2⟩), hs_h_eq r i1 (Or.inr ⟨r0, r1, r2⟩), hs_h_eq r i2 (Or.inr ⟨r0, r1, r2⟩)]; rfl
  have hgl := hsum3 (fun k => ztMulL (ziAbsL (afgGet sAJ.g k)) (box.w.get k)) (fun k h0 h1 h2 => by
    rw [hs_g_eq k h0 h1 h2]
    rfl)
  simp only [hS_ga.symm, hS_gb.symm, hS_gc.symm, SBoxW.get] at hgl
  unfold aCalcVBPBL AnalyticBase56.aCalcVBPB; dsimp only
  have hr0 := hrow 0; rw [afhGet_comm sAJ.h 1 0, afhGet_comm sAJ.h 2 0, afhGet_comm sAJ.h 3 0,
    afhGet_comm sAJ.h 4 0, afhGet_comm sAJ.h 5 0] at hr0
  have hr1 := hrow 1; rw [afhGet_comm sAJ.h 2 1, afhGet_comm sAJ.h 3 1, afhGet_comm sAJ.h 4 1,
    afhGet_comm sAJ.h 5 1] at hr1
  have hr2 := hrow 2
  rw [afhGet_comm sAJ.h 3 2, afhGet_comm sAJ.h 4 2, afhGet_comm sAJ.h 5 2] at hr2
  have hr3 := hrow 3; rw [afhGet_comm sAJ.h 4 3, afhGet_comm sAJ.h 5 3] at hr3
  have hr4 := hrow 4; rw [afhGet_comm sAJ.h 5 4] at hr4
  have hr5 := hrow 5
  change (((ztMulL (ziAbsL sAJ.h.h00) box.w.w0).add (ztMulL (ziAbsL sAJ.h.h10) box.w.w1)).add
    ((ztMulL (ziAbsL sAJ.h.h20) box.w.w2).add (ztMulL (ziAbsL sAJ.h.h30) box.w.w3))).add ((ztMulL
    (ziAbsL sAJ.h.h40) box.w.w4).add (ztMulL (ziAbsL sAJ.h.h50) box.w.w5)) = _ at hr0
  change (((ztMulL (ziAbsL sAJ.h.h10) box.w.w0).add (ztMulL (ziAbsL sAJ.h.h11) box.w.w1)).add
    ((ztMulL (ziAbsL sAJ.h.h21) box.w.w2).add (ztMulL (ziAbsL sAJ.h.h31) box.w.w3))).add ((ztMulL
    (ziAbsL sAJ.h.h41) box.w.w4).add (ztMulL (ziAbsL sAJ.h.h51) box.w.w5)) = _ at hr1
  change (((ztMulL (ziAbsL sAJ.h.h20) box.w.w0).add (ztMulL (ziAbsL sAJ.h.h21) box.w.w1)).add
    ((ztMulL (ziAbsL sAJ.h.h22) box.w.w2).add (ztMulL (ziAbsL sAJ.h.h32) box.w.w3))).add ((ztMulL
    (ziAbsL sAJ.h.h42) box.w.w4).add (ztMulL (ziAbsL sAJ.h.h52) box.w.w5)) = _ at hr2
  change (((ztMulL (ziAbsL sAJ.h.h30) box.w.w0).add (ztMulL (ziAbsL sAJ.h.h31) box.w.w1)).add
    ((ztMulL (ziAbsL sAJ.h.h32) box.w.w2).add (ztMulL (ziAbsL sAJ.h.h33) box.w.w3))).add ((ztMulL
    (ziAbsL sAJ.h.h43) box.w.w4).add (ztMulL (ziAbsL sAJ.h.h53) box.w.w5)) = _ at hr3
  change (((ztMulL (ziAbsL sAJ.h.h40) box.w.w0).add (ztMulL (ziAbsL sAJ.h.h41) box.w.w1)).add
    ((ztMulL (ziAbsL sAJ.h.h42) box.w.w2).add (ztMulL (ziAbsL sAJ.h.h43) box.w.w3))).add ((ztMulL
    (ziAbsL sAJ.h.h44) box.w.w4).add (ztMulL (ziAbsL sAJ.h.h54) box.w.w5)) = _ at hr4
  change (((ztMulL (ziAbsL sAJ.h.h50) box.w.w0).add (ztMulL (ziAbsL sAJ.h.h51) box.w.w1)).add
    ((ztMulL (ziAbsL sAJ.h.h52) box.w.w2).add (ztMulL (ziAbsL sAJ.h.h53) box.w.w3))).add ((ztMulL
    (ziAbsL sAJ.h.h54) box.w.w4).add (ztMulL (ziAbsL sAJ.h.h55) box.w.w5)) = _ at hr5
  have hq_sum := hsum3 (fun k => ztMulL (if k = i0 then Nat.add (Nat.add (ztMulL (ziAbsL S.haa)
    w0) (ztMulL (ziAbsL S.hba) w1)) (ztMulL (ziAbsL S.hca) w2) else if k = i1 then Nat.add
    (Nat.add (ztMulL (ziAbsL S.hba) w0) (ztMulL (ziAbsL S.hbb) w1)) (ztMulL (ziAbsL S.hcb) w2)
    else if k = i2 then Nat.add (Nat.add (ztMulL (ziAbsL S.hca) w0) (ztMulL (ziAbsL S.hcb) w1))
    (ztMulL (ziAbsL S.hcc) w2) else 0) (box.w.get k)) (fun k h0 h1 h2 => by simp [h0, h1, h2,
    hzt0])
  simp only [h01.symm, h02.symm, h12.symm, ↓reduceIte] at hq_sum
  have hq_sum' := hq_sum
  change Nat.add (Nat.add (Nat.add (ztMulL _ box.w.w0) (ztMulL _ box.w.w1)) (Nat.add (ztMulL _
    box.w.w2) (ztMulL _ box.w.w3))) (Nat.add (ztMulL _ box.w.w4) (ztMulL _ box.w.w5))
      = _ at hq_sum'
  have hgl_r : Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL sAJ.g.g0) box.w.w0) (ztMulL (ziAbsL
    sAJ.g.g1) box.w.w1)) (Nat.add (ztMulL (ziAbsL sAJ.g.g2) box.w.w2) (ztMulL (ziAbsL sAJ.g.g3)
    box.w.w3))) (Nat.add (ztMulL (ziAbsL sAJ.g.g4) box.w.w4) (ztMulL (ziAbsL sAJ.g.g5) box.w.w5))
    = Nat.add (Nat.add (ztMulL (ziAbsL S.ga) w0) (ztMulL (ziAbsL S.gb) w1)) (ztMulL (ziAbsL S.gc)
    w2) := hgl
  refine Prod.ext ?_ ?_
  · dsimp only; rw [hS_v, hgl_r, hr0, hr1, hr2, hr3, hr4, hr5, hq_sum']
  · dsimp only; rw [hr0, hr1, hr2, hr3, hr4, hr5]; rfl

private theorem sqrt_three_enclosure {b : CBox6} (i0 i1 i2 : Fin 6)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    {sf : (Fin 6 → ℝ) → ℝ} (hupos : ∀ x, boxMemV2 b x →
      0 < upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2))
    (hs_p1_zero : ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial1 k sf x = 0)
    (hs_p2_zero : ∀ j k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial2 j k sf x = 0) :
    let box := mkSBox56 b
    let w0 := box.w.get i0
    let w1 := box.w.get i1
    let w2 := box.w.get i2
    ∀ (SO : J3) (sO : AJ),
      SO.v = sO.v → SO.ga = afgGet sO.g i0 → SO.gb = afgGet sO.g i1 → SO.gc = afgGet sO.g i2 →
      (∀ a b' : Fin 6, (a = i0 ∧ b' = i0 → SO.haa = afhGet sO.h a b') ∧ (a = i1 ∧ b' = i0 → SO.hba =
        afhGet sO.h a b') ∧
        (a = i1 ∧ b' = i1 → SO.hbb = afhGet sO.h a b') ∧ (a = i2 ∧ b' = i0 → SO.hca = afhGet sO.h a
          b') ∧
        (a = i2 ∧ b' = i1 → SO.hcb = afhGet sO.h a b') ∧ (a = i2 ∧ b' = i2 → SO.hcc = afhGet sO.h a
          b')) →
      AEncl b sf sO →
      let ria := Nat.add (Nat.add (ztMulL (ziAbsL SO.haa) w0) (ztMulL (ziAbsL SO.hba) w1)) (ztMulL
        (ziAbsL SO.hca) w2)
      let rib := Nat.add (Nat.add (ztMulL (ziAbsL SO.hba) w0) (ztMulL (ziAbsL SO.hbb) w1)) (ztMulL
        (ziAbsL SO.hcb) w2)
      let ric := Nat.add (Nat.add (ztMulL (ziAbsL SO.hca) w0) (ztMulL (ziAbsL SO.hcb) w1)) (ztMulL
        (ziAbsL SO.hcc) w2)
      let gl2 := Nat.add (Nat.add (ztMulL (ziAbsL SO.ga) w0) (ztMulL (ziAbsL SO.gb) w1)) (ztMulL
        (ziAbsL SO.gc) w2)
      let q2 := Nat.add (Nat.add (ztMulL ria w0) (ztMulL rib w1)) (ztMulL ric w2)
      aCalcVBPBL box sO = (ziInfL SO.v (Nat.add gl2 (Nat.shiftRight (Nat.add q2 1) 1)), ⟨ziInfL
        (afgGet sO.g 0) (if 0 = i0 then ria else if 0 = i1 then rib else if 0 = i2 then ric else 0),
        ziInfL (afgGet sO.g 1) (if 1 = i0 then ria else if 1 = i1 then rib else if 1 = i2 then ric
        else 0), ziInfL (afgGet sO.g 2) (if 2 = i0 then ria else if 2 = i1 then rib else if 2 = i2
        then ric else 0), ziInfL (afgGet sO.g 3) (if 3 = i0 then ria else if 3 = i1 then rib else if
        3 = i2 then ric else 0), ziInfL (afgGet sO.g 4) (if 4 = i0 then ria else if 4 = i1 then rib
        else if 4 = i2 then ric else 0), ziInfL (afgGet sO.g 5) (if 5 = i0 then ria else if 5 = i1
        then rib else if 5 = i2 then ric else 0)⟩) →
      (∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2)) ∧ (∀ x,
        boxMemV2 b x → ContDiffAt ℝ 2 sf x) ∧ siMem SO.v (sf (boxMidV2 b)) ∧ siMem SO.ga (partial1
        i0 sf (boxMidV2 b)) ∧ siMem SO.gb (partial1 i1 sf (boxMidV2 b)) ∧ siMem SO.gc (partial1 i2
        sf (boxMidV2 b)) ∧
      (∀ ξ, boxMemV2 b ξ → siMem SO.haa (partial2 i0 i0 sf ξ) ∧ siMem SO.hba (partial2 i0 i1 sf ξ) ∧
        siMem SO.hbb (partial2 i1 i1 sf ξ) ∧ siMem SO.hca (partial2 i0 i2 sf ξ) ∧ siMem SO.hcb
        (partial2 i1 i2 sf ξ) ∧ siMem SO.hcc (partial2 i2 i2 sf ξ)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfL SO.v (Nat.add gl2 (Nat.shiftRight (Nat.add q2 1) 1))) (sf
        x)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfL SO.ga ria) (partial1 i0 sf x) ∧ siMem (ziInfL SO.gb rib)
        (partial1 i1 sf x) ∧ siMem (ziInfL SO.gc ric) (partial1 i2 sf x)) ∧
      (∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial1 k sf x = 0) ∧ (∀ j k, k ≠ i0 → k
        ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial2 j k sf x = 0) := by
  intro box w0 w1 w2 SO sO hSv hSga hSgb hSgc hSh hsAO ria rib ric gl2 q2 hvpeq
  refine ⟨hupos, hsAO.diff2, hSv ▸ hsAO.v_mem, hSga ▸ hsAO.g_mem i0, hSgb ▸ hsAO.g_mem i1, hSgc ▸
    hsAO.g_mem i2,
    fun ξ hξ => ⟨(hSh i0 i0).1 ⟨rfl, rfl⟩ ▸ hsAO.e_mem i0 i0 ξ hξ, (hSh i1 i0).2.1 ⟨rfl, rfl⟩ ▸
      hsAO.e_mem i1 i0 ξ hξ,
      (hSh i1 i1).2.2.1 ⟨rfl, rfl⟩ ▸ hsAO.e_mem i1 i1 ξ hξ, (hSh i2 i0).2.2.2.1 ⟨rfl, rfl⟩ ▸
          hsAO.e_mem i2 i0 ξ hξ,
      (hSh i2 i1).2.2.2.2.1 ⟨rfl, rfl⟩ ▸ hsAO.e_mem i2 i1 ξ hξ, (hSh i2 i2).2.2.2.2.2 ⟨rfl, rfl⟩ ▸
          hsAO.e_mem i2 i2 ξ hξ⟩,
    fun x hx => by have := (aCalcVBPBL_mem hsAO hx).1; rwa [hvpeq] at this,
    fun x hx => by
      have hp := (aCalcVBPBL_mem hsAO hx).2
      have hpa : ∀ r : Fin 6, afgGet (aCalcVBPBL box sO).2 r = ziInfL (afgGet sO.g r) (if r = i0
        then ria else if r = i1 then rib else if r = i2 then ric else 0) := fun r => by
        rw [hvpeq]
        fin_cases r <;> rfl
      exact ⟨by have := hp i0; rwa [hpa i0, ite_eq_left rfl, ← hSga] at this,
             by have := hp i1; rwa [hpa i1, ite_eq_right h01.symm, ite_eq_left rfl, ← hSgb] at
               this,
             by have := hp i2; rwa [hpa i2, ite_eq_right h02.symm, ite_eq_right h12.symm,
               ite_eq_left rfl, ← hSgc] at this⟩,
    hs_p1_zero, hs_p2_zero⟩

private theorem pack_sqrt_three_bounds {b : CBox6} (i0 i1 i2 : Fin 6) (w0 w1 w2 : Nat)
    (sf : (Fin 6 → ℝ) → ℝ) :
    ∀ (SO S' : J3) {SV' p0' p1' p2' : SI},
    let ria := Nat.add (Nat.add (ztMulL (ziAbsL SO.haa) w0) (ztMulL (ziAbsL SO.hba) w1)) (ztMulL
      (ziAbsL SO.hca) w2)
    let rib := Nat.add (Nat.add (ztMulL (ziAbsL SO.hba) w0) (ztMulL (ziAbsL
      SO.hbb) w1)) (ztMulL (ziAbsL SO.hcb) w2)
    let ric := Nat.add (Nat.add (ztMulL (ziAbsL
      SO.hca) w0) (ztMulL (ziAbsL SO.hcb) w1)) (ztMulL (ziAbsL SO.hcc) w2)
    let gl2 := Nat.add (Nat.add (ztMulL (ziAbsL SO.ga) w0) (ztMulL (ziAbsL SO.gb) w1)) (ztMulL
      (ziAbsL SO.gc) w2)
    let q2 := Nat.add (Nat.add (ztMulL ria w0) (ztMulL rib w1)) (ztMulL ric
      w2)
    (SO, ziInfL SO.v (Nat.add gl2 (Nat.shiftRight (Nat.add q2 1) 1)), ziInfL SO.ga ria, ziInfL
      SO.gb rib, ziInfL SO.gc ric) = (S', SV', p0', p1', p2') →
    let ria' := Nat.add (Nat.add (ztMulL (ziAbsL S'.haa) w0) (ztMulL (ziAbsL S'.hba) w1)) (ztMulL
      (ziAbsL S'.hca) w2)
    let rib' := Nat.add (Nat.add (ztMulL (ziAbsL S'.hba) w0) (ztMulL
      (ziAbsL S'.hbb) w1)) (ztMulL (ziAbsL S'.hcb) w2)
    let ric' := Nat.add (Nat.add (ztMulL
      (ziAbsL S'.hca) w0) (ztMulL (ziAbsL S'.hcb) w1)) (ztMulL (ziAbsL S'.hcc) w2)
    let gl2' := Nat.add (Nat.add (ztMulL (ziAbsL S'.ga) w0) (ztMulL (ziAbsL S'.gb) w1)) (ztMulL
      (ziAbsL S'.gc) w2)
    let q2' := Nat.add (Nat.add (ztMulL ria' w0) (ztMulL rib' w1)) (ztMulL
      ric' w2)
    (∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2)) ∧ (∀ x,
      boxMemV2 b x → ContDiffAt ℝ 2 sf x) ∧ siMem S'.v (sf (boxMidV2 b)) ∧ siMem S'.ga (partial1
      i0 sf (boxMidV2 b)) ∧ siMem S'.gb (partial1 i1 sf (boxMidV2 b)) ∧ siMem S'.gc (partial1 i2
      sf (boxMidV2 b)) ∧ (∀ ξ, boxMemV2 b ξ → siMem S'.haa (partial2 i0 i0 sf ξ) ∧ siMem S'.hba
      (partial2 i0 i1 sf ξ) ∧ siMem S'.hbb (partial2 i1 i1 sf ξ) ∧ siMem S'.hca (partial2 i0 i2 sf
      ξ) ∧ siMem S'.hcb (partial2 i1 i2 sf ξ) ∧ siMem S'.hcc (partial2 i2 i2 sf ξ)) ∧ (∀ x,
      boxMemV2 b x → siMem (ziInfL S'.v (Nat.add gl2' (Nat.shiftRight (Nat.add q2' 1) 1))) (sf x))
      ∧ (∀ x, boxMemV2 b x → siMem (ziInfL S'.ga ria') (partial1 i0 sf x) ∧ siMem (ziInfL S'.gb
      rib') (partial1 i1 sf x) ∧ siMem (ziInfL S'.gc ric') (partial1 i2 sf x)) ∧ (∀ k, k ≠ i0 → k
      ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial1 k sf x = 0) ∧ (∀ j k, k ≠ i0 → k ≠ i1 → k ≠ i2
      → ∀ x, boxMemV2 b x → partial2 j k sf x = 0) →
    (∀ (x : Fin 6 → ℝ), boxMemV2 b x → 0 < upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2)) ∧ (∀ x,
      boxMemV2 b x → ContDiffAt ℝ 2 sf x) ∧ siMem S'.v (sf (boxMidV2 b)) ∧ siMem S'.ga (partial1
      i0 sf (boxMidV2 b)) ∧ siMem S'.gb (partial1 i1 sf (boxMidV2 b)) ∧ siMem S'.gc (partial1 i2
      sf (boxMidV2 b)) ∧ (∀ ξ, boxMemV2 b ξ → siMem S'.haa (partial2 i0 i0 sf ξ) ∧ siMem S'.hba
      (partial2 i0 i1 sf ξ) ∧ siMem S'.hbb (partial2 i1 i1 sf ξ) ∧ siMem S'.hca (partial2 i0 i2 sf
      ξ) ∧ siMem S'.hcb (partial2 i1 i2 sf ξ) ∧ siMem S'.hcc (partial2 i2 i2 sf ξ)) ∧ (∀ x,
      boxMemV2 b x → siMem SV' (sf x)) ∧ (∀ x, boxMemV2 b x → siMem p0' (partial1 i0 sf x) ∧ siMem
      p1' (partial1 i1 sf x) ∧ siMem p2' (partial1 i2 sf x)) ∧ (∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀
      x, boxMemV2 b x → partial1 k sf x = 0) ∧ (∀ j k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b
      x → partial2 j k sf x = 0) := by
  intro _ _ _ _ _ _ _ _ _ _ _ ht _ _ _ _ _ h; cases ht; exact h

private theorem inflate_ups3_input (box : SBox56) (i0 i1 i2 : Fin 6)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    let y0 := box.c.get i0; let y1 := box.c.get i1; let y2 := box.c.get i2
    let w0 := box.w.get i0; let w1 := box.w.get i1; let w2 := box.w.get i2
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let uG : Fin 6 → SI := fun k =>
      if k = i0 then siDblK (siDblK (siMul56K y0 (siSubK (siAddK x1 x2) x0)))
      else if k = i1 then siDblK (siDblK (siMul56K y1 (siSubK (siAddK x0 x2) x1)))
      else if k = i2 then siDblK (siDblK (siMul56K y2 (siSubK (siAddK x0 x1) x2)))
      else .zero
    let uH : Fin 6 → Fin 6 → SI := fun j k =>
      if j = i0 ∧ k = i0 then siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X0) X0)))
      else if j = i1 ∧ k = i1 then siDblK (siDblK (siSubK (siAddK X0 X2) (siAddK (siDblK X1) X1)))
      else if j = i2 ∧ k = i2 then siDblK (siDblK (siSubK (siAddK X0 X1) (siAddK (siDblK X2) X2)))
      else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then siDblK (siDblK (siDblK (siMul56K Y0 Y1)))
      else if (j = i0 ∧ k = i2) ∨ (j = i2 ∧ k = i0) then siDblK (siDblK (siDblK (siMul56K Y0 Y2)))
      else if (j = i1 ∧ k = i2) ∨ (j = i2 ∧ k = i1) then siDblK (siDblK (siDblK (siMul56K Y1 Y2)))
      else .zero
    let uG' : AFG := ⟨uG 0, uG 1, uG 2, uG 3, uG 4, uG 5⟩
    let uH' : AFH := ⟨uH 0 0, uH 1 0, uH 1 1, uH 2 0, uH 2 1, uH 2 2,
      uH 3 0, uH 3 1, uH 3 2, uH 3 3, uH 4 0, uH 4 1, uH 4 2, uH 4 3, uH 4 4,
      uH 5 0, uH 5 1, uH 5 2, uH 5 3, uH 5 4, uH 5 5⟩
    let uAJ : AJ := ⟨siSubK (siDblK (siDblK (siMul56K x0 x1))) (let s := siSubK (siAddK x0 x1) x2;
      siMul56K s s), uG', uH'⟩
    (∀ x y : Fin 6, uH x y = uH y x) →
    (∀ a b' : Fin 6, afhGet uH' a b' = uH b' a) →
    aCalcVBPBL box uAJ =
      let ga := siDblK (siDblK (siMul56K y0 (siSubK (siAddK x1 x2) x0)))
      let gb := siDblK (siDblK (siMul56K y1 (siSubK (siAddK x0 x2) x1)))
      let gc := siDblK (siDblK (siMul56K y2 (siSubK (siAddK x0 x1) x2)))
      let haa := siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X0) X0)))
      let hbb := siDblK (siDblK (siSubK (siAddK X0 X2) (siAddK (siDblK X1) X1)))
      let hcc := siDblK (siDblK (siSubK (siAddK X0 X1) (siAddK (siDblK X2) X2)))
      let hab := siDblK (siDblK (siDblK (siMul56K Y0 Y1)))
      let hac := siDblK (siDblK (siDblK (siMul56K Y0 Y2)))
      let hbc := siDblK (siDblK (siDblK (siMul56K Y1 Y2)))
      let ra := Nat.add (Nat.add (ztMulL (ziAbsL haa) w0) (ztMulL (ziAbsL hab) w1)) (ztMulL (ziAbsL
        hac) w2)
      let rb := Nat.add (Nat.add (ztMulL (ziAbsL hab) w0) (ztMulL (ziAbsL hbb) w1)) (ztMulL (ziAbsL
        hbc) w2)
      let rc := Nat.add (Nat.add (ztMulL (ziAbsL hac) w0) (ztMulL (ziAbsL hbc) w1)) (ztMulL (ziAbsL
        hcc) w2)
      let gl := Nat.add (Nat.add (ztMulL (ziAbsL ga) w0) (ztMulL (ziAbsL gb) w1)) (ztMulL (ziAbsL
        gc) w2)
      let q := Nat.add (Nat.add (ztMulL ra w0) (ztMulL rb w1)) (ztMulL rc w2)
      (ziInfL uAJ.v (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1)),
       ⟨ziInfL (uG 0) (if 0 = i0 then ra else if 0 = i1 then rb else if 0 = i2 then rc else 0),
        ziInfL (uG 1) (if 1 = i0 then ra else if 1 = i1 then rb else if 1 = i2 then rc else 0),
        ziInfL (uG 2) (if 2 = i0 then ra else if 2 = i1 then rb else if 2 = i2 then rc else 0),
        ziInfL (uG 3) (if 3 = i0 then ra else if 3 = i1 then rb else if 3 = i2 then rc else 0),
        ziInfL (uG 4) (if 4 = i0 then ra else if 4 = i1 then rb else if 4 = i2 then rc else 0),
        ziInfL (uG 5)
          (if 5 = i0 then ra else if 5 = i1 then rb else if 5 = i2 then rc else 0)⟩) := by
  intro y0 y1 y2 w0 w1 w2 Y0 Y1 Y2 x0 x1 x2 X0 X1 X2 uG uH uG' uH' uAJ hsym_uH heq_uH
  let U : J3 := ⟨uAJ.v, uG i0, uG i1, uG i2, uH i0 i0, uH i1 i0, uH i1 i1, uH i2 i0, uH i2 i1,
    uH i2 i2⟩
  have hG (k : Fin 6) : afgGet uAJ.g k = uG k := by fin_cases k <;> rfl
  have hH (j k : Fin 6) : afhGet uAJ.h j k = uH j k := (heq_uH j k).trans (hsym_uH k j)
  have hGzero (k : Fin 6) (h0 : k ≠ i0) (h1 : k ≠ i1) (h2 : k ≠ i2) : afgGet uAJ.g k = .zero := by
    simp only [hG, uG, h0, h1, h2, ↓reduceIte]
  have hHzero (j k : Fin 6)
      (ho : (k ≠ i0 ∧ k ≠ i1 ∧ k ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2)) :
      afhGet uAJ.h j k = .zero := by
    rw [hH]
    rcases ho with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [uH, h0, h1, h2, and_false, false_and, or_self, ↓reduceIte]
  have hV := inflate_sparse_three box i0 i1 i2 h01 h02 h12 U uAJ rfl (hG i0).symm
    (hG i1).symm (hG i2).symm (fun a b' => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩ <;> exact (hH _ _).symm) hGzero hHzero
  simpa only [U, hG, uG, uH, h01, h02, h12, h01.symm, h02.symm, h12.symm, and_self,
    false_and, and_false, or_false, false_or, ↓reduceIte, w0, w1, w2] using hV

private theorem sqrt_ups3_derivatives_vanish {b : CBox6} (i0 i1 i2 : Fin 6)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hupos : ∀ x, boxMemV2 b x → 0 < ups3F i0 i1 i2 x)
    (huf_cd : ∀ x, ContDiffAt ℝ 2 (ups3F i0 i1 i2) x) :
    let sf := Real.sqrt ∘ ups3F i0 i1 i2
    (∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial1 k sf x = 0) ∧
    (∀ j k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial2 j k sf x = 0) := by
  dsimp only
  constructor
  · intro k h0 h1 h2 x hx
    rw [partial1_comp ((Real.contDiffAt_sqrt (ne_of_gt (hupos x hx))).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      ((huf_cd x).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) k,
      ups3F_partial1 i0 i1 i2 h01 h02 h12,
      ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, mul_zero]
  · intro j k h0 h1 h2 x hx
    rw [partial2_comp (Real.contDiffAt_sqrt (ne_of_gt (hupos x hx))) (huf_cd x) j k,
      ups3F_partial1 i0 i1 i2 h01 h02 h12 k, ups3F_partial2 i0 i1 i2 h01 h02 h12 j k]
    simp only [h0, h1, h2, false_and, or_self, ↓reduceIte, mul_zero, add_zero]

private theorem threeIndexHessian_symm (i0 i1 i2 : Fin 6) (d0 d1 d2 e01 e02 e12 : SI)
    (x y : Fin 6) :
    let uH : Fin 6 → Fin 6 → SI := fun j k =>
      if j = i0 ∧ k = i0 then d0
      else if j = i1 ∧ k = i1 then d1
      else if j = i2 ∧ k = i2 then d2
      else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then e01
      else if (j = i0 ∧ k = i2) ∨ (j = i2 ∧ k = i0) then e02
      else if (j = i1 ∧ k = i2) ∨ (j = i2 ∧ k = i1) then e12
      else .zero
    uH x y = uH y x := by
  intro uH
  by_cases h00 : x = i0 ∧ y = i0; · rw [h00.1, h00.2]
  by_cases h11 : x = i1 ∧ y = i1; · rw [h11.1, h11.2]
  by_cases h22 : x = i2 ∧ y = i2; · rw [h22.1, h22.2]
  dsimp only [uH]
  rw [ite_eq_right h00, ite_eq_right h11, ite_eq_right h22,
      ite_eq_right (fun h : y = i0 ∧ x = i0 => h00 ⟨h.2, h.1⟩),
      ite_eq_right (fun h : y = i1 ∧ x = i1 => h11 ⟨h.2, h.1⟩),
      ite_eq_right (fun h : y = i2 ∧ x = i2 => h22 ⟨h.2, h.1⟩)]
  have hswap : ∀ p q : Fin 6,
      ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ↔ ((y = p ∧ x = q) ∨ (y = q ∧ x = p)) :=
    fun _ _ => ⟨fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩),
                fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
  simp only [hswap i0 i1, hswap i0 i2, hswap i1 i2]

private theorem threeIndexHessian_eq_zero (i0 i1 i2 : Fin 6) (d0 d1 d2 e01 e02 e12 : SI)
    (j k : Fin 6)
    (h : (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) ∨ (k ≠ i0 ∧ k ≠ i1 ∧ k ≠ i2)) :
    (if j = i0 ∧ k = i0 then d0
      else if j = i1 ∧ k = i1 then d1
      else if j = i2 ∧ k = i2 then d2
      else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then e01
      else if (j = i0 ∧ k = i2) ∨ (j = i2 ∧ k = i0) then e02
      else if (j = i1 ∧ k = i2) ∨ (j = i2 ∧ k = i1) then e12
      else .zero) = .zero := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    (rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto),
         ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)])

private theorem afhGet_of_symm (uH : Fin 6 → Fin 6 → SI) (hsym_uH : ∀ x y : Fin 6, uH x y = uH y x)
    (a b' : Fin 6) :
    afhGet ⟨uH 0 0, uH 1 0, uH 1 1, uH 2 0, uH 2 1, uH 2 2, uH 3 0, uH 3 1, uH 3 2, uH 3 3, uH 4 0,
      uH 4 1, uH 4 2, uH 4 3, uH 4 4, uH 5 0, uH 5 1, uH 5 2, uH 5 3, uH 5 4, uH 5 5⟩ a b' =
        uH b' a := by
  match a, b' with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5
  | 0, 1 | 0, 2 | 1, 2 | 0, 3 | 1, 3 | 2, 3
  | 0, 4 | 1, 4 | 2, 4 | 3, 4 | 0, 5 | 1, 5 | 2, 5 | 3, 5 | 4, 5 => rfl
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 => exact hsym_uH _ _

theorem sqrtUps3_encl {b : CBox6} (i0 i1 i2 : Fin 6) (h01lt : i0 < i1) (h02lt : i0 < i2) (h12lt : i1
  < i2)
    (p0 p1 p2 p3 : QR) {S : J3} {SV p0B p1B p2B : SI}
    (hv : boxValidB b.lo b.hi = true)
    (hok :
      let box := mkSBox56 b
      let y0 := box.c.get i0; let y1 := box.c.get i1; let y2 := box.c.get i2
      let w0 := box.w.get i0; let w1 := box.w.get i1; let w2 := box.w.get i2
      let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
      let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
      let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
      sqrtUps3 w0 w1 w2 y0 y1 y2 Y0 Y1 Y2 x0 x1 x2 X0 X1 X2 p0 p1 p2 p3 = some (S, SV, p0B, p1B,
        p2B)) :
    let sf : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2))
    (∀ x, boxMemV2 b x → 0 < upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2)) ∧
    (∀ x, boxMemV2 b x → ContDiffAt ℝ 2 sf x) ∧
    siMem S.v (sf (boxMidV2 b)) ∧
    siMem S.ga (partial1 i0 sf (boxMidV2 b)) ∧
    siMem S.gb (partial1 i1 sf (boxMidV2 b)) ∧
    siMem S.gc (partial1 i2 sf (boxMidV2 b)) ∧
    (∀ ξ, boxMemV2 b ξ →
      siMem S.haa (partial2 i0 i0 sf ξ) ∧ siMem S.hba (partial2 i0 i1 sf ξ) ∧
      siMem S.hbb (partial2 i1 i1 sf ξ) ∧ siMem S.hca (partial2 i0 i2 sf ξ) ∧
      siMem S.hcb (partial2 i1 i2 sf ξ) ∧ siMem S.hcc (partial2 i2 i2 sf ξ)) ∧
    (∀ x, boxMemV2 b x → siMem SV (sf x)) ∧
    (∀ x, boxMemV2 b x → siMem p0B (partial1 i0 sf x) ∧ siMem p1B (partial1 i1 sf x) ∧ siMem p2B
      (partial1 i2 sf x)) ∧
    (∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial1 k sf x = 0) ∧
    (∀ j k, k ≠ i0 → k ≠ i1 → k ≠ i2 → ∀ x, boxMemV2 b x → partial2 j k sf x = 0) := by
  intro sf
  have h01 : i0 ≠ i1 := ne_of_lt h01lt; have h02 : i0 ≠ i2 := ne_of_lt h02lt; have h12 : i1 ≠ i2 :=
    ne_of_lt h12lt
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hv
  set c := boxMidV2 b
  set y0 := box.c.get i0; set y1 := box.c.get i1; set y2 := box.c.get i2
  set w0 := box.w.get i0; set w1 := box.w.get i1; set w2 := box.w.get i2
  set Y0 := ziInfL y0 w0; set Y1 := ziInfL y1 w1; set Y2 := ziInfL y2 w2
  set x0 := siMul56K y0 y0; set x1 := siMul56K y1 y1; set x2 := siMul56K y2 y2
  set X0 := siMul56K Y0 Y0; set X1 := siMul56K Y1 Y1; set X2 := siMul56K Y2 Y2
  let uG : Fin 6 → SI := fun k =>
    if k = i0 then siDblK (siDblK (siMul56K y0 (siSubK (siAddK x1 x2) x0)))
    else if k = i1 then siDblK (siDblK (siMul56K y1 (siSubK (siAddK x0 x2) x1)))
    else if k = i2 then siDblK (siDblK (siMul56K y2 (siSubK (siAddK x0 x1) x2)))
    else .zero
  let uH : Fin 6 → Fin 6 → SI := fun j k =>
    if j = i0 ∧ k = i0 then siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK (siDblK X0) X0)))
    else if j = i1 ∧ k = i1 then siDblK (siDblK (siSubK (siAddK X0 X2) (siAddK (siDblK X1) X1)))
    else if j = i2 ∧ k = i2 then siDblK (siDblK (siSubK (siAddK X0 X1) (siAddK (siDblK X2) X2)))
    else if (j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0) then siDblK (siDblK (siDblK (siMul56K Y0 Y1)))
    else if (j = i0 ∧ k = i2) ∨ (j = i2 ∧ k = i0) then siDblK (siDblK (siDblK (siMul56K Y0 Y2)))
    else if (j = i1 ∧ k = i2) ∨ (j = i2 ∧ k = i1) then siDblK (siDblK (siDblK (siMul56K Y1 Y2)))
    else .zero
  let uf := ups3F i0 i1 i2
  have huf_cd (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 uf x := by
    unfold uf ups3F upsX
    fun_prop
  let uG' : AFG := ⟨uG 0, uG 1, uG 2, uG 3, uG 4, uG 5⟩
  let uH' : AFH := ⟨uH 0 0, uH 1 0, uH 1 1, uH 2 0, uH 2 1, uH 2 2, uH 3 0, uH 3 1, uH 3 2, uH 3 3,
                    uH 4 0, uH 4 1, uH 4 2, uH 4 3, uH 4 4, uH 5 0, uH 5 1, uH 5 2, uH 5 3, uH 5 4,
                      uH 5 5⟩
  let uAJ : AJ := ⟨siSubK (siDblK (siDblK (siMul56K x0 x1))) (let s := siSubK (siAddK x0 x1) x2;
    siMul56K s s), uG', uH'⟩
  have hU_encl : AEncl b uf uAJ := ups3_input_encl hv i0 i1 i2 h01 h02 h12
  have hsym_uH : ∀ x y : Fin 6, uH x y = uH y x :=
    fun x y => threeIndexHessian_symm i0 i1 i2 _ _ _ _ _ _ x y
  have heq_uH : ∀ a b' : Fin 6, afhGet uH' a b' = uH b' a := afhGet_of_symm uH hsym_uH
  have hvp_eq := inflate_ups3_input box i0 i1 i2 h01 h02 h12 hsym_uH heq_uH
  unfold sqrtUps3 at hok; dsimp only at hok
  obtain ⟨uV, huV, hok⟩ := optSomeLp hok
  obtain ⟨uB, huB, hok⟩ := optSomeLp hok
  obtain ⟨uFv, huFv, hok⟩ := optSomeLp hok
  obtain ⟨uFb, huFb, hok⟩ := optSomeLp hok
  obtain ⟨i2vb, hi2vb, hok⟩ := optSomeLp hok
  injection hok with hprod
  have hS_eq : S = _ := congrArg Prod.fst hprod.symm
  have hSV_eq : SV = _ := congrArg (fun p => p.2.1) hprod.symm
  have hp0_eq : p0B = _ := congrArg (fun p => p.2.2.1) hprod.symm
  have hp1_eq : p1B = _ := congrArg (fun p => p.2.2.2.1) hprod.symm
  have hp2_eq : p2B = _ := congrArg (fun p => p.2.2.2.2) hprod.symm
  have hs_ok : aSqrtL box p0 p1 p2 p3 uAJ = some (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb
    (siNegK (siMul56K uFb i2vb))) := by
    have hvb_eq : (aCalcVBPBL box uAJ).1 =
        ziInfL (siSubK (siDblK (siDblK (siMul56K x0 x1))) (let s := siSubK (siAddK x0 x1) x2;
          siMul56K s s))
          (Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL (siDblK (siDblK (siMul56K y0 (siSubK (siAddK x1
            x2) x0))))) w0)
            (ztMulL (ziAbsL (siDblK (siDblK (siMul56K y1 (siSubK (siAddK x0 x2) x1))))) w1))
            (ztMulL (ziAbsL (siDblK (siDblK (siMul56K y2 (siSubK (siAddK x0 x1) x2))))) w2))
          (Nat.shiftRight (Nat.add (Nat.add (Nat.add
            (ztMulL (Nat.add (Nat.add (ztMulL (ziAbsL (siDblK (siDblK (siSubK (siAddK X1 X2) (siAddK
              (siDblK X0) X0))))) w0)
              (ztMulL (ziAbsL (siDblK (siDblK (siDblK (siMul56K Y0 Y1))))) w1))
              (ztMulL (ziAbsL (siDblK (siDblK (siDblK (siMul56K Y0 Y2))))) w2)) w0)
            (ztMulL (Nat.add (Nat.add (ztMulL (ziAbsL (siDblK (siDblK (siDblK (siMul56K Y0 Y1)))))
              w0)
              (ztMulL (ziAbsL (siDblK (siDblK (siSubK (siAddK X0 X2) (siAddK (siDblK X1) X1)))))
                w1))
              (ztMulL (ziAbsL (siDblK (siDblK (siDblK (siMul56K Y1 Y2))))) w2)) w1))
            (ztMulL (Nat.add (Nat.add (ztMulL (ziAbsL (siDblK (siDblK (siDblK (siMul56K Y0 Y2)))))
              w0)
              (ztMulL (ziAbsL (siDblK (siDblK (siDblK (siMul56K Y1 Y2))))) w1))
              (ztMulL (ziAbsL (siDblK (siDblK (siSubK (siAddK X0 X1) (siAddK (siDblK X2) X2)))))
                w2)) w2)) 1) 1)) := by
      rw [hvp_eq]
    unfold aSqrtL AnalyticBase56.aSqrt; dsimp only
    rw [show uAJ.v = siSubK (siDblK (siDblK (siMul56K x0 x1))) (let s := siSubK (siAddK x0 x1) x2;
      siMul56K s s) from rfl, hvb_eq]
    dsimp only [Option.casesOn]
    rw [huV]; dsimp only; rw [huB]; dsimp only; rw [huFv]; dsimp only; rw [huFb]; dsimp only; rw
      [hi2vb]
  obtain ⟨hupos, hsA⟩ := aSqrtL_encl hU_encl hs_ok
  have hS_v : S.v = uV := by rw [hS_eq]
  have hG_at : ∀ r : Fin 6, afgGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK (siMul56K
    uFb i2vb))).g r = siMul56K (uG r) uFv := fun r => by
    fin_cases r <;> rfl
  have hS_ga : S.ga = afgGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK (siMul56K uFb
    i2vb))).g i0 := by
    rw [hS_eq, hG_at]; dsimp only [uG]; rw [ite_eq_left rfl]
  have hS_gb : S.gb = afgGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK (siMul56K uFb
    i2vb))).g i1 := by
    rw [hS_eq, hG_at]; dsimp only [uG]; rw [ite_eq_right h01.symm, ite_eq_left rfl]
  have hS_gc : S.gc = afgGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK (siMul56K uFb
    i2vb))).g i2 := by
    rw [hS_eq, hG_at]; dsimp only [uG]; rw [ite_eq_right h02.symm, ite_eq_right h12.symm,
      ite_eq_left rfl]
  have hU_entry : ∀ a b' : Fin 6, a ≤ b' →
      afhGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK (siMul56K uFb i2vb))).h a b' =
      siAddK (siMul56K (siMul56K (afgGet (aCalcVBPBL box uAJ).2 a) (siNegK (siMul56K uFb i2vb)))
        (afgGet (aCalcVBPBL box uAJ).2 b'))
             (siMul56K (afhGet uH' a b') uFb) := fun a b' hab => by
    fin_cases a <;> fin_cases b' <;> first | exact absurd hab (by decide) | rfl
  have hg_at : ∀ r : Fin 6, afgGet (aCalcVBPBL box uAJ).2 r =
      ziInfL (uG r) (if r = i0 then _ else if r = i1 then _ else if r = i2 then _ else 0) := fun r
        => by
    rw [hvp_eq]; fin_cases r <;> rfl
  have hS_h : ∀ a b' : Fin 6,
      (a = i0 ∧ b' = i0 → S.haa = afhGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK
        (siMul56K uFb i2vb))).h a b') ∧
      (a = i1 ∧ b' = i0 → S.hba = afhGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK
        (siMul56K uFb i2vb))).h a b') ∧
      (a = i1 ∧ b' = i1 → S.hbb = afhGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK
        (siMul56K uFb i2vb))).h a b') ∧
      (a = i2 ∧ b' = i0 → S.hca = afhGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK
        (siMul56K uFb i2vb))).h a b') ∧
      (a = i2 ∧ b' = i1 → S.hcb = afhGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK
        (siMul56K uFb i2vb))).h a b') ∧
      (a = i2 ∧ b' = i2 → S.hcc = afhGet (aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK
        (siMul56K uFb i2vb))).h a b') := by
    intro a b'
    refine ⟨fun ⟨ha, hb'⟩ => ?_, fun ⟨ha, hb'⟩ => ?_, fun ⟨ha, hb'⟩ => ?_,
            fun ⟨ha, hb'⟩ => ?_, fun ⟨ha, hb'⟩ => ?_, fun ⟨ha, hb'⟩ => ?_⟩
    · rw [ha, hb', hS_eq, hU_entry i0 i0 le_rfl, hg_at i0, heq_uH]; simp only [uG, uH,
      and_self, ↓reduceIte, y0, y1, y2, x0, x1, x2, Y0, Y1, Y2,
      X0, X1, X2, w0, w1, w2]
    · rw [ha, hb', hS_eq, show afhGet _ i1 i0 = afhGet _ i0 i1 from afhGet_comm _ i0 i1, hU_entry i0
      i1 (le_of_lt h01lt), hg_at i0, hg_at i1, heq_uH]; simp only [uG, uH, h01, h02, h12, h01.symm,
      and_self, false_and, and_false, false_or, ↓reduceIte,
      y0, y1, y2, x0, x1, x2, Y0, Y1, Y2, X0, X1, X2, w0, w1, w2]
    · rw [ha, hb', hS_eq, hU_entry i1 i1 le_rfl, hg_at i1, heq_uH]; simp only [uG, uH,
      h01.symm, and_self, ↓reduceIte, y0, y1, y2, x0, x1, x2,
      Y0, Y1, Y2, X0, X1, X2, w0, w1, w2]
    · rw [ha, hb', hS_eq, show afhGet _ i2 i0 = afhGet _ i0 i2 from afhGet_comm _ i0 i2, hU_entry i0
      i2 (le_of_lt h02lt), hg_at i0, hg_at i2, heq_uH]; simp only [uG, uH, h01, h02,
      h02.symm, h12.symm, and_self, false_and, and_false, or_false, false_or, ↓reduceIte,
      y0, y1, y2, x0, x1, x2, Y0, Y1, Y2, X0, X1, X2, w0, w1, w2]
    · rw [ha, hb', hS_eq, show afhGet _ i2 i1 = afhGet _ i1 i2 from afhGet_comm _ i1 i2, hU_entry i1
      i2 (le_of_lt h12lt), hg_at i1, hg_at i2, heq_uH]; simp only [uG, uH, h12, h01.symm,
      h02.symm, h12.symm, and_self, false_and, and_false, or_false, false_or, ↓reduceIte,
      y0, y1, y2, x0, x1, x2, Y0, Y1, Y2, X0, X1, X2, w0, w1, w2]
    · rw [ha, hb', hS_eq, hU_entry i2 i2 le_rfl, hg_at i2, heq_uH]; simp only [uG, uH,
      h02.symm, h12.symm, and_self, ↓reduceIte, y0, y1, y2, x0, x1, x2,
      Y0, Y1, Y2, X0, X1, X2, w0, w1, w2]
  set sAJ := aUnaryL uAJ (aCalcVBPBL box uAJ).2 uV uFv uFb (siNegK (siMul56K uFb i2vb))
  have hm0r : ∀ I : SI, siMul56K I .zero = .zero := fun I => by cases I <;> rfl
  obtain ⟨hs_p1_zero, hs_p2_zero⟩ :=
    sqrt_ups3_derivatives_vanish i0 i1 i2 h01 h02 h12 hupos huf_cd
  have hs_g_eq : ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → afgGet sAJ.g k = .zero := fun k h0 h1 h2 => by
    rw [hG_at]; dsimp only [uG]; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; rfl
  have hs_h_eq : ∀ j k, (k ≠ i0 ∧ k ≠ i1 ∧ k ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) → afhGet sAJ.h j k =
    .zero := fun j k hd => by
    have hpk : ∀ r, r ≠ i0 → r ≠ i1 → r ≠ i2 → afgGet (aCalcVBPBL box uAJ).2 r = .zero := fun r h0
      h1 h2 => by
      rw [hg_at r]; simp only [uG, h0, h1, h2, ↓reduceIte]; rfl
    have hzero_uH : ∀ x y : Fin 6, (x ≠ i0 ∧ x ≠ i1 ∧ x ≠ i2) ∨ (y ≠ i0 ∧ y ≠ i1 ∧ y ≠ i2) → uH x y
      = .zero := fun x y hh => threeIndexHessian_eq_zero i0 i1 i2 _ _ _ _ _ _ x y hh
    have heq_ord : ∀ a b' : Fin 6, a ≤ b' → ((a ≠ i0 ∧ a ≠ i1 ∧ a ≠ i2) ∨ (b' ≠ i0 ∧ b' ≠ i1 ∧ b' ≠
      i2)) → afhGet sAJ.h a b' = .zero := fun a b' hab h => by
      rw [hU_entry a b' hab, heq_uH, hzero_uH b' a h.symm]
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [hpk a h0 h1 h2]; rfl
      · rw [hpk b' h0 h1 h2, hm0r]; rfl
    by_cases hjk : j ≤ k
    · exact heq_ord j k hjk hd.symm
    · rw [afhGet_comm]; exact heq_ord k j (le_of_not_ge hjk) hd
  have hs_vp_eq :=
    inflate_sparse_three box i0 i1 i2 h01 h02 h12 S sAJ hS_v hS_ga hS_gb hS_gc hS_h hs_g_eq hs_h_eq
  have hfin_r := sqrt_three_enclosure i0 i1 i2 h01 h02 h12 hupos hs_p1_zero hs_p2_zero
    S sAJ hS_v hS_ga hS_gb hS_gc hS_h hsA hs_vp_eq
  exact pack_sqrt_three_bounds i0 i1 i2 w0 w1 w2 sf _ S hprod hfin_r

private theorem mulSu126_135_hessian {b : CBox6} {f1 f2 : (Fin 6 → ℝ) → ℝ}
    {S1 S2 : J3} {V1 p10 p11 p15 V2 p20 p22 p24 : SI}
    (hd1 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f1 x) (hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f2 x)
    (h1h : ∀ ξ, boxMemV2 b ξ → siMem S1.haa (partial2 0 0 f1 ξ) ∧ siMem S1.hba (partial2 0 1 f1 ξ) ∧
      siMem S1.hbb (partial2 1 1 f1 ξ) ∧
      siMem S1.hca (partial2 0 5 f1 ξ) ∧ siMem S1.hcb (partial2 1 5 f1 ξ) ∧ siMem S1.hcc (partial2 5
        5 f1 ξ))
    (h2h : ∀ ξ, boxMemV2 b ξ → siMem S2.haa (partial2 0 0 f2 ξ) ∧ siMem S2.hba (partial2 0 2 f2 ξ) ∧
      siMem S2.hbb (partial2 2 2 f2 ξ) ∧
      siMem S2.hca (partial2 0 4 f2 ξ) ∧ siMem S2.hcb (partial2 2 4 f2 ξ) ∧ siMem S2.hcc (partial2 4
        4 f2 ξ))
    (hV1 : ∀ x, boxMemV2 b x → siMem V1 (f1 x))
    (hP1 : ∀ x, boxMemV2 b x → siMem p10 (partial1 0 f1 x) ∧ siMem p11 (partial1 1 f1 x) ∧ siMem p15
      (partial1 5 f1 x))
    (hV2 : ∀ x, boxMemV2 b x → siMem V2 (f2 x))
    (hP2 : ∀ x, boxMemV2 b x → siMem p20 (partial1 0 f2 x) ∧ siMem p22 (partial1 2 f2 x) ∧ siMem p24
      (partial1 4 f2 x))
    (hz1g : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 5 → ∀ x, boxMemV2 b x → partial1 k f1 x = 0)
    (hz1h : ∀ j k, k ≠ 0 → k ≠ 1 → k ≠ 5 → ∀ x, boxMemV2 b x → partial2 j k f1 x = 0)
    (hz2g : ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → ∀ x, boxMemV2 b x → partial1 k f2 x = 0)
    (hz2h : ∀ j k, k ≠ 0 → k ≠ 2 → k ≠ 4 → ∀ x, boxMemV2 b x → partial2 j k f2 x = 0) :
    let res := mulSu126At135 (mkSBox56 b) S1 V1 p10 p11 p15 S2 V2 p20 p22 p24
    ∀ (i j : Fin 6) (ξ : Fin 6 → ℝ), boxMemV2 b ξ →
      siMem (afhGet res.1.h i j) (partial2 j i (fun x => f1 x * f2 x) ξ) := by
  intro res i j ξ hξ
  have h1_g0 := hz1g; have h2_g0 := hz2g
  have hmul := partial2_mul (hd1 ξ hξ) (hd2 ξ hξ) j i
  have c1 := h1h ξ hξ; have c2 := h2h ξ hξ
  have p1 := hP1 ξ hξ; have p2 := hP2 ξ hξ
  have v1 := hV1 ξ hξ; have v2 := hV2 ξ hξ
  have g1z : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 5 → partial1 k f1 ξ = 0 := fun k a b c => h1_g0 k a b c ξ
    hξ
  have g2z : ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → partial1 k f2 ξ = 0 := fun k a b c => h2_g0 k a b c ξ
    hξ
  have h1z : ∀ a k, k ≠ 0 → k ≠ 1 → k ≠ 5 → partial2 a k f1 ξ = 0 := fun a k x y z => hz1h a k x
    y z ξ hξ
  have h2z : ∀ a k, k ≠ 0 → k ≠ 2 → k ≠ 4 → partial2 a k f2 ξ = 0 := fun a k x y z => hz2h a k x
    y z ξ hξ
  have h1zs : ∀ a k, k ≠ 0 → k ≠ 1 → k ≠ 5 → partial2 k a f1 ξ = 0 := fun a k x y z => by
    rw [partial2_comm (hd1 ξ hξ) k a]; exact h1z a k x y z
  have h2zs : ∀ a k, k ≠ 0 → k ≠ 2 → k ≠ 4 → partial2 k a f2 ξ = 0 := fun a k x y z => by
    rw [partial2_comm (hd2 ξ hξ) k a]; exact h2z a k x y z
  rw [hmul]
  match i, j with
  | 0, 0 =>
    convert siMemAddK (siMemAddK (siMemMul56K c1.1 v2) (siMemMul56K c2.1 v1))
      (siMemDblK (siMemMul56K p1.1 p2.1)) using 1 <;> (first | rfl | ring)
  | 1, 0 => rw [g2z 1 (by decide) (by decide) (by decide), h2z 0 1 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c1.2.1 v2) (siMemMul56K p1.2.1 p2.1) using 1 <;>
    (first | rfl | (rw [partial2_comm (hd1 ξ hξ) 0 1]; ring))
  | 0, 1 => rw [g2z 1 (by decide) (by decide) (by decide), h2zs 0 1 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c1.2.1 v2) (siMemMul56K p1.2.1 p2.1) using 1 <;>
    (first | rfl | (rw [partial2_comm (hd1 ξ hξ) 1 0]; ring))
  | 1, 1 => rw [g2z 1 (by decide) (by decide) (by decide), h2z 1 1 (by decide) (by decide) (by
    decide)]; convert siMemMul56K c1.2.2.1 v2 using 1 <;> (first | rfl | ring)
  | 2, 0 => rw [g1z 2 (by decide) (by decide) (by decide), h1z 0 2 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c2.2.1 v1) (siMemMul56K p1.1 p2.2.1) using 1 <;>
    (first | rfl | (rw [partial2_comm (hd2 ξ hξ) 0 2]; ring))
  | 0, 2 => rw [g1z 2 (by decide) (by decide) (by decide), h1zs 0 2 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c2.2.1 v1) (siMemMul56K p1.1 p2.2.1) using 1 <;>
    (first | rfl | (rw [partial2_comm (hd2 ξ hξ) 2 0]; ring))
  | 2, 1 => rw [g1z 2 (by decide) (by decide) (by decide), g2z 1 (by decide) (by decide) (by
    decide), h1z 1 2 (by decide) (by decide) (by decide), h2zs 2 1 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.1 p2.2.1 using 1 <;> (first | rfl | ring)
  | 1, 2 => rw [g1z 2 (by decide) (by decide) (by decide), g2z 1 (by decide) (by decide) (by
    decide), h1zs 1 2 (by decide) (by decide) (by decide), h2z 2 1 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.1 p2.2.1 using 1 <;> (first | rfl | ring)
  | 2, 2 => rw [g1z 2 (by decide) (by decide) (by decide), h1z 2 2 (by decide) (by decide) (by
    decide)]; convert siMemMul56K c2.2.2.1 v1 using 1 <;> (first | rfl | ring)
  | 3, 0 | 0, 3 => simp only [g1z 3 (by decide) (by decide) (by decide), g2z 3 (by decide) (by
    decide) (by decide), h1z _ 3 (by decide) (by decide) (by decide), h2z _ 3 (by decide) (by
    decide) (by decide), h1zs _ 3 (by decide) (by decide) (by decide), h2zs _ 3 (by decide) (by
    decide) (by decide), mul_zero, zero_mul, add_zero]; exact siMem_zero
  | 3, 1 | 1, 3 => simp only [g1z 3 (by decide) (by decide) (by decide), g2z 3 (by decide) (by
    decide) (by decide), h1z _ 3 (by decide) (by decide) (by decide), h2z _ 3 (by decide) (by
    decide) (by decide), h1zs _ 3 (by decide) (by decide) (by decide), h2zs _ 3 (by decide) (by
    decide) (by decide), mul_zero, zero_mul, add_zero]; exact siMem_zero
  | 3, 2 | 2, 3 => simp only [g1z 3 (by decide) (by decide) (by decide), g2z 3 (by decide) (by
    decide) (by decide), h1z _ 3 (by decide) (by decide) (by decide), h2z _ 3 (by decide) (by
    decide) (by decide), h1zs _ 3 (by decide) (by decide) (by decide), h2zs _ 3 (by decide) (by
    decide) (by decide), mul_zero, zero_mul, add_zero]; exact siMem_zero
  | 3, 3 => simp only [g1z 3 (by decide) (by decide) (by decide), g2z 3 (by decide) (by decide)
    (by decide), h1z 3 3 (by decide) (by decide) (by decide), h2z 3 3 (by decide) (by decide)
    (by decide), mul_zero, add_zero]; exact siMem_zero
  | 4, 0 => rw [g1z 4 (by decide) (by decide) (by decide), h1z 0 4 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c2.2.2.2.1 v1) (siMemMul56K p1.1 p2.2.2) using 1
    <;> (first | rfl | (rw [partial2_comm (hd2 ξ hξ) 0 4]; ring))
  | 0, 4 => rw [g1z 4 (by decide) (by decide) (by decide), h1zs 0 4 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c2.2.2.2.1 v1) (siMemMul56K p1.1 p2.2.2) using 1
    <;> (first | rfl | (rw [partial2_comm (hd2 ξ hξ) 4 0]; ring))
  | 4, 1 => rw [g1z 4 (by decide) (by decide) (by decide), g2z 1 (by decide) (by decide) (by
    decide), h1z 1 4 (by decide) (by decide) (by decide), h2zs 4 1 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.1 p2.2.2 using 1 <;> (first | rfl | ring)
  | 1, 4 => rw [g1z 4 (by decide) (by decide) (by decide), g2z 1 (by decide) (by decide) (by
    decide), h1zs 1 4 (by decide) (by decide) (by decide), h2z 4 1 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.1 p2.2.2 using 1 <;> (first | rfl | ring)
  | 4, 2 => rw [g1z 4 (by decide) (by decide) (by decide), g1z 2 (by decide) (by decide) (by
    decide), h1z 2 4 (by decide) (by decide) (by decide)]; convert siMemMul56K c2.2.2.2.2.1 v1
    using 1 <;> (first | rfl | (rw [partial2_comm (hd2 ξ hξ) 2 4]; ring))
  | 2, 4 => rw [g1z 4 (by decide) (by decide) (by decide), g1z 2 (by decide) (by decide) (by
    decide), h1zs 2 4 (by decide) (by decide) (by decide)]; convert siMemMul56K c2.2.2.2.2.1 v1
    using 1 <;> (first | rfl | (rw [partial2_comm (hd2 ξ hξ) 4 2]; ring))
  | 4, 3 | 3, 4 => simp only [g1z 3 (by decide) (by decide) (by decide), g2z 3 (by decide) (by
    decide) (by decide), h1z _ 3 (by decide) (by decide) (by decide), h2z _ 3 (by decide) (by
    decide) (by decide), h1zs _ 3 (by decide) (by decide) (by decide), h2zs _ 3 (by decide) (by
    decide) (by decide), mul_zero, zero_mul, add_zero]; exact siMem_zero
  | 4, 4 => rw [g1z 4 (by decide) (by decide) (by decide), h1z 4 4 (by decide) (by decide) (by
    decide)]; convert siMemMul56K c2.2.2.2.2.2 v1 using 1 <;> (first | rfl | ring)
  | 5, 0 => rw [g2z 5 (by decide) (by decide) (by decide), h2z 0 5 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c1.2.2.2.1 v2) (siMemMul56K p1.2.2 p2.1) using 1
    <;> (first | rfl | (rw [partial2_comm (hd1 ξ hξ) 0 5]; ring))
  | 0, 5 => rw [g2z 5 (by decide) (by decide) (by decide), h2zs 0 5 (by decide) (by decide) (by
    decide)]; convert siMemAddK (siMemMul56K c1.2.2.2.1 v2) (siMemMul56K p1.2.2 p2.1) using 1
    <;> (first | rfl | (rw [partial2_comm (hd1 ξ hξ) 5 0]; ring))
  | 5, 1 => rw [g2z 5 (by decide) (by decide) (by decide), g2z 1 (by decide) (by decide) (by
    decide), h2z 1 5 (by decide) (by decide) (by decide)]; convert siMemMul56K c1.2.2.2.2.1 v2
    using 1 <;> (first | rfl | (rw [partial2_comm (hd1 ξ hξ) 1 5]; ring))
  | 1, 5 => rw [g2z 5 (by decide) (by decide) (by decide), g2z 1 (by decide) (by decide) (by
    decide), h2zs 1 5 (by decide) (by decide) (by decide)]; convert siMemMul56K c1.2.2.2.2.1 v2
    using 1 <;> (first | rfl | (rw [partial2_comm (hd1 ξ hξ) 5 1]; ring))
  | 5, 2 => rw [g2z 5 (by decide) (by decide) (by decide), g1z 2 (by decide) (by decide) (by
    decide), h1zs 5 2 (by decide) (by decide) (by decide), h2z 2 5 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.2 p2.2.1 using 1 <;> (first | rfl | ring)
  | 2, 5 => rw [g2z 5 (by decide) (by decide) (by decide), g1z 2 (by decide) (by decide) (by
    decide), h1z 5 2 (by decide) (by decide) (by decide), h2zs 2 5 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.2 p2.2.1 using 1 <;> (first | rfl | ring)
  | 5, 3 | 3, 5 => simp only [g1z 3 (by decide) (by decide) (by decide), g2z 3 (by decide) (by
    decide) (by decide), h1z _ 3 (by decide) (by decide) (by decide), h2z _ 3 (by decide) (by
    decide) (by decide), h1zs _ 3 (by decide) (by decide) (by decide), h2zs _ 3 (by decide) (by
    decide) (by decide), mul_zero, zero_mul, add_zero]; exact siMem_zero
  | 5, 4 => rw [g2z 5 (by decide) (by decide) (by decide), g1z 4 (by decide) (by decide) (by
    decide), h1zs 5 4 (by decide) (by decide) (by decide), h2z 4 5 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.2 p2.2.2 using 1 <;> (first | rfl | ring)
  | 4, 5 => rw [g2z 5 (by decide) (by decide) (by decide), g1z 4 (by decide) (by decide) (by
    decide), h1z 5 4 (by decide) (by decide) (by decide), h2zs 4 5 (by decide) (by decide) (by
    decide)]; convert siMemMul56K p1.2.2 p2.2.2 using 1 <;> (first | rfl | ring)
  | 5, 5 => rw [g2z 5 (by decide) (by decide) (by decide), h2z 5 5 (by decide) (by decide) (by
    decide)]; convert siMemMul56K c1.2.2.2.2.2 v2 using 1 <;> (first | rfl | ring)

theorem mulSu126_135_encl {b : CBox6} {f1 f2 : (Fin 6 → ℝ) → ℝ}
    {S1 S2 : J3} {V1 p10 p11 p15 V2 p20 p22 p24 : SI}
    (hv : boxValidB b.lo b.hi = true)
    (hd1 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f1 x) (hd2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f2 x)
    (h1v : siMem S1.v (f1 (boxMidV2 b))) (h2v : siMem S2.v (f2 (boxMidV2 b)))
    (h1g : siMem S1.ga (partial1 0 f1 (boxMidV2 b)) ∧ siMem S1.gb (partial1 1 f1 (boxMidV2 b)) ∧
      siMem S1.gc (partial1 5 f1 (boxMidV2 b)))
    (h2g : siMem S2.ga (partial1 0 f2 (boxMidV2 b)) ∧ siMem S2.gb (partial1 2 f2 (boxMidV2 b)) ∧
      siMem S2.gc (partial1 4 f2 (boxMidV2 b)))
    (h1h : ∀ ξ, boxMemV2 b ξ → siMem S1.haa (partial2 0 0 f1 ξ) ∧ siMem S1.hba (partial2 0 1 f1 ξ) ∧
      siMem S1.hbb (partial2 1 1 f1 ξ) ∧
      siMem S1.hca (partial2 0 5 f1 ξ) ∧ siMem S1.hcb (partial2 1 5 f1 ξ) ∧ siMem S1.hcc (partial2 5
        5 f1 ξ))
    (h2h : ∀ ξ, boxMemV2 b ξ → siMem S2.haa (partial2 0 0 f2 ξ) ∧ siMem S2.hba (partial2 0 2 f2 ξ) ∧
      siMem S2.hbb (partial2 2 2 f2 ξ) ∧
      siMem S2.hca (partial2 0 4 f2 ξ) ∧ siMem S2.hcb (partial2 2 4 f2 ξ) ∧ siMem S2.hcc (partial2 4
        4 f2 ξ))
    (hV1 : ∀ x, boxMemV2 b x → siMem V1 (f1 x))
    (hP1 : ∀ x, boxMemV2 b x → siMem p10 (partial1 0 f1 x) ∧ siMem p11 (partial1 1 f1 x) ∧ siMem p15
      (partial1 5 f1 x))
    (hV2 : ∀ x, boxMemV2 b x → siMem V2 (f2 x))
    (hP2 : ∀ x, boxMemV2 b x → siMem p20 (partial1 0 f2 x) ∧ siMem p22 (partial1 2 f2 x) ∧ siMem p24
      (partial1 4 f2 x))
    (hz1g : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 5 → ∀ x, boxMemV2 b x → partial1 k f1 x = 0)
    (hz1h : ∀ j k, k ≠ 0 → k ≠ 1 → k ≠ 5 → ∀ x, boxMemV2 b x → partial2 j k f1 x = 0)
    (hz2g : ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → ∀ x, boxMemV2 b x → partial1 k f2 x = 0)
    (hz2h : ∀ j k, k ≠ 0 → k ≠ 2 → k ≠ 4 → ∀ x, boxMemV2 b x → partial2 j k f2 x = 0) :
    let res := mulSu126At135 (mkSBox56 b) S1 V1 p10 p11 p15 S2 V2 p20 p22 p24
    AEncl b (fun x => f1 x * f2 x) res.1 ∧
    (∀ x, boxMemV2 b x → siMem res.2.1 (f1 x * f2 x)) ∧
    (∀ i x, boxMemV2 b x → siMem (afgGet res.2.2 i) (partial1 i (fun y => f1 y * f2 y) x)) ∧
    (∀ x, boxMemV2 b x → partial1 3 (fun y => f1 y * f2 y) x = 0) ∧
    (∀ i x, boxMemV2 b x → partial2 i 3 (fun y => f1 y * f2 y) x = 0) := by
  intro res
  have hm := sBoxOk_mid_mem (mkSBox56_ok hv)
  have h1_g0 := hz1g; have h2_g0 := hz2g
  have hA : AEncl b (fun x => f1 x * f2 x) res.1 := by
    refine ⟨hv, fun x hx => (hd1 x hx).mul (hd2 x hx), siMemMul56K h1v h2v, ?_, ?_⟩
    · intro i
      rw [partial1_mul ((hd1 _ hm).of_le (by norm_num)) ((hd2 _ hm).of_le (by norm_num)) i]
      match i with
      | ⟨0, _⟩ =>
        simpa [res, mulSu126At135, afgGet, mul_comm, add_comm] using
          siMemAddK (siMemMul56K h2g.1 h1v) (siMemMul56K h1g.1 h2v)
      | ⟨1, _⟩ =>
        have hz := hz2g 1 (by decide) (by decide) (by decide) _ hm
        have h := siMemMul56K h1g.2.1 h2v
        rw [show f1 (boxMidV2 b) * partial1 ⟨1, by decide⟩ f2 (boxMidV2 b) + f2 (boxMidV2 b) *
          partial1 ⟨1, by decide⟩ f1 (boxMidV2 b) =
            partial1 1 f1 (boxMidV2 b) * f2 (boxMidV2 b) by
            rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hz]
            ring]
        exact h
      | ⟨2, _⟩ =>
        have hz := hz1g 2 (by decide) (by decide) (by decide) _ hm
        have h := siMemMul56K h2g.2.1 h1v
        rw [show f1 (boxMidV2 b) * partial1 ⟨2, by decide⟩ f2 (boxMidV2 b) + f2 (boxMidV2 b) *
          partial1 ⟨2, by decide⟩ f1 (boxMidV2 b) =
            partial1 2 f2 (boxMidV2 b) * f1 (boxMidV2 b) by
            rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, hz]
            ring]
        exact h
      | ⟨3, _⟩ =>
        have hz1 := hz1g 3 (by decide) (by decide) (by decide) _ hm
        have hz2 := hz2g 3 (by decide) (by decide) (by decide) _ hm
        change siMem .zero _
        rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, hz1, hz2, mul_zero, mul_zero, add_zero];
          exact siMem_zero
      | ⟨4, _⟩ =>
        have hz := hz1g 4 (by decide) (by decide) (by decide) _ hm
        have h := siMemMul56K h2g.2.2 h1v
        rw [show f1 (boxMidV2 b) * partial1 ⟨4, by decide⟩ f2 (boxMidV2 b) + f2 (boxMidV2 b) *
          partial1 ⟨4, by decide⟩ f1 (boxMidV2 b) =
            partial1 4 f2 (boxMidV2 b) * f1 (boxMidV2 b) by
            rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, hz]
            ring]
        exact h
      | ⟨5, _⟩ =>
        have hz := hz2g 5 (by decide) (by decide) (by decide) _ hm
        have h := siMemMul56K h1g.2.2 h2v
        rw [show f1 (boxMidV2 b) * partial1 ⟨5, by decide⟩ f2 (boxMidV2 b) + f2 (boxMidV2 b) *
          partial1 ⟨5, by decide⟩ f1 (boxMidV2 b) =
            partial1 5 f1 (boxMidV2 b) * f2 (boxMidV2 b) by
            rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, hz]
            ring]
        exact h
    · exact mulSu126_135_hessian hd1 hd2 h1h h2h hV1 hP1 hV2 hP2 hz1g hz1h hz2g hz2h
  refine ⟨hA, fun x hx => (aCalcVBPBL_mem hA hx).1, fun i x hx => (aCalcVBPBL_mem hA hx).2 i, ?_,
    ?_⟩
  · intro x hx
    rw [partial1_mul ((hd1 x hx).of_le (by norm_num)) ((hd2 x hx).of_le (by norm_num)) 3,
        hz1g 3 (by decide) (by decide) (by decide) x hx, hz2g 3 (by decide) (by decide) (by decide)
          x hx]
    ring
  · intro i x hx
    rw [partial2_mul (hd1 x hx) (hd2 x hx) i 3,
        hz1g 3 (by decide) (by decide) (by decide) x hx, hz2g 3 (by decide) (by decide) (by decide)
          x hx,
        hz1h i 3 (by decide) (by decide) (by decide) x hx, hz2h i 3 (by decide) (by decide) (by
          decide) x hx]
    ring

private theorem dXPartY_three_expansion :
    ∀ x : Fin 6 → ℝ, dXPartY 3 x =
    (x 4 * x 4 - x 2 * x 2) * (x 1 * x 1 - x 5 * x 5) +
    (x 0 * x 0) * ((x 1 * x 1 + x 2 * x 2 + (x 4 * x 4 + x 5 * x 5)) - (x 0 * x 0 + (x 3 * x 3 + x
      3 * x 3))) := fun x => by
  rw [← dXPartY_eq_dX4_3]; unfold deltaX4; ring

private theorem dXPartY_three_partial1 :
    ∀ (i : Fin 6) x, partial1 i (dXPartY 3) x = match i with
  | 0 => (x 0 * ((x 1 * x 1 + x 2 * x 2 + x 4 * x 4 + x 5 * x 5) - (x 0 * x 0 + x 0 * x 0 + (x 3 *
    x 3 + x 3 * x 3)))) +
         (x 0 * ((x 1 * x 1 + x 2 * x 2 + x 4 * x 4 + x 5 * x 5) - (x 0 * x 0 + x 0 * x 0 + (x 3 *
           x 3 + x 3 * x 3))))
  | 1 => (x 1 * (x 0 * x 0 + x 4 * x 4 - x 2 * x 2)) + (x 1 * (x 0 * x 0 + x 4 * x 4 - x 2 * x 2))
  | 2 => (x 2 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1)) + (x 2 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1))
  | 3 => (x 3 * (-(x 0 * x 0 + x 0 * x 0))) + (x 3 * (-(x 0 * x 0 + x 0 * x 0)))
  | 4 => (x 4 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) + (x 4 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
  | 5 => (x 5 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) + (x 5 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))
    := fun i x => by
  have f := fun k : Fin 6 => hasFDerivAtSq6 k x
  have hd := (((f 4).sub (f 2)).mul ((f 1).sub (f 5))).add ((f 0).mul ((((f 1).add (f 2)).add ((f
    4).add (f 5))).sub ((f 0).add ((f 3).add (f 3)))))
  have hd' : HasFDerivAt (dXPartY 3) _ x := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; rw [dXPartY_three_expansion])
  unfold partial1; rw [hd'.fderiv]
  fin_cases i <;> simp [coord] <;> ring

private theorem dXPartY_three_partial2 :
    ∀ (j i : Fin 6) x, partial2 j i (dXPartY 3) x =
  if i = 0 ∧ j = 0 then 2 * ((x 1 * x 1 + x 2 * x 2 + (x 4 * x 4 + x 5 * x 5)) - 2 * ((x 0 * x 0 +
    x 0 * x 0 + x 0 * x 0) + x 3 * x 3))
  else if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 4 * (x 1 * x 0)
  else if i = 1 ∧ j = 1 then 2 * (x 0 * x 0 + x 4 * x 4 - x 2 * x 2)
  else if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then 4 * (x 2 * x 0)
  else if (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -(4 * (x 2 * x 1))
  else if i = 2 ∧ j = 2 then 2 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1)
  else if (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then -(8 * (x 3 * x 0))
  else if i = 3 ∧ j = 3 then 2 * (-(x 0 * x 0 + x 0 * x 0))
  else if (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4) then 4 * (x 4 * x 0)
  else if (i = 4 ∧ j = 1) ∨ (i = 1 ∧ j = 4) then 4 * (x 4 * x 1)
  else if i = 4 ∧ j = 4 then 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)
  else if (i = 5 ∧ j = 0) ∨ (i = 0 ∧ j = 5) then 4 * (x 5 * x 0)
  else if (i = 5 ∧ j = 2) ∨ (i = 2 ∧ j = 5) then 4 * (x 5 * x 2)
  else if (i = 5 ∧ j = 4) ∨ (i = 4 ∧ j = 5) then -(4 * (x 5 * x 4))
  else if i = 5 ∧ j = 5 then 2 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)
  else 0 := fun j i x => by
  have f := fun k : Fin 6 => hasFDerivAtSq6 k x
  unfold partial2
  match i with
  | 0 =>
    have hd : HasFDerivAt (fun y => partial1 0 (dXPartY 3) y) _ x :=
      (((hasFDerivAtCoord6 0 x).mul ((((f 1).add (f 2)).add ((f 4).add (f 5))).sub (((f 0).add (f
        0)).add ((f 3).add (f 3))))).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
          rw [dXPartY_three_partial1 0 y]
          ring)
    change (fderiv ℝ (fun y => partial1 0 (dXPartY 3) y) x) (coord j) = _
    rw [hd.fderiv]
    match j with | 0 | 1 | 2 | 3 | 4 | 5 => simp [coord]; ring
  | 1 =>
    have hd : HasFDerivAt (fun y => partial1 1 (dXPartY 3) y) _ x :=
      (((hasFDerivAtCoord6 1 x).mul (((f 0).add (f 4)).sub (f 2))).const_mul
        2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
          rw [dXPartY_three_partial1 1 y]
          ring)
    change (fderiv ℝ (fun y => partial1 1 (dXPartY 3) y) x) (coord j) = _
    rw [hd.fderiv]
    fin_cases j <;> simp [coord] <;> ring
  | 2 =>
    have hd : HasFDerivAt (fun y => partial1 2 (dXPartY 3) y) _ x :=
      (((hasFDerivAtCoord6 2 x).mul (((f 0).add (f 5)).sub (f 1))).const_mul
        2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
          rw [dXPartY_three_partial1 2 y]
          ring)
    change (fderiv ℝ (fun y => partial1 2 (dXPartY 3) y) x) (coord j) = _
    rw [hd.fderiv]
    fin_cases j <;> simp [coord] <;> ring
  | 3 =>
    have hd : HasFDerivAt (fun y => partial1 3 (dXPartY 3) y) _ x :=
      (((hasFDerivAtCoord6 3 x).mul (((f 0).add (f 0)).neg)).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
          rw [dXPartY_three_partial1 3 y]
          ring)
    change (fderiv ℝ (fun y => partial1 3 (dXPartY 3) y) x) (coord j) = _
    rw [hd.fderiv]
    fin_cases j <;> simp [coord]
    ring
  | 4 =>
    have hd : HasFDerivAt (fun y => partial1 4 (dXPartY 3) y) _ x :=
      (((hasFDerivAtCoord6 4 x).mul (((f 0).add (f 1)).sub (f 5))).const_mul
        2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
          rw [dXPartY_three_partial1 4 y]
          ring)
    change (fderiv ℝ (fun y => partial1 4 (dXPartY 3) y) x) (coord j) = _
    rw [hd.fderiv]
    fin_cases j <;> simp [coord] <;> ring
  | 5 =>
    have hd : HasFDerivAt (fun y => partial1 5 (dXPartY 3) y) _ x :=
      (((hasFDerivAtCoord6 5 x).mul (((f 0).add (f 2)).sub (f 4))).const_mul
        2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
          rw [dXPartY_three_partial1 5 y]
          ring)
    change (fderiv ℝ (fun y => partial1 5 (dXPartY 3) y) x) (coord j) = _
    rw [hd.fderiv]
    fin_cases j <;> simp [coord] <;> ring

theorem mkD4AJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let Y3 := ziInfL y3 w3; let Y4 := ziInfL y4 w4; let Y5 := ziInfL y5 w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    AEncl b (dXPartY 3) (mkD4AJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
      X5) := by
  intro box y0 y1 y2 y3 y4 y5 w0 w1 w2 w3 w4 w5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
    X5
  have hb : SBoxOk box b := mkSBox56_ok hv
  have hcd : ∀ x, ContDiffAt ℝ 2 (dXPartY 3) x := fun x => by
    rw [show dXPartY 3 = fun y => _ from funext dXPartY_three_expansion]; fun_prop
  have hyc : ∀ k : Fin 6, siMem (box.c.get k) (boxMidV2 b k) := hb.c_mem
  have hxc : ∀ k : Fin 6, siMem (siMul56K (box.c.get k) (box.c.get k)) (boxMidV2 b k * boxMidV2 b k)
    :=
    fun k => siMemMul56K (hyc k) (hyc k)
  refine ⟨hv, fun x _ => hcd x, ?_, ?_, ?_⟩
  · rw [dXPartY_three_expansion]
    exact siMemAddK (siMemMul56K (siMemSubK (hxc 4) (hxc 2)) (siMemSubK (hxc 1) (hxc 5)))
      (siMemMul56K (hxc 0) (siMemSubK (siMemAddK (siMemAddK (hxc 1) (hxc 2)) (siMemAddK (hxc 4)
        (hxc 5)))
        (siMemAddK (hxc 0) (siMemDblK (hxc 3)))))
  · intro i; rw [dXPartY_three_partial1]
    fin_cases i
    · exact siMemDblK (siMemMul56K (hyc 0) (siMemSubK (siMemAddK (siMemAddK (siMemAddK (hxc 1)
      (hxc 2)) (hxc 4)) (hxc 5)) (siMemAddK (siMemDblK (hxc 0)) (siMemDblK (hxc 3)))))
    · exact siMemDblK (siMemMul56K (hyc 1) (siMemSubK (siMemAddK (hxc 0) (hxc 4)) (hxc 2)))
    · exact siMemDblK (siMemMul56K (hyc 2) (siMemSubK (siMemAddK (hxc 0) (hxc 5)) (hxc 1)))
    · exact siMemDblK (siMemMul56K (hyc 3) (siMemNegK (siMemDblK (hxc 0))))
    · exact siMemDblK (siMemMul56K (hyc 4) (siMemSubK (siMemAddK (hxc 0) (hxc 1)) (hxc 5)))
    · exact siMemDblK (siMemMul56K (hyc 5) (siMemSubK (siMemAddK (hxc 0) (hxc 2)) (hxc 4)))
  · intro i j ξ hξ; rw [dXPartY_three_partial2]; dsimp only [afhGet, mkD4AJ]
    have hY : ∀ k : Fin 6, siMem (ziInfL (box.c.get k) (box.w.get k)) (ξ k) :=
      fun k => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hξ k)
    have hX : ∀ k : Fin 6, siMem (siMul56K (ziInfL (box.c.get k) (box.w.get k)) (ziInfL (box.c.get
      k) (box.w.get k))) (ξ k * ξ k) :=
      fun k => siMemMul56K (hY k) (hY k)
    match i, j with
    | 0, 0 =>
      simp only [and_self, ↓reduceIte]
      convert siMemDblK (siMemSubK (siMemAddK
      (siMemAddK (hX 1) (hX 2)) (siMemAddK (hX 4) (hX 5))) (siMemDblK (siMemAddK (siMemAddK
      (siMemDblK (hX 0)) (hX 0)) (hX 3)))) using 1 <;> (first | rfl | ring)
    | 1, 0 | 0, 1 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, true_or, ↓reduceIte]
      convert siMemDblK (siMemDblK (siMemMul56K (hY 1) (hY 0)))
        using 1 <;> (first | rfl | ring)
    | 1, 1 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      ↓reduceIte]
      convert siMemDblK (siMemSubK (siMemAddK (hX 0) (hX 4)) (hX 2)) using 1 <;>
      (first | rfl | ring)
    | 2, 0 | 0, 2 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemDblK (siMemDblK (siMemMul56K (hY 2) (hY 0)))
        using 1 <;> (first | rfl | ring)
    | 2, 1 | 1, 2 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemNegK (siMemDblK (siMemDblK (siMemMul56K (hY 2)
      (hY 1)))) using 1 <;> (first | rfl | ring)
    | 2, 2 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      ↓reduceIte]
      convert siMemDblK (siMemSubK (siMemAddK (hX 0) (hX 5)) (hX 1)) using 1 <;>
      (first | rfl | ring)
    | 3, 0 | 0, 3 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemNegK (siMemDblK (siMemDblK (siMemDblK
      (siMemMul56K (hY 3) (hY 0))))) using 1 <;> (first | rfl | ring)
    | 3, 1 | 1, 3 | 3, 2 | 2, 3 =>
      simp only [Fin.isValue, Fin.reduceEq, and_false, false_and,
      or_self, ↓reduceIte]
      exact siMem_zero
    | 3, 3 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      ↓reduceIte]
      convert siMemDblK (siMemNegK (siMemDblK (hX 0))) using 1 <;> (first | rfl | ring)
    | 4, 0 | 0, 4 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemDblK (siMemDblK (siMemMul56K (hY 4) (hY 0)))
        using 1 <;> (first | rfl | ring)
    | 4, 1 | 1, 4 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemDblK (siMemDblK (siMemMul56K (hY 4) (hY 1)))
        using 1 <;> (first | rfl | ring)
    | 4, 2 | 2, 4 =>
      simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
      ↓reduceIte]
      exact siMem_zero
    | 4, 3 | 3, 4 =>
      simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
      ↓reduceIte]
      exact siMem_zero
    | 4, 4 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      ↓reduceIte]
      convert siMemDblK (siMemSubK (siMemAddK (hX 0) (hX 1)) (hX 5)) using 1 <;>
      (first | rfl | ring)
    | 5, 0 | 0, 5 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemDblK (siMemDblK (siMemMul56K (hY 5) (hY 0)))
        using 1 <;> (first | rfl | ring)
    | 5, 1 | 1, 5 =>
      simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
      ↓reduceIte]
      exact siMem_zero
    | 5, 2 | 2, 5 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemDblK (siMemDblK (siMemMul56K (hY 5) (hY 2)))
        using 1 <;> (first | rfl | ring)
    | 5, 3 | 3, 5 =>
      simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self,
      ↓reduceIte]
      exact siMem_zero
    | 5, 4 | 4, 5 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      or_true, true_or, ↓reduceIte]
      convert siMemNegK (siMemDblK (siMemDblK (siMemMul56K (hY 5)
      (hY 4)))) using 1 <;> (first | rfl | ring)
    | 5, 5 =>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self,
      ↓reduceIte]
      convert siMemDblK (siMemSubK (siMemAddK (hX 0) (hX 2)) (hX 4)) using 1 <;>
      (first | rfl | ring)

/-- Exact `Fin 6 ≃ Fin 6` equivalence for `cosElimTarget` slots. -/
def cosEquiv (slot : Fin 3) : Fin 6 ≃ Fin 6 :=
  match slot.val with
  | 0 => Equiv.refl _
  | 1 => ⟨fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5,
          fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5,
          by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
  | _ => ⟨fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4,
          fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3,
          by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

/-- Exact `Fin 6 ≃ Fin 6` equivalence for cyclic slots (`cycPerm`). -/
def cycEquiv (slot : Fin 3) : Fin 6 ≃ Fin 6 :=
  match slot.val with
  | 0 => Equiv.refl _
  | 1 => ⟨fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3,
          fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4,
          by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
  | _ => ⟨fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4,
          fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3,
          by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

/-- Reorder the endpoints of a rational certificate box by the coordinate map. -/
def permCBox (p : Fin 6 ≃ Fin 6) (b : CBox6) : CBox6 :=
  ⟨fun k => b.lo (p k), fun k => b.hi (p k)⟩

theorem mkSBox56_permCBox_cos (slot : Fin 3) (b : CBox6) :
    mkSBox56 (permCBox (cosEquiv slot) b) = permCosBox slot (mkSBox56 b) := by
  fin_cases slot <;> rfl

theorem mkSBox56_permCBox_cyc (slot : Fin 3) (b : CBox6) :
    mkSBox56 (permCBox (cycEquiv slot) b) = permCycBox slot (mkSBox56 b) := by
  fin_cases slot <;> rfl

theorem boxValidB_permCBox (p : Fin 6 ≃ Fin 6) {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    boxValidB (permCBox p b).lo (permCBox p b).hi = true := by
  simp only [boxValidB, List.all_eq_true, List.mem_finRange, true_implies] at hv ⊢
  intro k
  exact hv (p k)

theorem aEncl_unpermCos (slot : Fin 3) {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hA : AEncl (permCBox (cosEquiv slot) b) f A) :
    AEncl b (fun x => f (fun k => x (cosEquiv slot k))) (unpermCosAJ slot A) :=
  aEncl_comp_equiv (cosEquiv slot) hv (fun _ => rfl) (fun _ => rfl) hA
    (by fin_cases slot <;> rfl)
    (fun i => by fin_cases slot <;> fin_cases i <;> rfl)
    (fun i j => by fin_cases slot <;> fin_cases i <;> fin_cases j <;> rfl)

theorem aEncl_unpermCyc (slot : Fin 3) {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hA : AEncl (permCBox (cycEquiv slot) b) f A) :
    AEncl b (fun x => f (fun k => x (cycEquiv slot k))) (unpermCycAJ slot A) :=
  aEncl_comp_equiv (cycEquiv slot) hv (fun _ => rfl) (fun _ => rfl) hA
    (by fin_cases slot <;> rfl)
    (fun i => by fin_cases slot <;> fin_cases i <;> rfl)
    (fun i j => by fin_cases slot <;> fin_cases i <;> fin_cases j <;> rfl)

theorem mkD4SlotAJ_encl (slot : Fin 3) {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let Y3 := ziInfL y3 w3; let Y4 := ziInfL y4 w4; let Y5 := ziInfL y5 w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    AEncl b (dXPartY (slot.val + 3))
      (mkD4SlotAJ slot.val y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5)
        := by
  have hd := mkD4AJ_encl (boxValidB_permCBox (cycEquiv slot) hv)
  have hu := aEncl_unpermCyc slot hv hd
  have hfeq : (fun x => dXPartY 3 (fun k => x (cycEquiv slot k))) = dXPartY (slot.val + 3) := by
    funext x
    fin_cases slot
    · rfl
    · rw [← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4]; unfold deltaX4; simp [cycEquiv]
    · rw [← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_5]; unfold deltaX4; simp [cycEquiv]
  rw [hfeq] at hu
  fin_cases slot <;> simpa [mkD4SlotAJ, cycPerm, unpermCycAJ, permCycBox, mkSBox56_permCBox_cyc]
    using hu


private theorem dX4_p1_gen (g : (Fin 6 → ℝ) → ℝ) (ξ : Fin 6 → ℝ) (q a b c d e f : Fin 6)
    (heq : ∀ y, g y = deltaX4 (y a * y a) (y b * y b) (y c * y c) (y d * y d) (y e * y e) (y f * y
      f)) :
    partial1 q g ξ =
      (if a = q then 2 * ξ a * ((ξ b * ξ b + ξ c * ξ c + ξ e * ξ e + ξ f * ξ f) - (2 * (ξ a * ξ a) +
        2 * (ξ d * ξ d))) else 0) +
      (if b = q then 2 * ξ b * (ξ a * ξ a + ξ e * ξ e - ξ c * ξ c) else 0) +
      (if c = q then 2 * ξ c * (ξ a * ξ a + ξ f * ξ f - ξ b * ξ b) else 0) +
      (if d = q then 2 * ξ d * (-(2 * (ξ a * ξ a))) else 0) +
      (if e = q then 2 * ξ e * (ξ a * ξ a + ξ b * ξ b - ξ f * ξ f) else 0) +
      (if f = q then 2 * ξ f * (ξ a * ξ a + ξ c * ξ c - ξ e * ξ e) else 0) := by
  have fq := fun m : Fin 6 => (hasFDerivAtCoord6 m ξ).mul (hasFDerivAtCoord6 m ξ)
  have hd' : HasFDerivAt g _ ξ :=
    ((((fq e).sub (fq c)).mul ((fq b).sub (fq f))).add
     ((fq a).mul ((((fq b).add (fq c)).add ((fq e).add (fq f))).sub ((fq a).add ((fq d).add (fq
       d)))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        rw [heq y]
        unfold deltaX4
        ring)
  unfold partial1; rw [hd'.fderiv]
  simp [coord, Pi.single_apply]
  split_ifs <;> ring

private theorem deltaXY_partial1 :
    ∀ k : Fin 6, ∀ x, partial1 k deltaXY x = (x k + x k) * dXPartY k.val x := fun k x => by
  have f := fun m : Fin 6 => hasFDerivAtSq6 m x
  have hD_fd : HasFDerivAt deltaXY _ x := (((((((f 0).mul ((f 1).mul (f 2))).const_mul 4).sub
      ((f 0).mul (((f 1).add (f 2)).sub (f 3) |>.mul (((f 1).add (f 2)).sub (f 3))))).sub
      ((f 1).mul (((f 0).add (f 2)).sub (f 4) |>.mul (((f 0).add (f 2)).sub (f 4))))).sub
      ((f 2).mul (((f 0).add (f 1)).sub (f 5) |>.mul (((f 0).add (f 1)).sub (f 5))))).add
      (((((f 1).add (f 2)).sub (f 3)).mul (((f 0).add (f 2)).sub (f 4))).mul (((f 0).add (f
        1)).sub (f 5)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      unfold deltaXY deltaX
      ring)
  unfold partial1; rw [hD_fd.fderiv]
  fin_cases k <;>
    simp [coord, ← dXPartY_eq_dX4_0, ← dXPartY_eq_dX4_1, ← dXPartY_eq_dX4_2,
          ← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5, deltaX4] <;> ring

private theorem siMem_deltaX4 :
    ∀ (a b' c d e f : SI) {ra rb rc rd re rf : ℝ},
    siMem a ra → siMem b' rb → siMem c rc → siMem d rd → siMem e re → siMem f rf →
    siMem (siAddK (siMul56K (siSubK e c) (siSubK b' f))
                  (siMul56K a (siSubK (siAddK (siAddK b' c) (siAddK e f)) (siAddK a (siDblK d)))))
          ((re - rc) * (rb - rf) + ra * ((rb + rc + (re + rf)) - (ra + (rd + rd)))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ ha hb' hc hd he hf =>
    siMemAddK (siMemMul56K (siMemSubK he hc) (siMemSubK hb' hf))
      (siMemMul56K ha (siMemSubK (siMemAddK (siMemAddK hb' hc) (siMemAddK he hf)) (siMemAddK
        ha (siMemDblK hd))))

private theorem siMem_deltaX4_second_diagonal :
    ∀ (a b' c d e f : SI) {ra rb rc rd re rf : ℝ},
    siMem a ra → siMem b' rb → siMem c rc → siMem d rd → siMem e re → siMem f rf →
    siMem (siAddK (siDblK (siMul56K (siSubK e c) (siSubK b' f)))
                  (siMul56K (siDblK a) (siSubK (siAddK (siAddK b' c) (siAddK e f))
                                               (siAddK a (siDblK (siAddK (siDblK d) d))))))
          (2 * deltaX4 ra rb rc rd re rf - 8 * (ra * rd)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ ha hb' hc hd he hf => by
    have h := siMemAddK (siMemDblK (siMemMul56K (siMemSubK he hc) (siMemSubK hb' hf)))
      (siMemMul56K (siMemDblK ha) (siMemSubK (siMemAddK (siMemAddK hb' hc) (siMemAddK he
        hf))
                                                (siMemAddK ha (siMemDblK (siMemAddK (siMemDblK
                                                  hd) hd)))))
    convert h using 1; unfold deltaX4; ring

private theorem dXPartY_contDiffAt (ξ : Fin 6 → ℝ) :
    ∀ (opp : Fin 6), ContDiffAt ℝ 1 (dXPartY opp.val) ξ := fun opp => by
  fin_cases opp
  · rw [show dXPartY 0 = fun y => deltaX4 (y 3 * y 3) (y 2 * y 2) (y 4 * y 4) (y 0 * y 0) (y 5 *
    y 5) (y 1 * y 1) from funext fun y => (dXPartY_eq_dX4_0 y).symm]; unfold deltaX4; fun_prop
  · rw [show dXPartY 1 = fun y => deltaX4 (y 4 * y 4) (y 0 * y 0) (y 5 * y 5) (y 1 * y 1) (y 3 *
    y 3) (y 2 * y 2) from funext fun y => (dXPartY_eq_dX4_1 y).symm]; unfold deltaX4; fun_prop
  · rw [show dXPartY 2 = fun y => deltaX4 (y 5 * y 5) (y 0 * y 0) (y 4 * y 4) (y 2 * y 2) (y 3 *
    y 3) (y 1 * y 1) from funext fun y => (dXPartY_eq_dX4_2 y).symm]; unfold deltaX4; fun_prop
  · rw [show dXPartY 3 = fun y => deltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 *
    y 4) (y 5 * y 5) from funext fun y => (dXPartY_eq_dX4_3 y).symm]; unfold deltaX4; fun_prop
  · rw [show dXPartY 4 = fun y => deltaX4 (y 1 * y 1) (y 2 * y 2) (y 0 * y 0) (y 4 * y 4) (y 5 *
    y 5) (y 3 * y 3) from funext fun y => (dXPartY_eq_dX4_4 y).symm]; unfold deltaX4; fun_prop
  · rw [show dXPartY 5 = fun y => deltaX4 (y 2 * y 2) (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) (y 3 *
    y 3) (y 4 * y 4) from funext fun y => (dXPartY_eq_dX4_5 y).symm]; unfold deltaX4; fun_prop

private theorem dXPartY_doubled_coordinate_partial1 (ξ : Fin 6 → ℝ) :
    ∀ (p q : Fin 6) (opp : Fin 6),
    partial1 q (fun y => (y p + y p) * dXPartY opp y) ξ =
    (if q = p then 2 * dXPartY opp ξ else 0) + (ξ p + ξ p) * partial1 q (dXPartY opp) ξ := fun p
      q opp => by
  rw [partial1_mul (((contDiffCoord6Lp p).contDiffAt.of_le (by norm_num)).add
    ((contDiffCoord6Lp p).contDiffAt.of_le (by norm_num))) (dXPartY_contDiffAt ξ opp) q,
      partial1_add ((contDiffCoord6Lp p).contDiffAt.of_le (by norm_num)) ((contDiffCoord6Lp
        p).contDiffAt.of_le (by norm_num)) q,
      partial1Coord6]
  by_cases hqp : q = p
  · simp only [hqp, ↓reduceIte]; ring
  · simp only [hqp, ↓reduceIte, mul_zero, add_zero, zero_add]

private theorem mkDeltaAJ_center_gradient {b : CBox6}
    (y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI)
    (hyc : ∀ k : Fin 6, siMem (match k with
      | 0 => y0
      | 1 => y1
      | 2 => y2
      | 3 => y3
      | 4 => y4
      | 5 => y5) (boxMidV2 b k))
    (hxc : ∀ k : Fin 6, siMem (match k with
      | 0 => x0
      | 1 => x1
      | 2 => x2
      | 3 => x3
      | 4 => x4
      | 5 => x5) (boxMidV2 b k * boxMidV2 b k)) :
    ∀ i : Fin 6, siMem (afgGet
      (mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5).g i)
      (partial1 i deltaXY (boxMidV2 b)) := by
  intro i
  rw [deltaXY_partial1 i]
  match i with
  | 0 =>
    change siMem _ ((boxMidV2 b 0 + boxMidV2 b 0) * dXPartY 0 (boxMidV2 b))
    rw [← dXPartY_eq_dX4_0]
    exact Eq.mpr (congrArg (siMem _) (by unfold deltaX4; ring)) (siMemDblK
      (siMemMul56K (hyc 0) (siMem_deltaX4 _ _ _ _ _ _
        (hxc 3) (hxc 2) (hxc 4) (hxc 0) (hxc 5) (hxc 1))))
  | 1 =>
    change siMem _ ((boxMidV2 b 1 + boxMidV2 b 1) * dXPartY 1 (boxMidV2 b))
    rw [← dXPartY_eq_dX4_1]
    exact Eq.mpr (congrArg (siMem _) (by unfold deltaX4; ring)) (siMemDblK
      (siMemMul56K (hyc 1) (siMem_deltaX4 _ _ _ _ _ _
        (hxc 4) (hxc 0) (hxc 5) (hxc 1) (hxc 3) (hxc 2))))
  | 2 =>
    change siMem _ ((boxMidV2 b 2 + boxMidV2 b 2) * dXPartY 2 (boxMidV2 b))
    rw [← dXPartY_eq_dX4_2]
    exact Eq.mpr (congrArg (siMem _) (by unfold deltaX4; ring)) (siMemDblK
      (siMemMul56K (hyc 2) (siMem_deltaX4 _ _ _ _ _ _
        (hxc 5) (hxc 0) (hxc 4) (hxc 2) (hxc 3) (hxc 1))))
  | 3 =>
    change siMem _ ((boxMidV2 b 3 + boxMidV2 b 3) * dXPartY 3 (boxMidV2 b))
    rw [← dXPartY_eq_dX4_3]
    exact Eq.mpr (congrArg (siMem _) (by unfold deltaX4; ring)) (siMemDblK
      (siMemMul56K (hyc 3) (siMem_deltaX4 _ _ _ _ _ _
        (hxc 0) (hxc 1) (hxc 2) (hxc 3) (hxc 4) (hxc 5))))
  | 4 =>
    change siMem _ ((boxMidV2 b 4 + boxMidV2 b 4) * dXPartY 4 (boxMidV2 b))
    rw [← dXPartY_eq_dX4_4]
    exact Eq.mpr (congrArg (siMem _) (by unfold deltaX4; ring)) (siMemDblK
      (siMemMul56K (hyc 4) (siMem_deltaX4 _ _ _ _ _ _
        (hxc 1) (hxc 2) (hxc 0) (hxc 4) (hxc 5) (hxc 3))))
  | 5 =>
    change siMem _ ((boxMidV2 b 5 + boxMidV2 b 5) * dXPartY 5 (boxMidV2 b))
    rw [← dXPartY_eq_dX4_5]
    exact Eq.mpr (congrArg (siMem _) (by unfold deltaX4; ring)) (siMemDblK
      (siMemMul56K (hyc 5) (siMem_deltaX4 _ _ _ _ _ _
        (hxc 2) (hxc 0) (hxc 1) (hxc 5) (hxc 3) (hxc 4))))

private theorem mkDeltaAJ_encl_core {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI)
    (hyc : ∀ k : Fin 6, siMem (match k with
      | 0 => y0
      | 1 => y1
      | 2 => y2
      | 3 => y3
      | 4 => y4
      | 5 => y5) (boxMidV2 b k))
    (hxc : ∀ k : Fin 6, siMem (match k with
      | 0 => x0
      | 1 => x1
      | 2 => x2
      | 3 => x3
      | 4 => x4
      | 5 => x5) (boxMidV2 b k * boxMidV2 b k))
    (hY : ∀ k : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (match k with
      | 0 => Y0
      | 1 => Y1
      | 2 => Y2
      | 3 => Y3
      | 4 => Y4
      | 5 => Y5) (ξ k))
    (hX : ∀ k : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (match k with
      | 0 => X0
      | 1 => X1
      | 2 => X2
      | 3 => X3
      | 4 => X4
      | 5 => X5) (ξ k * ξ k)) :
    AEncl b deltaXY (mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
      X5) := by
  let Yf : Fin 6 → SI := fun | 0 => Y0 | 1 => Y1 | 2 => Y2 | 3 => Y3 | 4 => Y4 | 5 => Y5
  let Xf : Fin 6 → SI := fun | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | 5 => X5
  have hcd : ∀ x, ContDiffAt ℝ 2 deltaXY x := fun x => by unfold deltaXY deltaX; fun_prop
  refine ⟨hv, fun x _ => hcd x, ?_, ?_, ?_⟩
  · have a1 := siMemSubK (siMemAddK (hxc 1) (hxc 2)) (hxc 3)
    have a2 := siMemSubK (siMemAddK (hxc 0) (hxc 2)) (hxc 4)
    have a3 := siMemSubK (siMemAddK (hxc 0) (hxc 1)) (hxc 5)
    have h4 := siMemDblK (siMemDblK (siMemMul56K (hxc 0) (siMemMul56K (hxc 1) (hxc 2))))
    have h := siMemAddK (siMemSubK (siMemSubK (siMemSubK h4 (siMemMul56K (hxc 0) (siMemMul56K
      a1 a1)))
      (siMemMul56K (hxc 1) (siMemMul56K a2 a2))) (siMemMul56K (hxc 2) (siMemMul56K a3 a3)))
      (siMemMul56K (siMemMul56K a1 a2) a3)
    convert h using 1 <;> first | rfl | (unfold deltaXY deltaX; ring)
  · exact mkDeltaAJ_center_gradient y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5
      x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 hyc hxc
  · intro i j ξ hξ
    have hD_p2 : partial2 j i deltaXY ξ =
        partial1 j (fun y => (y i + y i) * dXPartY i.val y) ξ := by
      unfold partial2
      rw [show (fun y => partial1 i deltaXY y) = _ from funext (deltaXY_partial1 i)]
      rfl
    rw [hD_p2]
    have hcalc := dXPartY_doubled_coordinate_partial1 ξ
    have hy4m_eq : ∀ (a b' : Fin 6) (s : SI) {rs r : ℝ}, siMem s rs →
        r = (ξ a + ξ a) * (2 * ξ b' * rs) →
        siMem (siMul56K (siDblK (siDblK (siMul56K (Yf a) (Yf b')))) s) r := by
      intro a b' _ _ _ hs hr; rw [hr]
      have h := siMemMul56K (siMemDblK (siMemDblK (siMemMul56K (hY a ξ hξ) (hY b' ξ hξ)))) hs
      convert h using 1; ring
    have hmkD : ∀ (p a b' c d e f' : Fin 6), p = d → (∀ y, dXPartY p.val y = deltaX4 (y a * y a)
        (y b' * y b') (y c * y c) (y d * y d) (y e * y e) (y f' * y f')) → ((if a = d then 2 * ξ a
        * ((ξ b' * ξ b' + ξ c * ξ c + ξ e * ξ e + ξ f' * ξ f') -
        (2 * (ξ a * ξ a) + 2 * (ξ d * ξ d))) else 0) +
        (if b' = d then 2 * ξ b' * (ξ a * ξ a + ξ e * ξ e - ξ c * ξ c) else 0) +
        (if c = d then 2 * ξ c * (ξ a * ξ a + ξ f' * ξ f' - ξ b' * ξ b') else 0) +
        (if d = d then 2 * ξ d * (-(2 * (ξ a * ξ a))) else 0) +
        (if e = d then 2 * ξ e * (ξ a * ξ a + ξ b' * ξ b' - ξ f' * ξ f') else 0) +
        (if f' = d then 2 * ξ f' * (ξ a * ξ a + ξ c * ξ c - ξ e * ξ e) else 0)) = 2 * ξ d *
        (-(2 * (ξ a * ξ a))) → siMem (siAddK
        (siDblK (siMul56K (siSubK (Xf e) (Xf c)) (siSubK (Xf b') (Xf f')))) (siMul56K
        (siDblK (Xf a)) (siSubK (siAddK (siAddK (Xf b') (Xf c)) (siAddK (Xf e) (Xf f')))
        (siAddK (Xf a) (siDblK (siAddK (siDblK (Xf d)) (Xf d)))))))
        (partial1 p (fun y => (y p + y p) * dXPartY p.val y) ξ) := by
      intro p a b' c d e f' hpd hp hmatch; subst p
      rw [hcalc d d d, ite_eq_left rfl, hp ξ, (dX4_p1_gen _ ξ d a b' c d e f' hp).trans hmatch]
      convert siMem_deltaX4_second_diagonal _ _ _ _ _ _
        (hX a ξ hξ) (hX b' ξ hξ) (hX c ξ hξ) (hX d ξ hξ) (hX e ξ hξ) (hX f' ξ hξ) using 1
      ring
    have hX3 := fun (a b' c : Fin 6) => siMemSubK (siMemAddK (hX a ξ hξ) (hX b' ξ hξ)) (hX c ξ hξ)
    have hXu := fun (a b' c d e f' : Fin 6) => siMemSubK (siMemAddK (siMemAddK (siMemAddK (hX a
      ξ hξ) (hX b' ξ hξ)) (hX c ξ hξ)) (hX d ξ hξ)) (siMemAddK (siMemDblK (hX e ξ hξ)) (siMemDblK
      (hX f' ξ hξ)))
    have hD0 := fun y => (dXPartY_eq_dX4_0 y).symm; have hD1 := fun y => (dXPartY_eq_dX4_1 y).symm
    have hD2 := fun y => (dXPartY_eq_dX4_2 y).symm; have hD3 := fun y => (dXPartY_eq_dX4_3 y).symm
    have hD4 := fun y => (dXPartY_eq_dX4_4 y).symm; have hD5 := fun y => (dXPartY_eq_dX4_5 y).symm
    have hdx_o : ∀ (p q a b' a' b'' c' d' e' f' : Fin 6), q ≠ p →
      ((a = p ∧ b' = q) ∨ (a = q ∧ b' = p)) → (∀ y, dXPartY p.val y = deltaX4 (y a' * y a')
      (y b'' * y b'') (y c' * y c') (y d' * y d') (y e' * y e') (y f' * y f')) → {s : SI} →
      {rs : ℝ} → siMem s rs → ((if a' = q then 2 * ξ a' *
      ((ξ b'' * ξ b'' + ξ c' * ξ c' + ξ e' * ξ e' + ξ f' * ξ f') -
      (2 * (ξ a' * ξ a') + 2 * (ξ d' * ξ d'))) else 0) +
      (if b'' = q then 2 * ξ b'' * (ξ a' * ξ a' + ξ e' * ξ e' - ξ c' * ξ c') else 0) +
      (if c' = q then 2 * ξ c' * (ξ a' * ξ a' + ξ f' * ξ f' - ξ b'' * ξ b'') else 0) +
      (if d' = q then 2 * ξ d' * (-(2 * (ξ a' * ξ a'))) else 0) +
      (if e' = q then 2 * ξ e' * (ξ a' * ξ a' + ξ b'' * ξ b'' - ξ f' * ξ f') else 0) +
      (if f' = q then 2 * ξ f' * (ξ a' * ξ a' + ξ c' * ξ c' - ξ e' * ξ e') else 0)) = 2 * ξ q * rs
      → siMem (siMul56K (siDblK (siDblK (siMul56K (Yf a) (Yf b')))) s)
      (partial1 q (fun y => (y p + y p) * dXPartY p.val y) ξ) := by
      intro p q a b' a' b'' c' d' e' f' hpq hab hp s rs hs hmatch
      rw [hcalc p q p, ite_eq_right hpq, zero_add, (dX4_p1_gen _ ξ q a' b'' c' d' e' f' hp).trans
        hmatch]
      exact hy4m_eq a b' s hs (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring)
    have hsw : ∀ p q : Fin 6, partial1 q (fun y => (y p + y p) * dXPartY p.val y) ξ =
        partial1 p (fun y => (y q + y q) * dXPartY q.val y) ξ := fun p q => by
      have hp2 : ∀ a b' : Fin 6, partial2 b' a deltaXY ξ = partial1 b' (fun y => (y a + y a) *
        dXPartY a.val y) ξ :=
        fun a b' => by unfold partial2; rw [show (fun y => partial1 a deltaXY y) = _ from funext
          (deltaXY_partial1 a)]; rfl
      rw [← hp2 p q, ← hp2 q p, partial2_comm (hcd ξ) q p]
    have hupper : ∀ a b' : Fin 6, a < b' → siMem (afhGet (mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4
      Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5).h a b') (partial1 b' (fun y => (y a + y a) * dXPartY
      a.val y) ξ) := by
      intro a b' hab
      match a, b' with
      | 0, 1 =>
        exact hdx_o 0 1 1 0 3 2 4 0 5 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD0 (hX3 3 4 5) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; ring)
      | 0, 2 =>
        exact hdx_o 0 2 2 0 3 2 4 0 5 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD0 (hX3 3 5 4) (by
            rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide),
              ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring)
      | 1, 2 =>
        exact hdx_o 1 2 2 1 4 0 5 1 3 2 (by decide) (Or.inr ⟨rfl, rfl⟩) hD1 (hX3 4 5 3) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; ring)
      | 0, 3 =>
        exact hdx_o 0 3 3 0 3 2 4 0 5 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD0 (hXu 1 2 4 5 0 3) (by
              rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide),
                ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring)
      | 1, 3 =>
        exact hdx_o 1 3 3 1 4 0 5 1 3 2 (by decide) (Or.inr ⟨rfl, rfl⟩) hD1 (hX3 0 4 2) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; ring)
      | 2, 3 =>
        exact hdx_o 2 3 3 2 5 0 4 2 3 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD2 (hX3 0 5 1) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; ring)
      | 0, 4 =>
        exact hdx_o 0 4 4 0 3 2 4 0 5 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD0 (hX3 1 3 2) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
              ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring)
      | 1, 4 =>
        exact hdx_o 1 4 4 1 4 0 5 1 3 2 (by decide) (Or.inr ⟨rfl, rfl⟩) hD1 (hXu 0 2 3 5 1 4) (by
              rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide),
                ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring)
      | 2, 4 =>
        exact hdx_o 2 4 4 2 5 0 4 2 3 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD2 (hX3 1 5 0) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
              ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring)
      | 3, 4 =>
        exact hdx_o 3 4 4 3 0 1 2 3 4 5 (by decide) (Or.inr ⟨rfl, rfl⟩) hD3 (hX3 0 1 5) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; ring)
      | 0, 5 =>
        exact hdx_o 0 5 5 0 3 2 4 0 5 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD0 (hX3 2 3 1) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; ring)
      | 1, 5 =>
        exact hdx_o 1 5 5 1 4 0 5 1 3 2 (by decide) (Or.inr ⟨rfl, rfl⟩) hD1 (hX3 2 4 0) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
              ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring)
      | 2, 5 =>
        exact hdx_o 2 5 5 2 5 0 4 2 3 1 (by decide) (Or.inr ⟨rfl, rfl⟩) hD2 (hXu 0 1 3 4 2 5) (by
              rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide),
                ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring)
      | 3, 5 =>
        exact hdx_o 3 5 5 3 0 1 2 3 4 5 (by decide) (Or.inr ⟨rfl, rfl⟩) hD3 (hX3 0 2 4) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; ring)
      | 4, 5 =>
        exact hdx_o 4 5 5 4 1 2 0 4 5 3 (by decide) (Or.inr ⟨rfl, rfl⟩) hD4 (hX3 1 2 3) (by
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; ring)
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 4, 0 | 4, 1 | 4, 2 |
        4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => exact absurd hab (by decide)
    by_cases hlt : i < j
    · exact hupper i j hlt
    · by_cases heq : i = j
      · subst heq; match i with
        | 0 => exact hmkD 0 3 2 4 0 5 1 rfl hD0 (by simp only [Fin.reduceEq, ↓reduceIte, add_zero,
          zero_add])
        | 1 => exact hmkD 1 4 0 5 1 3 2 rfl hD1 (by simp only [Fin.reduceEq, ↓reduceIte, add_zero,
          zero_add])
        | 2 => exact hmkD 2 5 0 4 2 3 1 rfl hD2 (by simp only [Fin.reduceEq, ↓reduceIte, add_zero,
          zero_add])
        | 3 => exact hmkD 3 0 1 2 3 4 5 rfl hD3 (by simp only [Fin.reduceEq, ↓reduceIte, add_zero,
          zero_add])
        | 4 => exact hmkD 4 1 2 0 4 5 3 rfl hD4 (by simp only [Fin.reduceEq, ↓reduceIte, add_zero,
          zero_add])
        | 5 => exact hmkD 5 2 0 1 5 3 4 rfl hD5 (by simp only [Fin.reduceEq, ↓reduceIte, add_zero,
          zero_add])
      · rw [hsw i j, afhGet_comm]; exact hupper j i (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm
        heq))

theorem mkDeltaAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let Y0 := ziInfL y0 w0; let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2
    let Y3 := ziInfL y3 w3; let Y4 := ziInfL y4 w4; let Y5 := ziInfL y5 w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    AEncl b deltaXY (mkDeltaAJ y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
      X5) := by
  intro box y0 y1 y2 y3 y4 y5 w0 w1 w2 w3 w4 w5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
    X5
  have hb : SBoxOk box b := mkSBox56_ok hv
  have hY : ∀ k : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (ziInfL (box.c.get k) (box.w.get k)) (ξ k) :=
    fun k ξ hξ => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hξ k)
  exact mkDeltaAJ_encl_core hv y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4
    X5
    (fun k => by
      fin_cases k
      · exact hb.c_mem 0
      · exact hb.c_mem 1
      · exact hb.c_mem 2
      · exact hb.c_mem 3
      · exact hb.c_mem 4
      · exact hb.c_mem 5)
    (fun k => by
      fin_cases k
      · exact siMemMul56K (hb.c_mem 0) (hb.c_mem 0)
      · exact siMemMul56K (hb.c_mem 1) (hb.c_mem 1)
      · exact siMemMul56K (hb.c_mem 2) (hb.c_mem 2)
      · exact siMemMul56K (hb.c_mem 3) (hb.c_mem 3)
      · exact siMemMul56K (hb.c_mem 4) (hb.c_mem 4)
      · exact siMemMul56K (hb.c_mem 5) (hb.c_mem 5))
    (fun k ξ hξ => by
      fin_cases k
      · exact hY 0 ξ hξ
      · exact hY 1 ξ hξ
      · exact hY 2 ξ hξ
      · exact hY 3 ξ hξ
      · exact hY 4 ξ hξ
      · exact hY 5 ξ hξ)
    (fun k ξ hξ => by
      fin_cases k
      · exact siMemMul56K (hY 0 ξ hξ) (hY 0 ξ hξ)
      · exact siMemMul56K (hY 1 ξ hξ) (hY 1 ξ hξ)
      · exact siMemMul56K (hY 2 ξ hξ) (hY 2 ξ hξ)
      · exact siMemMul56K (hY 3 ξ hξ) (hY 3 ξ hξ)
      · exact siMemMul56K (hY 4 ξ hξ) (hY 4 ξ hξ)
      · exact siMemMul56K (hY 5 ξ hξ) (hY 5 ξ hξ))

end Kepler.Nli.Engines.LpCompact
