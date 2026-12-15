/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.MovingInitialLogVariation
public import LeanPool.Hilbert16.Proof.Analysis.PowerIntegralMajorant

/-!
# Quantitative logarithmic errors for a supplied scalar passage

Source: `coord/PROOF_ROUTE.md`, Section 2 item 4, expanding manuscript §2.4 lines 265–267.
This module assumes the actual smooth positive orbit and its power envelope. It neither
constructs solutions nor assumes uniform error bounds or parameter regularity.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A supplied normalized scalar family has explicit weighted logarithmic error bounds.

Source: `coord/PROOF_ROUTE.md`, Section 2 item 4; DAG `G09C_ScalarLogPassageEstimate`.

Proof in steps:
1. Apply `movingInitialLogVariation` with initial set (0,1), the supplied open domains
and diagonal condition. It gives smooth I, the exact log and power exit identities,
Z(s,s)=nu-E(1,s), Z_y=(X*E_x/y)*Z, its exponential solution, and
s*I'=-E(1,s)+integral_s^1 X*E_x*Z/y. Smoothness of e follows by exp and subtraction.
2. At fixed s, every partial passage [s,b] has 0<X<=1 and X<=(s/y)^c. The mixed
hypothesis splits into |E(X,y)|<=M*y*X and |X*E_x(X,y)|<=M*y*X.
All these functions are continuous on the compact positive interval by the supplied
open smoothness. Apply `powerIntegralMajorant` first to g=E(X,y), then to g=X*E_x.
Its hypotheses use eta<=c, 0<eta<1, and M>=0. Writing A=M/(1-eta), obtain
|I|<=A*s^eta and |integral_s^b X*E_x/y|<=A*s^eta<=A.
3. Since 0<=nu<=R and |E(1,s)|<=M*s<=M, the exponential solution yields
|Z(s,y)|<=(R+M)*exp A=B, uniformly for y in [s,1]. No division by Z is used.
Apply the same majorant with coefficient M*B to g=X*E_x*Z; continuity follows
from smoothness and its absolute value is at most M*B*y*X. Thus
|s*I'|<=M*s+B*A*s^eta. For 0<s<1 and eta<1, s<=s^eta, giving
|I|+|s*I'|<=(M+A*(1+B))*s^eta<=K*s^eta. A,B>=0 and K>=1.
4. The mean-value theorem for exp between 0 and I, with |I|<=A, gives
|exp I-1|<=exp A*|I|. Its chain rule gives s*e'=exp I*(s*I'). Combining
these estimates gives the claimed K'=exp A*K and K'>0. This step holds for any
size of A; it does not assume that I lies in a fixed small interval.
5. Positivity of X and the power envelope at y=1 give 0<d<=s^c<1, since
0<s<1 and 0<eta<=c. The identity d=s^nu*(1+e) is just the definition of e.

These steps use no parameter continuity, no sign of Z, and no nonresonance hypothesis.
For M=0 all errors vanish. An empty U cannot satisfy the passage inclusion. The
hypotheses on E concern the closed unit square; smoothness on Ω covers the actual
open family, including both sides of its diagonal. Only strictly positive s occur.
-/
theorem scalarLogPassageEstimate
    (nu R M c eta : ℝ) (hnu : 0 ≤ nu) (hnuR : nu ≤ R) (hM : 0 ≤ M)
    (heta : 0 < eta) (heta_one : eta < 1) (heta_c : eta ≤ c)
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω) (E : ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ E z.1 z.2) Ω)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hpassage : {z : ℝ × ℝ | z.1 ∈ Ioo 0 1 ∧ z.2 ∈ Icc z.1 1} ⊆ U)
    (X : ℝ → ℝ → ℝ)
    (hX : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ X z.1 z.2) U)
    (hdata : ∀ z ∈ U, 0 < z.2 ∧ 0 < X z.1 z.2 ∧ (X z.1 z.2, z.2) ∈ Ω ∧
      HasDerivAt (X z.1) (X z.1 z.2 * (-nu + E (X z.1 z.2) z.2) / z.2) z.2)
    (hdiag : ∀ s ∈ Ioo (0 : ℝ) 1, X s s = 1)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc s 1,
      X s y ≤ (s / y) ^ c ∧ X s y ≤ 1)
    (hmixed : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |E x y| + |x * deriv (fun u ↦ E u y) x| ≤ M * x * y) :
    let A := M / (1 - eta)
    let B := (R + M) * Real.exp A
    let K := 1 + M + A * (1 + B)
    let K' := Real.exp A * K
    let d : ℝ → ℝ := fun s ↦ X s 1
    let I : ℝ → ℝ := fun s ↦ ∫ y in s..1, E (X s y) y / y
    let e : ℝ → ℝ := fun s ↦ Real.exp (I s) - 1
    0 < K ∧ 0 < K' ∧
    ContDiffOn ℝ ∞ I (Ioo 0 1) ∧ ContDiffOn ℝ ∞ e (Ioo 0 1) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1,
      0 < d s ∧ d s < 1 ∧ Real.log (d s) = nu * Real.log s + I s ∧
      d s = s ^ nu * Real.exp (I s) ∧ d s = s ^ nu * (1 + e s) ∧
      |I s| + |s * deriv I s| ≤ K * s ^ eta ∧
      |e s| + s * |deriv e s| ≤ K' * s ^ eta := by
  let A := M / (1 - eta)
  let B := (R + M) * Real.exp A
  let K := 1 + M + A * (1 + B)
  let I : ℝ → ℝ := fun s ↦ ∫ y in s..1, E (X s y) y / y
  let e : ℝ → ℝ := fun s ↦ Real.exp (I s) - 1
  let Z : ℝ → ℝ → ℝ := fun s y ↦ s * deriv (fun r ↦ Real.log (X r y)) s
  let D : ℝ → ℝ → ℝ := fun s y ↦ X s y * deriv (fun x ↦ E x y) (X s y)
  have hA : 0 ≤ A := div_nonneg hM (sub_pos.mpr heta_one).le
  have hB : 0 ≤ B := mul_nonneg (add_nonneg (hnu.trans hnuR) hM) (Real.exp_pos _).le
  have hK : 0 < K := by dsimp [K]; positivity
  have hv := movingInitialLogVariation nu Ω hΩ E hE (Ioo 0 1) isOpen_Ioo
    (fun _ h ↦ h) U hU hpassage X hX hdata hdiag
  change 0 < K ∧ 0 < Real.exp A * K ∧
    ContDiffOn ℝ ∞ I (Ioo 0 1) ∧ ContDiffOn ℝ ∞ e (Ioo 0 1) ∧ _
  refine ⟨hK, mul_pos (Real.exp_pos _) hK, hv.1, hv.1.exp.sub contDiffOn_const, ?_⟩
  intro s hs
  have v := hv.2 s hs
  have hsp : 0 ≤ s ^ eta := (Real.rpow_pos_of_pos hs.1 eta).le
  have hsp1 : s ^ eta ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le heta.le
  have hself : s ≤ s ^ eta := Real.self_le_rpow_of_le_one hs.1.le hs.2.le heta_one.le
  have hloc (y : ℝ) (hy : y ∈ Icc s 1) := hdata (s, y) (hpassage ⟨hs, hy⟩)
  have hcX : ContinuousOn (X s) (Icc s 1) :=
    hX.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ hpassage ⟨hs, hy⟩)
  have hmap : MapsTo (fun y ↦ (X s y, y)) (Icc s 1) Ω := fun y hy ↦ (hloc y hy).2.2.1
  have hcE : ContinuousOn (fun y ↦ E (X s y) y) (Icc s 1) :=
    hE.continuousOn.comp (hcX.prodMk continuousOn_id) hmap
  have hcEx : ContinuousOn (fun y ↦ deriv (fun x ↦ E x y) (X s y)) (Icc s 1) := by
    have hcF := (hE.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn
    have hh := (hcF.clm_apply (continuousOn_const (c := (1, 0)))).comp
      (hcX.prodMk continuousOn_id) hmap
    apply hh.congr
    intro y hy
    have h := (hE.contDiffAt (hΩ.mem_nhds (hmap hy))).differentiableAt (by simp)
    exact (h.hasFDerivAt.comp_hasDerivAt (X s y)
      ((hasDerivAt_id (X s y)).prodMk (hasDerivAt_const (X s y) y))).deriv
  have hcD : ContinuousOn (D s) (Icc s 1) := hcX.mul hcEx
  have hcZ : ContinuousOn (Z s) (Icc s 1) :=
    fun y hy ↦ (v.2.1 y hy).1.continuousAt.continuousWithinAt
  have herr (y : ℝ) (hy : y ∈ Icc s 1) :
      |E (X s y) y| ≤ M * y * X s y ∧ |D s y| ≤ M * y * X s y := by
    have h := hmixed (X s y) ⟨(hloc y hy).2.1.le, (hbound s hs y hy).2⟩
      y ⟨(hloc y hy).1.le, hy.2⟩
    have he := abs_nonneg (E (X s y) y)
    have hd := abs_nonneg (D s y)
    dsimp only [D] at hd ⊢
    constructor <;> nlinarith
  have hmaj (b : ℝ) (hb : b ∈ Icc s 1) (N : ℝ) (g : ℝ → ℝ)
      (hN : 0 ≤ N) (hg : ContinuousOn g (Icc s b))
      (hgb : ∀ y ∈ Icc s b, |g y| ≤ N * y * X s y) :
      |∫ y in s..b, g y / y| ≤ N * s ^ eta / (1 - eta) := by
    have hsub : Icc s b ⊆ Icc s 1 := fun _ hy ↦ ⟨hy.1, hy.2.trans hb.2⟩
    exact ((powerIntegralMajorant s b c eta hs.1 hb.1 hb.2 heta heta_one heta_c
      (X s) (hcX.mono hsub) (fun y hy ↦ (hloc y (hsub hy)).2.1.le)
      (fun y hy ↦ (hbound s hs y (hsub hy)).1)).2.2.2 N g hN hg hgb).2
  have hIbound : |I s| ≤ A * s ^ eta := by
    convert hmaj 1 ⟨hs.2.le, le_rfl⟩ M (fun y ↦ E (X s y) y) hM hcE
      (fun y hy ↦ (herr y hy).1) using 1
    dsimp [I, A]
    ring
  have hDint (y : ℝ) (hy : y ∈ Icc s 1) :
      |∫ r in s..y, D s r / r| ≤ A := by
    have hsub : Icc s y ⊆ Icc s 1 := fun _ hr ↦ ⟨hr.1, hr.2.trans hy.2⟩
    have h := hmaj y hy M (D s) hM (hcD.mono hsub) (fun r hr ↦ (herr r (hsub hr)).2)
    calc
      _ ≤ M * s ^ eta / (1 - eta) := h
      _ = A * s ^ eta := by dsimp [A]; ring
      _ ≤ A := by nlinarith
  have hEdiag : |E 1 s| ≤ M * s := by
    have h := hmixed 1 ⟨by norm_num, le_rfl⟩ s ⟨hs.1.le, hs.2.le⟩
    simp only [mul_one] at h
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans h
  have hZbound (y : ℝ) (hy : y ∈ Icc s 1) : |Z s y| ≤ B := by
    have hz := (v.2.1 y hy).2
    change Z s y = (nu - E 1 s) * Real.exp (∫ r in s..y, D s r / r) at hz
    rw [hz, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hz0 : |nu - E 1 s| ≤ R + M := by
      calc
        _ ≤ |nu| + |E 1 s| := abs_sub _ _
        _ ≤ R + M := by rw [abs_of_nonneg hnu]; nlinarith
    exact mul_le_mul hz0 (Real.exp_le_exp.mpr ((le_abs_self _).trans (hDint y hy)))
      (Real.exp_pos _).le (add_nonneg (hnu.trans hnuR) hM)
  have hZint : |∫ y in s..1, D s y * Z s y / y| ≤ B * A * s ^ eta := by
    have h := hmaj 1 ⟨hs.2.le, le_rfl⟩ (M * B) (fun y ↦ D s y * Z s y)
      (mul_nonneg hM hB) (hcD.mul hcZ) (by
        intro y hy
        rw [abs_mul]
        calc
          _ ≤ (M * y * X s y) * B := mul_le_mul (herr y hy).2 (hZbound y hy)
            (abs_nonneg _) (mul_nonneg (mul_nonneg hM (hloc y hy).1.le)
              (hloc y hy).2.1.le)
          _ = M * B * y * X s y := by ring)
    convert h using 1
    dsimp [A]
    ring
  have hDI : |s * deriv I s| ≤ M * s + B * A * s ^ eta := by
    have h := v.2.2.2.2.2.1
    change s * deriv I s = -E 1 s + ∫ y in s..1, D s y * Z s y / y at h
    rw [h]
    calc
      _ ≤ |-E 1 s| + |∫ y in s..1, D s y * Z s y / y| := abs_add_le _ _
      _ ≤ M * s + B * A * s ^ eta := by rw [abs_neg]; exact add_le_add hEdiag hZint
  have htotal : |I s| + |s * deriv I s| ≤ K * s ^ eta := by
    have hMs : M * s ≤ M * s ^ eta := mul_le_mul_of_nonneg_left hself hM
    dsimp [K]
    nlinarith
  have hIA : |I s| ≤ A := hIbound.trans (by nlinarith)
  have hex : |e s| ≤ Real.exp A * |I s| := by
    have hbexp : ∀ x ∈ Icc (-A) A, ‖Real.exp x‖ ≤ Real.exp A := by
      intro x hx
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using
        Real.exp_le_exp.mpr hx.2
    have h := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) hbexp
      (show (0 : ℝ) ∈ Icc (-A) A from ⟨by linarith, hA⟩)
      (show I s ∈ Icc (-A) A from abs_le.mp hIA)
    simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero, e] using h
  have hederiv : deriv e s = Real.exp (I s) * deriv I s := by
    exact (((hv.1.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt.exp.sub_const 1).deriv
  have heD : s * |deriv e s| ≤ Real.exp A * |s * deriv I s| := by
    rw [hederiv, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hs.1]
    have heA : Real.exp (I s) ≤ Real.exp A :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans hIA)
    calc
      _ = Real.exp (I s) * (s * |deriv I s|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right heA (mul_nonneg hs.1.le (abs_nonneg _))
  have hdt : X s 1 < 1 := by
    have h := (hbound s hs 1 ⟨hs.2.le, le_rfl⟩).1
    simp only [div_one] at h
    exact h.trans_lt (Real.rpow_lt_one hs.1.le hs.2 (heta.trans_le heta_c))
  refine ⟨(hloc 1 ⟨hs.2.le, le_rfl⟩).2.1, hdt, v.2.2.1, v.2.2.2.1, ?_, htotal, ?_⟩
  · simpa only [e, add_sub_cancel] using v.2.2.2.1
  · calc
      _ ≤ Real.exp A * (|I s| + |s * deriv I s|) := by nlinarith
      _ ≤ Real.exp A * (K * s ^ eta) := mul_le_mul_of_nonneg_left htotal (Real.exp_pos _).le
      _ = _ := by ring

end Hilbert16
