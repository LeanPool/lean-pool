/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.AnalyticSamplingDifference
public import LeanPool.Hilbert16.Proof.Analysis.AnalyticCoordinatePartials
public import LeanPool.Hilbert16.Proof.WeightCoordinate
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic estimates for sampled analytic weights

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 315–319.
-/

@[expose] public section

namespace Hilbert16
open Set

/-- Uniform logarithmic C¹ error of the actual sampled weight ratio.

Source: §3.2, lines 315–319. Node: `C03_AnalyticSamplingLogEstimate`.
Take F=log H and G=log(∂x H), both jointly analytic by positivity and analytic
coordinate differentiation. Apply the scaled Taylor difference theorem to both.
The first parameter derivative of F is V/B. The exact logarithmic weight is
D_F + D_G/m, where D_F=-m(F(-a/m)-F(0)) and similarly for G.
Compactness bounds a∂tG(0) and its spatial derivative over the finite frequency
list. The Taylor error bounds therefore bound D_G and its derivative uniformly.
Adding D_G/m to D_F proves the two logarithmic estimates. The identities hold on
all of the open set U, so they also identify ambient derivatives at boundary
points and singleton compact sets. Positivity gives ratio=exp(log ratio), hence
analyticity of the ratio. Empty K and an empty frequency list require no extrema.
-/
theorem analytic_sampling_log_estimate (k : ℕ) (H : ℝ × ℝ → ℝ)
    (K U : Set ℝ) (r : ℝ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hr : 0 < r) (hH : AnalyticOnNhd ℝ H (Ioo (-r) r ×ˢ U))
    (hpos : ∀ t : ℝ, |t| < r → ∀ x ∈ U,
      0 < H (t, x) ∧ 0 < deriv (fun y ↦ H (t, y)) x)
    (a : Fin k → ℝ) :
    let B := fun x ↦ H (0, x)
    let V := fun x ↦ deriv (fun t ↦ H (t, x)) 0
    let Z := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
      WeightCoordinate.weight m (fun y ↦ H (-a i / (m : ℝ), y)) x /
        WeightCoordinate.weight m B x
    let p := fun (i : Fin k) (x : ℝ) ↦ a i * (V x / B x)
    (∀ i, AnalyticOnNhd ℝ (p i) U) ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ m : ℕ, m₀ ≤ m → ∀ i : Fin k,
          |-a i / (m : ℝ)| < r ∧ AnalyticOnNhd ℝ (Z i m) U ∧
          AnalyticOnNhd ℝ (fun x ↦ Real.log (Z i m x)) U ∧
          (∀ x ∈ U, 0 < Z i m x) ∧
          ∀ x ∈ K, |Real.log (Z i m x) - p i x| ≤ C / (m : ℝ) ∧
            |deriv (fun y ↦ Real.log (Z i m y)) x - deriv (p i) x| ≤ C / (m : ℝ) := by
  classical
  dsimp only
  let Ω := Ioo (-r) r ×ˢ U
  let X := fun q : ℝ × ℝ ↦ deriv (fun y ↦ H (q.1, y)) q.2
  let F := fun q ↦ Real.log (H q)
  let G := fun q ↦ Real.log (X q)
  have hF : AnalyticOnNhd ℝ F Ω := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact (analyticAt_log (hpos t (abs_lt.mpr ht) x hx).1).comp (hH _ ⟨ht, hx⟩)
  have hX : AnalyticOnNhd ℝ X Ω :=
    (analytic_coordinate_partials H Ω (isOpen_Ioo.prod hU) hH).2.1
  have hG : AnalyticOnNhd ℝ G Ω := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact (analyticAt_log (hpos t (abs_lt.mpr ht) x hx).2).comp (f := X) (hX _ ⟨ht, hx⟩)
  let VF := fun x ↦ deriv (fun t ↦ F (t, x)) 0
  let VG := fun x ↦ deriv (fun t ↦ G (t, x)) 0
  let DF := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
    -(m : ℝ) * (F (-a i / (m : ℝ), x) - F (0, x))
  let DG := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
    -(m : ℝ) * (G (-a i / (m : ℝ), x) - G (0, x))
  let Z := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
    WeightCoordinate.weight m (fun y ↦ H (-a i / (m : ℝ), y)) x /
      WeightCoordinate.weight m (fun y ↦ H (0, y)) x
  let p := fun (i : Fin k) (x : ℝ) ↦
    a i * (deriv (fun t ↦ H (t, x)) 0 / H (0, x))
  obtain ⟨hVF, nF, hnF, CF, hCF, hDF⟩ :=
    analytic_sampling_difference k F K U r hK hU hKU hr hF a
  obtain ⟨hVG, nG, hnG, CG, hCG, hDG⟩ :=
    analytic_sampling_difference k G K U r hK hU hKU hr hG a
  have hpEq (i : Fin k) : EqOn (fun x ↦ a i * VF x) (p i) U := by
    intro x hx
    have hd : DifferentiableAt ℝ (fun t ↦ H (t, x)) 0 :=
      ((hH (0, x) ⟨by constructor <;> linarith, hx⟩).comp (f := fun t : ℝ ↦ (t, x))
        (analyticAt_id.prod analyticAt_const)).differentiableAt
    dsimp [VF, F, p]
    rw [deriv.log hd (hpos 0 (by simpa using hr) x hx).1.ne']
  have hpreg (i : Fin k) : AnalyticOnNhd ℝ (p i) U :=
    (show AnalyticOnNhd ℝ (fun x ↦ a i * VF x) U from
      fun x hx ↦ analyticAt_const.mul (hVF x hx)).congr hU (hpEq i)
  have hVGreg (i : Fin k) : AnalyticOnNhd ℝ (fun x ↦ a i * VG x) U :=
    fun x hx ↦ analyticAt_const.mul (hVG x hx)
  have hVGcont (i : Fin k) :
      ContinuousOn (fun x ↦ |a i * VG x| + |deriv (fun y ↦ a i * VG y) x|) K :=
    (((hVGreg i).continuousOn.abs).add ((hVGreg i).deriv.continuousOn.abs)).mono hKU
  choose c hc using fun i ↦ hK.exists_bound_of_continuousOn (hVGcont i)
  let Q : ℝ := ∑ i : Fin k, max 0 (c i)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ le_max_left _ _
  have hVGbound (i : Fin k) (x : ℝ) (hx : x ∈ K) :
      |a i * VG x| ≤ Q ∧ |deriv (fun y ↦ a i * VG y) x| ≤ Q := by
    have hs : |a i * VG x| + |deriv (fun y ↦ a i * VG y) x| ≤ Q := by
      calc
        _ ≤ c i := by simpa only [Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg (abs_nonneg (a i * VG x))
            (abs_nonneg (deriv (fun y ↦ a i * VG y) x)))] using hc i x hx
        _ ≤ max 0 (c i) := le_max_right _ _
        _ ≤ Q := Finset.single_le_sum (fun j _ ↦ le_max_left 0 (c j)) (Finset.mem_univ i)
    constructor <;> linarith [abs_nonneg (a i * VG x),
      abs_nonneg (deriv (fun y ↦ a i * VG y) x)]
  refine ⟨hpreg, max nF nG, hnF.trans (le_max_left _ _), CF + Q + CG, by positivity, ?_⟩
  intro m hm i
  have hmF := (le_max_left _ _).trans hm
  have hmG := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := hnF.trans hmF
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmge : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨htr, hDFreg, hDFbound⟩ := hDF m hmF i
  obtain ⟨_, hDGreg, hDGbound⟩ := hDG m hmG i
  have hZpos (x : ℝ) (hx : x ∈ U) : 0 < Z i m x := by
    obtain ⟨ht, htx⟩ := hpos _ htr x hx
    obtain ⟨h0, h0x⟩ := hpos 0 (by simpa using hr) x hx
    exact div_pos (div_pos (Real.rpow_pos_of_pos ht _) htx)
      (div_pos (Real.rpow_pos_of_pos h0 _) h0x)
  have hlogEq : EqOn (fun x ↦ Real.log (Z i m x))
      (fun x ↦ DF i m x + DG i m x / (m : ℝ)) U := by
    intro x hx
    obtain ⟨ht, htx⟩ := hpos _ htr x hx
    obtain ⟨h0, h0x⟩ := hpos 0 (by simpa using hr) x hx
    dsimp [Z, WeightCoordinate.weight, DF, DG, F, G, X]
    rw [Real.log_div (div_pos (Real.rpow_pos_of_pos ht _) htx).ne'
      (div_pos (Real.rpow_pos_of_pos h0 _) h0x).ne',
      Real.log_div (Real.rpow_pos_of_pos ht _).ne' htx.ne',
      Real.log_div (Real.rpow_pos_of_pos h0 _).ne' h0x.ne',
      Real.log_rpow ht, Real.log_rpow h0]
    field_simp
    ring
  have hlogreg : AnalyticOnNhd ℝ (fun x ↦ Real.log (Z i m x)) U :=
    (show AnalyticOnNhd ℝ (fun x ↦ DF i m x + DG i m x / (m : ℝ)) U from
      fun x hx ↦ (hDFreg x hx).add ((hDGreg x hx).div analyticAt_const hmpos.ne')).congr
      hU hlogEq.symm
  have hZreg : AnalyticOnNhd ℝ (Z i m) U :=
    hlogreg.rexp.congr hU (fun x hx ↦ Real.exp_log (hZpos x hx))
  refine ⟨htr, hZreg, hlogreg, hZpos, ?_⟩
  intro x hx
  have hCGm : CG / (m : ℝ) ≤ CG := (div_le_iff₀ hmpos).mpr (by nlinarith)
  have hDGB : |DG i m x| ≤ Q + CG ∧ |deriv (DG i m) x| ≤ Q + CG := by
    obtain ⟨hv, hd⟩ := hDGbound x hx
    obtain ⟨hgv, hgd⟩ := hVGbound i x hx
    constructor
    · calc
        |DG i m x| ≤ |DG i m x - a i * VG x| + |a i * VG x| := by
          simpa only [sub_add_cancel] using abs_add_le (DG i m x - a i * VG x) (a i * VG x)
        _ ≤ Q + CG := by linarith
    · calc
        |deriv (DG i m) x| ≤ |deriv (DG i m) x - deriv (fun y ↦ a i * VG y) x| +
            |deriv (fun y ↦ a i * VG y) x| := by
          simpa only [sub_add_cancel] using abs_add_le
            (deriv (DG i m) x - deriv (fun y ↦ a i * VG y) x)
            (deriv (fun y ↦ a i * VG y) x)
        _ ≤ Q + CG := by linarith
  have hDFB := hDFbound x hx
  have hderivEq : deriv (fun y ↦ Real.log (Z i m y)) x =
      deriv (DF i m) x + deriv (DG i m) x / (m : ℝ) := by
    rw [hlogEq.deriv hU (hKU hx)]
    exact (((hDFreg x (hKU hx)).differentiableAt.hasDerivAt).add
      (((hDGreg x (hKU hx)).differentiableAt.hasDerivAt).div_const _)).deriv
  change |Real.log (Z i m x) - p i x| ≤ _ ∧
    |deriv (fun y ↦ Real.log (Z i m y)) x - deriv (p i) x| ≤ _
  constructor
  · have hvalEq : Real.log (Z i m x) = DF i m x + DG i m x / (m : ℝ) :=
      hlogEq (hKU hx)
    have hpvalEq : a i * VF x = p i x := hpEq i (hKU hx)
    rw [hvalEq, ← hpvalEq]
    calc
      |DF i m x + DG i m x / (m : ℝ) - a i * VF x| =
          |(DF i m x - a i * VF x) + DG i m x / (m : ℝ)| := by congr 1; ring
      _ ≤ |DF i m x - a i * VF x| + |DG i m x / (m : ℝ)| := abs_add_le _ _
      _ ≤ CF / (m : ℝ) + (Q + CG) / (m : ℝ) := add_le_add hDFB.1 (by
        rw [abs_div, abs_of_pos hmpos]
        exact div_le_div_of_nonneg_right hDGB.1 hmpos.le)
      _ = (CF + Q + CG) / (m : ℝ) := by ring
  · rw [hderivEq, ← (hpEq i).deriv hU (hKU hx)]
    calc
      |deriv (DF i m) x + deriv (DG i m) x / (m : ℝ) -
          deriv (fun y ↦ a i * VF y) x| =
          |(deriv (DF i m) x - deriv (fun y ↦ a i * VF y) x) +
            deriv (DG i m) x / (m : ℝ)| := by congr 1; ring
      _ ≤ |deriv (DF i m) x - deriv (fun y ↦ a i * VF y) x| +
          |deriv (DG i m) x / (m : ℝ)| := abs_add_le _ _
      _ ≤ CF / (m : ℝ) + (Q + CG) / (m : ℝ) := add_le_add hDFB.2 (by
        rw [abs_div, abs_of_pos hmpos]
        exact div_le_div_of_nonneg_right hDGB.2 hmpos.le)
      _ = (CF + Q + CG) / (m : ℝ) := by ring

end Hilbert16
