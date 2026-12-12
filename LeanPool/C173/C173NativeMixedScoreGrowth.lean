/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeAffinePartition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Native first score action coefficients grow by the exact sixth-energy gauge -/
@[expose] public section
noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators NNReal

namespace C173.Call47
open Pathwise Call46

variable {ι : Type*} [Fintype ι]

private theorem radius₀ (x : ι → ℝ) : 0 ≤ radiusSq x :=
  sum_nonneg (fun _ _ ↦ sq_nonneg _)

private theorem le_cube_gauge (r : ℝ) (hr : 0 ≤ r) : r ≤ 1 + r ^ 3 ∧ r ^ 2 ≤ 1 + r ^ 3 := by
  rcases le_total r 1 with h | h
  · have h2 : r ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr h 2
    exact ⟨h.trans (by linarith only [pow_nonneg hr 3]),
      h2.trans (by linarith only [pow_nonneg hr 3])⟩
  · have h3 : r ^ 2 ≤ r ^ 3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (sq_nonneg _) h
    have h1 : r ≤ r ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right hr h
    have h4 : r ^ 3 ≤ 1 + r ^ 3 := by linarith
    exact ⟨h1.trans (h3.trans h4), h3.trans h4⟩

private theorem abs_force_le (D : ι → ι → ℝ) (du : ℝ) (x : ι → ℝ) (i : ι) :
    |mixedDirectionalForce D du x i| ≤ (absEntries D+|du|) * √(1 + (radiusSq x) ^ 3) := by
  let r := radiusSq x
  let g := √(1 + r ^ 3)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = 1 + r ^ 3 := Real.sq_sqrt (by have := radius₀ x; positivity)
  have hx (j : ι) : (x j) ^ 2 ≤ r := single_le_sum (fun k _ ↦ sq_nonneg (x k)) (mem_univ j)
  have h1 (j : ι) : |x j| ≤ g := abs_le_of_sq_le_sq
    ((hx j).trans (hg2.symm ▸ (le_cube_gauge r (radius₀ x)).1)) hg
  have h3 : |(x i) ^ 3| ≤ g := by
    apply abs_le_of_sq_le_sq _ hg
    rw [hg2, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by decide, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (hx i) 3).trans (by linarith)
  have hrow : (∑ j, |D i j|) ≤ absEntries D :=
    single_le_sum (fun k _ ↦ sum_nonneg (fun j _ ↦ abs_nonneg (D k j))) (mem_univ i)
  unfold mixedDirectionalForce
  apply (abs_add_le _ _).trans
  have hLin : |∑ j, D i j * x j| ≤ absEntries D * g := by
    calc
      _ ≤ ∑ j, |D i j * x j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |D i j| * g := sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h1 j) (abs_nonneg _)
      _ = (∑ j, |D i j|) * g := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hrow hg
  rw [abs_mul, add_mul]
  exact add_le_add hLin (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

private theorem abs_force_product_sum_le (D K : ι → ι → ℝ) (du u : ℝ) (x : ι → ℝ) :
    |∑ i, mixedDirectionalForce D du x i * mixedDirectionalForce K u x i| ≤
      ((Fintype.card ι : ℝ) * (absEntries D+|du|) * (absEntries K+|u|)) * (1 + (radiusSq x)
        ^ 3) := by
  let A := absEntries D+|du|
  let B := absEntries K+|u|
  have hB : 0 ≤ B := add_nonneg (sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _)))
    (abs_nonneg _)
  let q := √(1 + (radiusSq x) ^ 3)
  have hq : q * q = 1 + (radiusSq x) ^ 3 := by
    rw [← pow_two]
    exact Real.sq_sqrt (by have := radius₀ x; positivity)
  calc
    _ ≤ ∑ i, |mixedDirectionalForce D du x i * mixedDirectionalForce K u x i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (A * q) * (B * q) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (abs_force_le D du x i) (abs_force_le K u x i)
        (abs_nonneg _) (mul_nonneg (add_nonneg
          (sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))) (abs_nonneg _))
            (Real.sqrt_nonneg _))
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      change (Fintype.card ι : ℝ) * ((A * q) * (B * q)) =
        ((Fintype.card ι : ℝ) * A * B) * (1 + (radiusSq x) ^ 3)
      rw [← hq]
      ring

private theorem abs_endpoint_dir (D : ι → ι → ℝ) (du : ℝ) (x : ι → ℝ) :
    |quarticPotential (fun _ ↦ du) 0 D x| ≤ (absEntries D/2+|du|/4) * (1 + (radiusSq x) ^ 3) := by
  have hD : 0 ≤ absEntries D := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have h := le_cube_gauge (radiusSq x) (radius₀ x)
  rw [add_mul]
  exact (abs_dirPotential_le D du x).trans
    (add_le_add (mul_le_mul_of_nonneg_left h.1 (by positivity))
      (mul_le_mul_of_nonneg_left h.2 (by positivity)))

private theorem abs_integral_le_clock_gauge {H : ℝ≥0} (p : StatePath ι H)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) {C : ℝ}
    (h : ∀ x, |f x| ≤ C * (1 + (radiusSq x) ^ 3)) :
    |∫ t in 0..(H : ℝ), f (extendPath H.coe_nonneg p t)| ≤
      C * ((H : ℝ)+∫ t in 0..(H : ℝ), (radiusSq (extendPath H.coe_nonneg p t)) ^ 3) := by
  let x := extendPath H.coe_nonneg p
  let q (t : ℝ) := radiusSq (x t) ^ 3
  have hx : Continuous x := (map_continuous p).comp continuous_projIcc
  have hq : Continuous q := by
    have h : Continuous (fun v : ι → ℝ ↦ radiusSq v) := by unfold radiusSq; fun_prop
    exact (h.comp hx).pow 3
  have h1 : IntervalIntegrable (fun t ↦ |f (x t)|) volume 0 (H : ℝ) :=
    ((hf.comp hx).abs).intervalIntegrable _ _
  have hq' : IntervalIntegrable q volume 0 (H : ℝ) := hq.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t ↦ C * (1 + q t)) volume 0 (H : ℝ) :=
    (continuous_const.add hq |>.const_mul C).intervalIntegrable _ _
  calc
    _ ≤ ∫ t in 0..(H : ℝ), |f (x t)| := intervalIntegral.abs_integral_le_integral_abs H.coe_nonneg
    _ ≤ ∫ t in 0..(H : ℝ), C * (1 + q t) :=
      intervalIntegral.integral_mono_on H.coe_nonneg h1 hc (fun t _ ↦ h (x t))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hq',
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_one, q, x]

/-- Every exact signed affine B5 action score has a uniform finite spatial
constant times one plus the native endpoint-inclusive sixth power. -/
theorem native_action_affine_scores_le_sixth_energy (K₀ K D : ι → ι → ℝ)
    {T : ℝ} (hT : 0 < T) (u du : ℝ) (H : ℝ≥0) :
    ∃ C ≥ 0, ∀ p : StatePath ι H,
      let x := extendPath H.coe_nonneg p
      |mixedActionLinearScore K₀ K D T u du H x| +
        |mixedActionQuadraticScore D T du H x| ≤ C * (1 + physicalEnergyPower H 3 p) := by
  let A := absEntries D+|du|
  let B := absEntries K+|u|
  let N := (Fintype.card ι : ℝ)
  let Wc := absEntries D/2+|du|/4
  let C1 := 2 * Wc/(2 * T) + H * absEntries D/2
  let C2 := (H + 1) * (3*|du|/2 + N * A * B/(2 * T) + N * A * A/(4 * T))
  have hEnt (L : ι → ι → ℝ) : 0 ≤ absEntries L := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _
    ↦ abs_nonneg _))
  have hD : 0 ≤ absEntries D := hEnt D
  have hA : 0 ≤ A := add_nonneg hD (abs_nonneg _)
  have hB : 0 ≤ B := add_nonneg (hEnt K) (abs_nonneg _)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hWc : 0 ≤ Wc := by dsimp [Wc]; positivity
  refine ⟨C1 + C2, by dsimp [C1, C2]; positivity, ?_⟩
  intro p
  let x := extendPath H.coe_nonneg p
  let J := ∫ t in 0..(H : ℝ), (radiusSq (x t)) ^ 3
  let J6 := physicalEnergyPower H 3 p
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg H.coe_nonneg (fun t _ ↦ pow_nonneg
    (radius₀ (x t)) _)
  have hJ6 : J6 = (radiusSq (x 0)) ^ 3 + (radiusSq (x H)) ^ 3 + J := by
    have h0 : (0 : ℝ) ∈ Icc 0 (H : ℝ) := ⟨le_rfl, H.coe_nonneg⟩
    have h1 : (H : ℝ) ∈ Icc 0 (H : ℝ) := ⟨H.coe_nonneg, le_rfl⟩
    simp only [J6, physicalEnergyPower, J, x, extendPath, projIcc_of_mem H.coe_nonneg h0,
      projIcc_of_mem H.coe_nonneg h1]
  have h0 : 0 ≤ (radiusSq (x 0)) ^ 3 := pow_nonneg (radius₀ (x 0)) _
  have h1 : 0 ≤ (radiusSq (x H)) ^ 3 := pow_nonneg (radius₀ (x H)) _
  have hJ6₀ : 0 ≤ J6 := hJ6.symm ▸ add_nonneg (add_nonneg h0 h1) hJ
  have hIJ : (H : ℝ) + J ≤ (H + 1) * (1 + J6) := by
    have hJle : J ≤ J6 := by linarith only [hJ6, h0, h1]
    nlinarith only [hJle, hJ6₀, mul_nonneg H.coe_nonneg hJ6₀]
  have hEp : |-(quarticPotential (fun _ ↦ du) 0 D (x 0) +
      quarticPotential (fun _ ↦ du) 0 D (x H))/(2 * T)| ≤
      (2 * Wc/(2 * T)) * (1 + J6) := by
    rw [abs_div, abs_of_pos (show 0 < 2 * T by positivity), abs_neg]
    have hs : |quarticPotential (fun _ ↦ du) 0 D (x 0) + quarticPotential (fun _ ↦ du) 0 D (x H)| ≤
        Wc * (1 + (radiusSq (x 0)) ^ 3) + Wc * (1 + (radiusSq (x H)) ^ 3) :=
      (abs_add_le _ _).trans (add_le_add (abs_endpoint_dir D du (x 0)) (abs_endpoint_dir D
        du (x H)))
    have hsum : |quarticPotential (fun _ ↦ du) 0 D (x 0) + quarticPotential (fun _ ↦ du) 0 D
      (x H)| ≤
        (2 * Wc) * (1 + J6) := by
      have tj := mul_nonneg hWc hJ
      have tj6 := mul_nonneg hWc hJ6₀
      have heq := congrArg (fun u : ℝ ↦ Wc * u) hJ6
      linarith only [hs, tj, tj6, heq]
    exact (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq (by ring)
  have hTrace : |H * (∑ i, D i i)/2| ≤ H * absEntries D/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ)<2), abs_mul, abs_of_nonneg H.coe_nonneg]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ H.coe_nonneg
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ ↦
      single_le_sum (fun j _ ↦ abs_nonneg (D i j)) (mem_univ i)))
  have hC (f : (ι → ℝ) → ℝ) (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
      (hbound : ∀ z, |f z| ≤ c * (1 + (radiusSq z) ^ 3)) :
      |∫ t in 0..(H : ℝ), f (x t)| ≤ c * ((H + 1) * (1 + J6)) :=
    (abs_integral_le_clock_gauge p hf hbound).trans (mul_le_mul_of_nonneg_left hIJ hc)
  have hRadius : |∫ t in 0..(H : ℝ), radiusSq (x t)| ≤ (H + 1) * (1 + J6) := by
    simpa only [one_mul] using hC radiusSq (by unfold radiusSq; fun_prop) zero_le_one
      (fun z ↦ by rw [abs_of_nonneg (radius₀ z), one_mul]; exact (le_cube_gauge _ (radius₀ z)).1)
  have hLin : |∫ t in 0..(H : ℝ), ∑ i, mixedDirectionalForce D du (x t) i *
      (quarticForce K₀ 0 0 (x t) i + extraForce K₀ K u (x t) i)| ≤ (N * A * B) * ((H + 1) *
        (1 + J6)) := by
    have hEq (z : ι → ℝ) (i : ι) :
        quarticForce K₀ 0 0 z i + extraForce K₀ K u z i = mixedDirectionalForce K u z i := by
      simp only [quarticForce, Pi.zero_apply, zero_mul, add_zero, extraForce, Call33.deltaForce,
        mixedDirectionalForce, sub_mul, sum_sub_distrib]
      ring
    simp_rw [hEq]
    exact hC _ (by unfold mixedDirectionalForce; fun_prop) (by positivity)
      (abs_force_product_sum_le D K du u)
  have hQuad : |∫ t in 0..(H : ℝ), ∑ i, (mixedDirectionalForce D du (x t) i) ^ 2| ≤
      (N * A * A) * ((H + 1) * (1 + J6)) := by
    simp_rw [pow_two]
    exact hC _ (by unfold mixedDirectionalForce; fun_prop) (by positivity)
      (abs_force_product_sum_le D D du du)
  have hJ1 : 1 ≤ 1 + J6 := by linarith
  have hTlin := div_le_div_of_nonneg_right hLin (show 0 ≤ 2 * T by positivity)
  have hTquad := div_le_div_of_nonneg_right hQuad (show 0 ≤ 4 * T by positivity)
  have hTrade : H * absEntries D/2 ≤ (H * absEntries D/2) * (1 + J6) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hJ1 (show 0 ≤ H * absEntries D/2 by positivity)
  let Jbound := (H + 1) * (1 + J6)
  have hRad' : |(3 * du/2) * (∫ t in 0..(H : ℝ), radiusSq (x t))| ≤ (3*|du|/2) * Jbound := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ)<2), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ)<3)]
    exact mul_le_mul_of_nonneg_left hRadius (by positivity)
  have hLin' : |-(∫ t in 0..(H : ℝ), ∑ i, mixedDirectionalForce D du (x t) i *
      (quarticForce K₀ 0 0 (x t) i + extraForce K₀ K u (x t) i))/(2 * T)| ≤ (N * A * B *
        Jbound)/(2 * T) := by
    rw [abs_div, abs_of_pos (show 0 < 2 * T by positivity), abs_neg]
    exact hTlin
  have hQuad' : |mixedActionQuadraticScore D T du H x| ≤ (N * A * A * Jbound)/(4 * T) := by
    rw [mixedActionQuadraticScore, abs_div, abs_of_pos (show 0 < 4 * T by positivity), abs_neg]
    exact hTquad
  have hL : |mixedActionLinearScore K₀ K D T u du H x| ≤
      (2 * Wc/(2 * T)) * (1 + J6) + ((H : ℝ) * absEntries D/2) * (1 + J6) +
        (3*|du|/2) * Jbound + (N * A * B * Jbound)/(2 * T) := by
    unfold mixedActionLinearScore
    rw [sub_eq_add_neg, ← neg_div]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hEp (hTrace.trans hTrade))) hRad'))
      hLin')
  change |mixedActionLinearScore K₀ K D T u du H x| +
      |mixedActionQuadraticScore D T du H x| ≤ (C1 + C2) * (1 + J6)
  apply (add_le_add hL hQuad').trans_eq
  dsimp only [C1, C2, Jbound]
  ring

end C173.Call47
