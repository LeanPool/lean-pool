/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ProjectionBudget
public import LeanPool.C182DirectionalRank.U22P.PhysicalNormalBand
public import LeanPool.C182DirectionalRank.U22P.GaussianTarget

/-! Transfer the exact one-dimensional crop bound to the actual projected
coefficients and divide by the proved above-plane target mass. The 1/R
Plancherel factor cancels the target Jacobian; no untracked polynomial or
unnormalized coefficient sum is discarded. -/

@[expose] public section
noncomputable section
namespace U22P
open Complex Real Set MeasureTheory U22V.Laguerre
/-- First `N + 1` projection coefficients of the packet translated by `Y`. -/
def selected {n : ℕ} (c : Fin (n + 1) → ℂ) (s Y : ℝ) (N : ℕ) (i : Fin (N + 1)) :=
  packetCoeff s (translated Y c) i

/-- Factor bounding the squared selected coefficient amplitude by the input coefficient energy. -/
def coeffUpper (n N : ℕ) (Y r : ℝ) :=
  ((N:ℝ)+1)*(((n:ℝ)+1)*(Real.exp |Y| * 2^n))^2*(1-r)⁻¹^2*(r⁻¹^N)^2

theorem selected_amp {n : ℕ} (c : Fin (n + 1) → ℂ) (s Y : ℝ) (N : ℕ) (r : ℝ) :
    (coeffAmp (selected c s Y N) r)^2 ≤ coeffUpper n N Y r * ∑ i, ‖c i‖^2 := by
  let q := selected c s Y N
  have mass := translatedProjectionBudget s Y c (Finset.range (N+1))
  have eq : ∑ i, ‖q i‖^2 = ∑ i ∈ Finset.range (N+1), ‖packetCoeff s (translated Y c) i‖^2 :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖packetCoeff s (translated Y c) i‖^2) _
  have hcs : (∑ i, ‖q i‖)^2 ≤ (∑ i, ‖q i‖^2)*((N:ℝ)+1) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖q i‖) (fun _ : Fin (N+1) =>
        (1:ℝ))
  rw [eq] at hcs
  have e := hcs.trans (mul_le_mul_of_nonneg_right mass (by positivity))
  change ((∑ i, ‖q i‖)*(1-r)⁻¹*r⁻¹^N)^2 ≤ _
  simp only [mul_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (sq_nonneg _)) (sq_nonneg
      _)).trans_eq
  unfold coeffUpper; ring

/-- Exponent combining strip growth, Fourier decay and the target window mass bound. -/
def cropGrowth (R b η r H : ℝ) (n : ℕ) :=
  2*stripCost b r H - 2*H^2 + b^2 + 2*b*η + (η+window n/(2*b*R))^2

/-- Factor bounding the squared Fourier crop error relative to target window energy. -/
def cropRelative (n N : ℕ) (R b η r H : ℝ) :=
  (16*b/(3*H))*coeffUpper n N (2*b*R*η) r * Real.exp (R * cropGrowth R b η r H n)

/-- Squared Gaussian target mass integrated over the finite normal window above `η`. -/
def windowEnergy {n : ℕ} (c : Fin (n + 1) → ℂ) (R b η : ℝ) :=
  ∫ x in Ioc η (η+window n/(2*b*R)), Real.exp (-R*(x+b)^2)*‖packet c (2*b*R*(x-η))‖^2

theorem crop_relative_energy {n : ℕ} (c : Fin (n + 1) → ℂ) (N : ℕ) (σ : ℝ) {R b η r H : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1) (hH : 0 < H) :
    let q := selected c σ (2*b*R*η) N
    (2*Real.pi)⁻¹*((cropPref q R b r H)^2*Real.exp (-2*H*(R*H))/H) ≤
      cropRelative n N R b η r H * windowEnergy c R b η := by
  dsimp only
  let q := selected c σ (2*b*R*η) N
  let B := coeffUpper n N (2*b*R*η) r
  let M := ∑ i, ‖c i‖^2
  let E := -R*b^2-2*R*b*η-R*(η+window n/(2*b*R))^2
  have low := gaussianTarget_window c hR hb hη
  change (2*b*R)⁻¹*(Real.exp E*(3/4*M)) ≤ windowEnergy c R b η at low
  have hp : 0 ≤ cropRelative n N R b η r H := by unfold cropRelative coeffUpper; positivity
  refine (mul_le_mul_of_nonneg_left low hp).trans' ?_
  have e := selected_amp c σ (2*b*R*η) N r
  change (coeffAmp q r)^2 ≤ B*M at e
  have hsq : 0 ≤ Real.pi/(R/4) := by positivity
  have fac : (2*Real.pi)⁻¹*((cropPref q R b r H)^2*Real.exp (-2*H*(R*H))/H) =
      (2/(R*H))*Real.exp (2*R*stripCost b r H-2*R*H^2)*(coeffAmp q r)^2 := by
    unfold cropPref; simp only [mul_pow,Real.sq_sqrt hsq]
    rw [show (Real.exp (R*stripCost b r H))^2 = Real.exp (2*R*stripCost b r H) by
      rw [sq,←Real.exp_add]; congr 1; ring]
    rw [show Real.exp (2*R*stripCost b r H-2*R*H^2) =
          Real.exp (2*R*stripCost b r H)*Real.exp (-2*H*(R*H)) by rw [←Real.exp_add]; congr 1; ring]
    field_simp [Real.pi_ne_zero]; ring
  rw [fac]
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq
  change _ = ((16*b/(3*H))*B*Real.exp (R*cropGrowth R b η r H n))*((2*b*R)⁻¹*(Real.exp E*(3/4*M)))
  have expfac : Real.exp (2*R*stripCost b r H-2*R*H^2) =
      Real.exp (R*cropGrowth R b η r H n)*Real.exp E := by
    rw [←Real.exp_add]; congr 1; unfold cropGrowth E; ring
  rw [expfac]
  field_simp; ring

end U22P
