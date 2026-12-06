/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ProjectedCropBudget

/-! Deep exterior on the opposite normal side. An exact Gaussian Mills-type
bound, not a tail premise: for S>b the square tail past x=-S pays
exp[-R(S-b)^2/2]/(R(S-b)), times the coefficient/continuation cost. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set Complex U22V.Laguerre

theorem deep_normal_tail {N : ℕ} (q : Fin (N + 1) → ℂ) {R b r S : ℝ} (p : ℝ)
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) (hS : b < S) :
    (∫ x in Iic (-S), ‖normalField q R b p x‖^2) ≤
      (coeffAmp q r)^2 * Real.exp (R*(2*stripCost b r 0-(S-b)^2/2))/(R*(S-b)) := by
  let w := S-b
  let a := R*w
  have ha : 0<a := mul_pos hR (sub_pos.mpr hS)
  let C := (coeffAmp q r)^2 * Real.exp (R*(2*stripCost b r 0-w^2/2)+a*S)
  have hn (x : ℝ) : ‖normalField q R b p x‖ ≤ (coeffAmp q r * Real.exp (R*stripCost b r
      0))*Real.exp (-(R/4)*(x+b)^2) := by
    simpa [normalField,norm_mul,Complex.norm_exp,mul_re,
        mul_im] using gaussian_strip_bound q hR hb hr h1 x 0 (by simp : |(0:ℝ)|≤0)
  have tw (x : ℝ) : ‖normalField q R b p x‖^2 ≤ C*Real.exp (a*x) := by
    have h := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hn x))).mpr (hn x)
    apply h.trans
    have e (z : ℝ) : (Real.exp z)^2=Real.exp (2*z) := by rw [sq,←Real.exp_add,two_mul]
    dsimp only [C]; simp only [mul_pow,e,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    dsimp only [a,w]
    nlinarith only [mul_nonneg hR.le (sq_nonneg (x+S))]
  have h := integral_mono_of_nonneg (μ:=volume.restrict (Iic (-S))) (.of_forall (fun x =>
      sq_nonneg (‖normalField q R b p x‖)))
    ((integrableOn_exp_mul_Iic ha (-S)).const_mul C) (.of_forall tw)
  rw [integral_const_mul,integral_exp_mul_Iic ha] at h
  apply h.trans_eq
  change ((coeffAmp q r)^2 * Real.exp (R*(2*stripCost b r 0-w^2/2)+a*S)) * (Real.exp (a*(-S))/a) =
    (coeffAmp q r)^2 * Real.exp (R*(2*stripCost b r 0-w^2/2))/a
  rw [Real.exp_add,show a*(-S)= -(a*S) by ring,Real.exp_neg]
  field_simp

/-- The explicit factor bounding deep negative-side energy relative to the target window energy. -/
def deepRelative (n N : ℕ) (R b η r S : ℝ) :=
  (8*b/(3*(S-b)))*coeffUpper n N (2*b*R*η) r *
    Real.exp (R*(2*stripCost b r 0-(S-b)^2/2+b^2+2*b*η+(η+window n/(2*b*R))^2))

theorem deep_relative_energy {n : ℕ} (c : Fin (n + 1) → ℂ) (N : ℕ) (σ p : ℝ) {R b η r S : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1) (hS : b < S) :
    let q := selected c σ (2*b*R*η) N
    (∫ x in Iic (-S), ‖normalField q R b p x‖^2) ≤ deepRelative n N R b η r S * windowEnergy c R b
        η := by
  dsimp only
  let q := selected c σ (2*b*R*η) N
  let B := coeffUpper n N (2*b*R*η) r
  let M := ∑ i, ‖c i‖^2
  let E := -R*b^2-2*R*b*η-R*(η+window n/(2*b*R))^2
  have e := selected_amp c σ (2*b*R*η) N r
  change (coeffAmp q r)^2 ≤ B*M at e
  have low := gaussianTarget_window c hR hb hη
  change (2*b*R)⁻¹*(Real.exp E*(3/4*M)) ≤ windowEnergy c R b η at low
  have hp : 0≤deepRelative n N R b η r S := by unfold deepRelative coeffUpper; positivity
  refine (deep_normal_tail q p hR hb.le hr h1 hS).trans ?_
  refine (mul_le_mul_of_nonneg_left low hp).trans' ?_
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le)
      (by positivity)).trans_eq
  change _ = ((8*b/(3*(S-b)))*B*Real.exp (R*(2*stripCost b r 0-(S-b)^2/2+b^2+2*b*η+(η+window
      n/(2*b*R))^2)))*((2*b*R)⁻¹*(Real.exp E*(3/4*M)))
  have expfac : Real.exp (R*(2*stripCost b r 0-(S-b)^2/2)) =
    Real.exp (R*(2*stripCost b r 0-(S-b)^2/2+b^2+2*b*η+(η+window n/(2*b*R))^2))*Real.exp E := by
    rw [←Real.exp_add]; congr 1; unfold E; ring
  rw [expfac]
  field_simp; ring

end U22P
