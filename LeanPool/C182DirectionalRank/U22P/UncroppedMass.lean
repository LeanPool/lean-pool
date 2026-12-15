/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.DeepNormalExterior
public import LeanPool.C182DirectionalRank.U22P.CropExponent

/-! Whole-space size before the transverse localization: for the actual
projected packet relative to its short positive target window. The extra
sqrt(R) is retained exactly, rather than hidden as an assumed prefactor. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set Complex U22V.Laguerre Real Filter
open scoped Topology
/-- Upper-bound factor for full-line projected energy relative to the target-window energy. -/
def fullRelative (n N : ℕ) (R b η r : ℝ) :=
  (8*b*Real.sqrt (2*Real.pi)/(3:ℝ))*Real.sqrt R*coeffUpper n N (2*b*R*η) r *
    Real.exp (R*(2*stripCost b r 0+b^2+2*b*η+(η+window n/(2*b*R))^2))

theorem full_normal_mass {N : ℕ} (q : Fin (N + 1) → ℂ) (p : ℝ) {R b r : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) :
    (∫ x : ℝ, ‖normalField q R b p x‖^2) ≤
      (coeffAmp q r)^2 * Real.exp (2*R*stripCost b r 0)*Real.sqrt (Real.pi/(R/2)) := by
  let A := (coeffAmp q r)^2 * Real.exp (2*R*stripCost b r 0)
  have hi := ((integrable_exp_neg_mul_sq (show 0<R/2 by positivity)).comp_add_right b).const_mul A
  have h : (∫ x : ℝ, ‖normalField q R b p x‖^2) ≤ ∫ x : ℝ, A*Real.exp (-(R/2)*(x+b)^2) := by
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    filter_upwards with x
    have hn : ‖normalField q R b p x‖ ≤ coeffAmp q r * Real.exp (R*stripCost b r
        0)*Real.exp (-(R/4)*(x+b)^2) := by
      simpa [normalField,norm_mul,Complex.norm_exp,mul_re,
          mul_im] using gaussian_strip_bound q hR hb hr h1 x 0 (by simp : |(0:ℝ)|≤0)
    have v := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr hn
    have ex (x y : ℝ) (he : x+x=y) : (Real.exp x)^2=Real.exp y := by rw [sq,←Real.exp_add,he]
    simpa only [mul_pow,ex (R*stripCost b r 0) (2*R*stripCost b r 0) (by ring),
        ex (-(R/4)*(x+b)^2) (-(R/2)*(x+b)^2) (by ring)] using v
  rwa [integral_const_mul,integral_add_right_eq_self (fun x : ℝ => Real.exp (-(R/2)*x^2)),
      integral_gaussian] at h

theorem full_relative_energy {n : ℕ} (c : Fin (n + 1) → ℂ) (N : ℕ) (σ p : ℝ) {R b η r : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1) :
    let q := selected c σ (2*b*R*η) N
    (∫ x : ℝ, ‖normalField q R b p x‖^2) ≤ fullRelative n N R b η r * windowEnergy c R b η := by
  dsimp only
  let q := selected c σ (2*b*R*η) N
  let B := coeffUpper n N (2*b*R*η) r
  let M := ∑ i, ‖c i‖^2
  let E := -R*b^2-2*R*b*η-R*(η+window n/(2*b*R))^2
  have e := selected_amp c σ (2*b*R*η) N r
  change (coeffAmp q r)^2 ≤ B*M at e
  have low := gaussianTarget_window c hR hb hη
  change (2*b*R)⁻¹*(Real.exp E*(3/4*M)) ≤ windowEnergy c R b η at low
  have hp : 0≤fullRelative n N R b η r := by unfold fullRelative coeffUpper; positivity
  refine (full_normal_mass q p hR hb.le hr h1).trans ((mul_le_mul_of_nonneg_left low hp).trans' ?_)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)).trans_eq
  change _ = ((8*b*Real.sqrt (2*Real.pi)/3)*Real.sqrt R*B*Real.exp (R*(2*stripCost b r
      0+b^2+2*b*η+(η+window n/(2*b*R))^2)))*((2*b*R)⁻¹*(Real.exp E*(3/4*M)))
  have ex : Real.exp (2*R*stripCost b r 0) =
    Real.exp (R*(2*stripCost b r 0+b^2+2*b*η+(η+window n/(2*b*R))^2))*Real.exp E := by
    rw [←Real.exp_add]; congr 1; unfold E; ring
  rw [ex,show Real.pi/(R/2)=2*Real.pi/R by ring,Real.sqrt_div (by positivity)]
  have pos := Real.sqrt_pos.mpr hR
  field_simp
  rw [Real.sq_sqrt hR.le]; ring

end U22P
