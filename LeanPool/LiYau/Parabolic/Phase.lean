/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Test

/-! # Oscillatory tests with parabolic frequency scaling -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}

/-- The linear oscillatory phase with quadratic scaling in time and linear scaling in space. -/
def phase (p : P) (r : ℝ) : D →L[ℝ] ℝ :=
  (r^2 * p.1) • ContinuousLinearMap.fst ℝ ℝ X +
    r • (p.2.comp (ContinuousLinearMap.snd ℝ ℝ X))

/-- The complex exponential with the specified scaled parabolic phase. -/
def wave (p : P) (r : ℝ) (z : D) : ℂ := Complex.exp (Complex.I * phase p r z)
/-- The spatial symbol of a field at a point and frequency. -/
def symbol (v : Field J X) (p : P) (z : D) : ℂ := Complex.I * p.2 (v.val z.2)

theorem wave_smooth (p : P) (r : ℝ) : ContDiff ℝ ∞ (wave p r) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (phase p r).contDiff)).cexp

theorem wave_norm (p : P) (r : ℝ) (z : D) : ‖wave p r z‖ = 1 := by
  simp [wave,Complex.norm_exp]

theorem wave_diff (p : P) (r : ℝ) (V : D → D) (z : D) :
    along V (wave p r) z = wave p r z * (Complex.I * phase p r (V z)) := by
  have a := (Complex.ofRealCLM.comp (phase p r)).hasFDerivAt (x := z)
  have b := (a.const_mul Complex.I).cexp
  unfold along wave
  exact congrArg (fun l : D →L[ℝ] ℂ => l (V z)) b.fderiv

theorem along_mul (V : D → D) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (z : D) :
    along V (f*g) z = along V f z * g z + f z * along V g z := by
  unfold along
  rw [fderiv_mul (a.differentiable (by simp) z) (b.differentiable (by simp) z)]
  simp [mul_comm,add_comm]

theorem wave_space (p : P) (r : ℝ) (v : Field J X) (z : D) :
    along (space v) (wave p r) z = wave p r z * (r * symbol v p z) := by
  rw [wave_diff]
  congr 1
  simp [phase,space,symbol]
  ring

theorem wave_time (p : P) (r : ℝ) (z : D) :
    along time (wave p r) z = wave p r z * (r^2 * (Complex.I * p.1)) := by
  rw [wave_diff]
  congr 1
  simp [phase,time]
  ring


theorem symbol_smooth (v : Field J X) : ContDiff ℝ ∞ (Function.uncurry (symbol v)) := by
  have a : ContDiff ℝ ∞ (fun x => (v.val x : X)) :=
    contMDiff_vectorSpace_iff_contDiff.mp v.property
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_snd.comp contDiff_fst).clm_apply (a.comp (contDiff_snd.comp contDiff_snd))))

theorem wave_first (v : Field J X) (p : P) (r : ℝ) (c : ContDiff ℝ ∞ f) :
    along (space v) (wave p r * f) =
      wave p r * (along (space v) f + (fun _ => (r : ℂ)) * (symbol v p * f)) := by
  funext z
  rw [along_mul _ (wave_smooth p r) c,wave_space]
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

theorem along_add (V : D → D) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (z : D) :
    along V (f+g) z = along V f z + along V g z := by
  unfold along
  rw [fderiv_add (a.differentiable (by simp) z) (b.differentiable (by simp) z)]
  rfl

end
end LiYau.VectorForm.Parabolic
