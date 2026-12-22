/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # Fourier moments of distributions of arbitrarily high Sobolev order -/

@[expose] public section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ContDiff
namespace LiYau.Regularity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "μ" => (volume : Measure E)

theorem test_eq {f g : E → ℂ} (a : LocallyIntegrable f μ) (b : LocallyIntegrable g μ)
    (h : ∀ φ : 𝓢(E, ℂ), (∫ x, φ x • f x) = ∫ x, φ x • g x) :
    f =ᵐ[μ] g := by
  apply ae_eq_of_integral_contDiff_smul_eq a b
  intro u c k
  have K : HasCompactSupport (fun x => (u x : ℂ)) :=
    k.comp_left (show Complex.ofReal 0 = 0 by simp)
  have C : ContDiff ℝ ∞ (fun x => (u x : ℂ)) := Complex.ofRealCLM.contDiff.comp c
  have e : (∫ x, (u x : ℂ) • f x) = ∫ x, (u x : ℂ) • g x := h (K.toSchwartzMap C)
  simpa only [Complex.coe_smul] using e

theorem weight_eq {p : ENNReal} [h₁ : Fact (1 ≤ p)] (v w : Lp ℂ p μ) {a : E → ℂ} (c :
  a.HasTemperateGrowth)
    (h : smulLeftCLM ℂ a (v : 𝓢'(E, ℂ)) = (w : 𝓢'(E, ℂ))) :
    (fun x => a x * v x) =ᵐ[μ] w := by
  have i := (Lp.memLp v).locallyIntegrable h₁.out
  apply test_eq (i.continuous_mul c.1.continuous)
    ((Lp.memLp w).locallyIntegrable h₁.out)
  intro φ
  have e := congrArg (fun u : 𝓢'(E,ℂ) => u φ) h
  simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply c, smul_eq_mul] at e
  simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using e


theorem moments {f : 𝓢'(E, ℂ)} (h : ∀ s : ℝ, MemSobolev s 2 f) :
    ∃ v : Lp ℂ 1 μ, 𝓕 f = (v : 𝓢'(E,ℂ)) ∧
      ∀ n : ℕ, Integrable (fun x => ‖x‖ ^ n * ‖v x‖) μ := by
  let d : ℝ := Module.finrank ℝ E + 1
  have hd : (Module.finrank ℝ E : ℝ) < 2 * d := by
    unfold d
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨v,e⟩ := (h d).fourier_memL1 hd
  refine ⟨v,e,fun n => ?_⟩
  have a : MemSobolev d 2 (besselPotential E ℂ (2 * n) f) :=
    memSobolev_besselPotential_iff.mpr (h _)
  obtain ⟨w,b⟩ := a.fourier_memL1 hd
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,e] at b
  have c := weight_eq v w (by fun_prop) b
  refine (memLp_one_iff_integrable.mp (Lp.memLp w)).norm.mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v).norm) ?_
  filter_upwards [c] with x j
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← j, norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    show (2 * (n : ℝ)) / 2 = n by ring, Real.rpow_natCast]
  gcongr
  nlinarith [sq_nonneg (‖x‖ - 1)]

end
end LiYau.Regularity
