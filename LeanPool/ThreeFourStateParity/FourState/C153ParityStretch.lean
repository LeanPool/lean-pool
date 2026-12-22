/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.FixedTargetFourierLimits.C153IntegerSmoothing
/-! # Stretching the conditional displacement to its parity class

The map sending a conditional center count to the displacement `C+2*count`
preserves the ℓ¹ norm and interchanges step-one and step-two differences.
-/

@[expose] public section

noncomputable section

open scoped lp NNReal

namespace C153.FastSmoothing

open IntegerSmoothing

/-- Coordinates in the retained and complementary integer parity classes. -/
private def parityEquiv (c : ℤ) : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | .inl x => c + 2 * x
    | .inr x => c + 2 * x + 1
  invFun z := if (z - c) % 2 = 0 then .inl ((z - c) / 2) else .inr ((z - c) / 2)
  left_inv := by
    rintro (x | x)
    · simp
    · have hz : (c + 2 * x + 1 - c) % 2 ≠ 0 := by omega
      simp [hz]
      omega
  right_inv z := by
    dsimp only
    by_cases hz : (z - c) % 2 = 0
    · rw [ite_eq_left hz]
      change c + 2 * ((z - c) / 2) = z
      omega
    · rw [ite_eq_right hz]
      change c + 2 * ((z - c) / 2) + 1 = z
      omega

/-- Extend a mass along the injection `x ↦ c+2*x`, filling the other
parity class with zero. -/
def stretchFun (c : ℤ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  if (x - c) % 2 = 0 then f ((x - c) / 2) else 0

/-- Purely discrete norm preservation under a one-parity embedding. -/
theorem hasSum_stretch_norm (c : ℤ) {f : ℤ → ℝ} {n : ℝ}
    (h : HasSum (fun x ↦ ‖f x‖) n) :
    HasSum (fun x ↦ ‖stretchFun c f x‖) n := by
  let e := parityEquiv c
  let w := fun z : ℤ ⊕ ℤ ↦ ‖stretchFun c f (e z)‖
  have heven : w ∘ Sum.inl = fun z ↦ ‖f z‖ := by
    funext z
    simp [w, e, parityEquiv, stretchFun]
  have hodd : w ∘ Sum.inr = fun _ : ℤ ↦ 0 := by
    funext z
    have hm : (c + 2 * z + 1 - c) % 2 ≠ 0 := by omega
    simp [w, e, parityEquiv, stretchFun, hm]
  have h₀ : HasSum (w ∘ Sum.inl) n := heven ▸ h
  have h₁ : HasSum (w ∘ Sum.inr) 0 := hodd ▸ hasSum_zero
  apply e.hasSum_iff.mp
  change HasSum w n
  simpa only [add_zero] using h₀.sum h₁

/-- The stretched conditional law lies in ℓ¹. -/
def stretch (c : ℤ) (f : Mass) : Mass := by
  have hf : HasSum (fun x ↦ ‖f x‖) ‖f‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f
  refine ⟨stretchFun c f, (memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)).2 ?_⟩
  simpa only [ENNReal.toReal_one, Real.rpow_one] using (hasSum_stretch_norm c hf).summable

/-- Every conditional displacement has the same ℓ¹ norm as the original mass. -/
theorem stretch_norm (c : ℤ) (f : Mass) : ‖stretch c f‖ = ‖f‖ := by
  have hf := lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f
  have h₁ : HasSum (fun x ↦ ‖f x‖) ‖f‖ := by simpa using hf
  have h₂ : HasSum (fun x ↦ ‖stretch c f x‖) ‖stretch c f‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) (stretch c f)
  change HasSum (fun x ↦ ‖stretchFun c f x‖) ‖stretch c f‖ at h₂
  exact h₂.unique (hasSum_stretch_norm c h₁)

/-- Difference along the parity sublattice. -/
def diffTwo (f : Mass) : Mass := shift 2 f - f

/-- A two-step difference of the displaced law is the stretched one-step difference. -/
theorem diffTwo_stretch (c : ℤ) (f : Mass) :
    diffTwo (stretch c f) = stretch c (diff f) := by
  ext x
  simp only [diffTwo, FunLike.coe_sub, Pi.sub_apply, shift_apply]
  change stretchFun c f (x - 2) - stretchFun c f x = stretchFun c (diff f) x
  have hm : (x - 2 - c) % 2 = (x - c) % 2 := by omega
  have hd : (x - 2 - c) / 2 = (x - c) / 2 - 1 := by omega
  simp only [stretchFun, hm, hd]
  split <;> simp [diff]

/-- The exact quantity smoothed in Eq. (D1) is the second difference of the
undilated conditional binomial mass, with no norm or scaling loss. -/
theorem second_difference_conditional_norm (c : ℤ) (f : Mass) :
    ‖diffTwo (diffTwo (stretch c f))‖ = ‖diff (diff f)‖ := by
  rw [diffTwo_stretch, diffTwo_stretch, stretch_norm]

end C153.FastSmoothing
