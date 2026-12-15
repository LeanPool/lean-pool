/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileCompetitionLocalization
public import LeanPool.C173.C173NativeProfileDarkSpringTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact graded displacement on the original fixed physical box -/
@[expose] public section
noncomputable section
namespace C173.Call47

/-- Original ordered graded coefficients ((A_g,B_g,C_g)) in Appendix F.
The positive-g profile uses this exact linear spring shear. -/
def nativeProfileGradedCoordinates (α κ T g : ℝ) (θ : NativeGraphParams) : ℝ × ℝ × ℝ :=
  ((θ.1-α+3*nativeProfileDarkSpringSlope α κ T*g*(θ.2.1-κ))/g ^ 4,
   (θ.2.2-g)/g ^ 4,(θ.2.1-κ)/g ^ 2)

/-- The reconstruction from the three rescaled coefficients is the exact
physical affine graded path, not a first-order approximation. -/
theorem nativeProfile_gradedCoordinates_reconstruct {α κ T g : ℝ} (hg : g ≠ 0)
    (θ : NativeGraphParams) :
    let q := nativeProfileGradedCoordinates α κ T g θ
    θ = (α-3*nativeProfileDarkSpringSlope α κ T*g*(q.2.2*g ^ 2)+q.1*g ^ 4,
      κ+q.2.2*g ^ 2,g+q.2.1*g ^ 4) := by
  dsimp only [nativeProfileGradedCoordinates]
  apply Prod.ext
  · field_simp [hg]; ring
  · apply Prod.ext
    · field_simp [hg]; ring
    · field_simp [hg]; ring

/-- Convert the actual chart competition, baseline and spring estimates
into the three *literal* graded bounds for an arbitrary fixed-box
competitor. No convergent optimizer sequence, differentiable competitor,
or fractional-power exclusion is assumed. The spring secant is consumed
through the already-derived bound on (|k-κ|). -/
theorem nativeProfile_graded_competitor_transfer {α κ T g : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hg : 0 < g) (hg1 : g ≤ 1)
    (x y y₀ : NativeGraphParams) (hk : 0 ≤ x.2.1) {M B J K : ℝ}
    (hJ : 0 ≤ J)
    (hReg : nativeProfileRegularDist x y ≤ M * g ^ 4)
    (hBase : nativeProfileRegularDist y₀ (α, κ, g) ≤ B * g ^ 4)
    (hSpring : |x.2.1 - κ| ≤ K * g ^ 2)
    (hAdjA : |y.1 - y₀.1 + 3 * (nativeProfileDarkVariance α x.2.1 T -
        nativeProfileDarkVariance α κ T) * g| ≤ J * g ^ 2 * |x.2.1 - κ|)
    (hAdjU : |y.2.2 - y₀.2.2| ≤ J * g ^ 2 * |x.2.1 - κ|) :
    let q := nativeProfileGradedCoordinates α κ T g x
    |q.1| ≤ M+B+J*K+126*T/α^3*K^2 ∧
      |q.2.1| ≤ M+B+J*K ∧ |q.2.2| ≤ K := by
  let d := x.2.1-κ
  let v := nativeProfileDarkVariance α x.2.1 T-nativeProfileDarkVariance α κ T
  let s := nativeProfileDarkSpringSlope α κ T
  have hRₐ : |x.1-y.1| ≤ M*g ^ 4 :=
    (le_add_of_nonneg_right (abs_nonneg (x.2.2-y.2.2))).trans hReg
  have hRu : |x.2.2-y.2.2| ≤ M*g ^ 4 :=
    (le_add_of_nonneg_left (abs_nonneg (x.1-y.1))).trans hReg
  have hBₐ : |y₀.1-α| ≤ B*g ^ 4 :=
    (le_add_of_nonneg_right (abs_nonneg (y₀.2.2-g))).trans hBase
  have hBu : |y₀.2.2-g| ≤ B*g ^ 4 :=
    (le_add_of_nonneg_left (abs_nonneg (y₀.1-α))).trans hBase
  have hA' : |y.1-y₀.1+3*v*g| ≤ J*K*g ^ 4 := by
    have h := hAdjA.trans (mul_le_mul_of_nonneg_left hSpring (by positivity : 0 ≤ J*g ^ 2))
    convert h using 1; ring
  have hU' : |y.2.2-y₀.2.2| ≤ J*K*g ^ 4 := by
    have h := hAdjU.trans (mul_le_mul_of_nonneg_left hSpring (by positivity : 0 ≤ J*g ^ 2))
    convert h using 1; ring
  have hV : |s*d-v| ≤ (42*T/α^3)*|d|^2 := by
    rw [abs_sub_comm]
    exact nativeProfile_darkVariance_quadratic_error hα hκ hk hT
  have hDsq : |d|^2 ≤ (K*g ^ 2)^2 := pow_le_pow_left₀ (abs_nonneg _) hSpring 2
  have hg5 : g^5 ≤ g ^ 4 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hg1
  have hV' : |3*g*(s*d-v)| ≤ (126*T/α^3*K^2)*g ^ 4 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*g)]
    calc
      3*g*|s*d-v| ≤ 3*g*((42*T/α^3)*|d|^2) := mul_le_mul_of_nonneg_left hV (by positivity)
      _ ≤ 3*g*((42*T/α^3)*(K*g ^ 2)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDsq (by positivity)) (by positivity)
      _ = (126*T/α^3*K^2)*g^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg5 (by positivity)
  have hTotA : |x.1-α+3*s*g*d| ≤ (M+B+J*K+126*T/α^3*K^2)*g ^ 4 := by
    rw [show x.1-α+3*s*g*d = (x.1-y.1)+((y.1-y₀.1+3*v*g)+
      ((y₀.1-α)+3*g*(s*d-v))) by ring]
    have hAbs := (abs_add_le _ _).trans
      (add_le_add hRₐ ((abs_add_le _ _).trans
        (add_le_add hA' ((abs_add_le _ _).trans (add_le_add hBₐ hV')))))
    convert hAbs using 1; ring
  have hTotU : |x.2.2-g| ≤ (M+B+J*K)*g ^ 4 := by
    rw [show x.2.2-g = (x.2.2-y.2.2)+((y.2.2-y₀.2.2)+(y₀.2.2-g)) by ring]
    have hAbs := (abs_add_le _ _).trans
      (add_le_add hRu ((abs_add_le _ _).trans (add_le_add hU' hBu)))
    convert hAbs using 1; ring
  dsimp only [nativeProfileGradedCoordinates]
  simp only [abs_div,abs_of_nonneg (pow_nonneg hg.le 4),abs_of_nonneg (pow_nonneg hg.le 2)]
  exact ⟨(div_le_iff₀ (by positivity)).2 hTotA,
    (div_le_iff₀ (by positivity)).2 hTotU,(div_le_iff₀ (by positivity)).2 hSpring⟩

end C173.Call47
