/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileLiteralGradedTransfer
import Mathlib.Tactic.Ring

/-! # One fixed-box localization inequality, with the native F7 secant explicit -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An arbitrary physical competitor with normalized root error at most
(M) gets uniform bounds on all three original graded coordinates.
This joins the exact native T5 fourth contact, true same-spring matching,
the native adjusted-coordinate bound and the F7 lower secant. The
latter is an explicit remaining input, not an assumed optimum, smooth
competitor, or synthetic law. -/
theorem nativeProfile_graded_from_native_secant {f : NativeGraphParams → F}
    {α κ T g : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hg : 0 < g) (hg1 : g ≤ 1)
    (A U target : F) (probe : F →L[ℝ] ℝ)
    (x y y₀ : NativeGraphParams) (hk : 0 ≤ x.2.1)
    {L B J M M₀ c : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hc : 0 < c)
    (hInv : nativeProfileRegularDist x y ≤
      L * ‖nativeRegularReadout A U (f x) - nativeRegularReadout A U (f y)‖)
    (hInv₀ : nativeProfileRegularDist (α, κ, g) y₀ ≤
      L * ‖nativeRegularReadout A U (f (α, κ, g)) - nativeRegularReadout A U (f y₀)‖)
    (hFor : ‖f x - f y‖ ≤ B * nativeProfileRegularDist x y)
    (hFor₀ : ‖f (α, κ, g) - f y₀‖ ≤ B * nativeProfileRegularDist (α, κ, g) y₀)
    (hMatch : nativeRegularReadout A U (f y) = nativeRegularReadout A U target)
    (hMatch₀ : nativeRegularReadout A U (f y₀) = nativeRegularReadout A U target)
    (hT5 : ‖f (α, κ, g) - target‖ ≤ M₀ * g ^ 4)
    (hErr : ‖f x - target‖ ≤ M * g ^ 4)
    (hSec : c * g ^ 2 * |x.2.1 - κ| ≤ |probe (f y) - probe (f y₀)|)
    (hAdjA : |y.1 - y₀.1 + 3 * (nativeProfileDarkVariance α x.2.1 T -
        nativeProfileDarkVariance α κ T) * g| ≤ J * g ^ 2 * |x.2.1 - κ|)
    (hAdjU : |y.2.2 - y₀.2.2| ≤ J * g ^ 2 * |x.2.1 - κ|) :
    let R := ‖nativeRegularReadout A U‖
    let K := ‖probe‖*(M+B*L*R*M+(1+B*L*R)*M₀)/c
    let C := L*R*(M+M₀)+J*K
    let q := nativeProfileGradedCoordinates α κ T g x
    |q.1| ≤ C+126*T/α^3*K^2 ∧ |q.2.1| ≤ C ∧ |q.2.2| ≤ K := by
  let R := ‖nativeRegularReadout A U‖
  let K := ‖probe‖*(M+B*L*R*M+(1+B*L*R)*M₀)/c
  let C := L*R*(M+M₀)+J*K
  obtain ⟨hR,hF⟩ := nativeProfile_competitor_matches_at_spring A U target
    hL hB hInv hFor hMatch hErr
  obtain ⟨hR₀,hF₀⟩ := nativeProfile_matched_baseline_bound A U target
    hL hB hInv₀ hFor₀ hMatch₀ hT5
  have hSpring : |x.2.1-κ| ≤ K*g ^ 2 :=
    nativeProfile_competitive_spring_bound probe hc hg hSec hErr hF hF₀
  have hR₀' : nativeProfileRegularDist y₀ (α,κ,g) ≤ L*R*M₀*g ^ 4 := by
    unfold nativeProfileRegularDist at hR₀ ⊢
    rw [abs_sub_comm y₀.1 α,abs_sub_comm y₀.2.2 g]
    exact hR₀
  have h := nativeProfile_graded_competitor_transfer hα hκ hT hg hg1 x y y₀ hk hJ
    hR hR₀' hSpring hAdjA hAdjU
  have hsum : L*R*M+L*R*M₀+J*K = C := by unfold C; ring
  rw [hsum] at h
  exact h

end C173.Call47
