/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceCleanDecoder
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Face Error Limit -/

@[expose] public section

namespace U1.OpenFace
open Filter
open scoped Topology
noncomputable section

/-- Error envelope for the negative-face clean-center decoder. -/
def faceErrorEnvelope (R : ℕ) (α B : ℝ) : ℝ :=
  let d := ((((R / 100 : ℕ) : ℝ) / 64) ^ interiorExponent)
  2 * ((R : ℝ) + 1) * (Real.exp (-α * d / 16) + Real.exp (-B * Real.sqrt d / 2))

theorem faceErrorEnvelope_nonneg (R : ℕ) (α B : ℝ) : 0 ≤ faceErrorEnvelope R α B :=
  by
  unfold faceErrorEnvelope
  positivity

theorem interiorExponent_gt_one : 1 < interiorExponent :=
  by
  unfold interiorExponent
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  simpa using (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))

theorem scaled_triangle_thresholds {R : ℕ} (A : FaceLayout R) (α B : ℝ) (ha : 0 ≤ α)
    (hbig : 52428800 ≤ α * (R : ℝ)) (hB : 131072 ≤ B) :
    16384 / (2 : ℝ) ^ A.depth ≤ α / 16 ∧
      16384 / (2 : ℝ) ^ A.depth ≤ B / (2 * ((A.N : ℝ) + 1)) :=
  by
  let d := (2 : ℝ) ^ A.depth
  have hd : 0 < d := by unfold d; positivity
  have hN : 6 * ((R / 100 : ℕ) : ℝ) ≤ (A.N : ℝ) := by exact_mod_cast A.contain
  have hsmall : (A.N : ℝ) + 1 ≤ 4 * d :=
    by
    have hpos : 0 < (2 : ℕ) ^ A.depth := by positivity
    have h : A.N + 1 ≤ 4 * 2 ^ A.depth := by unfold FaceLayout.N triangleSize; omega
    unfold d
    exact_mod_cast h
  have hr : (R : ℝ) ≤ 200 * ((R / 100 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 200 * (R / 100) by have := A.large; omega)
  have hr' : (R : ℝ) ≤ 200 * d := by linarith
  have hz := mul_le_mul_of_nonneg_left hr' ha
  have hl := mul_le_mul_of_nonneg_left hsmall (by norm_num : 0 ≤ (32768 : ℝ))
  have hBd := mul_le_mul_of_nonneg_right hB hd.le
  change 16384 / d ≤ α / 16 ∧ 16384 / d ≤ B / (2 * ((A.N : ℝ) + 1))
  constructor
  · apply (div_le_iff₀ hd).2
    nlinarith
  · apply (div_le_div_iff₀ hd (by positivity : 0 < 2 * ((A.N : ℝ) + 1))).2
    linarith

theorem nat_mul_stretched_exp_tendsto (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun R : ℕ => (R : ℝ) * Real.exp (-c * (R : ℝ) ^ a)) atTop (𝓝 0) :=
  by
  have h :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a⁻¹ c hc).comp
      ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  change ((R : ℝ) ^ a) ^ a⁻¹ * Real.exp (-c * (R : ℝ) ^ a) = _
  rw [← Real.rpow_mul (by positivity : 0 ≤ (R : ℝ)), mul_inv_cancel₀ ha.ne', Real.rpow_one]

/-- The two physical-contest exponents beat the number of translated local decisions
as soon as αR is bounded below by any fixed positive number. -/
theorem faceErrorEnvelope_tendsto (α : ℕ → ℝ) (B c : ℝ) (hB : 0 < B) (hc : 0 < c)
    (hα : ∀ᶠ R in atTop, c ≤ α R * (R : ℝ)) :
    Tendsto (fun R => faceErrorEnvelope R (α R) B) atTop (𝓝 0) := by
  let p := interiorExponent
  have hp : 1 < p := interiorExponent_gt_one
  let k₁ := c/(16*(12800:ℝ)^p)
  let k₂ := B/(2*(12800:ℝ)^(p/2))
  have hk₁ : 0 < k₁ := by unfold k₁; positivity
  have hk₂ : 0 < k₂ := by unfold k₂; positivity
  have h₁ := nat_mul_stretched_exp_tendsto (p-1) k₁ (by linarith) hk₁
  have h₂ := nat_mul_stretched_exp_tendsto (p/2) k₂ (by linarith) hk₂
  have htop : Tendsto (fun R : ℕ => 4*((R : ℝ)*Real.exp (-k₁*(R : ℝ)^(p-1))+
      (R : ℝ)*Real.exp (-k₂*(R : ℝ)^(p/2)))) atTop (𝓝 0) := by
    simpa using (h₁.add h₂).const_mul 4
  refine squeeze_zero' (Eventually.of_forall (fun R => faceErrorEnvelope_nonneg R _ _)) ?_ htop
  filter_upwards [hα,eventually_ge_atTop (200:ℕ)] with R hRa hR
  let X := (R : ℝ)
  let r := ((R/100:ℕ):ℝ)
  have hX : 0 < X := by unfold X; exact_mod_cast (by omega : 0<R)
  have hr : X ≤ 200*r := by unfold X r; exact_mod_cast (by omega : R≤200*(R/100))
  have ha : 0 ≤ α R := by
    by_contra h
    push Not at h
    have hn := mul_neg_of_neg_of_pos h hX
    linarith
  have hn : X/12800 ≤ r/64 := by linarith
  have hd : (X/12800)^p ≤ (r/64)^p := Real.rpow_le_rpow (by positivity) hn (by linarith)
  have hm : X*X^(p-1)=X^p := by
    calc
      _ = X^(1:ℝ)*X^(p-1) := by rw [Real.rpow_one]
      _ = X^(1+(p-1)) := (Real.rpow_add hX _ _).symm
      _ = _ := by congr 1; ring
  have hdiv : (X/12800)^p = X^p/(12800:ℝ)^p := Real.div_rpow hX.le (by norm_num) p
  have hm₁ : k₁*X^(p-1) ≤ α R*((r/64)^p)/16 := by
    have g := mul_le_mul_of_nonneg_right hRa (Real.rpow_nonneg hX.le (p-1))
    change c*X^(p-1) ≤ α R*X*X^(p-1) at g
    rw [mul_assoc,hm] at g
    have hw := mul_le_mul_of_nonneg_left hd ha
    rw [hdiv] at hw
    unfold k₁
    have ht : 0 < (12800:ℝ)^p := by positivity
    calc
      _ = (c*X^(p-1))/(16*(12800:ℝ)^p) := by ring
      _ ≤ (α R*X^p)/(16*(12800:ℝ)^p) := div_le_div_of_nonneg_right g (by positivity)
      _ = α R*(X^p/(12800:ℝ)^p)/16 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hw (by norm_num)
  have hm₂ : k₂*X^(p/2) ≤ B*Real.sqrt ((r/64)^p)/2 := by
    have h := Real.sqrt_le_sqrt hd
    have hleft : Real.sqrt ((X/12800)^p) = X^(p/2)/(12800:ℝ)^(p/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ X/12800)]
      rw [show p * (1/2:ℝ)=p/2 by ring]
      exact Real.div_rpow hX.le (by norm_num) _
    rw [hleft] at h
    unfold k₂
    calc
      _ = B*(X^(p/2)/(12800:ℝ)^(p/2))/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hB.le) (by norm_num)
  have he₁ : Real.exp (-α R*((r/64)^p)/16) ≤ Real.exp (-k₁*X^(p-1)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he₂ : Real.exp (-B*Real.sqrt ((r/64)^p)/2) ≤ Real.exp (-k₂*X^(p/2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hX1 : 1 ≤ X := by unfold X; exact_mod_cast (by omega : 1≤R)
  change 2*(X+1)*(Real.exp (-α R*((r/64)^p)/16)+Real.exp (-B*Real.sqrt ((r/64)^p)/2)) ≤ _
  calc
    _ ≤ 2*(X+1)*(Real.exp (-k₁*X^(p-1))+Real.exp (-k₂*X^(p/2))) :=
      mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) (by positivity)
    _ ≤ 4*X*(Real.exp (-k₁*X^(p-1))+Real.exp (-k₂*X^(p/2))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end
end U1.OpenFace
