/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkSupport
public import LeanPool.C173.C173PhysicalActionVariables
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # C173 Native Spring Translated Action -/

public section
noncomputable section
open Matrix MeasureTheory Set
open scoped NNReal BigOperators

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

/-- On the original dark-path support, the complete physical A action
on x=z+brightLift(y) consists of endpoint, force, and trace polynomials
with at most two bright powers in its dark-dependent parts.
Both deterministic quartic pieces are retained here. -/
theorem native_spring_translated_physical_action {H : ℝ≥0}
    (G : PairGraph) (α κ : ℝ) {T : ℝ} (hT : 0 < T)
    (z : StatePath Site H) (y : Call34.BrightPath H)
    (hz : ∀ v : Horizon (H : ℝ), (∑ i : Site, z v i) = 0) :
    let K := pairStiffness G α κ
    let Z := extendPath H.coe_nonneg z
    let m (t : ℝ) := y (projIcc 0 (H : ℝ) H.coe_nonneg t)/16
    let Q (n : ℕ) (t : ℝ) := ∑ i : Site, (Z t i) ^ n
    let Q₂ (t : ℝ) := ∑ i : Site, Z t i * ((K *ᵥ Z t) i + α * Z t i)
    let Q₃ (t : ℝ) := ∑ i : Site, (3 * (Z t i) ^ 2 * (K *ᵥ Z t) i + α * (Z t i) ^ 3)
    let Q₄ (t : ℝ) := ∑ i : Site, (Z t i) ^ 3 * (K *ᵥ Z t) i
    let endpoint (t : ℝ) := 16 * m t ^ 4 + 6 * m t ^ 2 * Q 2 t + 4 * m t * Q 3 t + Q 4 t
    8 * T * physicalActionA K T H (extendPath H.coe_nonneg (z + Call34.brightLift y)) =
      endpoint 0 + endpoint H+
      4 * (∫ t in 0..(H : ℝ), (16 * α * m t ^ 4 + 3 * m t ^ 2 * Q₂ t + m t * Q₃ t + Q₄ t))-
      12 * T * (∫ t in 0..(H : ℝ), (16 * m t ^ 2 + Q 2 t)) := by
  let K := pairStiffness G α κ
  let Z := extendPath H.coe_nonneg z
  let X := extendPath H.coe_nonneg (z + Call34.brightLift y : StatePath Site H)
  let m (t : ℝ) := y (projIcc 0 (H : ℝ) H.coe_nonneg t)/16
  let Q (n : ℕ) (t : ℝ) := ∑ i : Site, (Z t i) ^ n
  let Q₂ (t : ℝ) := ∑ i : Site, Z t i * ((K *ᵥ Z t) i + α * Z t i)
  let Q₃ (t : ℝ) := ∑ i : Site, (3 * (Z t i) ^ 2 * (K *ᵥ Z t) i + α * (Z t i) ^ 3)
  let Q₄ (t : ℝ) := ∑ i : Site, (Z t i) ^ 3 * (K *ᵥ Z t) i
  let endpoint (t : ℝ) := 16 * m t ^ 4 + 6 * m t ^ 2 * Q 2 t + 4 * m t * Q 3 t + Q 4 t
  have hX (t : ℝ) (i : Site) : X t i = Z t i + m t := rfl
  have hZ (t : ℝ) : (∑ i : Site, Z t i) = 0 := hz (projIcc 0 (H : ℝ) H.coe_nonneg t)
  have hEnd (t : ℝ) : (∑ i : Site, (X t i) ^ 4) = endpoint t := by
    simp_rw [hX]
    exact native_spring_endpoint_bright_translation (m t) (Z t) (hZ t)
  have hTrace (t : ℝ) : (∑ i : Site, (X t i) ^ 2) = 16 * m t ^ 2 + Q 2 t := by
    have hs (i : Site) : (X t i) ^ 2 = m t ^ 2 + 2 * m t * Z t i + (Z t i) ^ 2 := by rw [hX]; ring
    simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hZ, mul_zero, add_zero, Q]
  have hForce (t : ℝ) :
      (∑ i : Site, (X t i) ^ 3 * quarticForce K 0 0 (X t) i) =
        16 * α * m t ^ 4 + 3 * m t ^ 2 * Q₂ t + m t * Q₃ t + Q₄ t := by
    have he (i : Site) : quarticForce K 0 0 (X t) i = (K *ᵥ X t) i := by
      simp [quarticForce, mulVec, dotProduct]
    simp only [he]
    rw [show X t = fun i => Z t i + m t from funext (hX t)]
    exact native_spring_force_bright_translation G α κ (m t) (Z t) (hZ t)
  have hXC : Continuous X := (z + Call34.brightLift y).continuous.comp continuous_projIcc
  let F (i : Site) (t : ℝ) := (X t i) ^ 3 * quarticForce K 0 0 (X t) i
  let B (i : Site) (t : ℝ) := (X t i) ^ 2
  have fC (i : Site) : Continuous (F i) :=
    (((continuous_apply i).comp hXC).pow 3).mul
      ((continuous_apply i).comp ((continuous_quarticForce K 0 0).comp hXC))
  have bC (i : Site) : Continuous (B i) := ((continuous_apply i).comp hXC).pow 2
  have eF : (∑ i : Site, ∫ t in 0..(H : ℝ), F i t) =
      ∫ t in 0..(H : ℝ), ∑ i : Site, F i t :=
    (intervalIntegral.integral_finsetSum (fun i _ => (fC i).intervalIntegrable _ _)).symm
  have eB : (∑ i : Site, ∫ t in 0..(H : ℝ), B i t) =
      ∫ t in 0..(H : ℝ), ∑ i : Site, B i t :=
    (intervalIntegral.integral_finsetSum (fun i _ => (bC i).intervalIntegrable _ _)).symm
  change 8 * T * physicalActionA K T H X =
      endpoint 0 + endpoint H+
      4 * (∫ t in 0..(H : ℝ), (16 * α * m t ^ 4 + 3 * m t ^ 2 * Q₂ t + m t * Q₃ t + Q₄ t))-
      12 * T * (∫ t in 0..(H : ℝ), (16 * m t ^ 2 + Q 2 t))
  unfold physicalActionA
  rw [mul_div_cancel₀ _ (by positivity : (8 : ℝ) * T ≠ 0)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i : Site, (X 0 i) ^ 4) + (∑ i : Site, (X H i) ^ 4)+
      4 * (∑ i : Site, ∫ t in 0..(H : ℝ), F i t)-
      12 * T * (∑ i : Site, ∫ t in 0..(H : ℝ), B i t) = _
  rw [hEnd, hEnd, eF, eB]
  simp only [F, B, hForce, hTrace]

end C173.SpringBridge
