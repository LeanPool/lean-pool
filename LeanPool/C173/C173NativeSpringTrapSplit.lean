/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringTranslatedAction
public import LeanPool.C173.C173NativeProfileE2ScoreSeat
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Trap Split -/

public section
noncomputable section
open Matrix MeasureTheory Set
open scoped NNReal BigOperators

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43 C173.Call47
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

/-- No bright–dark mixed term is present in the exact quadratic form
of the original 16-site harmonic stiffness. -/
theorem native_spring_pair_energy_split
    (G : PairGraph) (α κ m : ℝ) (z : Site → ℝ) (hz : (∑ i : Site, z i) = 0) :
    let K := pairStiffness G α κ
    let x := fun i => z i + m
    (∑ i : Site, x i * (K *ᵥ x) i) = (∑ i : Site, z i * (K *ᵥ z) i) + 16 * α * m ^ 2 := by
  let K := pairStiffness G α κ
  let x := fun i : Site => z i + m
  let D := K *ᵥ z
  have sym (i j : Site) : K i j = K j i := by
    have hd : Call38.diag i j = Call38.diag j i := by
      by_cases h : i=j
      · simp [h]
      · simp [Call38.diag, h, Ne.symm h]
    simp only [K, pairStiffness, hd, (adjacency_relations G).1 i j]
  have hCols (j : Site) : (∑ i : Site, K i j) = α :=
    (Finset.sum_congr rfl (fun i _ => sym i j)).trans (real_stiffness_rows G α κ j)
  have hD : (∑ i : Site, D i) = 0 := by
    change (∑ i : Site, ∑ j : Site, K i j * z j) = 0
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hCols, ← Finset.mul_sum, hz, mul_zero]
  have hX (i : Site) : (K *ᵥ x) i = D i + α * m := by
    change (∑ j : Site, K i j * (z j + m)) = (∑ j : Site, K i j * z j) + α * m
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [real_stiffness_rows G α κ i]
  have he (i : Site) : x i * (K *ᵥ x) i = z i * D i + m * D i + (α * m) * z i + α * m ^ 2 := by
    rw [hX]
    dsimp only [x]
    ring
  change (∑ i : Site, x i * (K *ᵥ x) i) = (∑ i : Site, z i * D i) + 16 * α * m ^ 2
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hD, hz, mul_zero, add_zero]
  ring

/-- Exact B5 trap slope on a translated original dark path:
only the literal bright quadratic path enters its difference from the
dark slope. Therefore in a centered dark covariance, the trap insertion
itself brings no observed slot. -/
theorem native_spring_trap_slope_split {H : ℝ≥0}
    (G : PairGraph) (α κ T : ℝ)
    (z : StatePath Site H) (y : Call34.BrightPath H)
    (hz : ∀ v : Horizon (H : ℝ), (∑ i : Site, z v i) = 0) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let m (t : ℝ) := y (projIcc 0 (H : ℝ) H.coe_nonneg t)/16
    nativeGraphActionSlope Γ H.coe_nonneg (z + Call34.brightLift y) K T (α, κ, 0) (1, 0, 0) =
      nativeProfileTrapAction K T z-
        (16 * m 0 ^ 2 + 16 * m H ^ 2)/(4 * T)-
        (∫ t in 0..(H : ℝ), (16 * α * m t ^ 2))/(2 * T) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let X := extendPath H.coe_nonneg (z + Call34.brightLift y : StatePath Site H)
  let Z := extendPath H.coe_nonneg z
  let m (t : ℝ) := y (projIcc 0 (H : ℝ) H.coe_nonneg t)/16
  have hX (t : ℝ) (i : Site) : X t i = Z t i + m t := rfl
  have hZ (t : ℝ) : (∑ i : Site, Z t i) = 0 := hz (projIcc 0 (H : ℝ) H.coe_nonneg t)
  have hTrace (t : ℝ) : (∑ i : Site, (X t i) ^ 2) = (∑ i : Site, (Z t i) ^ 2) + 16 * m t ^ 2 := by
    have e (i : Site) : (X t i) ^ 2 = (Z t i) ^ 2 + 2 * m t * Z t i + m t ^ 2 := by rw [hX]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hZ, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, nsmul_eq_mul]
  have eK : pairStiffness G α κ = K := pairStiffness_eq_harmonicGraphMatrix G α κ
  have hEnergy (t : ℝ) :
      (∑ i : Site, X t i * (K *ᵥ X t) i) = (∑ i : Site, Z t i * (K *ᵥ Z t) i) + 16 * α * m
        t ^ 2 := by
    have e := native_spring_pair_energy_split G α κ (m t) (Z t) (hZ t)
    change _ = (∑ i : Site, Z t i * ((pairStiffness G α κ) *ᵥ Z t) i) + 16 * α * m t ^ 2 at e
    rw [show X t = fun i => Z t i + m t from funext (hX t)]
    simpa only [eK] using e
  have hZC : Continuous Z := z.continuous.comp continuous_projIcc
  have hm : Continuous m := (y.continuous.comp continuous_projIcc).div_const 16
  let b (t : ℝ) := ∑ i : Site, Z t i * (K *ᵥ Z t) i
  let c (t : ℝ) := 16 * α * m t ^ 2
  have hb : Continuous b := by
    unfold b mulVec dotProduct
    exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp hZC).mul
      (continuous_finsetSum _ (fun j _ => continuous_const.mul ((continuous_apply j).comp hZC))))
  have hc : Continuous c := (hm.pow 2).const_mul _
  have I : (∫ t in 0..(H : ℝ), (b t + c t)) =
      (∫ t in 0..(H : ℝ), b t)+∫ t in 0..(H : ℝ), c t :=
    intervalIntegral.integral_add (hb.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  change nativeGraphActionSlope Γ H.coe_nonneg (z + Call34.brightLift y) K T (α, κ, 0) (1, 0, 0) = _
  rw [show nativeGraphActionSlope Γ H.coe_nonneg (z + Call34.brightLift y) K T (α, κ, 0) (1, 0, 0) =
      nativeProfileTrapAction K T (z + Call34.brightLift y) from
    nativeProfile_trap_slope_eq_action G α κ T (z + Call34.brightLift y)]
  unfold nativeProfileTrapAction
  change -((∑ i : Site, (X 0 i) ^ 2) + (∑ i : Site, (X H i) ^ 2))/(4 * T) + 16 * (H : ℝ)/2-
    (∫ t in 0..(H : ℝ), ∑ i : Site, X t i * (K *ᵥ X t) i)/(2 * T) = _
  simp only [hTrace, hEnergy]
  change _-(∫ t in 0..(H : ℝ), (b t + c t))/(2 * T) = _
  rw [I]
  dsimp only [b, c, Z, m]
  ring

end C173.SpringBridge
