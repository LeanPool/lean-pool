/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringClockTermReadback
public import LeanPool.C173.C173NativeSpringTrapSplit
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Trap Dark Clock Table -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Set
open scoped NNReal BigOperators
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call47

/-- Exact three bright-degree-zero clock terms of the actual dark trap
action. The physical graph field is not supplied or replaced. -/
def nativeSpringTrapDarkClockTerms (T : ℝ) : List NativeSpringClockTerm :=
  [⟨.endpointZero, 0, [0, 0], -(1/(4 * T))⟩,
   ⟨.endpointHorizon, 0, [0, 0], -(1/(4 * T))⟩,
   ⟨.force, 0, [0, 1], -(1/(2 * T))⟩]

theorem native_spring_trap_dark_clock_terms_degree_zero (T : ℝ)
    (v : NativeSpringClockTerm) (h : v ∈ nativeSpringTrapDarkClockTerms T) :
    v.brightDegree = 0 := by
  change v ∈ ([⟨.endpointZero, 0, [0, 0], -(1/(4 * T))⟩,
    ⟨.endpointHorizon, 0, [0, 0], -(1/(4 * T))⟩, ⟨.force, 0, [0, 1], -(1/(2 * T))⟩]
      : List NativeSpringClockTerm) at h
  rcases List.mem_cons.mp h with e|h
  · subst v
    rfl
  rcases List.mem_cons.mp h with e|h
  · subst v
    rfl
  have e := List.mem_singleton.mp h
  subst v
  rfl

/-- The actual dark part of the original signed trap slope is the
same physical dark vertex clocks, plus the printed constant. The
apparent y argument on the right is harmless: all exponents are zero. -/
theorem native_spring_actual_trap_dark_clock_table {H : ℝ≥0}
    (G : PairGraph) (α k T : ℝ) (y : Call34.BrightPath H) (z : StatePath Site H) :
    nativeProfileTrapAction (pairStiffness G α k) T z =
      16 * (H : ℝ)/2 + ((nativeSpringTrapDarkClockTerms T).map
        (fun v => nativeSpringClockTermValue G α k y v z)).sum := by
  let K := pairStiffness G α k
  let Z := extendPath H.coe_nonneg z
  let R (t : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg t
  let s₀ : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
  let sH : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have r₀ : R 0 = s₀ := projIcc_of_mem H.coe_nonneg s₀.property
  have rH : R (H : ℝ) = sH := projIcc_of_mem H.coe_nonneg sH.property
  have a (s : Horizon (H : ℝ)) :
      (∑ i : Site, nativeSpringDarkFlagWord G α k i [0, 0] s z) =
          ∑ i : Site, (z s i) ^ 2 := by
    have e := (native_spring_dark_action_shapes_as_actual_words G α k s z).1 2
    have ep : nativeSpringExtendedDarkPower z 2 s = ∑ i : Site, (z s i) ^ 2 := by
      simp only [nativeSpringExtendedDarkPower, extendPath, projIcc_of_mem H.coe_nonneg s.property]
    exact e.symm.trans ep
  have b (s : Horizon (H : ℝ)) :
      (∑ i : Site, nativeSpringDarkFlagWord G α k i [0, 1] s z) =
          ∑ i : Site, z s i * (K *ᵥ z s) i := by
    let w (l : List (Fin 2)) := ∑ i : Site, nativeSpringDarkFlagWord G α k i l s z
    have e := (native_spring_dark_action_shapes_as_actual_words G α k s z).2.1
    have h₁ : nativeSpringExtendedH G α k z s = w [0, 1] + α * w [0, 0] := by
      simpa only [w, Finset.sum_add_distrib, ← Finset.mul_sum] using e
    have h₂ : nativeSpringExtendedH G α k z s =
        (∑ i : Site, z s i * (K *ᵥ z s) i) + α * (∑ i : Site, (z s i) ^ 2) := by
      have hd (i : Site) :
          z s i * ((K *ᵥ z s) i + α * z s i) =
          z s i * (K *ᵥ z s) i + α * (z s i) ^ 2 := by ring
      change (∑ i : Site, Z s i * ((K *ᵥ Z s) i + α * Z s i)) = _
      have zs : Z s = z s := by
        simp only [Z, extendPath, projIcc_of_mem H.coe_nonneg s.property]
      rw [zs]
      simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum]
    change w [0, 1] = _
    have h₃ : w [0, 0] = ∑ i : Site, (z s i) ^ 2 := a s
    rw [h₃] at h₁
    exact add_right_cancel (h₁.symm.trans h₂)
  have e₀ :
      nativeSpringClockTermValue G α k y ⟨.endpointZero, 0, [0, 0], -(1/(4 * T))⟩ z =
        -(1/(4 * T)) * (∑ i : Site, (Z 0 i) ^ 2) := by
    rw [native_spring_clock_term_value_site_sum, native_spring_actual_vertex_clock_by_kind]
    change -(1/(4 * T)) * ((y s₀/16) ^ 0*
      ∑ i : Site, nativeSpringDarkFlagWord G α k i [0, 0] s₀ z) = _
    rw [pow_zero, one_mul, a]
    change -(1/(4 * T)) * (∑ i : Site, (z s₀ i) ^ 2) = -(1/(4 * T)) * (∑ i : Site, (z (R 0) i) ^ 2)
    rw [r₀]
  have eH :
      nativeSpringClockTermValue G α k y ⟨.endpointHorizon, 0, [0, 0], -(1/(4 * T))⟩ z =
        -(1/(4 * T)) * (∑ i : Site, (Z H i) ^ 2) := by
    rw [native_spring_clock_term_value_site_sum, native_spring_actual_vertex_clock_by_kind]
    change -(1/(4 * T)) * ((y sH/16) ^ 0*
      ∑ i : Site, nativeSpringDarkFlagWord G α k i [0, 0] sH z) = _
    rw [pow_zero, one_mul, a]
    change -(1/(4 * T)) * (∑ i : Site, (z sH i) ^ 2) = -(1/(4 * T)) * (∑ i : Site, (z (R H) i) ^ 2)
    rw [rH]
  have eF :
      nativeSpringClockTermValue G α k y ⟨.force, 0, [0, 1], -(1/(2 * T))⟩ z =
        -(1/(2 * T)) * (∫ t in 0..(H : ℝ), ∑ i : Site, Z t i * (K *ᵥ Z t) i) := by
    rw [native_spring_clock_term_value_site_sum, native_spring_actual_vertex_clock_by_kind]
    change -(1/(2 * T)) * (∫ t in 0..(H : ℝ), (y (R t)/16) ^ 0*
      ∑ i : Site, nativeSpringDarkFlagWord G α k i [0, 1] (R t) z) = _
    simp only [pow_zero, one_mul, b]
    rfl
  unfold nativeProfileTrapAction nativeSpringTrapDarkClockTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e₀, eH, eF]
  change -((∑ i : Site, (Z 0 i) ^ 2) + (∑ i : Site, (Z H i) ^ 2))/(4 * T)+
    16 * (H : ℝ)/2-(∫ t in 0..(H : ℝ), ∑ i : Site, Z t i * (K *ᵥ Z t) i)/(2 * T) = _
  ring

end C173.SpringBridge
