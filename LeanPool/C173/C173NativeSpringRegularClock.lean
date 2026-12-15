/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualFubiniMoments
public import LeanPool.C173.C173NativeSpringOneSlotWick
public import LeanPool.C173.C173NativeSpringF6F7Interface
import all LeanPool.C173.C173NativeProfileE1ActionIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # C173 Native Spring Regular Clock -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call40 C173.Call47

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Annihilation of an original single-date power includes absolute
integrability. The zero-dimensional time measure below just reuses
the verified joint moment bound; the observed experiment is unchanged. -/
theorem actual_original_bridge_single_power_zero
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r s : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) (n : ℕ) :
    let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    Integrable (fun w => W w * Y s w ^ n) P ∧ (∫ w, W w * Y s w ^ n ∂P) = 0 := by
  refine ⟨?_, actual_original_harmonic_bridge_one_slot G h16 hα hκ hT path hind hH a b c p q r s
    hab hbc hsep hpq hqr n⟩
  let ν : Measure Unit := Measure.dirac ()
  have hν : ν ≠ 0 := Measure.dirac_ne_zero
  have hProd := actual_bright_bridge_joint_monomial_integrable G h16 hα hκ hT path hind hH
    a b c p q r (ν := ν) (fun _ => s) (fun _ => s) measurable_const measurable_const n 0
  simp only [pow_zero, mul_one] at hProd
  exact hProd.of_comp_fst hν

/-- Annihilation and absolute integrability of the literal native
one-clock bulk moments in E1/E2, on their original unnormalized time
measure (the simultaneous bridge covariance criterion is pointwise). -/
theorem actual_original_bridge_readout_power_zero
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) (n : ℕ) :
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    Integrable (fun w => W w * nativeProfileReadoutPower (Y w) n) P ∧
      (∫ w, W w * nativeProfileReadoutPower (Y w) n ∂P) = 0 := by
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let ν := vertexTimeMeasure H .trace
  let _ : IsFiniteMeasure ν := C173.Call44.vertex_time_finite H .trace
  let F (z : Ω × Horizon (H : ℝ)) := W z.1 * Y z.1 z.2 ^ n
  have hProd := actual_bright_bridge_joint_monomial_integrable G h16 hα hκ hT path hind hH
    a b c p q r (ν := ν) id id measurable_id measurable_id n 0
  simp only [pow_zero, mul_one, id_eq] at hProd
  have hI : Integrable F (P.prod ν) := hProd
  have hf (w : Ω) : W w * nativeProfileReadoutPower (Y w) n = ∫ t, F (w, t) ∂ν :=
    (integral_const_mul (W w) (fun t : Horizon (H : ℝ) => Y w t ^ n)).symm
  have hG : Integrable (fun w => ∫ t, F (w, t) ∂ν) P := hI.integral_prod_left
  refine ⟨hG.congr (Filter.Eventually.of_forall fun w => (hf w).symm), ?_⟩
  change (∫ w, W w * nativeProfileReadoutPower (Y w) n ∂P) = 0
  calc
    _ = ∫ w, ∫ t, F (w, t) ∂ν ∂P := integral_congr_ae (Filter.Eventually.of_forall hf)
    _ = ∫ t, ∫ w, F (w, t) ∂P ∂ν := integral_integral_swap hI
    _ = 0 := by
      have hz (t : Horizon (H : ℝ)) : (∫ w, F (w, t) ∂P) = 0 :=
        actual_original_harmonic_bridge_one_slot G h16 hα hκ hT path hind hH a b c p q r t
          hab hbc hsep hpq hqr n
      simp only [hz, integral_zero]

end C173.SpringBridge
