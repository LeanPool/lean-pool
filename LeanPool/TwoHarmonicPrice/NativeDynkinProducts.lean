/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeIntegratedMartingale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Extract the bracket from the linear and quadratic Dynkin identities on a lift. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- The primitive at a real endpoint of a process extended by its value at zero. -/
def prim (a : Proc Ω) (ω : Ω) (s : ℝ) :=
  ∫ u in (0 : ℝ)..s, a u.toNNReal ω

theorem prim_deriv {a : Proc Ω} {ω : Ω} (h : Continuous (fun t => a t ω)) (s : ℝ) :
    HasDerivAt (prim a ω) (a s.toNNReal ω) s := by
  have c : Continuous (fun u : ℝ => a u.toNNReal ω) := h.comp continuous_real_toNNReal
  exact
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem area_cont {a : Proc Ω} {ω : Ω} (h : Continuous (fun t => a t ω)) :
    Continuous (fun t => area a t ω) :=
  (continuous_iff_continuousAt.mpr (fun s => (prim_deriv h s).continuousAt)).comp
    NNReal.continuous_coe

theorem area_parts {b c : Proc Ω} {ω : Ω} (hb : Continuous (fun t => b t ω))
    (hc : Continuous (fun t => c t ω)) (t : ℝ≥0) :
    area (b * area c + c * area b) t ω = area b t ω * area c t ω := by
  let f := fun s => prim b ω s * prim c ω s
  let g := fun s : ℝ => b s.toNNReal ω * prim c ω s + prim b ω s * c s.toNNReal ω
  have der (s : ℝ) : HasDerivAt f (g s) s := (prim_deriv hb s).mul (prim_deriv hc s)
  have cb : Continuous (prim b ω) :=
    continuous_iff_continuousAt.mpr fun s => (prim_deriv hb s).continuousAt
  have cc : Continuous (prim c ω) :=
    continuous_iff_continuousAt.mpr fun s => (prim_deriv hc s).continuousAt
  have cg : Continuous g :=
    ((hb.comp continuous_real_toNNReal).mul cc).add
      (cb.mul (hc.comp continuous_real_toNNReal))
  refine Eq.trans (b := ∫ s in (0 : ℝ)..(t : ℝ), g s) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [g, Pi.add_apply, Pi.mul_apply, area, prim, Real.coe_toNNReal _ hs.1]
    ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s)
        (cg.intervalIntegrable _ _)]
    simp [f, prim, area]

/-- Forms the generator of a coordinate product from its two drifts and twice the cross
mobility. -/
def genProd (U V b c a : Proc Ω) : Proc Ω := fun t ω =>
  b t ω * V t ω + c t ω * U t ω + 2 * a t ω

theorem area_genProd {U V b c a : Proc Ω} {ω : Ω} (hu : Continuous (fun t => U t ω))
    (hv : Continuous (fun t => V t ω)) (hb : Continuous (fun t => b t ω))
    (hc : Continuous (fun t => c t ω)) (ha : Continuous (fun t => a t ω)) (t : ℝ≥0) :
    area (genProd U V b c a) t ω =
      area (b * (V - area c)) t ω + area (c * (U - area b)) t ω + area b t ω * area c t ω +
        2 * area a t ω := by
  have h₁ : Continuous (fun s : ℝ => (b * (V - area c)) s.toNNReal ω) :=
    (hb.mul (hv.sub (area_cont hc))).comp continuous_real_toNNReal
  have h₂ : Continuous (fun s : ℝ => (c * (U - area b)) s.toNNReal ω) :=
    (hc.mul (hu.sub (area_cont hb))).comp continuous_real_toNNReal
  have h₃ : Continuous (fun s : ℝ => (b * area c + c * area b) s.toNNReal ω) :=
    ((hb.mul (area_cont hc)).add (hc.mul (area_cont hb))).comp continuous_real_toNNReal
  have h₄ : Continuous (fun s : ℝ => 2 * a s.toNNReal ω) :=
    continuous_const.mul (ha.comp continuous_real_toNNReal)
  have h₅ :
    Continuous
      (fun s : ℝ => (b * (V - area c)) s.toNNReal ω + (c * (U - area b)) s.toNNReal ω) :=
    h₁.add h₂
  have h₆ :
    Continuous
      (fun s : ℝ =>
        (b * (V - area c)) s.toNNReal ω + (c * (U - area b)) s.toNNReal ω +
          (b * area c + c * area b) s.toNNReal ω) :=
    h₅.add h₃
  rw [← area_parts hb hc]
  simp only [area] at h₁ h₂ h₃ ⊢
  rw [← intervalIntegral.integral_const_mul, ←
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _), ←
    intervalIntegral.integral_add (h₅.intervalIntegrable _ _) (h₃.intervalIntegrable _ _), ←
    intervalIntegral.integral_add (h₆.intervalIntegrable _ _) (h₄.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [genProd, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

theorem drift_bracket {U V b c a : Proc Ω} (hu : ∀ ω, Continuous (fun t => U t ω))
    (hv : ∀ ω, Continuous (fun t => V t ω)) (hb : ∀ ω, Continuous (fun t => b t ω))
    (hc : ∀ ω, Continuous (fun t => c t ω)) (ha : ∀ ω, Continuous (fun t => a t ω))
    (bm : ∀ t, StronglyMeasurable[F t] (b t)) (cm : ∀ t, StronglyMeasurable[F t] (c t))
    {K : ℝ} (hk : 0 ≤ K) (bb : ∀ t ω, ‖b t ω‖ ≤ K) (cb : ∀ t ω, ‖c t ω‖ ≤ K)
    (m : Martingale (U - area b) F P) (n : Martingale (V - area c) F P)
    (p : Cross F P U V (area (genProd U V b c a))) :
    Cross F P (U - area b) (V - area c) (fun t ω => 2 * area a t ω) := by
  have l := drift_correction n (fun ω => (hv ω).sub (area_cont (hc ω))) bm hb hk bb
  have r := drift_correction m (fun ω => (hu ω).sub (area_cont (hb ω))) cm hc hk cb
  unfold Cross
  convert (Martingale.sub p l).sub r using 1
  funext t ω
  simp only [Pi.sub_apply]
  rw [show area (genProd U V b c a) t ω = _ from
      area_genProd (hu ω) (hv ω) (hb ω) (hc ω) (ha ω) t]
  ring

end Bridge
end C201.AppendixB.Path
