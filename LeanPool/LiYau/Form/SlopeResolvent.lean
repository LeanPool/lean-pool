/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.AverageSlope
public import LeanPool.LiYau.Form.HeatApprox

/-! # Integrated sublinearity at the initial endpoint for generator-domain data -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
variable {φ : ℝ → ℝ}

omit [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] [SigmaFinite μ] in
theorem lift_window_eq (l : D.HasOperator u (-v)) (hs : 0 < s) (j : s ≤ t) :
    h.heatLift u s = h.heatLift u t + (-1:ℝ) • (∫ r in s..t, h.heatLift v r) := by
  apply h.injective
  rw [map_add,map_smul,h.j_heatLift _ hs,h.j_heatLift _ (hs.trans_le j),
    h.lift_integral v hs j,neg_one_smul]
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((h.heat_continuous v).intervalIntegrable 0 s) ((h.heat_continuous v).intervalIntegrable s t)
  have p := h.heat_integral l hs.le
  have q := h.heat_integral l (hs.le.trans j)
  rw [neg_neg] at p q
  rw [p,q] at e
  rw [sub_add_eq_add_sub,sub_left_inj] at e
  rw [← e,add_neg_cancel_right]

theorem slope_window (l : D.HasOperator u (-v)) (hs : 0 < s) (j : s < t)
    (b : ∀ r ∈ Ioc 0 t, ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift v r) x) ≤ φ r)
    (i : IntervalIntegrable φ volume 0 t) :
    ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift u s) x) ≤
      √(h.formGamma d (h.heatLift u t) x) + ∫ r in s..t, φ r := by
  let w := ∫ r in s..t, h.heatLift v r
  have k := h.slope_integral d j (h.lift_window v hs j.le).intervalIntegrable
    (i.mono_set (by
      rw [uIcc_of_le j.le, uIcc_of_le (hs.trans j).le]
      exact Icc_subset_Icc_left hs.le))
    (fun r hr => b r ⟨hs.trans hr.1,hr.2⟩)
  rw [h.lift_window_eq l hs j.le]
  filter_upwards [h.formGamma_add d (h.heatLift u t) ((-1:ℝ) • w),
    h.formGamma_smul d w (-1),k] with x hx he hi
  rw [he,neg_sq,one_pow,one_mul] at hx
  exact hx.trans (add_le_add le_rfl hi)

theorem slope_resolvent (l : D.HasOperator (D.j a) (-v)) (ht : 0 < t)
    (b : ∀ r ∈ Ioc 0 t, ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift v r) x) ≤ φ r)
    (i : IntervalIntegrable φ volume 0 t) :
    ∀ᵐ x ∂μ, √(h.formGamma d a x) ≤
      √(h.formGamma d (h.heatLift (D.j a) t) x) + ∫ r in (0:ℝ)..t, φ r := by
  let s (n : ℕ) := 1/((n:ℝ)+1)
  have p (n) : 0 < s n := by unfold s; positivity
  have q : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk,hx⟩ := h.formGamma_subseq d (h.heatLift_limit a p q)
  have c := intervalIntegral.continuousOn_primitive_interval
    (f := φ) (μ := volume) (a := 0) (b := t) (by
      rw [uIcc_of_le ht.le,integrableOn_Icc_iff_integrableOn_Ioc]; exact i.1)
  rw [uIcc_of_le ht.le] at c
  have z : Tendsto (fun n => ∫ r in (0:ℝ)..s n, φ r) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (c (0:ℝ) ⟨le_rfl,ht.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨q,(q.eventually (gt_mem_nhds ht)).mono
        fun n hn => ⟨(p n).le,(show s n < t from hn).le⟩⟩)
  have y (n) : ∀ᵐ x ∂μ, s n < t → √(h.formGamma d (h.heatLift (D.j a) (s n)) x) ≤
      √(h.formGamma d (h.heatLift (D.j a) t) x) +
        (∫ r in (0 : ℝ)..t, φ r) - ∫ r in (0 : ℝ)..s n, φ r := by
    by_cases hn : s n < t
    · have r := intervalIntegral.integral_add_adjacent_intervals
        (i.mono_set (by
          rw [uIcc_of_le (p n).le, uIcc_of_le ht.le]
          exact Icc_subset_Icc_right hn.le))
        (i.mono_set (by rw [uIcc_of_le hn.le,uIcc_of_le ht.le]; exact Icc_subset_Icc_left (p n).le))
      filter_upwards [h.slope_window d l (p n) hn b i] with x he _
      rw [← r,add_sub_assoc,add_sub_cancel_left]
      exact he
    exact Eventually.of_forall fun _ h' => (hn h').elim
  filter_upwards [hx,ae_all_iff.mpr y] with x he hy
  have m := (z.comp hk.tendsto_atTop).const_sub
    (√(h.formGamma d (h.heatLift (D.j a) t) x) + ∫ r in (0:ℝ)..t, φ r)
  rw [sub_zero] at m
  exact le_of_tendsto_of_tendsto he.sqrt m
    (((q.comp hk.tendsto_atTop).eventually (gt_mem_nhds ht)).mono fun n hn => hy (k n) hn)

namespace Kernel
variable {h} {p : ℝ → X → X → ℝ} (K : h.Kernel p) (d : h.EnergyDominant)
include K

theorem semigroup_int (e : ⇑u =ᵐ[μ] f) (j : ⇑v =ᵐ[μ] g) (l : D.HasOperator u (-v))
    (ht : 0 < t)
    (b : ∀ r ∈ Ioc 0 t, ∀ᵐ x ∂μ, √(h.localGamma d (fun x => ∫ y, p r x y * g y ∂μ) x) ≤ φ r)
    (i : IntervalIntegrable φ volume 0 t) :
    ∀ᵐ x ∂μ, √(h.localGamma d (fun x => (∫ y, p t x y * f y ∂μ) -
      ∫ r in (0:ℝ)..t, ∫ y, p r x y * g y ∂μ) x) ≤
      √(h.localGamma d (fun x => ∫ y, p t x y * f y ∂μ) x) + ∫ r in (0:ℝ)..t, φ r := by
  have m := K.time_ftc e j l ht
  obtain ⟨a,rfl,k⟩ := l
  have z (r) (hr : r ∈ Ioc 0 t) : ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift v r) x) ≤ φ r := by
    filter_upwards [h.localGamma_global d (K.lift_version j hr.1),b r hr] with x hx hy
    rwa [← hx]
  filter_upwards [h.localGamma_global d (e.trans m),h.localGamma_global d (K.lift_version e ht),
    h.slope_resolvent d (a := a) ⟨a,rfl,k⟩ ht z i] with x hx hy hz
  rwa [hx,hy]

end Kernel
end
end LiYau.FormData.IsDirichlet
