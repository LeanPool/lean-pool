/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import LeanPool.LiYau.Interval.Mixed

/-! # Maximum tests for the time window and the reflecting interval -/

@[expose] public section

open Set Filter Topology Metric

namespace LiYau.Interval

lemma time_max {f : ℝ → ℝ} {a b t d : ℝ} (ha : a < t) (hb : t ≤ b)
    (hd : HasDerivAt f d t) (hm : ∀ s ∈ Icc a b, f s ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ico_mem_nhdsLT ha] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs.1,hs.2.le.trans hb⟩))
    (sub_nonpos.mpr hs.2.le)

lemma second_max {f g : ℝ → ℝ} {x d : ℝ} (hm : IsLocalMax f x)
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) (hg : HasDerivAt g d x) :
    g x = 0 ∧ d ≤ 0 := by
  have he : deriv f =ᶠ[𝓝 x] g := hf.mono fun _ h => h.deriv
  refine ⟨hm.hasDerivAt_eq_zero hf.self_of_nhds,?_⟩
  by_contra! h
  have hd : deriv (deriv f) x = d := he.deriv_eq.trans hg.deriv
  have hmin := isLocalMin_of_deriv_deriv_pos (hd.symm ▸ h : deriv (deriv f) x > 0)
    hm.deriv_eq_zero hf.self_of_nhds.continuousAt
  have hc : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm,hmin] with y hy hy'
    exact le_antisymm hy hy'
  rw [hc.deriv.deriv_eq] at hd
  rw [deriv_const', deriv_const] at hd
  exact h.ne hd

variable {V : Set X} {x : X} {f g : X → ℝ}

lemma at_interior (h : (x : ℝ) ∈ Ioo (0 : ℝ) 1) {d : ℝ} (hd : Dx f d x) :
    HasDerivAt (extI f) d x :=
  HasDerivWithinAt.hasDerivAt hd (Icc_mem_nhds h.1 h.2)

lemma space_max {d : ℝ} (ho : IsOpen V) (hx : x ∈ V)
    (hm : ∀ y ∈ V, f y ≤ f x)
    (hf : ∀ y ∈ V, Dx f (g y) y) (hg : Dx g d x)
    (hl : (x : ℝ) = 0 → 0 < g x) (hr : (x : ℝ) = 1 → g x < 0) :
    g x = 0 ∧ d ≤ 0 := by
  have hV : ∀ᶠ y in 𝓝 (x:ℝ), projIcc 0 1 zero_le_one y ∈ V :=
    continuous_projIcc.continuousAt.eventually (ho.eventually_mem
      (by rw [projIcc_of_mem _ x.property]; exact hx))
  have hm' : IsLocalMax (extI f) (x:ℝ) := by
    filter_upwards [hV] with y hy
    rw [extI_val]
    exact hm _ hy
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hf x hx)
  have hh : (x:ℝ) ∈ Ioo (0:ℝ) 1 := by
    constructor
    · by_contra! h
      have he := le_antisymm h x.property.1
      have H : 𝓝[>] (x:ℝ) ≤ 𝓝[Icc (0:ℝ) 1 \ {(x:ℝ)}] (x:ℝ) := by
        rw [nhdsWithin,nhdsWithin]
        apply le_inf inf_le_left
        rw [le_principal_iff]
        filter_upwards [Ioc_mem_nhdsGT (show (x:ℝ) < 1 by linarith)] with y hy
        exact ⟨⟨x.property.1.trans hy.1.le,hy.2⟩,hy.1.ne'⟩
      apply (hl he).not_ge
      apply le_of_tendsto (hd.mono_left H)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hm',self_mem_nhdsWithin] with y hy hy'
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr (le_of_lt hy'))
    · by_contra! h
      have he := le_antisymm x.property.2 h
      have H : 𝓝[<] (x:ℝ) ≤ 𝓝[Icc (0:ℝ) 1 \ {(x:ℝ)}] (x:ℝ) := by
        rw [nhdsWithin,nhdsWithin]
        apply le_inf inf_le_left
        rw [le_principal_iff]
        filter_upwards [Ico_mem_nhdsLT (show 0 < (x:ℝ) by linarith)] with y hy
        exact ⟨⟨hy.1,hy.2.le.trans x.property.2⟩,hy.2.ne⟩
      apply (hr he).not_ge
      apply ge_of_tendsto (hd.mono_left H)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hm',self_mem_nhdsWithin] with y hy hy'
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr (le_of_lt hy'))
  rw [← extI_val g x]
  apply second_max hm' _ (at_interior hh hg)
  filter_upwards [hV,isOpen_Ioo.eventually_mem hh] with y hy hy'
  let z : X := ⟨y,Ioo_subset_Icc_self hy'⟩
  rw [projIcc_of_mem _ z.property] at hy
  change HasDerivAt (extI f) (extI g z) z
  rw [extI_val]
  exact at_interior hy' (hf z hy)

end LiYau.Interval
