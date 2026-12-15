/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Interval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Calculus

(section `Calc` of the figure-eight soundness proof)
-/

@[expose] public section


open Set

namespace Fig8C


lemma first_exit' {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {U : Set X} (hU : IsOpen U)
    {h : ℝ} (hc : ContinuousOn γ (Icc 0 h)) (h0 : γ 0 ∈ U)
    (hstep : ∀ s ∈ Ioc 0 h, (∀ r ∈ Ioo 0 s, γ r ∈ U) → γ s ∈ U) :
    ∀ s ∈ Icc 0 h, γ s ∈ U := by
  by_contra hne
  push Not at hne
  set K := Icc 0 h ∩ γ ⁻¹' Uᶜ
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  obtain ⟨s, hs⟩ := hne
  have hKne : K.Nonempty := ⟨s, hs.1, hs.2⟩
  obtain ⟨m, hm, hmin⟩ := hK.exists_isLeast hKne
  obtain ⟨⟨hm0, hmh⟩, hmU⟩ := hm
  have hm0' : 0 < m := by
    rcases hm0.lt_or_eq with h' | h'
    · exact h'
    · subst h'; exact absurd h0 hmU
  apply hmU
  refine hstep m ⟨hm0', hmh⟩ fun r hr => ?_
  by_contra hrU
  have : m ≤ r := hmin ⟨⟨hr.1.le, hr.2.le.trans hmh⟩, hrU⟩
  linarith [hr.2]

lemma mvt1 {f f1 : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) :
    ∃ c ∈ Ioo 0 h, f h = f 0 + h * f1 c := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f1 hh
    (fun s hs => (d0 s hs).continuousAt.continuousWithinAt)
    (fun s hs => d0 s (Ioo_subset_Icc_self hs))
  refine ⟨c, hc, ?_⟩
  rw [he, sub_zero]; field_simp; ring

lemma taylor1_le {f f1 : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h) (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s)
    (hK : ∀ s ∈ Ioo 0 h, f1 s ≤ K) : f h ≤ f 0 + h * K := by
  rcases hh.lt_or_eq with hh | hh
  · obtain ⟨c, hc, he⟩ := mvt1 hh d0
    rw [he]; have := hK c hc; nlinarith
  · subst hh; simp

lemma taylor2_le {f f1 f2 : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (hK : ∀ s ∈ Ioo 0 h, f2 s ≤ K) : f h ≤ f 0 + h * f1 0 + h ^ 2 / 2 * K := by
  set ψ := fun s => f s - s * f1 0 - s ^ 2 / 2 * K
  have dψ : ∀ s ∈ Icc 0 h, HasDerivAt ψ (f1 s - f1 0 - s * K) s := by
    intro s hs
    exact (((d0 s hs).sub ((hasDerivAt_id' s).mul_const (f1 0))).sub
      (((hasDerivAt_pow 2 s).div_const 2).mul_const K)).congr_deriv (by norm_num)
  have hb : ∀ s ∈ Ioo 0 h, f1 s - f1 0 - s * K ≤ 0 := by
    intro s hs
    have := taylor1_le (f := f1) (f1 := f2) (K := K) hs.1.le
      (fun r hr => d1 r ⟨hr.1, hr.2.trans hs.2.le⟩) (fun r hr => hK r ⟨hr.1, hr.2.trans hs.2⟩)
    linarith
  have := taylor1_le hh dψ hb
  simp only [ψ] at this; simp at this; linarith

lemma taylor3_le {f f1 f2 f3 : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (d2 : ∀ s ∈ Icc 0 h, HasDerivAt f2 (f3 s) s)
    (hK : ∀ s ∈ Ioo 0 h, f3 s ≤ K) :
    f h ≤ f 0 + h * f1 0 + h ^ 2 / 2 * f2 0 + h ^ 3 / 6 * K := by
  set ψ := fun s => f s - s * f1 0 - s ^ 2 / 2 * f2 0 - s ^ 3 / 6 * K
  have dψ : ∀ s ∈ Icc 0 h, HasDerivAt ψ (f1 s - f1 0 - s * f2 0 - s ^ 2 / 2 * K) s := by
    intro s hs
    exact ((((d0 s hs).sub ((hasDerivAt_id' s).mul_const (f1 0))).sub
      (((hasDerivAt_pow 2 s).div_const 2).mul_const (f2 0))).sub
      (((hasDerivAt_pow 3 s).div_const 6).mul_const K)).congr_deriv (by ring_nf)
  have hb : ∀ s ∈ Ioo 0 h, f1 s - f1 0 - s * f2 0 - s ^ 2 / 2 * K ≤ 0 := by
    intro s hs
    have := taylor2_le (f := f1) (f1 := f2) (f2 := f3) (K := K) hs.1.le
      (fun r hr => d1 r ⟨hr.1, hr.2.trans hs.2.le⟩) (fun r hr => d2 r ⟨hr.1, hr.2.trans hs.2.le⟩)
      (fun r hr => hK r ⟨hr.1, hr.2.trans hs.2⟩)
    linarith
  have := taylor1_le hh dψ hb
  simp only [ψ] at this; simp at this; linarith

/-- negate a derivative statement -/
lemma neg_derivs {f f1 : ℝ → ℝ} {h : ℝ} (d : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) :
    ∀ s ∈ Icc 0 h, HasDerivAt (fun s => -f s) ((fun s => -f1 s) s) s :=
  fun s hs => (d s hs).neg

/-- A second-order Taylor remainder coefficient lies between bounds on the second derivative. -/
lemma taylor2_exists {f f1 f2 : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    {L U : ℝ} (hb : ∀ s ∈ Ioo 0 h, L ≤ f2 s ∧ f2 s ≤ U) :
    ∃ c, L ≤ c ∧ c ≤ U ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * c := by
  have hu := taylor2_le hh.le d0 d1 (K := U) fun s hs => (hb s hs).2
  have hl := taylor2_le hh.le (neg_derivs d0) (neg_derivs d1) (K := -L)
    fun s hs => by have := (hb s hs).1; simp; linarith
  have hp : 0 < h ^ 2 / 2 := by positivity
  refine ⟨(f h - f 0 - h * f1 0) / (h ^ 2 / 2), ?_, ?_, by field_simp; ring⟩
  · rw [le_div_iff₀ hp]; simp at hl; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

/-- second-order Taylor with interval remainder -/
lemma taylor2_mem {f f1 f2 : ℝ → ℝ} {h : ℝ} {J : IV} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (hJ : ∀ s ∈ Ioo 0 h, IV.mem (f2 s) J) :
    ∃ c, IV.mem c J ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * c := by
  obtain ⟨c, hl, hu, heq⟩ :=
    taylor2_exists hh d0 d1 (L := toR J.lo) (U := toR J.hi) hJ
  exact ⟨c, ⟨hl, hu⟩, heq⟩

lemma taylor3_mem {f f1 f2 f3 : ℝ → ℝ} {h : ℝ} {J : IV} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (d2 : ∀ s ∈ Icc 0 h, HasDerivAt f2 (f3 s) s)
    (hJ : ∀ s ∈ Ioo 0 h, IV.mem (f3 s) J) :
    ∃ c, IV.mem c J ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * f2 0 + h ^ 3 / 6 * c := by
  have hu := taylor3_le hh.le d0 d1 d2 (K := toR J.hi) fun s hs => (hJ s hs).2
  have hl := taylor3_le hh.le (neg_derivs d0) (neg_derivs d1) (neg_derivs d2) (K := -toR J.lo)
    fun s hs => by have := (hJ s hs).1; simp; linarith
  have hp : 0 < h ^ 3 / 6 := by positivity
  refine ⟨(f h - f 0 - h * f1 0 - h ^ 2 / 2 * f2 0) / (h ^ 3 / 6), ⟨?_, ?_⟩, by field_simp; ring⟩
  · rw [le_div_iff₀ hp]; simp at hl; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

end Fig8C
