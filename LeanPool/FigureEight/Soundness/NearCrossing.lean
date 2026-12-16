/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import LeanPool.FigureEight.Soundness.ForceDerivative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# NearCrossing

(section `Near` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Figure8

namespace Fig8C

lemma imc_eq (z w : ℂ) : (conj z * w).im = z.re * w.im - z.im * w.re := by
  simp [Complex.mul_im]; ring

lemma mvt_Icc {f f' : ℝ → ℝ} {x y : ℝ} (hxy : x < y) (hd : ∀ s ∈ Icc x y, HasDerivAt f (f' s) s) :
    ∃ c ∈ Ioo x y, f y - f x = (y - x) * f' c := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  refine ⟨c, hc, ?_⟩
  rw [he]; field_simp [sub_ne_zero.mpr hxy.ne']

/-- body 0 leaves the origin turning clockwise -/
theorem near_zero {q v a j : ℝ → ℂ} {t1 : ℝ}
    (hq : ∀ s ∈ Icc 0 t1, HasDerivAt q (v s) s) (hv : ∀ s ∈ Icc 0 t1, HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Icc 0 t1, HasDerivAt a (j s) s) (q0 : q 0 = 0) (a0 : a 0 = 0)
    (hre : ∀ s ∈ Icc 0 t1, 0 < (v s).re)
    (hvj : ∀ s ∈ Icc 0 t1, ∀ u ∈ Icc 0 t1, (v s).re * (j u).im - (v s).im * (j u).re < 0) :
    ∀ t ∈ Ioc 0 t1, 0 < (q t).re ∧ (conj (q t) * v t).im < 0 := by
  intro t ht
  have hT : ∀ s ∈ Icc 0 t, s ∈ Icc 0 t1 := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · obtain ⟨c, hc, e⟩ := mvt_Icc ht.1 (fun s hs => hasDerivAt_re (hq s (hT s hs)))
    rw [q0, Complex.zero_re] at e
    have := hre c (hT c (Ioo_subset_Icc_self hc))
    nlinarith [ht.1]
  · rw [imc_eq]
    set vt := v t
    -- χ(s) = imc(vt, a s) < 0 for s ∈ (0,t]
    have hχ : ∀ s ∈ Ioc 0 t, vt.re * (a s).im - vt.im * (a s).re < 0 := by
      intro s hs
      have hd : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => vt.re * (a u).im - vt.im * (a u).re)
          (vt.re * (j u).im - vt.im * (j u).re) u := fun u hu =>
        ((hasDerivAt_im (ha u (hT u ⟨hu.1, hu.2.trans hs.2⟩))).const_mul vt.re).sub
          ((hasDerivAt_re (ha u (hT u ⟨hu.1, hu.2.trans hs.2⟩))).const_mul vt.im)
      obtain ⟨c, hc, e⟩ := mvt_Icc hs.1 hd
      rw [a0] at e; simp only [Complex.zero_im, Complex.zero_re, mul_zero, sub_zero] at e
      have := hvj t ⟨ht.1.le, ht.2⟩ c (hT c ⟨hc.1.le, hc.2.le.trans hs.2⟩)
      nlinarith [hs.1]
    -- ψ(s) = imc(v s, vt) < 0 for s ∈ [0,t)
    have hψd : ∀ u ∈ Icc 0 t, HasDerivAt (fun u => (v u).re * vt.im - (v u).im * vt.re)
        ((a u).re * vt.im - (a u).im * vt.re) u := fun u hu =>
      ((hasDerivAt_re (hv u (hT u hu))).mul_const vt.im).sub
        ((hasDerivAt_im (hv u (hT u hu))).mul_const vt.re)
    have hψ : ∀ s ∈ Ico 0 t, (v s).re * vt.im - (v s).im * vt.re < 0 := by
      intro s hs
      obtain ⟨c, hc, e⟩ := mvt_Icc hs.2 (fun u hu => hψd u ⟨hs.1.trans hu.1, hu.2⟩)
      have h1 := hχ c ⟨hs.1.trans_lt hc.1, hc.2.le⟩
      have h2 : (v t).re * vt.im - (v t).im * vt.re = 0 := by simp only [vt]; ring
      have h3 : 0 < t - s := by linarith [hs.2]
      nlinarith
    -- φ(s) = imc(q s, vt): φ(0) = 0, φ' = ψ < 0
    have hφd : ∀ u ∈ Icc 0 t, HasDerivAt (fun u => (q u).re * vt.im - (q u).im * vt.re)
        ((v u).re * vt.im - (v u).im * vt.re) u := fun u hu =>
      ((hasDerivAt_re (hq u (hT u hu))).mul_const vt.im).sub
        ((hasDerivAt_im (hq u (hT u hu))).mul_const vt.re)
    obtain ⟨c, hc, e⟩ := mvt_Icc ht.1 hφd
    rw [q0] at e; simp only [Complex.zero_im, Complex.zero_re, zero_mul, sub_zero] at e
    have := hψ c ⟨hc.1.le, hc.2⟩
    nlinarith [ht.1]

end Fig8C
