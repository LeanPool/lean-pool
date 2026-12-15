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
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Planar convexity of a lobe: tangent angle and one-sidedness of tangent lines

Planar convexity of a lobe: tangent angle and one-sidedness of tangent lines.
-/

@[expose] public section

open ComplexConjugate

namespace Fig8Cvx

open ComplexConjugate Set Complex

/-- cross product `p × q = Im (conj p * q)` -/
def cr (p q : ℂ) : ℝ := (conj p * q).im

lemma cr_eq (p q : ℂ) : cr p q = p.re * q.im - p.im * q.re := by
  simp [cr, Complex.mul_im]; ring

lemma hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => (f u).re) f'.re s :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h :)

lemma hasDerivAt_im' {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => (f u).im) f'.im s :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h :)

lemma hasDerivAt_cr {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (c : ℂ) (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => cr c (f u)) (cr c f') s := by
  have := ((hasDerivAt_im' h).const_mul c.re).sub ((hasDerivAt_re' h).const_mul c.im)
  simp only [cr_eq]
  exact this

lemma hasDerivAt_cr' {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (c : ℂ) (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => cr (f u) c) (cr f' c) s := by
  have := ((hasDerivAt_re' h).mul_const c.im).sub ((hasDerivAt_im' h).mul_const c.re)
  simp only [cr_eq]
  exact this

/-- Hypotheses on a lobe `x : [0, L] → ℂ` traversed clockwise. -/
structure LobeHyp (x v a : ℝ → ℂ) (L : ℝ) : Prop where
  hL : 0 < L
  dx : ∀ s ∈ Icc 0 L, HasDerivAt x (v s) s
  dv : ∀ s ∈ Icc 0 L, HasDerivAt v (a s) s
  x0 : x 0 = 0
  xL : x L = 0
  re : ∀ s ∈ Ioo 0 L, 0 < (x s).re
  ang : ∀ s ∈ Ioo 0 L, cr (x s) (v s) < 0
  slit : ∀ s ∈ Icc 0 L, I * v s ∈ slitPlane
  curv : ∀ s ∈ Ioo 0 L, cr (v s) (a s) < 0
  v0re : 0 < (v 0).re
  v0im : 0 < (v 0).im
  vL : v L = -conj (v 0)

variable {x v a : ℝ → ℂ} {L : ℝ}

lemma v_ne (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Icc 0 L) : v s ≠ 0 := by
  intro h0
  have := slitPlane_ne_zero (H.slit s hs)
  rw [h0, mul_zero] at this
  exact this rfl

/-- tangent angle -/
noncomputable def φ (v : ℝ → ℂ) (s : ℝ) : ℝ := arg (I * v s)

lemma phi_lt_pi (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Icc 0 L) : φ v s < Real.pi := by
  have := H.slit s hs
  rw [mem_slitPlane_iff] at this
  exact arg_lt_pi_iff.2 (this.imp le_of_lt id)

lemma phi_gt (s : ℝ) : -Real.pi < φ v s := neg_pi_lt_arg _

lemma phi_anti (H : LobeHyp x v a L) : StrictAntiOn (φ v) (Icc 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 L)
  · intro s hs
    have hv := (H.dv s hs).continuousAt
    have hIv : ContinuousAt (fun u => I * v u) s := (continuous_const_mul I).continuousAt.comp hv
    exact (ContinuousAt.comp (f := fun u => I * v u) (continuousAt_arg (H.slit s hs))
        hIv).continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hs' : s ∈ Icc 0 L := Ioo_subset_Icc_self hs
    have hd := (((H.dv s hs').const_mul I).clog_real (H.slit s hs'))
    have hd2 := hasDerivAt_im' hd
    have e : (fun t => (log (I * v t)).im) = φ v := by funext t; simp [φ, log_im]
    rw [e] at hd2
    rw [hd2.deriv]
    have hv0 := v_ne H hs'
    rw [mul_div_mul_left _ _ I_ne_zero, div_im]
    have hc := H.curv s hs
    rw [cr_eq] at hc
    have hn : 0 < normSq (v s) := normSq_pos.2 hv0
    rw [← sub_div] at *
    rw [div_neg_iff]
    right
    exact ⟨by nlinarith [hc], hn⟩

lemma cr_I (p q : ℂ) : cr (I * p) (I * q) = cr p q := by
  simp only [cr_eq, mul_re, mul_im, I_re, I_im]; ring

lemma cr_sin (H : LobeHyp x v a L) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    cr (v t) (v s) = ‖v t‖ * ‖v s‖ * Real.sin (φ v s - φ v t) := by
  rw [← cr_I]
  have hA : I * v t ≠ 0 := mul_ne_zero I_ne_zero (v_ne H ht)
  have hB : I * v s ≠ 0 := mul_ne_zero I_ne_zero (v_ne H hs)
  have nA : ‖I * v t‖ = ‖v t‖ := by rw [norm_mul, norm_I, one_mul]
  have nB : ‖I * v s‖ = ‖v s‖ := by rw [norm_mul, norm_I, one_mul]
  have pA : 0 < ‖I * v t‖ := norm_pos_iff.2 hA
  have pB : 0 < ‖I * v s‖ := norm_pos_iff.2 hB
  rw [Real.sin_sub]
  simp only [φ]
  rw [sin_arg, sin_arg, cos_arg hA, cos_arg hB, ← nA, ← nB, cr_eq]
  field_simp

/-- generic: no interior maximum when the derivative, once nonnegative, stays positive -/
lemma no_int_max {h h' : ℝ → ℝ} {p q : ℝ} (hd : ∀ s ∈ Icc p q, HasDerivAt h (h' s) s)
    (hP : ∀ s1 ∈ Ioo p q, 0 ≤ h' s1 → ∀ s2 ∈ Ioc s1 q, 0 < h' s2) :
    ∀ s ∈ Ioo p q, h s < max (h p) (h q) := by
  intro s hs
  by_contra hcon
  push Not at hcon
  have hpq : p ≤ q := (hs.1.trans hs.2).le
  have hc : ContinuousOn h (Icc p q) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have key : ∀ m ∈ Ioo p q, IsMaxOn h (Icc p q) m → False := by
    intro m hm hmx
    have hlm : IsLocalMax h m := hmx.isLocalMax (Icc_mem_nhds hm.1 hm.2)
    have h0 := hlm.hasDerivAt_eq_zero (hd m (Ioo_subset_Icc_self hm))
    have hinc : StrictMonoOn h (Icc m q) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc hm.1.le le_rfl))
      intro u hu
      rw [interior_Icc] at hu
      rw [(hd u ⟨by linarith [hm.1, hu.1], hu.2.le⟩).deriv]
      exact hP m hm h0.ge u ⟨hu.1, hu.2.le⟩
    have h1 := hinc (left_mem_Icc.2 hm.2.le) (right_mem_Icc.2 hm.2.le) hm.2
    have h2 := hmx (right_mem_Icc.2 hpq)
    simp only [mem_ofPred_eq] at h2
    linarith
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p, left_mem_Icc.2 hpq⟩ hc
  by_cases hmi : m ∈ Ioo p q
  · exact key m hmi hmax
  · apply key s hs
    intro u hu
    have hu' := hmax hu
    simp only [mem_ofPred_eq] at hu' ⊢
    have : h m ≤ max (h p) (h q) := by
      rcases eq_or_lt_of_le hm.1 with e | e
      · rw [← e]; exact le_max_left _ _
      rcases eq_or_lt_of_le hm.2 with e' | e'
      · rw [e']; exact le_max_right _ _
      exact absurd ⟨e, e'⟩ hmi
    linarith

/-- reflected version -/
lemma no_int_max' {h h' : ℝ → ℝ} {p q : ℝ} (hd : ∀ s ∈ Icc p q, HasDerivAt h (h' s) s)
    (hP : ∀ s1 ∈ Ioo p q, h' s1 ≤ 0 → ∀ s2 ∈ Ico p s1, h' s2 < 0) :
    ∀ s ∈ Ioo p q, h s < max (h p) (h q) := by
  intro s hs
  have hd' : ∀ u ∈ Icc (-q) (-p), HasDerivAt (fun u => h (-u)) (-h' (-u)) u := by
    intro u hu
    have := HasDerivAt.comp_const_sub (0 : ℝ) u
        (by rw [zero_sub]; exact hd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    simpa using this
  have := no_int_max hd' (fun s1 hs1 h1 s2 hs2 => by
    have := hP (-s1) ⟨by linarith [hs1.2], by linarith [hs1.1]⟩ (by linarith) (-s2)
      ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
    linarith) (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simp only [neg_neg] at this
  rwa [max_comm] at this

end Fig8Cvx
