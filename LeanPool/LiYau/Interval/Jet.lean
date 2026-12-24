/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.FluxEval

/-! # Classical derivatives up to the reflecting endpoints -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

/-- Extend a function on the unit interval by projecting the argument to the interval. -/
noncomputable def extI (f : X → ℝ) (s : ℝ) := f (projIcc 0 1 zero_le_one s)

@[simp] lemma extI_val (f : X → ℝ) (x : X) : extI f x = f x := by
  unfold extI
  rw [projIcc_of_mem _ x.property]

variable {V : Set X} {x : X} {f g : X → ℝ}

/-- Spatial differentiation is relative to [0,1] at its two endpoints. -/
def Dx (f : X → ℝ) (a : ℝ) (x : X) := HasDerivWithinAt (extI f) a (Icc 0 1) x

lemma ac_classical {p : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval p 0 1)
    (hv : IsOpen V) (hx : x ∈ V) (hc : ContinuousOn g V)
    (ha : ∀ᵐ (z : X) ∂volume.restrict V, p z = f z)
    (hf : ContinuousOn f V)
    (hd : ∀ᵐ (z : X) ∂volume.restrict V, deriv p z = g z) : Dx f (g x) x := by
  have he := Measure.eqOn_of_ae_eq ha (acContinuous hp).continuousOn hf
    (by rw [hv.interior_eq]; exact subset_closure)
  apply HasDerivWithinAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hv.mem_nhds hx) ((hc.continuousAt (hv.mem_nhds hx)).preimage_mem_nhds
      (ball_mem_nhds _ hε)))
  have hb : ∀ᵐ (z : X) ∂volume.restrict (ball x r), |deriv p z - g x| ≤ ε := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show ball x r ⊆ V from fun z hz => (hs hz).1) hd,
      ae_restrict_mem isOpen_ball.measurableSet] with z h hz
    rw [h,← Real.dist_eq]
    exact (mem_ball.mp (hs hz).2).le
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (x:ℝ) hr)] with y hy hy'
  let z : X := ⟨y,hy⟩
  have hz : z ∈ ball x r := hy'
  have H := ac_remainder hp hε.le hb hz
  change ‖extI f z - extI f x - ((z:ℝ) - x) • g x‖ ≤ ε * ‖(z:ℝ) - x‖
  rw [extI_val,extI_val,← he (hs hz).1,← he hx,smul_eq_mul,mul_comm _ (g x),
    Real.norm_eq_abs,← dist_eq_norm]
  exact H

variable {I : Set ℝ} {u v w : ℝ → X → ℝ}

/-- Continuity and partial derivative data for the interval solution on a cylinder. -/
structure Jet (I : Set ℝ) (V : Set X) (u v p : ℝ → X → ℝ) : Prop where
  cont : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ V)
  dt : ∀ t ∈ I, ∀ x ∈ V, HasDerivAt (fun s => u s x) (v t x) t
  dx : ∀ t ∈ I, ∀ x ∈ V, Dx (u t) (p t x) x
  dxx : ∀ t ∈ I, ∀ x ∈ V, Dx (p t) (v t x) x
  left : ∀ t ∈ I, (0:X) ∈ V → p t 0 = 0
  right : ∀ t ∈ I, (1:X) ∈ V → p t 1 = 0

lemma joint_flux {p : ℝ → ℝ → ℝ} (hi : IsOpen I) (hv : IsOpen V)
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ V))
    (ht : ∀ t ∈ I, ∀ x : X, ContinuousAt (fun s => p s x) t)
    (hp : ∀ t ∈ I, AbsolutelyContinuousOnInterval (p t) 0 1)
    (hd : ∀ t ∈ I, ∀ᵐ (x : X) ∂volume.restrict V, deriv (p t) x = v t x) :
    ContinuousOn (fun q : ℝ × X => p q.1 q.2) (I ×ˢ V) := by
  rintro ⟨t,x⟩ ⟨hT,hX⟩
  let N := |v t x| + 1
  have hn : 0 < N := by unfold N; positivity
  have H := (hi.prod hv).mem_nhds (show (t,x) ∈ I ×ˢ V from ⟨hT,hX⟩)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem H ((hc.continuousAt H).abs.eventually (gt_mem_nhds
      (show |v t x| < N by unfold N; linarith))))
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨d,hd',hd''⟩ := Metric.continuousAt_iff.mp (ht t hT x) (ε/2) (by positivity)
  refine ⟨min r (min d (ε/2/N)),by positivity,?_⟩
  rintro ⟨s,y⟩ h
  rw [Prod.dist_eq,max_lt_iff] at h
  have h1 := (lt_min_iff.mp h.1)
  have h2 := (lt_min_iff.mp h.2)
  have hh (z : X) (hz : z ∈ ball x r) : (s,z) ∈ I ×ˢ V ∧ |v s z| < N :=
    hs (mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt h1.1 hz))
  have hx := mem_ball_self (x := x) hr
  have si := (hh x hx).1.1
  have hl := ac_lip (hp s si) (x := x) (r := r) (k := ⟨N,hn.le⟩) (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show ball x r ⊆ V from fun z hz => (hh z hz).1.2) (hd s si),
      ae_restrict_mem isOpen_ball.measurableSet] with z e hz
    rw [e,Real.norm_eq_abs]
    exact (hh z hz).2.le)
  have H1 : dist (p s y) (p s x) < ε/2 :=
    (hl.dist_le_mul y h2.1 x hx).trans_lt (by
      change N * dist y x < _
      rw [mul_comm]
      exact (lt_div_iff₀ hn).mp (lt_min_iff.mp h2.2).2)
  exact (dist_triangle (p s y) (p s x) (p t x)).trans_lt
    (by linarith [show dist (p s x) (p t x) < ε/2 from hd'' (lt_min_iff.mp h1.2).1])

end LiYau.Interval
