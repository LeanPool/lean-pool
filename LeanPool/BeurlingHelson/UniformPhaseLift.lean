/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! # Uniformly continuous phase lifts -/

@[expose] public section
namespace FourierBank

open Set
namespace FourierHitCover

/-- The unit complex number `exp (i x)`. -/
noncomputable def phaseExp (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

theorem phase_chord (x y : ℝ) :
    ‖phaseExp x-phaseExp y‖ = |2*Real.sin ((x-y)/2)| := by
  have he : phaseExp x = phaseExp (x-y)*phaseExp y := by
    simp only [phaseExp, ←Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [he, ←sub_one_mul, norm_mul]
  have hn : ‖phaseExp y‖=1 := Complex.norm_exp_ofReal_mul_I y
  rw [hn,mul_one]
  have hs := Complex.norm_exp_I_mul_ofReal_sub_one (x-y)
  simpa [phaseExp,mul_comm Complex.I,Real.norm_eq_abs] using hs

theorem phase_chord_positive (p q δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ Real.pi)
    (hd : |p - q| = δ) :
    ‖phaseExp p-phaseExp q‖=2*Real.sin (δ/2) ∧ 0<2*Real.sin (δ/2) := by
  have hp : 0<Real.sin (δ/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_pos])
  constructor
  · rw [phase_chord]
    rcases le_total 0 (p-q) with h | h
    · rw [abs_of_nonneg h] at hd
      rw [hd,abs_of_pos (by positivity : 0<2*Real.sin (δ/2))]
    · rw [abs_of_nonpos h] at hd
      have hh : p-q= -δ := by linarith
      rw [hh,show -δ/2=-(δ/2) by ring,Real.sin_neg,show 2*(-Real.sin (δ/2))=-(2*Real.sin (δ/2)) by
          ring,
        abs_neg,abs_of_pos (by positivity : 0<2*Real.sin (δ/2))]
  · positivity

/-- A continuous lift of a uniformly continuous circle-valued map on
    the real line is uniformly continuous; small chords alone without
    continuity of the lift would not suffice. -/
theorem uniform_continuous_phase_lift (p : ℝ → ℝ) (hp : Continuous p)
    (hex : UniformContinuous (fun x => phaseExp (p x))) :
    UniformContinuous p := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  let e : ℝ := min (ε/2) Real.pi
  have he : 0<e := lt_min (by linarith) Real.pi_pos
  have he1 : e≤Real.pi := min_le_right _ _
  have heε : e<ε := (min_le_left _ _).trans_lt (by linarith)
  let c : ℝ := 2*Real.sin (e/2)
  have hc : 0<c := by
    dsimp [c]
    have hp' : 0<Real.sin (e/2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    positivity
  obtain ⟨d,hd,huc⟩ := Metric.uniformContinuous_iff.mp hex c hc
  refine ⟨d,hd,?_⟩
  intro x y hxy
  rw [Real.dist_eq] at hxy ⊢
  by_contra! bad
  let g : ℝ→ℝ := fun s => |p (y+s*(x-y))-p y|
  have hg : Continuous g :=
      ((hp.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
          continuous_const).abs
  have h0 : g 0=0 := by simp [g]
  have h1 : g 1=|p x-p y| := by simp [g]
  have hmem : e∈Icc (g 0) (g 1) := by rw [h0,h1]; exact ⟨he.le, heε.le.trans bad⟩
  obtain ⟨s,hs,hge⟩ := intermediate_value_Icc (by norm_num: (0:ℝ)≤1) hg.continuousOn hmem
  let z := y+s*(x-y)
  have hz : |z-y|<d := by
    dsimp [z]
    rw [show y+s*(x-y)-y=s*(x-y) by ring,abs_mul,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hs.2 (abs_nonneg (x-y))) hxy
  have hh := huc (show dist z y<d by simpa [Real.dist_eq] using hz)
  rw [dist_eq_norm] at hh
  have hch := (phase_chord_positive (p z) (p y) e he he1 hge).1
  rw [hch] at hh
  exact (lt_irrefl c) hh

/-- Normalizing a nonvanishing uniformly continuous complex signal with
    uniform positive lower bound preserves uniform continuity. -/
theorem normalized_dist (z w : ℂ) (m : ℝ) (hm : 0 < m) (hz : m ≤ ‖z‖) (hw : m ≤ ‖w‖) :
    ‖z/(‖z‖:ℂ)-w/(‖w‖:ℂ)‖ ≤ 2*‖z-w‖/m := by
  have hz0 : 0<‖z‖ := hm.trans_le hz
  have hw0 : 0<‖w‖ := hm.trans_le hw
  have hzC : (‖z‖:ℂ)≠0 := by exact_mod_cast hz0.ne'
  have hwC : (‖w‖:ℂ)≠0 := by exact_mod_cast hw0.ne'
  have he : z/(‖z‖:ℂ)-w/(‖w‖:ℂ) =
      (z-w)/(‖z‖:ℂ) + (w/(‖w‖:ℂ))*((‖w‖:ℂ)-(‖z‖:ℂ))/(‖z‖:ℂ) := by
    field_simp
    ring
  rw [he]
  have h1 := norm_add_le ((z-w)/(‖z‖:ℂ)) ((w/(‖w‖:ℂ))*((‖w‖:ℂ)-(‖z‖:ℂ))/(‖z‖:ℂ))
  rw [norm_div,norm_div,norm_mul,norm_div, ←Complex.ofReal_sub] at h1
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),abs_of_nonneg
      (norm_nonneg w)] at h1
  have hn : ‖w‖/‖w‖=1 := div_self hw0.ne'
  rw [hn,one_mul] at h1
  have h2 : |‖w‖-‖z‖|≤‖z-w‖ := by
    have hp := abs_norm_sub_norm_le w z
    simpa [norm_sub_rev] using hp
  have hh := div_le_div_of_nonneg_right h2 hz0.le
  have h3 : ‖z-w‖/‖z‖+|‖w‖-‖z‖|/‖z‖≤2*‖z-w‖/‖z‖ := by rw [mul_div_assoc]; linarith
  simpa only [Complex.ofReal_sub] using h1.trans
      (h3.trans (div_le_div_of_nonneg_left (by positivity) hm hz))

theorem uniform_normalized (f : ℝ → ℂ) (hf : UniformContinuous f) (m : ℝ) (hm : 0 < m)
    (hbound : ∀ x, m ≤ ‖f x‖) :
    UniformContinuous (fun x => f x/(‖f x‖:ℂ)) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp hf (ε*m/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  have hxy' := hh hxy
  rw [dist_eq_norm] at hxy' ⊢
  apply lt_of_le_of_lt (normalized_dist (f x) (f y) m hm (hbound x) (hbound y))
  apply (div_lt_iff₀ hm).mpr
  linarith

theorem uniform_nonzero_signal_phase (p : ℝ → ℝ) (f : ℝ → ℂ)
    (hp : Continuous p) (hf : UniformContinuous f) (m : ℝ) (hm : 0 < m)
    (hbound : ∀ x, m ≤ ‖f x‖) (hphase : ∀ x, phaseExp (p x) = f x / (‖f x‖ : ℂ)) :
    UniformContinuous p := by
  apply uniform_continuous_phase_lift p hp
  have hh := uniform_normalized f hf m hm hbound
  simpa only [hphase] using hh

end FourierHitCover

end FourierBank
