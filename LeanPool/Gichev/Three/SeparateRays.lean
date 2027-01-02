/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.PlaneIndex

/-!
# Winding of leading forms with no common ray
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

variable {k l : ℕ} {u v : ℂ → ℝ} {D : ℤ} {C : ℂ}

/-- The second leading form is nonzero on every zero ray of the k-th sine mode. -/
def Separate (k l : ℕ) (C : ℂ) := ∀ x, sn k x = 0 → piece l C (phase x) ≠ 0

/-- Without common leading rays, remove every higher term. -/
theorem leading_loop (hk : k > 0) (hl : l > 0) (sep : Separate k l C)
    (hu : Leading u k 1) (hv : Leading v l C) (h : LocalDegree (couple u v) D) :
    Winds (w (sn k) (fun x => piece l C (phase x))) D := by
  obtain ⟨G, ga, g0, iD⟩ := reduce_plane hk hl hu hv h
  let V (r x : ℝ) := shell l G (rayPt r x)
  let M (x : ℝ) := piece l C (phase x)
  have ss : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, sn k x = 0 → 0 < V r x * M x := by
    apply finite_rays hk
    · intro r x n h
      have per : Function.Periodic (V r) (2 * π) :=
        fun x => congrArg (shell l G) (rayPt_periodic r x)
      have mw : Wave l M := piece_wave _ _
      rw [wave_period mw, ←zsmul_eq_mul, per.zsmul n _]
      exact h
    intro x hx
    have d := factor_limit (i:=l) ga .rfl x
    rw [g0] at d
    have t : Tendsto (fun r => V r x / r ^ l * M x) (𝓝[>] 0) (𝓝 (M x * M x)) :=
      d.mul_const (M x)
    filter_upwards [t.eventually (eventually_gt_nhds (mul_self_pos.mpr (sep x hx))),
      self_mem_nhdsWithin] with r hr rp
    change 0 < V r x / r ^ l * M x at hr
    rw [div_mul_eq_mul_div] at hr
    exact (div_pos_iff_of_pos_right (pow_pos (show 0 < r from rp) _)).mp hr
  obtain ⟨r, ⟨⟨hw, hs⟩, ha⟩, hr⟩ :=
    (((iD.and ss).and (all_small_circles ga.eventually_analyticAt)).and self_mem_nhdsWithin).exists
  have vloop : Loop (V r) := by
    constructor
    · apply continuous_iff_continuousAt.mpr
      intro x
      have c : Continuous (rayPt r) := by unfold rayPt phase;fun_prop
      exact ((c.continuousAt.pow l).mul ((ha x).continuousAt.comp c.continuousAt)).im
    exact congrArg (shell l G) (by simpa using rayPt_periodic r 0)
  have mloop : Loop M := by
    obtain ⟨b, a, _, e⟩ := piece_wave l C
    unfold M
    rw [funext e]
    exact (Loop.mul (F:=fun _ => b) ⟨continuous_const, rfl⟩ (rot_loop l a))
  have p := (normalize (show 0 < r from hr) vloop
    (fun x hx he => by have ht := hs x hx;rw [he, zero_mul] at ht;exact lt_irrefl _ ht)).mp hw
  exact (replaceY (sn_loop k) vloop mloop hs).mp p

lemma pure_abs (hk : k > 0) (hl : l > 0) (sep : Separate k l C)
    (h : Winds (w (sn k) (fun x => piece l C (phase x))) D) :
    D = 0 ∨ D.natAbs = k.gcd l := by
  obtain ⟨b, a, hn, e⟩ := piece_wave l C
  have pos : 0 < b := hn.lt_of_ne (by
    intro z;have nz := sep 0 (by simp [sn])
    change piece l C (phase 0) ≠ 0 at nz
    simp [e, ←z] at nz)
  rw [funext e] at h
  have s (x : ℝ) (hx : sn k x = 0) : 0 < b * rot l a x * rot l a x := by
    have nz : rot l a x ≠ 0 := by
      intro he;apply sep x hx;simpa only [he, mul_zero] using e x
    rw [mul_assoc]
    exact mul_pos pos (mul_self_pos.mpr nz)
  have t := (replaceY (sn_loop k)
    (Loop.mul (F:=fun _ => b) ⟨continuous_const, rfl⟩ (rot_loop l a)) (rot_loop l a) s).mp h
  exact turns hk hl t
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
