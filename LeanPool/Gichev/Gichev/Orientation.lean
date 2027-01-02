/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.LocalRows

/-!
# Orientation and winding of small displacements
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open Real unitInterval

theorem Winds.div {F G : I → ℂ} {d e : ℤ} (hf : Winds F d) (hg : Winds G e) :
    Winds (fun t => F t / G t) (d - e) := by
  obtain ⟨hf, a, ca, ea, ha⟩ := hf
  obtain ⟨hg, b, cb, eb, hb⟩ := hg
  refine ⟨fun t => div_ne_zero (hf t) (hg t), fun t => a t - b t, ca.sub cb, ?_, fun t => ?_⟩
  · push_cast; linear_combination ea - eb
  · rw [Complex.arg_div_coe_angle (hf t) (hg t), Angle.coe_sub, ha, hb]

namespace Axes
variable (T : Axes)

theorem height_winds :
    ∀ᶠ r in 𝓝 (0 : ℝ), Winds (fun t => (T.height (around 0 r t) : ℂ)) 0 := by
  let F (r : ℝ) (t : I) := (T.height (around 0 r t) : ℂ)
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F height around; fun_prop
  have he : F 0 = fun _ => (T.h : ℂ) := by funext t; simp [F, around, height]
  have hw : Winds (F 0) 0 := by rw [he]; exact Winds.const (Complex.ofReal_ne_zero.mpr T.above)
  have hl (r) : F r 1 = F r 0 := by unfold F; rw [around_closed]
  exact (winds_near F 0 hc hl hw.1).mono fun _ h => (h 0).mp hw

theorem displacement_small {R : ℝ} (hR : 0 < R) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t, ‖T.displacement (around 0 r t)‖ ≤ R := by
  suffices hh : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Set.univ, ‖T.displacement (around 0 r t)‖ < R from
    hh.mono fun _ hr t => (hr t trivial).le
  apply uniform_compact isCompact_univ
  intro t _
  have hn : (T.height (around 0 0 t) : ℂ) ≠ 0 := by simp [around, height, T.above]
  have hc : ContinuousAt (fun w : ℝ × I => T.displacement (around 0 w.1 w.2)) (0, t) := by
    unfold displacement
    have h₁ : Continuous (fun w : ℝ × I => lin ⟨T.a, T.c⟩ ⟨T.b, T.d⟩ (around 0 w.1 w.2)) := by
      unfold lin around; fun_prop
    have h₂ : Continuous (fun w : ℝ × I => (T.height (around 0 w.1 w.2) : ℂ)) := by
      unfold height around; fun_prop
    exact h₁.continuousAt.div h₂.continuousAt hn
  exact hc.norm.eventually (eventually_lt_nhds (by simpa [around, displacement, lin] using hR))

theorem displacement_cont {r : ℝ} (hn : ∀ t, (T.height (around 0 r t) : ℂ) ≠ 0) :
    Continuous (fun t => T.displacement (around 0 r t)) := by
  unfold displacement
  apply Continuous.div _ _ hn
  · unfold lin around; fun_prop
  · unfold height around; fun_prop

theorem displacement_winds {r : ℝ} (hr : 0 < r)
    (hw : Winds (fun t => (T.height (around 0 r t) : ℂ)) 0) :
    Winds (fun t => T.displacement (around 0 r t)) (sgn T.det) := by
  have hn : cross ⟨T.a, T.c⟩ ⟨T.b, T.d⟩ = T.det := by simp [cross, det, mul_comm]
  have h := (lin_center (hn.trans_ne T.regular) hr).div hw
  rw [hn, sub_zero] at h
  exact h

end Axes

variable {P : Type} {n : ℕ} {f g : Form} (D : Chart P n f g) (i : P)

theorem orientation (T : Axes) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Winds (fun t => T.target (D.center i) f g (around 0 r t)) (sgn T.det * D.degree i) := by
  filter_upwards [T.height_winds.filter_mono nhdsWithin_le_nhds,
    (T.displacement_small (D.positive i)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r hw hs hpos
  have hl : T.displacement (around 0 r 1) = T.displacement (around 0 r 0) := by rw [around_closed]
  have he := loop_sign D i (T.displacement_cont hw.1) hl (show T.det ≠ 0 from T.regular)
    (T.displacement_winds hpos hw) hs
  have hh (t) := T.target_eq (D.center i) hf hg (around 0 r t)
    (Complex.ofReal_ne_zero.mp (hw.1 t))
  simpa only [hh, mul_zero, zero_add] using (hw.pow n).mul he

end ForgetDB.Harmonics.Signed.Gichev
