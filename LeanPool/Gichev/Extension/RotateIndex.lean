/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.IntrinsicMode

/-!
# Winding under rotations of the angular variable
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

variable {a : ℝ} {f g f' g' : Form}

lemma shift_winds {F G : ℝ → ℝ} (p : Continuous F) (q : Continuous G)
    (u : Function.Periodic F (2 * π)) (v : Function.Periodic G (2 * π))
    (hw : Winds (w F G) D) (x : ℝ) (ha : a ≠ 0) :
    Winds (w (fun t => a * F (t + x)) (fun t => G (t + x))) (orient a D) := by
  let A (s : I) := 1 - (s : ℝ) + s*|a|
  let L (s : I) := w (fun t => A s * F (t + s * x)) (fun t => G (t + s * x))
  have lc : Continuous (Function.uncurry L) := by
    unfold Function.uncurry L w A
    apply joined_cont <;> fun_prop
  have le (s : I) : L s 1 = L s 0 := by
    simp [L, w, add_comm (2 * π) (s * x), u _, v _]
  have nz (s t : I) : L s t ≠ 0 := by
    have pos : 0 < A s := by
      unfold A
      rcases s.property.1.eq_or_lt with h0|hs
      · simp [←h0]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos hs (abs_pos.mpr ha))
    let θ := 2 * π * t + s * x
    let j : ℤ := ⌊θ / (2 * π)⌋
    let r : I := ⟨Int.fract (θ / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have e : θ = 2 * π * r + j * (2 * π) := by
      change θ = 2 * π * (θ / (2 * π) - j) + j * (2 * π)
      rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne'];ring
    intro h
    have hu := (mul_eq_zero.mp (show A s * F θ = 0 from congrArg Complex.re h)).resolve_left pos.ne'
    have hv : G θ = 0 := congrArg Complex.im h
    rw [e, ←zsmul_eq_mul, u.zsmul j _] at hu
    rw [e, ←zsmul_eq_mul, v.zsmul j _] at hv
    exact hw.1 r (Complex.ext hu hv)
  have z : L 0 = w F G := by funext t;simp [L, A, w]
  rw [←z, winds_homotopy L lc le nz] at hw
  unfold orient
  split_ifs with hp
  · simpa [L, A, abs_of_pos hp] using hw
  have E : (fun t => (-1 : ℂ) * starRingEnd ℂ (L 1 t)) =
      w (fun t => a * F (t + x)) (fun t => G (t + x)) := by
    funext t;apply Complex.ext <;> simp [L, A, w, abs_of_nonpos (not_lt.mp hp)]
  rw [←E]
  simpa only [zero_add] using (Winds.const (show (-1 : ℂ) ≠ 0 by norm_num)).mul hw.conj

lemma roll_degree (x a : ℝ) (ha : a ≠ 0)
    (hf : Harmonic n f) (zf : onChart f 0 = 0)
    (hg : Harmonic n g) (zg : onChart g 0 = 0)
    (u : ∀ s t, eval (polarPoint s t) f' = a * eval (polarPoint s (t + x)) f)
    (v : ∀ s t, eval (polarPoint s t) g' = eval (polarPoint s (t + x)) g)
    (h : Degree f g D) : Degree f' g' (orient a D) := by
  obtain ⟨U, hu, eu⟩ := all_forms hf zf
  obtain ⟨V, hv, ev⟩ := all_forms hg zg
  unfold Models at eu ev
  filter_upwards [h] with s h
  have E : polarTrace f g s = w (series n U s) (series n V s) := by
    funext t;exact Complex.ext (eu _ _) (ev _ _)
  rw [E] at h
  have E' : polarTrace f' g' s =
    w (fun t => a * series n U s (t + x)) (fun t => series n V s (t + x)) := by
    funext t; simp only [polarTrace, w, u, v, eu, ev]; norm_num
  rw [E']
  exact shift_winds (regular hu s).1 (regular hv s).1 (regular hu s).2 (regular hv s).2 h x ha

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
