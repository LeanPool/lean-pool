/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Intermediate

/-!
# Exchanging and folding angular frequencies in a winding computation
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Quadrants
variable {k l m : ℕ} {u : ℝ} {D : ℤ}

lemma away (hk : k > 0) (hw : Winds (w (sn k) (rot l u)) D) :
    ∀ x, sn k x = 0 → rot l u x ≠ 0 := by
  apply trace_nonzero (r:=1) (D:=D) (V:=fun _ => rot l u) hk
  · intro x
    simp [rot, mul_add, add_sub_right_comm (l * x) _ u, cos_add_nat_mul_two_pi]
  simpa using hw

lemma translate {V : ℝ → ℝ} (cv : Continuous V)
    (per : ∀ x, V (x + 2 * π) = V x) (hw : Winds (w (sn k) V) D) (α : ℝ) :
    Winds (w (fun x => sn k (α + x)) (fun x => V (α + x))) D := by
  let L (s : I) := w (fun x => sn k (s * α + x)) (fun x => V (s * α + x))
  have hc : Continuous (Function.uncurry L) := by
    apply joined_cont
    · unfold sn;fun_prop
    fun_prop
  have he (s) : L s 1 = L s 0 := by
    simp [L, w, sn, per, mul_add, sin_add_nat_mul_two_pi]
  have hn : ∀ x, sn k x = 0 → V x ≠ 0 := by
    intro x h
    let j : ℤ := ⌊x / (2 * π)⌋
    let t : I := ⟨Int.fract (x / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have e : x = 2 * π * t + j * (2 * π) := by
      change x = 2 * π * (x / (2 * π) - j) + j * (2 * π)
      rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne'];ring
    have hv : Function.Periodic V (2 * π) := per
    rw [e, sn, mul_add, show (k : ℝ) * (j * (2 * π)) = ↑((k : ℤ) * j) * (2 * π) by push_cast;ring,
      sin_add_int_mul_two_pi] at h
    rw [e, ←zsmul_eq_mul, hv.zsmul j (2 * π * t)]
    intro hz
    exact hw.1 t (Complex.ext h hz)
  have nz (s t) : L s t ≠ 0 := fun h =>
    hn _ (congrArg Complex.re h) (congrArg Complex.im h)
  have z : L 0 = w (sn k) V := by funext t;simp [L, w]
  rw [←z, winds_homotopy L hc he nz] at hw
  simpa [L] using hw

/-- Phase after interchanging two angular frequencies and translating the angle. -/
def shiftedPhase (k l : ℕ) (u : ℝ) := π / 2 - k * ((u - π / 2) / l)

lemma exchange (hl : l > 0) (hw : Winds (w (sn k) (rot l u)) D) :
    Winds (w (sn l) (rot k (shiftedPhase k l u))) (-D) := by
  let x := (u - π / 2) / l
  have e : (fun t => rot l u (x + t)) = sn l := by
    funext t
    rw [rot, sn, show (l : ℝ) * (x + t) - u = l * t - π / 2 by unfold x;field_simp;ring,
      cos_sub_pi_div_two]
  have f : (fun t => sn k (x + t)) = rot k (shiftedPhase k l u) := by
    funext t
    rw [rot, sn, shiftedPhase,
      show (k : ℝ) * t - (π / 2 - k * ((u - π / 2) / l)) =
        k * (x + t) - π / 2 by unfold x;ring,
      cos_sub_pi_div_two]
  have per : ∀ t, rot l u (t + 2 * π) = rot l u t := fun t => by
    simp [rot, mul_add, add_sub_right_comm (l * t) _ u, cos_add_nat_mul_two_pi]
  rw [←e, ←f]
  exact swap (translate (rot_loop l u).1 per hw x)

lemma fold (hk : k > 0) (hw : Winds (w (sn k) (rot l u)) D)
    {v : ℝ} (h : (m + l = 2 * k ∧ v = -u) ∨ (l = m + 2 * k ∧ v = u)) :
    Winds (w (sn k) (rot m v)) D := by
  apply (replaceY (sn_loop k) (rot_loop l u) (rot_loop m v) ?_).mp hw
  intro t ht
  have hn := away hk hw _ ht
  obtain ⟨i, hi⟩ := Real.sin_eq_zero_iff.mp ht
  have eq : rot m v t = rot l u t := by
    unfold rot
    rcases h with ⟨h, hh⟩|⟨h, hh⟩ <;> rw [hh]
    · have h' : (m : ℝ) + l = 2 * k := by exact_mod_cast h
      rw [show (m : ℝ) * t- -u = -(l * t - u) + i * (2 * π) by linear_combination t * h' - 2 * hi,
        cos_add_int_mul_two_pi, cos_neg]
    have h' : (l : ℝ) = m + 2 * k := by exact_mod_cast h
    rw [show (l : ℝ) * t - u = m * t - u + i * (2 * π) by
      linear_combination t * h' - 2 * hi, cos_add_int_mul_two_pi]
  rw [eq]; exact mul_self_pos.mpr hn

end Quadrants
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
