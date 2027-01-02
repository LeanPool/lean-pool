/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SignedPhase
public import LeanPool.Gichev.Three.SeparateRays

/-!
# Sign of the index for separated leading forms
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

/-- Explicit sign with normalized first leading form Im(z^k) and a positive
    amplitude times cos(l t - u) as the second leading form. -/
theorem separated_sign {k l : ℕ} {u b : ℝ} {D : ℤ} {C : ℂ} {U V : ℂ → ℝ}
    (hk : k > 0) (hl : l > 0) (sep : Separate k l C)
    (hu : Leading U k 1) (hv : Leading V l C) (h : LocalDegree (couple U V) D)
    (hb : b > 0) (e : ∀ x, piece l C (phase x) = b * rot l u x) :
    let g := k.gcd l
    let a := k / g
    let c := l / g
    (D : ℝ) = if a%2 = 1 ∧ c%2 = 1
      then -(g : ℝ) * (-1 : ℝ) ^ ((a - 1) / 2) * sgn (cos (a * u)) else 0 := by
  have hw := leading_loop hk hl sep hu hv h
  rw [funext e] at hw
  have s (x : ℝ) (hx : sn k x = 0) : 0 < b * rot l u x * rot l u x := by
    have nz : rot l u x ≠ 0 := by
      intro he;apply sep x hx;simpa only [he, mul_zero] using e x
    rw [mul_assoc]
    exact mul_pos hb (mul_self_pos.mpr nz)
  have t := (replaceY (sn_loop k)
    (Loop.mul (F:=fun _ => b) ⟨continuous_const, rfl⟩ (rot_loop l u)) (rot_loop l u) s).mp hw
  dsimp only
  rw [Quadrants.cosine_sign hk t]
  unfold Quadrants.answer
  split <;> ring

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
