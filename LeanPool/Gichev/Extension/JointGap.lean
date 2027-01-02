/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.TwoTilts

/-!
# Separation of deformed roots for unequal degrees
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

open Polynomial ForgetDB.Harmonics.Angular
variable {n m : ℕ} {c d : ℝ}

/-- A common deformed root at nonzero tilt must be a nondegenerate odd-degree crossing. -/
def safe (n m : ℕ) (c d : ℝ) (w : W) : Prop :=
  let (e, t, R, x) := w
  e ≠ 0 → deform (L n) e t R (c * x) = 0 → deform (L m) e t R (d * x) = 0 →
    Odd n ∧ Odd m ∧ t = 0 ∧ x = 0 ∧ sepSlope n m c d e t R ≠ 0 ∧ slope (L n) e t R ≠ 0

lemma near (h : n ≠ m) (cd : c ≠ d) (r A B : ℝ) : ∀ᶠ w in 𝓝 ((0, r, A, B) : W), safe n m c d w := by
  by_cases hn : (L n).eval r = 0
  case neg =>
    have C1 : Continuous (fun w : W => deform (L n) w.1 w.2.1 w.2.2.1 (c * w.2.2.2)) := by
      unfold deform twist quad; fun_prop
    filter_upwards [C1.continuousAt.eventually_ne (x:=(0, r, A, B)) (y:=0)
      (by simpa [deform] using hn)] with w hw
    exact fun _ hz => absurd hz hw
  by_cases hm : (L m).eval r = 0
  case neg =>
    have C1 : Continuous (fun w : W => deform (L m) w.1 w.2.1 w.2.2.1 (d * w.2.2.2)) := by
      unfold deform twist quad; fun_prop
    filter_upwards [C1.continuousAt.eventually_ne (x:=(0, r, A, B)) (y:=0)
      (by simpa [deform] using hm)] with w hw
    exact fun _ _ hz => absurd hz hw
  by_cases hr : r = 0
  · subst r
    have c1 : Continuous (fun w : W => slope (L n) w.1 w.2.1 w.2.2.1) := by
      unfold slope quad; fun_prop
    have c2 : Continuous (fun w : W => sepSlope n m c d w.1 w.2.1 w.2.2.1) := by
      unfold sepSlope slope quad; fun_prop
    have hn' := zero_odd hn
    have hm' := zero_odd hm
    filter_upwards [c1.continuousAt.eventually_ne (x:=(0, 0, A, B)) (y:=0)
      (by simpa [slope] using simple hn), c2.continuousAt.eventually_ne
      (x:=(0, 0, A, B)) (y:=0) (sepSlope_nonzero cd hn' hm' A)] with w h₁ h₂
    rcases w with ⟨e, t, R, x⟩
    intro he hp hq
    obtain ⟨ht, hx⟩ := zero_forced hn' hm' he h₂ h₁ hp hq
    exact ⟨hn', hm', ht, hx, h₂, h₁⟩
  have D : Continuous (fun w : W => (sec (L n) r).eval w.2.1) := by fun_prop
  have D0 : (sec (L n) r).eval r ≠ 0 := by rw [sec_at];exact simple hn
  have C : ContinuousAt (fun w : W => gap n m r w.1 w.2.1 w.2.2.1 (c * w.2.2.2) (d * w.2.2.2))
      (0, r, A, B) := by
    unfold gap rescale corr twist quad
    fun_prop (disch := exact D0)
  filter_upwards [D.continuousAt.eventually_ne (x:=(0, r, A, B)) (y:=0) D0,
    C.eventually_ne (gap_ne h hr hn hm A (c * B) (d * B))] with w hD hg
  exact fun he hp hq => absurd (gap_zero hn hm he hD hp hq) hg

theorem separate (h : n ≠ m) (cd : c ≠ d) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ z ∈ ball, safe n m c d (e, z) := by
  apply tube ball_compact
  rintro ⟨r, A, B⟩ _
  exact near h cd r A B

end SplitRoots.Joint
end
