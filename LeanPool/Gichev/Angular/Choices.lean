/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Frame
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Existence of frames at all poles and uniqueness of the Fourier coefficients. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Angular.Cartesian
open Signed (Space Sphere)
open scoped InnerProductSpace

/-- Reflect the standard frame across the bisecting plane. -/
def frames : Law.Frames := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let L (u : Sphere) := Submodule.reflection (ℝ ∙ (e 2 - u.val))ᗮ
  refine ⟨fun u => L u ∘ e, fun u => e.orthonormal.comp_linearIsometryEquiv (L u), ?_⟩
  intro u
  change L u (e 2) = u.val
  apply Submodule.reflection_sub
  rw [e.orthonormal.1]
  simp

/-- The selected frame can be prescribed at the point under study. -/
theorem frame_extends (u : Sphere) (e : Fin 3 → Space) (ho : Orthonormal ℝ e)
    (hn : e 2 = u.val) : ∃ T : Law.Frames, T.axis u = e := by
  classical
  refine ⟨⟨fun v => if v = u then e else frames.axis v, ?_, ?_⟩, ite_eq_left rfl⟩
  · intro v
    split
    · exact ho
    · exact frames.ortho _
  · intro v
    split
    · subst v
      exact hn
    · exact frames.north _

variable {n : ℕ} {f : R} {A B : Fin n → Coeff}

/-- Equality on the sphere fixes the two coefficients of every frequency. -/
theorem Represents.unique (ha : Represents n f A) (hb : Represents n f B) : A = B := by
  have he (C : Fin n → Coeff) : (∑ i, dot (A i) (C i)) = ∑ i, dot (B i) (C i) := by
    rw [← inner_harmonic, ← inner_harmonic, inner, inner, sphere, sphere]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    intro h hh
    apply congrArg average
    funext t
    rw [← ha h hh t, hb h hh t]
  funext i
  have hd (c : Coeff) : dot (A i) c = dot (B i) c := by
    specialize he (fun j => if j = i then c else ⟨0, 0⟩)
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at he
    · simpa using he
    · intro j _ hj
      simp [hj, dot]
    · simp
    · intro j _ hj
      simp [hj, dot]
    · simp
  have ha' : (A i).a = (B i).a := by simpa [dot] using hd ⟨1, 0⟩
  have hb' : (A i).b = (B i).b := by simpa [dot] using hd ⟨0, 1⟩
  exact congrArg₂ Coeff.mk ha' hb'

end ForgetDB.Harmonics.Angular.Cartesian
