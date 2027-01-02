/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Period

/-!
# Winding under deformations that preserve crossing signs
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

/-- A continuous real coordinate whose values at zero and one full turn agree. -/
def Loop (F : ℝ → ℝ) : Prop := Continuous F ∧ F (2 * π) = F 0
variable {F G K A B S H : ℝ → ℝ} {D : ℤ}

lemma Loop.add (f : Loop F) (g : Loop G) : Loop (fun x => F x + G x) :=
  ⟨f.1.add g.1, by simp only [f.2, g.2]⟩
lemma Loop.mul (f : Loop F) (g : Loop G) : Loop (fun x => F x * G x) :=
  ⟨f.1.mul g.1, by simp only [f.2, g.2]⟩
lemma Loop.sub (f : Loop F) (g : Loop G) : Loop (fun x => F x - G x) :=
  ⟨f.1.sub g.1, by simp only [f.2, g.2]⟩

lemma replaceY (f : Loop F) (g : Loop G) (k : Loop K)
    (h : ∀ t, F t = 0 → 0 < G t * K t) :
    Winds (w F G) D ↔ Winds (w F K) D := by
  let L (u : I) := w F (fun t => (1 - (u : ℝ)) * G t + u * K t)
  have hc : Continuous (Function.uncurry L) := by
    have cf := f.1; have cg := g.1; have ck := k.1
    apply joined_cont <;> fun_prop
  have he (u) : L u 1 = L u 0 := by simp [L, w, f.2, g.2, k.2]
  have hn (u t) : L u t ≠ 0 := by
    intro ht
    let x := 2 * π * (t : ℝ)
    have hx : F x = 0 := congrArg Complex.re ht
    have hy : (1 - (u : ℝ)) * G x + u * K x = 0 := congrArg Complex.im ht
    have p := h x hx
    have one : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.property.2
    have two := u.property.1
    rcases two.eq_or_lt with h0|h0
    · rw [←h0] at hy;simp at hy;simp [hy] at p
    have H := mul_pos h0 p
    nlinarith [mul_nonneg one (sq_nonneg (G x)), congrArg (fun y => y * G x) hy]
  have z : L 0 = w F G := by funext t;simp [L, w]
  have o : L 1 = w F K := by funext t;simp [L, w]
  rw [←z, ←o];exact winds_homotopy L hc he hn

lemma swap {D : ℤ} (h : Winds (w F G) D) : Winds (w G F) (-D) :=
  trace_swap (F:=fun _ => F) (G:=fun _ => G) (s:=0) h
lemma replaceX (f : Loop F) (g : Loop G) (k : Loop K)
    (h : ∀ t, F t = 0 → 0 < G t * K t) :
    Winds (w G F) D ↔ Winds (w K F) D := by
  constructor
  · intro hw;simpa using swap ((replaceY f g k h).mp (swap hw))
  intro hw;simpa using swap ((replaceY f g k h).mpr (swap hw))

lemma mirror_zero (a : Loop A) (b : Loop B) (ma : ∀ x, A (2 * π - x) = A x)
    (mb : ∀ x, B (2 * π - x) = B x) (nz : ∀ x, A x = 0 → B x ≠ 0) :
    Winds (w A B) 0 := by
  let L (s t : I) : ℂ :=
    ⟨A (π + s * (2 * π * t - π)), B (π + s * (2 * π * t - π))⟩
  have hc : Continuous (Function.uncurry L) :=
    joined_cont (a.1.comp (by fun_prop)) (b.1.comp (by fun_prop))
  have he (s) : L s 1 = L s 0 := by
    unfold L
    rw [show π + (s : ℝ) * (2 * π * ↑(1 : I) - π) =
      2 * π - (π + s * (2 * π * ↑(0 : I) - π)) by simp; ring, ma, mb]
  have nd (x : ℝ) : (⟨A x, B x⟩ : ℂ) ≠ 0 :=
    fun h => nz x (congrArg Complex.re h) (congrArg Complex.im h)
  have z : L 0 = fun _ => (⟨A π, B π⟩ : ℂ) := by funext t;simp [L]
  have o : L 1 = w A B := by funext t;simp [L, w]
  rw [←o, ←winds_homotopy L hc he (fun _ _ => nd _), z]
  exact Winds.const (nd _)

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
