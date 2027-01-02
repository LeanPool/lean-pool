/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.LiftModes
public import LeanPool.Gichev.Three.Uniform

/-!
# Transverse examples for unequal degrees
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

/-- Restrict `f` to the line through `(x, y, t)` in direction `(i, j, k)`. -/
def Trace (f : V) (x y t i j k : ℝ) :=
  fun s : ℝ => f (x + s * i) (y + s * j) (t + s * k)

/-- The only tangent direction annihilating both directional derivatives is zero. -/
def Regular (f g : V) (x y t : ℝ) :=
  ∀ i j k : ℝ, x * i + y * j + t * k = 0 →
    HasDerivAt (Trace f x y t i j k) 0 0 → HasDerivAt (Trace g x y t i j k) 0 0 →
    i = 0 ∧ j = 0 ∧ k = 0

lemma line (x k : ℝ) : HasDerivAt (fun s : ℝ => x + s * k) k 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const k).const_add x)

@[fun_prop] lemma diff_eval (p : ℝ[X]) {t : ℝ → ℝ} (h : Differentiable ℝ t) :
    Differentiable ℝ (fun x => p.eval (t x)) :=
  (show Differentiable ℝ (fun x => p.eval x) from fun x => (p.hasDerivAt x).differentiableAt).comp h

lemma derivF {n : ℕ} (h : Odd n) (y e c i j k : ℝ) :
    HasDerivAt (Trace (F n e c) 0 y 0 i j k)
      (k * slope (L n) e 0 (0 ^ 2 - y ^ 2) + e ^ 3 * (c * i) * (L n).derivative.eval 0) 0 := by
  let S := fun s : ℝ => slope (L n) e (0 + s * k) ((0 + s * i) ^ 2 - (y + s * j) ^ 2)
  have ds : Differentiable ℝ S := by unfold S slope quad;fun_prop
  have H := ((line 0 k).mul (ds 0).hasDerivAt).add
    ((((line 0 i).const_mul c).const_mul (e ^ 3)).mul
      (((L n).derivative.hasDerivAt (0 + 0 * k)).comp (h:=fun s => 0 + s * k) 0 (line 0 k)))
  unfold Trace F
  simp only [factor (vanishes h)]
  simpa [S, Function.comp_def] using! H

lemma transverse {n m : ℕ} {e y : ℝ} (hn : Odd n) (hm : Odd m) (he : e ≠ 0)
    (hy : y ≠ 0) (hs : slope (L m) e 0 (0 ^ 2 - y ^ 2) ≠ 0) :
    Regular (F n e 1) (F m e 0) 0 y 0 := by
  intro i j k ht h1 h2
  have A := (derivF hn y e 1 i j k).unique h1
  have B := (derivF hm y e 0 i j k).unique h2
  simp only [zero_mul, mul_zero, add_zero] at B
  have hk := (mul_eq_zero.mp B).resolve_right hs
  subst k
  simp only [zero_mul, zero_add, one_mul] at A
  simp only [zero_mul, zero_add, add_zero] at ht
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp A).resolve_right (simple (vanishes hn)))).resolve_left
    (pow_ne_zero 3 he), (mul_eq_zero.mp ht).resolve_left hy, rfl⟩

/-- All common zeros on the unit sphere are regular and form the two points on the y-axis if `P`
holds, or the empty set otherwise. -/
def exactPair (f g : V) (P : Prop) : Prop :=
  ∀ x y t, Unit3 x y t →
    ((f x y t = 0 ∧ g x y t = 0) ↔ P ∧ t = 0 ∧ x = 0) ∧
    (f x y t = 0 → g x y t = 0 → Regular f g x y t)

theorem explicit_unequal {n m : ℕ} (h : n ≠ m) :
    ∃ e, exactPair (F n e 1) (F m e 0) (Odd n ∧ Odd m) := by
  obtain ⟨e, he, hu⟩ := uniform h
  refine ⟨e, ?_⟩
  intro x y t H
  unfold Unit3 at H
  have ht : t ∈ box := by
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hx : x ∈ box := by
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg y]
  have hR : x ^ 2 - y ^ 2 ∈ box := by
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg t]
  have S := hu t ht _ hR _ hx
  simp only [safe] at S
  simp only [F, one_mul, zero_mul]
  constructor
  · constructor
    · rintro ⟨hp, hq⟩
      obtain ⟨a, b, c, d, _⟩ := S he hp hq
      exact ⟨⟨a, b⟩, c, d⟩
    rintro ⟨⟨hn, hm⟩, rfl, rfl⟩
    simp [factor (vanishes hn), factor (vanishes hm)]
  intro hp hq
  obtain ⟨hn, hm, ht0, hx0, hs⟩ := S he hp hq
  subst x t
  have hy : y ≠ 0 := by intro h0;rw [h0] at H;norm_num at H
  simpa [F] using transverse hn hm he hy hs

theorem realize_unequal {n m : ℕ} (h : n ≠ m) :
    ∃ f g, Represents n f ∧ Represents m g ∧ exactPair f g (Odd n ∧ Odd m) := by
  obtain ⟨e, he⟩ := explicit_unequal h
  exact ⟨_, _, is_harmonic _ _ _, is_harmonic _ _ _, he⟩

end SplitRoots
