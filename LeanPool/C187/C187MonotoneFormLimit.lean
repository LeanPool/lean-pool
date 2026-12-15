/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MonotoneFormSolutions

/-! Recovery of the limit weak equation on the limiting form domain. -/

@[expose] public section

open Filter
open scoped Topology

namespace C187.PassB

private theorem eq_of_quadratic_upper {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b) : a = 0 := by
  have hd : 0 < b + 1 := by linarith
  have ht := mul_le_mul_of_nonneg_right (h (a / (b + 1))) (sq_nonneg (b + 1))
  have hnum : 2 * a ^ 2 * (b + 1) ≤ a ^ 2 * b := by
    calc
      _ = (2 * (a / (b + 1)) * a) * (b + 1) ^ 2 := by
        field_simp [hd.ne']
      _ ≤ ((a / (b + 1)) ^ 2 * b) * (b + 1) ^ 2 := ht
      _ = _ := by field_simp [hd.ne']
  by_contra hne
  have hcontr : 0 < a ^ 2 * (b + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
  nlinarith only [hnum, hcontr]

private theorem monotone_form_solution_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (f : E →L[ℝ] ℝ) (u : E) (hu : ∀ v, B u v = f v) (v : E) :
    2 * f v - B v v ≤ f u := by
  have h := hp (v - u)
  rw [map_sub B v u] at h
  change 0 ≤ B v (v - u) - B u (v - u) at h
  rw [map_sub (B v), map_sub (B u), hs v u, hu v, hu u] at h
  linarith

/-- If the strong limit lies in the increasing forms' limiting domain, it
satisfies the exact limiting weak equation on every test in that domain. -/
theorem monotone_form_limit_weak_solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    (J : F →ₗ[ℝ] E) (B : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (Blim : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hsym : ∀ n x y, B n x y = B n y x) (hpsd : ∀ n x, 0 ≤ B n x x)
    (hmono : ∀ x, Monotone (fun n => B n x x))
    (hlimsym : ∀ x y, Blim x y = Blim y x)
    (hdiag : ∀ v, Tendsto (fun n => B n (J v) (J v)) atTop (𝓝 (Blim v v)))
    (f : E →L[ℝ] ℝ) (u : ℕ → E) (hsol : ∀ n v, B n (u n) v = f v)
    (x : F) (hx : Tendsto u atTop (𝓝 (J x))) :
    ∀ v, Blim x v = f (J v) := by
  have hf : Tendsto (fun n => f (u n)) atTop (𝓝 (f (J x))) :=
    f.continuous.continuousAt.tendsto.comp hx
  have hmax (v : F) : 2 * f (J v) - Blim v v ≤ f (J x) :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hdiag v)) hf
      (Eventually.of_forall fun n => monotone_form_solution_max (B n) (hsym n) (hpsd n)
        f (u n) (hsol n) (J v))
  have hlimit (n : ℕ) : B n (J x) (J x) ≤ f (J x) := by
    have hC : Continuous (fun y : E => B n y y) :=
      (B n).continuous.clm_apply continuous_id
    have hL : Tendsto (fun m => B n (u m) (u m)) atTop (𝓝 (B n (J x) (J x))) :=
      hC.continuousAt.tendsto.comp hx
    apply le_of_tendsto_of_tendsto hL hf
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hmono (u m) hm).trans_eq (hsol m (u m))
  have hxe : Blim x x = f (J x) := by
    have h := le_of_tendsto (hdiag x) (Eventually.of_forall hlimit)
    linarith only [h, hmax x]
  intro v
  have hv : 0 ≤ Blim v v := ge_of_tendsto (hdiag v) (Eventually.of_forall fun n => hpsd n (J v))
  have hs (t : ℝ) :
      2 * t * (f (J v) - Blim x v) ≤ t ^ 2 * Blim v v := by
    have ht := hmax (x + t • v)
    simp only [map_add, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply,
      hxe, hlimsym v x] at ht
    nlinarith only [ht]
  have he := eq_of_quadratic_upper hv hs
  linarith

end C187.PassB
