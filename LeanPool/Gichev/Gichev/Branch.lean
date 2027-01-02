/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Compact
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
/-!
# Tangents to regular branches of a nodal set
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

/-- A parameter together with two affine coordinates. -/
abbrev Ambient (K : Type) := K × K × K

section
variable {K : Type} [NontriviallyNormedField K]
/-- Extract the indicated spatial coordinate, with zero variation in the last homogeneous
coordinate. -/
def ax (i : Fin 3) : (Ambient K →L[K] K) :=
  if i = 0 then (ContinuousLinearMap.fst K K K).comp (ContinuousLinearMap.snd K K (K × K))
  else if i = 1 then (ContinuousLinearMap.snd K K K).comp (ContinuousLinearMap.snd K K (K × K))
  else 0

/-- The spatial differential of the dehomogenized polynomial, ignoring parameter variation. -/
def df (f : Poly K) (z : K × K) : Ambient K →L[K] K :=
  eval (pt z) (pderiv 0 f) • ax 0 + eval (pt z) (pderiv 1 f) • ax 1

theorem df_apply (f : Poly K) (z : K × K) (v : Ambient K) :
    df f z v = eval (pt z) (pderiv 0 f) * v.2.1 + eval (pt z) (pderiv 1 f) * v.2.2 := by
  simp [df, ax]

theorem strict_eval (p : Poly K) (z : Ambient K) :
    HasStrictFDerivAt (fun w : Ambient K => eval (pt w.2) p) (df p z.2) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
             have he : df (C c) z.2 = 0 := by
               apply ContinuousLinearMap.ext; intro v
               simp [df_apply]
             simp only [he, eval_C]
             exact hasStrictFDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    apply ContinuousLinearMap.ext; intro v
    simp [df_apply]
    ring
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun w : Ambient K => pt w.2 i) (ax (K := K) i) z := by
      fin_cases i
      · exact (ax (K := K) 0).hasStrictFDerivAt
      · exact (ax (K := K) 1).hasStrictFDerivAt
      · exact hasStrictFDerivAt_const _ _
    simp only [map_mul, eval_X]
    convert hp.mul hX using 1
    apply ContinuousLinearMap.ext; intro v
    fin_cases i <;> simp [df_apply, ax, pt, pderiv_X] <;> ring
end

variable {n : ℕ} {f g : CForm} {s : ℂ}

/-- The common affine zeros of both members of the pencil at parameter `t`. -/
def Root (n : ℕ) (f g : CForm) (t : ℂ) :=
  zeroAt (pencil n 0 f t) (pencil n 1 g t)

/-- Record the parameter alongside the two polynomial values in the affine chart. -/
def track (n : ℕ) (f g : CForm) (w : Ambient ℂ) : Ambient ℂ :=
  (w.1, eval (pt w.2) (pencil n 0 f w.1), eval (pt w.2) (pencil n 1 g w.1))

theorem track_eq (w : Ambient ℂ) : track n f g w = (w.1, 0) ↔ Root n f g w.1 w.2 := by
  simp [track, Root, zeroAt, Prod.ext_iff]

/-- Differential of a pencil member with respect to the parameter and both chart coordinates. -/
def tangent (n : ℕ) (j : Fin 3) (f : CForm) (w : Ambient ℂ) :=
  df (grid n j) w.2 + w.1 • df f w.2 +
    eval (pt w.2) f • ContinuousLinearMap.fst ℂ ℂ CPoint

theorem tangent_apply (j : Fin 3) (w v : Ambient ℂ) (hv : v.1 = 0) :
    tangent n j f w v = df (pencil n j f w.1) w.2 v := by
  simp [tangent, pencil, df_apply, hv]
  ring

theorem has_tangent (j : Fin 3) (w : Ambient ℂ) :
    HasStrictFDerivAt (fun v : Ambient ℂ => eval (pt v.2) (pencil n j f v.1))
      (tangent n j f w) w := by
  have he := (strict_eval (grid n j) w).add
    ((ContinuousLinearMap.fst ℂ ℂ CPoint).hasStrictFDerivAt.mul (strict_eval f w))
  simpa only [pencil, map_add, map_mul, eval_C, tangent, add_assoc, Pi.add_def,
    Pi.mul_def] using! he

theorem regular (hs : s ∉ bad n f g) {x : CPoint} (hx : Root n f g s x) :
    eval (pt x) (jac (pencil n 0 f s) (pencil n 1 g s)) ≠ 0 := by
  intro he
  exact hs ⟨pt x, fun hz => by have := congrFun hz 2; simp [pt] at this,
    hx.1, hx.2, by rw [he, mul_zero]⟩

theorem branch (hs : s ∉ bad n f g) (x : CPoint) (hx : Root n f g s x) :
    ∃ r : ℂ → CPoint, Tendsto r (𝓝 s) (𝓝 x) ∧ (∀ᶠ t in 𝓝 s, Root n f g t (r t)) ∧
      ∀ᶠ w in 𝓝 (s, x), Root n f g w.1 w.2 → w.2 = r w.1 := by
  let w := (s, x)
  let A := (ContinuousLinearMap.fst ℂ ℂ CPoint).prod
    ((tangent n 0 f w).prod (tangent n 1 g w))
  have hk : A.toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro v hv
    have hu : v.1 = 0 := congrArg Prod.fst hv
    have h₀ : tangent n 0 f w v = 0 := congrArg (fun y : Ambient ℂ => y.2.1) hv
    have h₁ : tangent n 1 g w v = 0 := congrArg (fun y : Ambient ℂ => y.2.2) hv
    rw [tangent_apply _ _ _ hu, df_apply] at h₀ h₁
    have hj := regular hs hx
    simp only [jac, map_sub, map_mul] at hj
    let a := pencil n 0 f s
    let b := pencil n 1 g s
    let J := eval (pt x) (jac a b)
    have hn : J ≠ 0 := by simpa [J, jac, a, b] using hj
    refine Prod.ext hu (Prod.ext (mul_eq_zero.mp (show J * v.2.1 = 0 from ?_) |>.resolve_left hn)
      (mul_eq_zero.mp (show J * v.2.2 = 0 from ?_) |>.resolve_left hn))
    · simp only [J, jac, map_sub, map_mul, a, b]
      dsimp only [w] at h₀ h₁
      linear_combination eval (pt x) (pderiv 1 b) * h₀ - eval (pt x) (pderiv 1 a) * h₁
    · simp only [J, jac, map_sub, map_mul, a, b]
      dsimp only [w] at h₀ h₁
      linear_combination eval (pt x) (pderiv 0 a) * h₁ - eval (pt x) (pderiv 0 b) * h₀
  let E := ContinuousLinearEquiv.ofBijective A hk (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)))
  have ht : HasStrictFDerivAt (track n f g) E.toContinuousLinearMap w :=
    (ContinuousLinearMap.fst ℂ ℂ CPoint).hasStrictFDerivAt.prodMk
      ((has_tangent 0 w).prodMk (has_tangent 1 w))
  let inv := ht.localInverse (track n f g) E w
  have hw : track n f g w = (s, 0) := (track_eq w).mpr hx
  have ht' : Tendsto (fun t : ℂ => (t, (0 : CPoint))) (𝓝 s) (𝓝 (track n f g w)) := by
    rw [hw]; exact tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun t => (inv (t, 0)).2, continuous_snd.continuousAt.tendsto.comp
    (ht.localInverse_tendsto.comp ht'), ?_, ?_⟩
  · filter_upwards [ht'.eventually ht.eventually_right_inverse] with t he
    have eq : track n f g (inv (t, 0)) = (t, 0) := he
    have hh : (inv (t, 0)).1 = t := congrArg Prod.fst eq
    simpa only [hh] using (track_eq (n := n) (f := f) (g := g) (inv (t,
      0))).mp (eq.trans (by rw [hh]))
  · filter_upwards [ht.eventually_left_inverse] with y he
    intro hy
    rw [(track_eq y).mpr hy] at he
    exact congrArg Prod.snd he.symm

end ForgetDB.Harmonics.Signed.Gichev
