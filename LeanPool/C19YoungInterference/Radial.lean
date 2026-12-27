/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Refinement
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Derivatives of a freely outgoing radial reference -/

@[expose] public section

namespace YoungInterference.Radial

noncomputable section
open scoped BigOperators Topology

/-- Outgoing spherical wave with inverse-radius spreading and retarded launch time. -/
def pulse (g : ℝ → ℝ) (c t r : ℝ) : ℝ := g (t - r / c) / r

/-- First radial derivative of an outgoing spherical wave. -/
def firstRadius (g g₁ : ℝ → ℝ) (c t r : ℝ) : ℝ :=
  -g₁ (t - r / c) / (c * r) - g (t - r / c) / r ^ 2

/-- Second radial derivative of an outgoing spherical wave. -/
def secondRadius (g g₁ g₂ : ℝ → ℝ) (c t r : ℝ) : ℝ :=
  g₂ (t - r / c) / (c ^ 2 * r) + 2 * g₁ (t - r / c) / (c * r ^ 2) + 2 * g (t - r / c) / r ^ 3

private theorem retarded_deriv (c t r : ℝ) :
    HasDerivAt (fun z : ℝ => t - z / c) (-1 / c) r := by
  simpa [neg_div] using ((hasDerivAt_id r).div_const c).const_sub t

theorem firstTime_hasDerivAt (g : ℝ → ℝ) (g₁ c t r : ℝ)
    (hg : HasDerivAt g g₁ (t - r / c)) :
    HasDerivAt (fun s => pulse g c s r) (g₁ / r) t := by
  simpa [pulse, Function.comp_def] using
    (hg.comp t ((hasDerivAt_id t).sub_const (r / c))).div_const r

theorem firstRadius_hasDerivAt (g g₁ : ℝ → ℝ) (c t r : ℝ) (hr : r ≠ 0)
    (hg : HasDerivAt g (g₁ (t - r / c)) (t - r / c)) :
    HasDerivAt (pulse g c t) (firstRadius g g₁ c t r) r := by
  have hp := (hg.comp r (retarded_deriv c t r)).div (hasDerivAt_id r) hr
  convert hp using 1
  · rfl
  · unfold firstRadius
    simp only [Function.comp_apply, id_eq, div_eq_mul_inv, mul_inv_rev]
    field_simp [hr]

theorem secondRadius_hasDerivAt (g g₁ g₂ : ℝ → ℝ) (c t r : ℝ)
    (hc : c ≠ 0) (hr : r ≠ 0)
    (hg : HasDerivAt g (g₁ (t - r / c)) (t - r / c))
    (hg₁ : HasDerivAt g₁ (g₂ (t - r / c)) (t - r / c)) :
    HasDerivAt (firstRadius g g₁ c t) (secondRadius g g₁ g₂ c t r) r := by
  have ha := ((hg₁.comp r (retarded_deriv c t r)).neg).div
    ((hasDerivAt_id r).const_mul c) (mul_ne_zero hc hr)
  have hb := (hg.comp r (retarded_deriv c t r)).div
    ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
  convert ha.sub hb using 1
  · rfl
  · unfold secondRadius
    simp only [Function.comp_apply, Pi.pow_apply, id_eq, Pi.neg_apply]
    field_simp [hc, hr]
    ring

theorem radial_wave_equation (g g₁ g₂ : ℝ → ℝ) (c t r : ℝ)
    (hc : c ≠ 0) (hr : r ≠ 0) :
    g₂ (t - r / c) / r =
      c ^ 2 * (secondRadius g g₁ g₂ c t r + (2 / r) * firstRadius g g₁ c t r) := by
  unfold firstRadius secondRadius
  field_simp
  ring

/-- Real coordinates enter through the radius. The radial Hessian uses the
first and second radial derivatives and has the three-dimensional trace. -/
def spatialHessian (x : Fin 3 → ℝ) (r A B : ℝ) : C19Core.CoarseGraining.Hessian :=
  fun i j => (B - A / r) / r ^ 2 * (x i * x j) + if i = j then A / r else 0

theorem trace_spatialHessian (x : Fin 3 → ℝ) (r A B : ℝ) (hr : r ≠ 0)
    (hx : ∑ i, (x i) ^ 2 = r ^ 2) :
    C19Core.CoarseGraining.trace (spatialHessian x r A B) = B + 2 * A / r := by
  unfold C19Core.CoarseGraining.trace spatialHessian
  have hs : ∑ i, x i * x i = r ^ 2 := by simpa only [pow_two] using hx
  simp only [ite_true, Finset.sum_add_distrib, ← Finset.mul_sum, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hr]
  ring

theorem outgoing_wave_trace (g g₁ g₂ : ℝ → ℝ) (c t r : ℝ) (x : Fin 3 → ℝ)
    (hc : c ≠ 0) (hr : r ≠ 0) (hx : ∑ i, (x i) ^ 2 = r ^ 2)
    (hg₂ : HasDerivAt g₁ (g₂ (t - r / c)) (t - r / c)) :
    HasDerivAt (fun s => pulse g₁ c s r)
      (c ^ 2 * C19Core.CoarseGraining.trace
        (spatialHessian x r (firstRadius g g₁ c t r) (secondRadius g g₁ g₂ c t r))) t := by
  rw [trace_spatialHessian x r _ _ hr hx]
  rw [show 2 * firstRadius g g₁ c t r / r = (2 / r) * firstRadius g g₁ c t r by ring,
    ← radial_wave_equation g g₁ g₂ c t r hc hr]
  exact firstTime_hasDerivAt g₁ _ c t r hg₂

/-- Differentiate the distance along any straight line through a nonzero point. -/
theorem distance_derivative (x v : Fin 3 → ℝ) (s r : ℝ) (hr : 0 < r)
    (he : ∑ i, (x i + s * v i) ^ 2 = r ^ 2) :
    HasDerivAt (fun a => Real.sqrt (∑ i, (x i + a * v i) ^ 2))
      ((∑ i, (x i + s * v i) * v i) / r) s := by
  have hu (i : Fin 3) : HasDerivAt (fun a => (x i + a * v i) ^ 2)
      (2 * ((x i + s * v i) * v i)) s := by
    convert ((((hasDerivAt_id s).mul_const (v i)).const_add (x i)).pow 2) using 1
    · funext a
      rfl
    · simp only [id_eq]
      ring
  have hh := HasDerivAt.sum (u := Finset.univ) (fun i _ => hu i)
  have hs := hh.sqrt (by
    simp only [Finset.sum_apply, he]
    exact pow_ne_zero 2 hr.ne')
  convert hs using 1
  · funext a
    simp only [Finset.sum_apply]
  · simp only [Finset.sum_apply, he, Real.sqrt_sq hr.le, ← Finset.mul_sum]
    field_simp


/-- Projection of the point on a direction along its Cartesian line. -/
def lineDot (x v : Fin 3 → ℝ) (s : ℝ) : ℝ := ∑ i, (x i + s * v i) * v i

/-- Distance from the radial center along a Cartesian line. -/
def lineRadius (x v : Fin 3 → ℝ) (s : ℝ) : ℝ := Real.sqrt (∑ i, (x i + s * v i) ^ 2)

theorem lineRadius_hasDerivAt (x v : Fin 3 → ℝ) (s : ℝ) (hr : 0 < lineRadius x v s) :
    HasDerivAt (lineRadius x v) (lineDot x v s / lineRadius x v s) s := by
  exact distance_derivative x v s _ hr
    (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

theorem lineDot_hasDerivAt (x v : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (lineDot x v) (∑ i, (v i) ^ 2) s := by
  have h (i : Fin 3) : HasDerivAt (fun z => (x i + z * v i) * v i) ((v i) ^ 2) s := by
    simpa [pow_two, mul_comm] using
      ((((hasDerivAt_id s).mul_const (v i)).const_add (x i)).mul_const (v i))
  convert HasDerivAt.sum (u := Finset.univ) (fun i _ => h i) using 1
  funext z
  simp only [lineDot, Finset.sum_apply]

theorem linear_radial_curvature (g g₁ g₂ : ℝ → ℝ) (c t s : ℝ) (x v : Fin 3 → ℝ)
    (hc : c ≠ 0) (hR : 0 < lineRadius x v s)
    (hg₁ : ∀ y, HasDerivAt g (g₁ y) y)
    (hg₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) :
    let r := lineRadius x v s
    let B := secondRadius g g₁ g₂ c t r
    let A := firstRadius g g₁ c t r
    let d := lineDot x v s
    iteratedDeriv 2 (fun a => pulse g c t (lineRadius x v a)) s =
      B * (d / r) ^ 2 + A * ((∑ i, (v i) ^ 2) / r - d ^ 2 / r ^ 3) := by
  dsimp only
  let r := lineRadius x v s
  let d := lineDot x v s
  let U := fun a => pulse g c t (lineRadius x v a)
  let F := fun a => firstRadius g g₁ c t (lineRadius x v a) *
    (lineDot x v a / lineRadius x v a)
  have hd := lineRadius_hasDerivAt x v s hR
  have hcpos : ∀ᶠ a : ℝ in 𝓝 s, 0 < lineRadius x v a :=
    hd.continuousAt.eventually (lt_mem_nhds hR)
  have he : deriv U =ᶠ[𝓝 s] F := by
    filter_upwards [hcpos] with a ha
    have ht := (firstRadius_hasDerivAt g g₁ c t (lineRadius x v a) ha.ne'
      (hg₁ _)).comp a (lineRadius_hasDerivAt x v a ha)
    exact ht.deriv
  have hr₁ := (secondRadius_hasDerivAt g g₁ g₂ c t r hc hR.ne'
    (hg₁ _) (hg₂ _)).comp s hd
  have hr₂ := (lineDot_hasDerivAt x v s).div hd hR.ne'
  have hh := (hr₁.mul hr₂).congr_of_eventuallyEq he
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hh.deriv]
  change secondRadius g g₁ g₂ c t r * (d / r) * (d / r) +
    firstRadius g g₁ c t r * (((∑ i, (v i) ^ 2) * r - d * (d / r)) / r ^ 2) = _
  have hAlg (R D S A B : ℝ) (hr : R ≠ 0) :
      B * (D / R) * (D / R) + A * ((S * R - D * (D / R)) / R ^ 2) = B * (D / R) ^ 2 + A * (S / R
        - D ^ 2 / R ^ 3) := by
    field_simp [hr]
  exact hAlg r d _ _ _ hR.ne'


/-- Hessian contraction for the physical line through the point. -/
theorem curvature_spatialHessian (x v : Fin 3 → ℝ) (r A B : ℝ) (hr : r ≠ 0) :
    (∑ i, ∑ j, v i * v j * spatialHessian x r A B i j) =
      B * ((∑ i, x i * v i) / r) ^ 2 +
        A * ((∑ i, (v i) ^ 2) / r - (∑ i, x i * v i) ^ 2 / r ^ 3) := by
  simp [spatialHessian, Fin.sum_univ_succ]
  field_simp [hr]
  ring

/-- The three-dimensional Hessian supplied to the sampling theorem is the
actual directional second variation of a radial pulse away from its center. -/
theorem directional_wave_curvature (g g₁ g₂ : ℝ → ℝ) (c t r : ℝ) (x v : Fin 3 → ℝ)
    (hc : c ≠ 0) (hr : 0 < r) (hx : ∑ i, (x i) ^ 2 = r ^ 2)
    (hg₁ : ∀ y, HasDerivAt g (g₁ y) y)
    (hg₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) :
    iteratedDeriv 2 (fun a => pulse g c t (lineRadius x v a)) 0 =
      ∑ i, ∑ j, v i * v j*
        spatialHessian x r (firstRadius g g₁ c t r) (secondRadius g g₁ g₂ c t r) i j := by
  have hR : lineRadius x v 0 = r := by
    unfold lineRadius
    simp [hx, Real.sqrt_sq hr.le]
  have he := linear_radial_curvature g g₁ g₂ c t 0 x v hc (by rw [hR]; exact hr) hg₁ hg₂
  dsimp only at he
  rw [hR] at he
  rw [curvature_spatialHessian x v r _ _ hr.ne']
  simpa [lineDot] using he

/-- The temporal second derivative of the same pulse equals the native
optical speed squared times the trace of the spatial Hessian. -/
theorem time_wave_curvature (g g₁ g₂ : ℝ → ℝ) (t r : ℝ) (x : Fin 3 → ℝ)
    (hr : r ≠ 0) (hx : ∑ i, (x i) ^ 2 = r ^ 2)
    (hg₁ : ∀ y, HasDerivAt g (g₁ y) y)
    (hg₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) :
    let c := Real.sqrt 12
    iteratedDeriv 2 (fun s => pulse g c s r) t =
      12 * C19Core.CoarseGraining.trace
        (spatialHessian x r (firstRadius g g₁ c t r) (secondRadius g g₁ g₂ c t r)) := by
  let c := Real.sqrt 12
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hc2 : c ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have he : deriv (fun s => pulse g c s r) = fun s => pulse g₁ c s r := by
    funext s
    exact (firstTime_hasDerivAt g (g₁ (s - r / c)) c s r (hg₁ _)).deriv
  change iteratedDeriv (1 + 1) (fun s => pulse g c s r) t = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, he]
  have hd := (outgoing_wave_trace g g₁ g₂ c t r x hc hr hx (hg₂ _)).deriv
  rw [hc2] at hd
  exact hd

end
end YoungInterference.Radial
