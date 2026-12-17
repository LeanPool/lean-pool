/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Force

/-! # Transverse variations about an aligned background -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type} [Fintype S]

/-- Linearized force on transverse perturbations of an aligned background. -/
def tangent (G : C19Lattice S) (r p u v : S → ℂ) : State S :=
  let j := lap G (area r p u v)
  fields 0 0
    (fun i => lap G u i + j i * star (p i) / 361 - (loadR (r i) (p i) 0 0 : ℂ) * u i)
    (fun i => -j i * star (r i) / 361 - (loadP (r i) (p i) 0 0 : ℂ) * v i)

/-- Componentwise derivative of a state-valued curve at parameter zero. -/
def Along (f : ℝ → State S) (s : State S) :=
  ∀ i k, HasDerivAt (fun t => (f t).chi i k) (s.chi i k) 0 ∧
    HasDerivAt (fun t => (f t).psi i k) (s.psi i k) 0

omit [Fintype S] in
theorem lap_scale (G : C19Lattice S) (f : S → ℂ) (t : ℝ) (i : S) :
    lap G (scale t f) i = (t : ℂ) * lap G f i := by
  unfold lap scale
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem ray (x : ℂ) : HasDerivAt (fun t : ℝ => (t : ℂ) * x) x 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const x)

theorem loads (r p u v : ℂ) :
    HasDerivAt (fun t : ℝ => (loadR r p (t * u) (t * v) : ℂ)) 0 0 ∧
    HasDerivAt (fun t : ℝ => (loadP r p (t * u) (t * v) : ℂ)) 0 0 := by
  have dn (x : ℂ) : HasDerivAt (fun t : ℝ => Complex.normSq (t*x)) 0 0 := by
    simpa [map_mul, Complex.normSq_ofReal] using
      (((hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))).mul_const (Complex.normSq x))
  have a := (dn u).const_add (Complex.normSq r)
  have b := (dn v).const_add (Complex.normSq p)
  constructor
  · have hi :=
      (((((a.sub_const 361).pow 5).const_mul 3).div_const ((19:ℝ)^8)).add b).ofReal_comp
    norm_num [loadR, radial] at hi ⊢
    exact hi
  · simpa [loadP] using (((a.add_const (Complex.normSq p)).add (dn v)).ofReal_comp)

/-- Differentiate all six acceleration coordinates at the same aligned state. -/
theorem acceleration_tangent (G : C19Lattice S) (r p u v : S → ℂ) :
    Along (fun t => acceleration (fields r p (scale t u) (scale t v)) (c19Bond G))
      (tangent G r p u v) := by
  intro i k
  have sc (t : ℝ) : area r p (scale t u) (scale t v) = scale t (area r p u v) := by
    funext j
    unfold area scale
    ring
  have j := ray (lap G (area r p u v) i)
  obtain ⟨a,b⟩ := loads (r i) (p i) (u i) (v i)
  simp only [native, push, tangent, sc, lap_scale]
  fin_cases k
  · constructor
    · simpa [fields, scale] using! (((ray (lap G u i)).add
        ((j.mul_const (star (p i))).div_const 361)).sub (a.mul (ray (u i))))
    · simpa [fields, scale] using! (((j.neg.mul_const (star (r i))).div_const 361).sub
        (b.mul (ray (v i))))
  · constructor <;> exact hasDerivAt_const _ _
  · constructor
    · simpa [fields, scale] using! ((((j.mul (ray (v i)).star).div_const 361).const_sub
        (lap G r i)).sub (a.mul_const (r i)))
    · simpa [fields, scale] using! (((j.mul (ray (u i)).star).div_const 361).sub
        (b.mul_const (p i)))

/-- Linearized Verlet update of the two transverse fields from successive input layers. -/
def step (h : ℝ) (G : C19Lattice S) (r p oldU oldV u v : S → ℂ) : State S :=
  let a := tangent G r p u v
  fields 0 0 (fun i => 2 * u i - oldU i + (h : ℂ) ^ 2 * a.chi i 0)
    (fun i => 2 * v i - oldV i + (h : ℂ) ^ 2 * a.psi i 0)

/-- Two independent input layers. Only the current background enters the force. -/
theorem verlet_tangent (h : ℝ) (G : C19Lattice S) (R P r p oldU oldV u v : S → ℂ) :
    Along (fun t => advance h (c19Bond G)
      (fields R P (scale t oldU) (scale t oldV)) (fields r p (scale t u) (scale t v)))
      (step h G r p oldU oldV u v) := by
  intro i k
  obtain ⟨a,b⟩ := acceleration_tangent G r p u v i k
  unfold advance
  fin_cases k
  · exact ⟨(((ray (u i)).const_mul 2).sub (ray (oldU i))).add (a.const_mul _),
      (((ray (v i)).const_mul 2).sub (ray (oldV i))).add (b.const_mul _)⟩
  · constructor
    · simpa [step, fields, tangent] using (a.const_mul ((h:ℂ)^2)).const_add (2*0-0)
    · simpa [step, fields, tangent] using (b.const_mul ((h:ℂ)^2)).const_add (2*0-0)
  · constructor
    · simpa [step, fields, tangent] using (a.const_mul ((h:ℂ)^2)).const_add (2*r i-R i)
    · simpa [step, fields, tangent] using (b.const_mul ((h:ℂ)^2)).const_add (2*p i-P i)

end
end LeanMetric
