/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Readout

/-! Vacuum Maxwell equations on all spacetime points for a single wave vector.
The differential operators below are coordinate partials, using the affine
phase along each coordinate line. The field values are the face limits. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology

/-- Derivative along a coordinate line with phase rate r. -/
def partialAt (f : ℝ → ℝ) (θ r : ℝ) := deriv (fun s => f (θ + s*r)) 0

/-- Three spatial partials of each component of the observed field. -/
def gradient (k : V) (f : ℝ → V) (θ : ℝ) (a j : Fin 3) :=
  partialAt (fun r => f r j) θ (k a)

/-- Trace of the spatial derivative matrix. -/
def divergence (k : V) (f : ℝ → V) (θ : ℝ) :=
  let g := gradient k f θ
  g 0 0 + g 1 1 + g 2 2

/-- Spatial curl of the field along the plane-wave phase. -/
def curl (k : V) (f : ℝ → V) (θ : ℝ) := spin (gradient k f θ)

/-- Time derivative at a fixed spatial position. -/
def dt (k : V) (f : ℝ → V) (θ : ℝ) (j : Fin 3) :=
  partialAt (fun r => f r j) θ (-freq k)

theorem partial_chain {f : ℝ → ℝ} {θ y : ℝ} (h : HasDerivAt f y θ) (r : ℝ) :
    partialAt f θ r = y * r := by
  have hf : HasDerivAt f y (θ + 0*r) := by simpa using h
  have g := hf.comp (h := fun s => θ + s*r) 0
    (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add θ)
  rw [one_mul] at g
  exact g.deriv

/-- Coordinate displacements in ordinary x, y, z, t yield these same lines. -/
theorem phase_lines (k x : V) (t s : ℝ) (a : Fin 3) :
    phase k (fun j => x j + if j=a then s else 0) t = phase k x t + s*k a ∧
    phase k x (t+s) = phase k x t + s*(-freq k) := by
  fin_cases a <;> constructor <;> simp [phase, inner3] <;> ring

theorem curl_chain {f : ℝ → V} {θ : ℝ} {y : V}
    (h : ∀ j, HasDerivAt (fun s => f s j) (y j) θ) (k : V) :
    curl k f θ = cross3 k y ∧ divergence k f θ = inner3 k y ∧
    dt k f θ = scale (-freq k) y := by
  have g (a j) : gradient k f θ a j = y j * k a := partial_chain (h j) (k a)
  refine ⟨?_,?_,?_⟩
  · exact congrArg antisymmetricComponents (funext fun a => funext fun j =>
      (g a j).trans (mul_comm (y j) (k a)))
  · simp only [divergence, g, inner3]; ring
  · funext j; exact (partial_chain (h j) _).trans (mul_comm _ _)

variable {k : V} (m : Mode k)

/-- Second phase derivative of the real carrier. -/
def bend (θ : ℝ) (j : Fin 3) :=
  -(m.u j * Real.cos θ) - m.v j * Real.sin θ

theorem tangent_deriv (θ : ℝ) (j : Fin 3) :
    HasDerivAt (fun r => tangent m r j) (bend m θ j) θ := by
  have h := ((Real.hasDerivAt_sin θ).const_mul (m.u j)).neg.fun_add
    ((Real.hasDerivAt_cos θ).const_mul (m.v j))
  simpa [tangent, bend, sub_eq_add_neg] using h

theorem bend_transverse (θ : ℝ) : inner3 k (bend m θ) = 0 := by
  have u := m.transverseU
  have v := m.transverseV
  unfold inner3 at *
  unfold bend
  linear_combination -Real.cos θ * u - Real.sin θ * v

theorem electric_deriv (θ : ℝ) (j : Fin 3) :
    HasDerivAt (fun r => electric m r j) (scale (freq k) (bend m θ) j) θ :=
  (tangent_deriv m θ j).const_mul _

theorem magnetic_deriv (θ : ℝ) (j : Fin 3) :
    HasDerivAt (fun r => magnetic m r j) (cross3 k (bend m θ) j) θ := by
  have g (a b : Fin 3) := ((tangent_deriv m θ b).const_mul (k a)).fun_sub
    ((tangent_deriv m θ a).const_mul (k b))
  fin_cases j
  · exact g 1 2
  · exact g 2 0
  · exact g 0 1

/-- The four vacuum laws at a single phase in the native speed convention. -/
def MaxwellAt (k : V) (E B : ℝ → V) (θ : ℝ) : Prop :=
  divergence k E θ = 0 ∧ divergence k B θ = 0 ∧
  (∀ j, dt k B θ j = -curl k E θ j) ∧
  (∀ j, dt k E θ j = 12 * curl k B θ j)

theorem vacuum (θ : ℝ) : MaxwellAt k (electric m) (magnetic m) θ := by
  obtain ⟨ce, de, te⟩ := curl_chain (f := electric m) (electric_deriv m θ) k
  obtain ⟨cb, db, tb⟩ := curl_chain (f := magnetic m) (magnetic_deriv m θ) k
  have p := bend_transverse m θ
  unfold MaxwellAt
  rw [ce, de, te, cb, db, tb, perpendicular]
  refine ⟨?_, rfl, ?_, ?_⟩
  · unfold inner3 scale
    unfold inner3 at p
    linear_combination freq k * p
  · intro j; fin_cases j <;> simp [scale, cross3, antisymmetricComponents] <;> ring
  · intro j
    rw [triple, p]
    unfold scale
    linear_combination -bend m θ j * freq_sq k

/-- Same preparation from the action through both real face limits. -/
theorem action_to_maxwell (x : V) (t : ℝ) :
    let θ := phase k x t
    (∀ e, Stage1.FreelyEvolves tick (history m e)) ∧
    (∀ j, Tendsto (fun e => timeReading m θ e j) (𝓝[≠] 0) (𝓝 (electric m θ j))) ∧
    (∀ j, Tendsto (fun e => spin (faceReading m θ e) j) (𝓝[≠] 0) (𝓝 (magnetic m θ j))) ∧
    MaxwellAt k (electric m) (magnetic m) θ :=
  ⟨native_wave m, electric_limit m _, magnetic_limit m _, vacuum m _⟩

end
end LeanEinstein.Wave
